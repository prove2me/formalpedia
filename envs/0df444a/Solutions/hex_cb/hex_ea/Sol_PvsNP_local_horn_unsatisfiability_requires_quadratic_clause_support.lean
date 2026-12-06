-- Prove2me | solution 1 for PvsNP.local_horn_unsatisfiability_requires_quadratic_clause_support
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T21:22:27.080188+00:00
-- url     : https://prove2.me/submissions/cdff912a-deb4-4039-bfac-677461e2fc83

import Mathlib

set_option autoImplicit false

namespace PvsNP.LocalHornLeastModel

variable {Site Symbol : Type*}

/-- A single synchronous update with two named neighbors. -/
def evolution (left right : Site → Site) (rule : Symbol → Symbol → Symbol → Symbol)
    (initial : Site → Symbol) : ℕ → Site → Symbol
  | 0 => initial
  | t + 1 => fun i =>
      let row := evolution left right rule initial t
      rule (row (left i)) (row i) (row (right i))

/-- Two-premise Horn rules, with auxiliary atoms for the first two reads. -/
structure Model (left right : Site → Site) (rule : Symbol → Symbol → Symbol → Symbol)
    (initial : Site → Symbol) (limit : ℕ) where
  cell : ℕ → Site → Symbol → Prop
  pair : ℕ → Site → Symbol → Symbol → Prop
  seeded : ∀ i, cell 0 i (initial i)
  seesPair : ∀ t < limit, ∀ i a b, cell t (left i) a → cell t i b → pair t i a b
  evolves : ∀ t < limit, ∀ i a b c, pair t i a b → cell t (right i) c → cell (t + 1) i (rule a b c)

/-- The literal computed tableau, with no extra positive atoms. -/
def exactModel (left right : Site → Site) (rule : Symbol → Symbol → Symbol → Symbol)
    (initial : Site → Symbol) (limit : ℕ) : Model left right rule initial limit where
  cell t i a := evolution left right rule initial t i = a
  pair t i a b := evolution left right rule initial t (left i) = a ∧
    evolution left right rule initial t i = b
  seeded _ := rfl
  seesPair _ _ _ _ _ h₁ h₂ := ⟨h₁, h₂⟩
  evolves t _ i a b c h₁ h₂ := by
    change rule (evolution left right rule initial t (left i))
      (evolution left right rule initial t i) (evolution left right rule initial t (right i)) =
      rule a b c
    rw [h₁.1, h₁.2, h₂]

/-- Every satisfying assignment of the positive formula includes the
true run. No exclusivity axioms on symbols are needed. -/
theorem forcedCell {left right : Site → Site} {rule : Symbol → Symbol → Symbol → Symbol}
    {initial : Site → Symbol} {limit : ℕ} (m : Model left right rule initial limit)
    (t : ℕ) (bound : t ≤ limit) :
    ∀ i, m.cell t i (evolution left right rule initial t i) := by
  induction t with
  | zero => exact m.seeded
  | succ t ih =>
    intro i
    have step : t < limit := by omega
    have previous := ih step.le
    exact m.evolves t step i _ _ _ (m.seesPair t step i _ _ (previous _) (previous _)) (previous _)

/-- Adding just one negative query literal is unsatisfiable exactly
when it asks to exclude the actual terminal symbol. -/
theorem forbidding_actual_unsat (left right : Site → Site) (rule : Symbol → Symbol → Symbol → Symbol)
    (initial : Site → Symbol) (limit : ℕ) (site : Site) (excluded : Symbol) :
    (¬ ∃ m : Model left right rule initial limit, ¬ m.cell limit site excluded) ↔
    evolution left right rule initial limit site = excluded := by
  constructor
  · intro unsat
    by_contra unequal
    exact unsat ⟨exactModel left right rule initial limit, unequal⟩
  · rintro actual ⟨m, forbids⟩
    exact forbids (actual ▸ forcedCell m limit le_rfl site)


end PvsNP.LocalHornLeastModel

namespace PvsNP.HornProofCone

open scoped BigOperators

/-- In the local Horn template, a derived cell at positive time needs
all three adjacent cells from the previous time. -/
def PremiseClosed (used : Finset (ℕ × ℤ)) : Prop :=
  ∀ t z, (t + 1, z) ∈ used →
    (t, z - 1) ∈ used ∧ (t, z) ∈ used ∧ (t, z + 1) ∈ used

private def point (time : ℕ) : ℤ ↪ ℕ × ℤ :=
  ⟨fun x => (time, x), fun _ _ same => congrArg Prod.snd same⟩

private noncomputable def row (time : ℕ) (origin : ℤ) (lag : ℕ) : Finset (ℕ × ℤ) :=
  (Finset.Icc (origin - (lag : ℤ)) (origin + (lag : ℤ))).map (point (time - lag))

/-- Clock layers in the backward spatial cone of the supplied endpoint. -/
noncomputable def cone (time : ℕ) (origin : ℤ) : Finset (ℕ × ℤ) :=
  (Finset.range (time + 1)).biUnion (row time origin)

theorem mem_cone_iff {time : ℕ} {origin : ℤ} {x : ℕ × ℤ} :
    x ∈ cone time origin ↔ x.1 ≤ time ∧
      origin - ((time - x.1 : ℕ) : ℤ) ≤ x.2 ∧ x.2 ≤ origin + ((time - x.1 : ℕ) : ℤ) := by
  constructor
  · intro h
    obtain ⟨lag, before, hrow⟩ := Finset.mem_biUnion.mp h
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hrow
    have bound : lag ≤ time := Nat.lt_succ_iff.mp (Finset.mem_range.mp before)
    have interval := Finset.mem_Icc.mp hz
    change time - lag ≤ time ∧
      origin - ((time - (time - lag) : ℕ) : ℤ) ≤ z ∧
      z ≤ origin + ((time - (time - lag) : ℕ) : ℤ)
    rw [Nat.sub_sub_self bound]
    exact ⟨Nat.sub_le _ _, interval⟩
  · rintro ⟨before, lower, upper⟩
    refine Finset.mem_biUnion.mpr ⟨time - x.1, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finset.mem_map.mpr ⟨x.2, Finset.mem_Icc.mpr ⟨lower, upper⟩, by
      change (time - (time - x.1), x.2) = x
      rw [Nat.sub_sub_self before]⟩

theorem cone_used (used : Finset (ℕ × ℤ)) (closed : PremiseClosed used)
    (time : ℕ) (origin : ℤ) (terminal : (time, origin) ∈ used) :
    cone time origin ⊆ used := by
  have layer (lag : ℕ) (bounded : lag ≤ time) :
      ∀ z : ℤ, origin - (lag : ℤ) ≤ z → z ≤ origin + (lag : ℤ) → (time - lag, z) ∈ used := by
    induction lag with
    | zero =>
      intro z lo hi
      have e : z = origin := by omega
      simpa [e] using terminal
    | succ lag ih =>
      intro z lo hi
      have b : lag ≤ time := by omega
      have htime : time - (lag + 1) + 1 = time - lag := by omega
      by_cases low : z < origin - (lag : ℤ)
      · have p := ih b (z + 1) (by push_cast at lo; omega) (by omega)
        rw [← htime] at p
        simpa using (closed _ _ p).1
      · by_cases high : origin + (lag : ℤ) < z
        · have p := ih b (z - 1) (by omega) (by push_cast at hi; omega)
          rw [← htime] at p
          simpa using (closed _ _ p).2.2
        · have p := ih b z (by omega) (by omega)
          rw [← htime] at p
          exact (closed _ _ p).2.1
  intro x hx
  obtain ⟨lag, hLag, hRow⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hRow
  have bounded := Nat.lt_succ_iff.mp (Finset.mem_range.mp hLag)
  exact layer lag bounded z (Finset.mem_Icc.mp hz).1 (Finset.mem_Icc.mp hz).2

private theorem sum_odd_layers (time : ℕ) :
    (∑ lag ∈ Finset.range (time + 1), (2 * lag + 1)) = (time + 1)^2 := by
  induction time with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + 1 = (n + 1).succ by omega, Finset.sum_range_succ, ih]
    simp only [Nat.succ_eq_add_one]
    ring

theorem cone_card (time : ℕ) (origin : ℤ) : (cone time origin).card = (time + 1)^2 := by
  have disjoint : (↑(Finset.range (time + 1)) : Set ℕ).PairwiseDisjoint (row time origin) := by
    intro a ha b hb neq
    refine Finset.disjoint_left.mpr ?_
    intro x xa xb
    obtain ⟨za, _, eza⟩ := Finset.mem_map.mp xa
    obtain ⟨zb, _, ezb⟩ := Finset.mem_map.mp xb
    have eq := congrArg Prod.fst (eza.trans ezb.symm)
    change time - a = time - b at eq
    have ha' : a < time + 1 := Finset.mem_range.mp ha
    have hb' : b < time + 1 := Finset.mem_range.mp hb
    omega
  rw [cone, Finset.card_biUnion disjoint, ← sum_odd_layers]
  apply Finset.sum_congr rfl
  intro lag _
  rw [row, Finset.card_map, Int.card_Icc]
  omega

/-- Even a shared proof DAG must name at least quadratically many
distinct time-site conclusions when each derivation uses the local
three-premise rule. -/
theorem verification_budget (used : Finset (ℕ × ℤ)) (closed : PremiseClosed used)
    (time : ℕ) (origin : ℤ) (terminal : (time, origin) ∈ used) :
    (time + 1)^2 ≤ used.card := by
  have bound := Finset.card_le_card (cone_used used closed time origin terminal)
  rwa [cone_card] at bound


end PvsNP.HornProofCone

namespace PvsNP.HornEssentialCore

inductive Clause (Symbol : Type*) where
  | seed (site : ℤ)
  | reads (time : ℕ) (site : ℤ) (left center : Symbol)
  | update (time : ℕ) (site : ℤ) (left center right : Symbol)
  deriving DecidableEq

inductive Omitted where
  | seed (site : ℤ)
  | reads (time : ℕ) (site : ℤ)
  | update (time : ℕ) (site : ℤ)
  deriving DecidableEq

variable {Symbol : Type*}

abbrev trace (rule : Symbol → Symbol → Symbol → Symbol) (initial : ℤ → Symbol) :=
  PvsNP.LocalHornLeastModel.evolution (fun i => i-1) (fun i => i+1) rule initial

def Omitted.clauseAt (rule : Symbol → Symbol → Symbol → Symbol) (initial : ℤ → Symbol)
    (omitted : Omitted) : Clause Symbol :=
  match omitted with
  | .seed i => .seed i
  | .reads t i => .reads t i (trace rule initial t (i-1)) (trace rule initial t i)
  | .update t i =>
    .update t i (trace rule initial t (i-1)) (trace rule initial t i) (trace rule initial t (i+1))

def available (omitted : Omitted) : ℕ → ℤ → Prop
  | 0, i => omitted ≠ .seed i
  | t+1, i => omitted ≠ .reads t i ∧ omitted ≠ .update t i ∧
    available omitted t (i-1) ∧ available omitted t i ∧ available omitted t (i+1)

def remainingCell (rule : Symbol → Symbol → Symbol → Symbol) (initial : ℤ → Symbol)
    (omitted : Omitted) (time : ℕ) (site : ℤ) (symbol : Symbol) : Prop :=
  available omitted time site ∧ trace rule initial time site = symbol

def remainingPair (rule : Symbol → Symbol → Symbol → Symbol) (initial : ℤ → Symbol)
    (omitted : Omitted) (time : ℕ) (site : ℤ) (left center : Symbol) : Prop :=
  omitted ≠ .reads time site ∧
    remainingCell rule initial omitted time (site-1) left ∧
    remainingCell rule initial omitted time site center

def Holds (rule : Symbol → Symbol → Symbol → Symbol) (initial : ℤ → Symbol)
    (cell : ℕ → ℤ → Symbol → Prop) (pair : ℕ → ℤ → Symbol → Symbol → Prop) :
    Clause Symbol → Prop
  | .seed i => cell 0 i (initial i)
  | .reads t i a b => cell t (i-1) a → cell t i b → pair t i a b
  | .update t i a b c => pair t i a b → cell t (i+1) c → cell (t+1) i (rule a b c)

/-- Deleting a genuine clause makes the remaining positive theory true
under the actual facts with precisely the unavailable cells suppressed. -/
theorem satisfies_other_clauses (rule : Symbol → Symbol → Symbol → Symbol)
    (initial : ℤ → Symbol) (omitted : Omitted) (clause : Clause Symbol)
    (kept : omitted.clauseAt rule initial ≠ clause) :
    Holds rule initial (remainingCell rule initial omitted) (remainingPair rule initial omitted) clause := by
  cases clause with
  | seed i =>
    change omitted ≠ .seed i ∧ trace rule initial 0 i = initial i
    exact ⟨fun e => kept (by simp [e, Omitted.clauseAt]), rfl⟩
  | reads t i a b =>
    intro left center
    refine ⟨?_, left, center⟩
    intro equal
    apply kept
    simp only [equal, Omitted.clauseAt]
    rw [left.2, center.2]
  | update t i a b c =>
    intro leftCenter right
    have unmarked : omitted ≠ .update t i := by
      intro equal
      apply kept
      simp only [equal, Omitted.clauseAt]
      rw [leftCenter.2.1.2, leftCenter.2.2.2, right.2]
    refine ⟨⟨leftCenter.1, unmarked, leftCenter.2.1.1, leftCenter.2.2.1, right.1⟩, ?_⟩
    change rule (trace rule initial t (i-1)) (trace rule initial t i) (trace rule initial t (i+1)) =
      rule a b c
    rw [leftCenter.2.1.2, leftCenter.2.2.2, right.2]

def Omitted.origin : Omitted → ℕ × ℤ
  | .seed i => (0, i)
  | .reads t i | .update t i => (t+1, i)

theorem missing_at_origin (omitted : Omitted) :
    ¬ available omitted omitted.origin.1 omitted.origin.2 := by
  cases omitted <;> simp [Omitted.origin, available]

/-- A retained terminal fact implies availability at every point of its
backward cone. -/
theorem available_before (omitted : Omitted) (time lag : ℕ) (terminal : ℤ)
    (bounded : lag ≤ time) (accepted : available omitted time terminal) :
    ∀ site : ℤ, terminal - (lag : ℤ) ≤ site → site ≤ terminal + (lag : ℤ) →
      available omitted (time - lag) site := by
  induction lag with
  | zero =>
    intro site lo hi
    have same : site = terminal := by omega
    simpa [same] using accepted
  | succ lag ih =>
    intro site lo hi
    have earlier : lag ≤ time := by omega
    have sameTime : time - (lag + 1) + 1 = time - lag := by omega
    by_cases below : site < terminal - (lag : ℤ)
    · have previous := ih earlier (site+1) (by push_cast at lo; omega) (by omega)
      rw [← sameTime] at previous
      simpa only [Int.add_sub_cancel] using previous.2.2.1
    · by_cases above : terminal + (lag : ℤ) < site
      · have previous := ih earlier (site-1) (by omega) (by push_cast at hi; omega)
        rw [← sameTime] at previous
        simpa only [Int.sub_add_cancel] using previous.2.2.2.2
      · have previous := ih earlier site (by omega) (by omega)
        rw [← sameTime] at previous
        exact previous.2.2.2.1

def Satisfiable [DecidableEq Symbol] (rule : Symbol → Symbol → Symbol → Symbol)
    (initial : ℤ → Symbol) (used : Finset (Clause Symbol)) (limit : ℕ)
    (site : ℤ) (forbidden : Symbol) : Prop :=
  ∃ cell pair, (∀ c ∈ used, Holds rule initial cell pair c) ∧ ¬ cell limit site forbidden

/-- Every positive premise selected by the actual run in the cone is
essential, even when the refutation is allowed arbitrary inferences. -/
theorem essential_clause [DecidableEq Symbol] (rule : Symbol → Symbol → Symbol → Symbol)
    (initial : ℤ → Symbol) (used : Finset (Clause Symbol)) (limit : ℕ)
    (site : ℤ) (forbidden : Symbol) (unsat : ¬ Satisfiable rule initial used limit site forbidden)
    (omitted : Omitted) (withinTime : omitted.origin.1 ≤ limit)
    (withinLeft : site - ((limit - omitted.origin.1 : ℕ) : ℤ) ≤ omitted.origin.2)
    (withinRight : omitted.origin.2 ≤ site + ((limit - omitted.origin.1 : ℕ) : ℤ)) :
    omitted.clauseAt rule initial ∈ used := by
  by_contra absent
  apply unsat
  refine ⟨remainingCell rule initial omitted, remainingPair rule initial omitted, ?_, ?_⟩
  · intro c hc
    exact satisfies_other_clauses rule initial omitted c (fun e => absent (e.symm ▸ hc))
  · intro h
    have earlier := available_before omitted limit (limit - omitted.origin.1) site
      (Nat.sub_le _ _) h.1 omitted.origin.2 withinLeft withinRight
    rw [Nat.sub_sub_self withinTime] at earlier
    exact missing_at_origin omitted earlier

private def clauseSite : Clause Symbol → ℕ × ℤ
  | .seed i => (0, i)
  | .reads t i _ _ => (t, i)
  | .update t i _ _ _ => (t+1, i)

private def cellClause (rule : Symbol → Symbol → Symbol → Symbol) (initial : ℤ → Symbol) :
    ℕ × ℤ → Clause Symbol
  | (0, i) => .seed i
  | (t+1, i) => (Omitted.update t i).clauseAt rule initial

private def cellKey (rule : Symbol → Symbol → Symbol → Symbol) (initial : ℤ → Symbol) :
    ℕ × ℤ ↪ Clause Symbol where
  toFun := cellClause rule initial
  inj' := by
    have recovery (x : ℕ × ℤ) : clauseSite (cellClause rule initial x) = x := by
      obtain ⟨t, i⟩ := x
      cases t <;> rfl
    intro x y same
    simpa only [recovery] using congrArg clauseSite same

private def pairKey (rule : Symbol → Symbol → Symbol → Symbol) (initial : ℤ → Symbol) :
    ℕ × ℤ ↪ Clause Symbol where
  toFun := fun (t, i) => (Omitted.reads t i).clauseAt rule initial
  inj' := by
    intro x y same
    exact congrArg clauseSite same

open PvsNP.HornProofCone

private noncomputable def cellPremises (rule : Symbol → Symbol → Symbol → Symbol)
    (initial : ℤ → Symbol) (limit : ℕ) (site : ℤ) : Finset (Clause Symbol) :=
  (cone limit site).map (cellKey rule initial)

private noncomputable def pairPremises (rule : Symbol → Symbol → Symbol → Symbol)
    (initial : ℤ → Symbol) (limit : ℕ) (site : ℤ) : Finset (Clause Symbol) :=
  match limit with
  | 0 => ∅
  | t+1 => (cone t site).map (pairKey rule initial)

noncomputable def core [DecidableEq Symbol] (rule : Symbol → Symbol → Symbol → Symbol)
    (initial : ℤ → Symbol) (limit : ℕ) (site : ℤ) : Finset (Clause Symbol) :=
  cellPremises rule initial limit site ∪ pairPremises rule initial limit site

theorem core_card [DecidableEq Symbol] (rule : Symbol → Symbol → Symbol → Symbol)
    (initial : ℤ → Symbol) (limit : ℕ) (site : ℤ) :
    (core rule initial limit site).card = (limit+1)^2 + limit^2 := by
  have disjoint : Disjoint (cellPremises rule initial limit site)
      (pairPremises rule initial limit site) := by
    refine Finset.disjoint_left.mpr ?_
    intro c cell pair
    obtain ⟨⟨t,i⟩, _, rfl⟩ := Finset.mem_map.mp cell
    cases limit with
    | zero => exact Finset.notMem_empty _ pair
    | succ T =>
      obtain ⟨⟨s,j⟩, _, equal⟩ := Finset.mem_map.mp pair
      cases t <;> cases equal
  rw [core, Finset.card_union_of_disjoint disjoint, cellPremises, Finset.card_map, cone_card]
  cases limit <;> simp [pairPremises, cone_card]

private theorem shift_pair {T t : ℕ} {z i : ℤ} :
    (t+1,i) ∈ cone (T+1) z ↔ (t,i) ∈ cone T z := by
  rw [mem_cone_iff, mem_cone_iff]
  simp [Nat.succ_sub_succ_eq_sub]

theorem core_subset_of_unsat [DecidableEq Symbol] (rule : Symbol → Symbol → Symbol → Symbol)
    (initial : ℤ → Symbol) (used : Finset (Clause Symbol)) (limit : ℕ) (site : ℤ)
    (forbidden : Symbol) (unsat : ¬ Satisfiable rule initial used limit site forbidden) :
    core rule initial limit site ⊆ used := by
  intro clause member
  rcases Finset.mem_union.mp member with hcell | hpair
  · obtain ⟨⟨t,i⟩, hsite, rfl⟩ := Finset.mem_map.mp hcell
    obtain ⟨hTime, hLeft, hRight⟩ := mem_cone_iff.mp hsite
    cases t with
    | zero =>
      exact essential_clause rule initial used limit site forbidden unsat (.seed i) hTime hLeft hRight
    | succ t =>
      exact essential_clause rule initial used limit site forbidden unsat (.update t i) hTime hLeft hRight
  · cases limit with
    | zero => exact (Finset.notMem_empty _ hpair).elim
    | succ T =>
      obtain ⟨⟨t,i⟩, hsite, rfl⟩ := Finset.mem_map.mp hpair
      obtain ⟨hTime, hLeft, hRight⟩ := mem_cone_iff.mp (shift_pair.mpr hsite)
      exact essential_clause rule initial used (T+1) site forbidden unsat (.reads t i)
        hTime hLeft hRight

theorem core_derives_actual [DecidableEq Symbol] (rule : Symbol → Symbol → Symbol → Symbol)
    (initial : ℤ → Symbol) (used : Finset (Clause Symbol)) (limit : ℕ) (site : ℤ)
    (included : core rule initial limit site ⊆ used)
    (cell : ℕ → ℤ → Symbol → Prop) (pair : ℕ → ℤ → Symbol → Symbol → Prop)
    (hp : ∀ c ∈ used, Holds rule initial cell pair c) :
    cell limit site (trace rule initial limit site) := by
  have facts : ∀ t i, (t,i) ∈ cone limit site → cell t i (trace rule initial t i) := by
    intro t
    induction t with
    | zero =>
      intro i atSite
      exact hp _ (included (Finset.mem_union_left _ (Finset.mem_map_of_mem _ atSite)))
    | succ t ih =>
      intro i atSite
      obtain ⟨hTime, hLeft, hRight⟩ := mem_cone_iff.mp atSite
      change site - ((limit - (t+1) : ℕ) : ℤ) ≤ i at hLeft
      change i ≤ site + ((limit - (t+1) : ℕ) : ℤ) at hRight
      change t+1 ≤ limit at hTime
      have expanded : limit - t = limit - (t+1) + 1 := by omega
      have inPrevious (j : ℤ) (lo : i-1 ≤ j) (hi : j ≤ i+1) :
          (t,j) ∈ cone limit site := by
        refine mem_cone_iff.mpr ⟨by omega, ?_, ?_⟩
        · change site - ((limit - t : ℕ) : ℤ) ≤ j
          rw [expanded, Nat.cast_add, Nat.cast_one]
          omega
        · change j ≤ site + ((limit - t : ℕ) : ℤ)
          rw [expanded, Nat.cast_add, Nat.cast_one]
          omega
      have pairMem : (Omitted.reads t i).clauseAt rule initial ∈ pairPremises rule initial limit site := by
        cases limit with
        | zero => omega
        | succ T => exact Finset.mem_map_of_mem (pairKey rule initial) (shift_pair.mp atSite)
      have pairH := hp _ (included (Finset.mem_union_right _ pairMem))
      have updateH := hp _ (included (Finset.mem_union_left (pairPremises rule initial limit site)
        (Finset.mem_map_of_mem (cellKey rule initial) atSite)))
      exact updateH
        (pairH (ih _ (inPrevious _ (by omega) (by omega)))
          (ih _ (inPrevious _ (by omega) (by omega))))
        (ih _ (inPrevious _ (by omega) (by omega)))
  exact facts limit site (mem_cone_iff.mpr (by simp))

theorem unsat_iff_core_subset [DecidableEq Symbol] (rule : Symbol → Symbol → Symbol → Symbol)
    (initial : ℤ → Symbol) (used : Finset (Clause Symbol)) (limit : ℕ) (site : ℤ) :
    (¬ Satisfiable rule initial used limit site (trace rule initial limit site)) ↔
      core rule initial limit site ⊆ used := by
  refine ⟨core_subset_of_unsat rule initial used limit site _, ?_⟩
  rintro h ⟨cell, pair, hp, denied⟩
  exact denied (core_derives_actual rule initial used limit site h cell pair hp)

theorem essential_budget [DecidableEq Symbol] (rule : Symbol → Symbol → Symbol → Symbol)
    (initial : ℤ → Symbol) (used : Finset (Clause Symbol)) (limit : ℕ) (site : ℤ)
    (forbidden : Symbol) (unsat : ¬ Satisfiable rule initial used limit site forbidden) :
    (limit+1)^2 + limit^2 ≤ used.card := by
  rw [← core_card rule initial limit site]
  exact Finset.card_le_card (core_subset_of_unsat rule initial used limit site forbidden unsat)

end PvsNP.HornEssentialCore

theorem solution {S : Type} [DecidableEq S]
    (rule : S → S → S → S) (initial : ℤ → S)
    (seeds : Finset ℤ) (reads : Finset (ℕ × ℤ × S × S))
    (updates : Finset (ℕ × ℤ × S × S × S)) (T : ℕ) (z : ℤ) (forbidden : S)
    (unsat : ¬ ∃ (cell : ℕ → ℤ → S → Prop) (pair : ℕ → ℤ → S → S → Prop),
      (∀ i ∈ seeds, cell 0 i (initial i)) ∧
      (∀ t i a b, (t,i,a,b) ∈ reads → cell t (i-1) a → cell t i b → pair t i a b) ∧
      (∀ t i a b c, (t,i,a,b,c) ∈ updates →
        pair t i a b → cell t (i+1) c → cell (t+1) i (rule a b c)) ∧
      ¬ cell T z forbidden) :
    (T+1)^2 + T^2 ≤ seeds.card + reads.card + updates.card := by
  let seedKey : ℤ ↪ PvsNP.HornEssentialCore.Clause S :=
    ⟨.seed, fun _ _ same => PvsNP.HornEssentialCore.Clause.seed.inj same⟩
  let readKey : (ℕ × ℤ × S × S) ↪ PvsNP.HornEssentialCore.Clause S :=
    ⟨fun (t,i,a,b) => .reads t i a b, by
      rintro ⟨t,i,a,b⟩ ⟨u,j,c,d⟩ h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := PvsNP.HornEssentialCore.Clause.reads.inj h
      rfl⟩
  let updateKey : (ℕ × ℤ × S × S × S) ↪ PvsNP.HornEssentialCore.Clause S :=
    ⟨fun (t,i,a,b,c) => .update t i a b c, by
      rintro ⟨t,i,a,b,c⟩ ⟨u,j,d,e,f⟩ h
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := PvsNP.HornEssentialCore.Clause.update.inj h
      rfl⟩
  let used := (seeds.map seedKey ∪ reads.map readKey) ∪ updates.map updateKey
  have notSat : ¬ PvsNP.HornEssentialCore.Satisfiable rule initial used T z forbidden := by
    rintro ⟨cell, pair, contains, denied⟩
    refine unsat ⟨cell, pair, ?_, ?_, ?_, denied⟩
    · intro i hi
      exact contains _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_map_of_mem seedKey hi)))
    · intro t i a b h
      exact contains _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_map_of_mem readKey h)))
    · intro t i a b c h
      exact contains _ (Finset.mem_union_right _ (Finset.mem_map_of_mem updateKey h))
  apply (PvsNP.HornEssentialCore.essential_budget rule initial used T z forbidden notSat).trans
  dsimp only [used]
  calc
    _ ≤ (seeds.map seedKey ∪ reads.map readKey).card + (updates.map updateKey).card :=
      Finset.card_union_le _ _
    _ ≤ (seeds.map seedKey).card + (reads.map readKey).card + (updates.map updateKey).card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = _ := by simp only [Finset.card_map]
