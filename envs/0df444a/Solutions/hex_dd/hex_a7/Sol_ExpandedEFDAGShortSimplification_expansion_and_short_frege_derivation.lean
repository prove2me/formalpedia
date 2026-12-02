-- Prove2me | solution 1 for ExpandedEFDAGShortSimplification.expansion_and_short_frege_derivation
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-01T09:57:49.654155+00:00
-- url     : https://prove2.me/submissions/026c55a0-51f7-4ae4-8f05-1e04618f3a43

import Definitions.hex_fa.hex_ea.Def_Def_ExpandedEFDAGShortSimplification
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Ring

-- Source module: ExpandedProgress
namespace ExpandedEFDAGShortSimplification

theorem fullyExpanded_occurrences_zero (n : Nat) :
    occurrences 0 (fullyExpanded n) = 2 ^ n := by
  induction n with
  | zero => simp [fullyExpanded, x, occurrences]
  | succ n ih =>
      have hu : 3 * n + 2 ≠ 0 := by omega
      have hv : 3 * n + 3 ≠ 0 := by omega
      simp [fullyExpanded, disj, conj, occurrences, u, v, hu, hv, ih, Nat.pow_succ]
      omega

theorem simplified_occurrences_zero (n : Nat) :
    occurrences 0 (simplified n) = 1 := by
  induction n with
  | zero => simp [simplified, x, occurrences]
  | succ n ih =>
      have hu : 3 * n + 2 ≠ 0 := by omega
      have hv : 3 * n + 3 ≠ 0 := by omega
      simp [simplified, conj, disj, occurrences, u, v, hu, hv, ih]

/-- The extension at stage `i` introduces a variable distinct from the
variables used for the two side conditions at that stage. -/
theorem extension_variable_fresh (i : Nat) :
    z (i + 1) ≠ u i ∧ z (i + 1) ≠ v i := by
  constructor <;> simp [z, u, v] <;> intro h <;> omega

end ExpandedEFDAGShortSimplification

-- Source module: ExpandedFinish
namespace ExpandedEFDAGShortSimplification

/-- The occurrence-count half of `FullClaim`, discharged by the progress module. -/
theorem expanded_occurrences_claim :
    ∀ i, occurrences 0 (fullyExpanded i) = 2 ^ i :=
  fullyExpanded_occurrences_zero

/-- Each stage extension is one of the premises available to an `n`-stage proof. -/
theorem extension_mem_stage_premises {n i : Nat} (hi : i < n) :
    extension i ∈ (List.range n).map extension := by
  apply List.mem_map.mpr
  exact ⟨i, List.mem_range.mpr hi, rfl⟩

/-- The target at a positive stage is the iff whose right side is the simplified
recurrence. This exposes the exact stage goal for a Hilbert derivation. -/
theorem simplified_stage_goal (i : Nat) :
    iff (z (i + 1)) (conj (simplified i) (disj (u i) (v i))) =
      iff (z (i + 1)) (simplified (i + 1)) := by
  rfl

end ExpandedEFDAGShortSimplification

-- Source module: HilbertCore
namespace HilbertCore

inductive Term where
  | atom (i : Nat)
  | neg (a : Term)
  | imp (a b : Term)
  deriving DecidableEq

namespace Term

def conj (a b : Term) : Term := .neg (.imp a (.neg b))
def disj (a b : Term) : Term := .imp (.neg a) b
def iff (a b : Term) : Term := conj (.imp a b) (.imp b a)

def eval (v : Nat → Bool) : Term → Bool
  | .atom i => v i
  | .neg a => !(eval v a)
  | .imp a b => !(eval v a) || eval v b

def atoms : Term → Finset Nat
  | .atom i => {i}
  | .neg a => atoms a
  | .imp a b => atoms a ∪ atoms b

def lit (v : Nat → Bool) (i : Nat) : Term := if v i then .atom i else .neg (.atom i)
def truthLit (v : Nat → Bool) (a : Term) : Term := if eval v a then a else .neg a

end Term

inductive Derives (P : Term → Prop) : Term → Prop
  | axK (a b) : Derives P (.imp a (.imp b a))
  | axS (a b c) : Derives P (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)))
  | axC (a b) : Derives P (.imp (.imp (.neg b) (.neg a)) (.imp a b))
  | hyp {a} : P a → Derives P a
  | mp {a b} : Derives P (.imp a b) → Derives P a → Derives P b

namespace Derives

variable {P Q : Term → Prop} {a b c : Term}

theorem weakening (h : ∀ x, P x → Q x) (d : Derives P a) : Derives Q a := by
  induction d with
  | axK a b => exact axK a b
  | axS a b c => exact axS a b c
  | axC a b => exact axC a b
  | hyp ha => exact hyp (h _ ha)
  | mp _ _ hab ha => exact hab.mp ha

theorem self (P : Term → Prop) (a : Term) : Derives P (.imp a a) :=
  ((axS a (.imp a a) a).mp (axK a (.imp a a))).mp (axK a a)

theorem liftRight (d : Derives P b) (a : Term) : Derives P (.imp a b) :=
  (axK b a).mp d

def Add (P : Term → Prop) (a : Term) : Term → Prop := fun x => P x ∨ x = a

theorem added (P : Term → Prop) (a : Term) : Derives (Add P a) a := hyp (Or.inr rfl)

theorem inAdded (d : Derives P b) (a : Term) : Derives (Add P a) b :=
  d.weakening (fun _ => Or.inl)

theorem discharge (d : Derives (Add P a) b) : Derives P (.imp a b) := by
  induction d with
  | axK x y => exact (axK x y : Derives P _).liftRight a
  | axS x y z => exact (axS x y z : Derives P _).liftRight a
  | axC x y => exact (axC x y : Derives P _).liftRight a
  | @hyp x hx =>
    rcases hx with hx | rfl
    · exact (hyp hx).liftRight a
    · exact self P x
  | @mp x y _ _ hx hy => exact ((axS a x y).mp hx).mp hy

theorem explode (hn : Derives P (.neg a)) (hp : Derives P a) (b : Term) : Derives P b :=
  ((axC a b).mp (hn.liftRight (.neg b))).mp hp

theorem contradiction (hn : Derives (Add P (.neg a)) (.neg b))
    (hp : Derives (Add P (.neg a)) b) : Derives P a :=
  let I := Term.imp (.atom 0) (.atom 0)
  ((axC I a).mp (explode hn hp (.neg I)).discharge).mp (self P (.atom 0))

theorem doubleElim (h : Derives P (.neg (.neg a))) : Derives P a :=
  contradiction (h.inAdded (.neg a)) (added P (.neg a))

theorem doubleIntro (h : Derives P a) : Derives P (.neg (.neg a)) :=
  ((axC a (.neg (.neg a))).mp
    (doubleElim (added P (.neg (.neg (.neg a))))).discharge).mp h

theorem byCases (hp : Derives (Add P a) b) (hn : Derives (Add P (.neg a)) b) :
    Derives P b := by
  let R := Add P (.neg b)
  have hnb : Derives R (.neg b) := added P _
  have hab : Derives R (.imp a b) := hp.discharge.inAdded _
  have hnot : Derives R (.neg a) :=
    contradiction (hnb.inAdded _) ((hab.inAdded _).mp (doubleElim (added R _)))
  exact contradiction (added P _) ((hn.discharge.inAdded _).mp hnot)

end Derives

open Term Derives

private theorem evaluated (P : Term → Prop) (v : Nat → Bool) (f : Term)
    (h : ∀ i ∈ f.atoms, Derives P (lit v i)) : Derives P (truthLit v f) := by
  induction f with
  | atom i => exact h i (Finset.mem_singleton_self i)
  | neg f ih =>
    have hf := ih h
    cases he : eval v f with
    | false => simpa [truthLit, eval, he] using hf
    | true =>
      have hp : Derives P f := by simpa [truthLit, he] using hf
      simpa [truthLit, eval, he] using doubleIntro hp
  | imp f g ihf ihg =>
    have hf := ihf (fun i hi => h i (Finset.mem_union.mpr (Or.inl hi)))
    have hg := ihg (fun i hi => h i (Finset.mem_union.mpr (Or.inr hi)))
    cases he : eval v f with
    | false =>
      have hn : Derives P (.neg f) := by simpa [truthLit, he] using hf
      have hp : Derives P (.imp f g) := (explode (hn.inAdded f) (added P f) g).discharge
      simpa [truthLit, eval, he] using hp
    | true =>
      cases hgval : eval v g with
      | true =>
        have hp : Derives P g := by simpa [truthLit, hgval] using hg
        simpa [truthLit, eval, he, hgval] using hp.liftRight f
      | false =>
        have hp : Derives P f := by simpa [truthLit, he] using hf
        have hn : Derives P (.neg g) := by simpa [truthLit, hgval] using hg
        have hng : Derives P (.neg (.imp f g)) :=
          contradiction (hn.inAdded _) ((doubleElim (added P _)).mp (hp.inAdded _))
        simpa [truthLit, eval, he, hgval] using hng

private def withLits (s : Finset Nat) (v : Nat → Bool) (g : Term) : Prop :=
  ∃ i ∈ s, g = lit v i

private theorem dischargeLits (s : Finset Nat) (f : Term)
    (h : ∀ v, Derives (withLits s v) f) : Derives (fun _ => False) f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (h (fun _ => false)).weakening (by simp [withLits])
  | @insert i s his ih =>
    apply ih
    intro v
    have transfer (bit : Bool) : Derives (Derives.Add (withLits s v)
        (if bit then Term.atom i else Term.neg (Term.atom i))) f := by
      apply (h (Function.update v i bit)).weakening
      rintro g ⟨j, hj, rfl⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Or.inr (by simp [lit])
      · have hji : j ≠ i := fun e => his (e ▸ hj)
        exact Or.inl ⟨j, hj, by simp [lit, Function.update_of_ne hji]⟩
    exact byCases (transfer true) (transfer false)

/-- Every tautological finite template has a derivation in the three stated axiom schemes. -/
theorem complete (f : Term) (h : ∀ v, eval v f = true) :
    Derives (fun _ => False) f := by
  apply dischargeLits f.atoms
  intro v
  have h₁ := evaluated (withLits f.atoms v) v f (fun i hi => hyp ⟨i, hi, rfl⟩)
  simpa [truthLit, h v] using h₁

end HilbertCore

-- Source module: ExpandedList
namespace ExpandedEFDAGShortSimplification

private theorem permitted_old {P p q : List Formula} (hp : IsProof P p)
    (i : Fin (p ++ q).length) (hi : i.val < p.length) :
    Axiom ((p ++ q).get i) ∨ (p ++ q).get i ∈ P ∨
      ∃ j k : Fin (p ++ q).length, j.val < i.val ∧ k.val < i.val ∧
        (p ++ q).get k = .imp ((p ++ q).get j) ((p ++ q).get i) := by
  let a : Fin p.length := ⟨i.val, hi⟩
  have ha : (p ++ q).get i = p.get a := by
    simp [a, List.get_eq_getElem, List.getElem_append_left hi]
  rw [ha]
  rcases hp a with h | h | ⟨j, k, hj, hk, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · right; right
    refine ⟨⟨j.val, by simp only [List.length_append]; omega⟩,
      ⟨k.val, by simp only [List.length_append]; omega⟩, hj, hk, ?_⟩
    simpa [List.get_eq_getElem, List.getElem_append_left j.isLt,
      List.getElem_append_left k.isLt] using h

theorem proof_append {P p q : List Formula} (hp : IsProof P p) (hq : IsProof P q) :
    IsProof P (p ++ q) := by
  intro i
  by_cases hi : i.val < p.length
  · exact permitted_old hp i hi
  · have hpl : p.length ≤ i.val := by omega
    have hlt := i.isLt
    simp only [List.length_append] at hlt
    let a : Fin q.length := ⟨i.val - p.length, by omega⟩
    have ha : (p ++ q).get i = q.get a := by
      simp [a, List.get_eq_getElem, List.getElem_append_right hpl]
    rw [ha]
    rcases hq a with h | h | ⟨j, k, hj, hk, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · right; right
      refine ⟨⟨p.length + j.val, by simp only [List.length_append]; omega⟩,
        ⟨p.length + k.val, by simp only [List.length_append]; omega⟩, ?_, ?_, ?_⟩
      · change j.val < i.val - p.length at hj
        change p.length + j.val < i.val
        omega
      · change k.val < i.val - p.length at hk
        change p.length + k.val < i.val
        omega
      · simpa [List.get_eq_getElem, List.getElem_append_right (Nat.le_add_right p.length j.val),
          List.getElem_append_right (Nat.le_add_right p.length k.val)] using h

theorem proof_mono {P Q p : List Formula} (h : ∀ a ∈ P, a ∈ Q)
    (hp : IsProof P p) : IsProof Q p := by
  intro i
  rcases hp i with ha | hb | hm
  · exact Or.inl ha
  · exact Or.inr (Or.inl (h _ hb))
  · exact Or.inr (Or.inr hm)

theorem proof_single {P : List Formula} {a : Formula} (h : Axiom a ∨ a ∈ P) :
    IsProof P [a] := by
  intro i
  have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
  have he : ([a] : List Formula).get i = a := by simp [List.get_eq_getElem, hi]
  rw [he]
  exact h.elim Or.inl (fun h => Or.inr (Or.inl h))

theorem proof_snoc_mp {P p : List Formula} {a b : Formula} (hp : IsProof P p)
    (ha : a ∈ p) (hab : (.imp a b) ∈ p) : IsProof P (p ++ [b]) := by
  intro i
  by_cases hi : i.val < p.length
  · exact permitted_old hp i hi
  have hlt := i.isLt
  simp only [List.length_append, List.length_singleton] at hlt
  have he : i.val = p.length := by omega
  obtain ⟨j, hj, ha⟩ := List.getElem_of_mem ha
  obtain ⟨k, hk, hab⟩ := List.getElem_of_mem hab
  right; right
  refine ⟨⟨j, by simpa using Nat.lt_succ_of_lt hj⟩,
    ⟨k, by simpa using Nat.lt_succ_of_lt hk⟩, by simpa [he] using hj,
    by simpa [he] using hk, ?_⟩
  have hir : p.length ≤ i.val := he.ge
  have hb : (p ++ [b]).get i = b := by
    simp [List.get_eq_getElem, List.getElem_append_right hir, he]
  rw [hb]
  simpa [List.get_eq_getElem, List.getElem_append_left hj,
    List.getElem_append_left hk, ha] using hab

def replaceAtoms (σ : Nat → Formula) : Formula → Formula
  | .var i => σ i
  | .neg a => .neg (replaceAtoms σ a)
  | .imp a b => .imp (replaceAtoms σ a) (replaceAtoms σ b)

private theorem axiom_replace (σ : Nat → Formula) {a : Formula} (ha : Axiom a) :
    Axiom (replaceAtoms σ a) := by
  rcases ha with ⟨a, b, rfl⟩ | ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩
  · exact Or.inl ⟨replaceAtoms σ a, replaceAtoms σ b, rfl⟩
  · exact Or.inr (Or.inl ⟨replaceAtoms σ a, replaceAtoms σ b, replaceAtoms σ c, rfl⟩)
  · exact Or.inr (Or.inr ⟨replaceAtoms σ a, replaceAtoms σ b, rfl⟩)

theorem proof_replace (σ : Nat → Formula) {p : List Formula} (hp : IsProof [] p) :
    IsProof [] (p.map (replaceAtoms σ)) := by
  intro i
  let a : Fin p.length := ⟨i.val, by simpa using i.isLt⟩
  rcases hp a with h | h | ⟨j, k, hj, hk, hm⟩
  · exact Or.inl (by simpa [a] using axiom_replace σ h)
  · exact False.elim (List.not_mem_nil h)
  · right; right
    refine ⟨⟨j.val, by simpa using j.isLt⟩, ⟨k.val, by simpa using k.isLt⟩, hj, hk, ?_⟩
    simpa [replaceAtoms, a] using congrArg (replaceAtoms σ) hm

def embed : HilbertCore.Term → Formula
  | .atom i => .var i
  | .neg a => .neg (embed a)
  | .imp a b => .imp (embed a) (embed b)

/-- Convert a Hilbert derivation into the exact indexed proof format. -/
theorem derive_list {f : HilbertCore.Term} (h : HilbertCore.Derives (fun _ => False) f) :
    ∃ p, IsProof [] p ∧ embed f ∈ p := by
  induction h with
  | axK a b => exact ⟨[_], proof_single (Or.inl (Or.inl ⟨embed a, embed b, rfl⟩)), by simp [embed]⟩
  | axS a b c => exact ⟨[_], proof_single (Or.inl (Or.inr (Or.inl ⟨embed a, embed b, embed c, rfl⟩))), by simp [embed]⟩
  | axC a b => exact ⟨[_], proof_single (Or.inl (Or.inr (Or.inr ⟨embed a, embed b, rfl⟩))), by simp [embed]⟩
  | hyp h => exact h.elim
  | @mp a b _ _ hImp hArg =>
    obtain ⟨p, hp, hm⟩ := hImp
    obtain ⟨q, hq, ha⟩ := hArg
    refine ⟨p ++ q ++ [embed b], proof_snoc_mp (a := embed a) (proof_append hp hq) ?_ ?_, by simp⟩
    · exact List.mem_append.mpr (Or.inr ha)
    · exact List.mem_append.mpr (Or.inl hm)

end ExpandedEFDAGShortSimplification

-- Source module: ExpandedStages
namespace ExpandedEFDAGShortSimplification

open HilbertCore (Term)

private def prevTemplate : Term := Term.iff (.atom 0) (.atom 1)
private def extensionTemplate : Term := Term.iff (.atom 2)
  (Term.disj (Term.conj (.atom 0) (.atom 3)) (Term.conj (.atom 0) (.atom 4)))
private def goalTemplate : Term := Term.iff (.atom 2)
  (Term.conj (.atom 1) (Term.disj (.atom 3) (.atom 4)))
private def stepTemplate : Term := .imp prevTemplate (.imp extensionTemplate goalTemplate)
private def baseTemplate : Term := Term.iff (.atom 0) (.atom 0)

theorem templates_exist : ∃ base step : List Formula,
    IsProof [] base ∧ embed baseTemplate ∈ base ∧
    IsProof [] step ∧ embed stepTemplate ∈ step := by
  have hbase : ∀ v, Term.eval v baseTemplate = true := by
    intro v
    cases h0 : v 0 <;> simp [baseTemplate, Term.iff, Term.conj, Term.eval, h0]
  have hstep : ∀ v, Term.eval v stepTemplate = true := by
    intro v
    cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;> cases h4 : v 4 <;>
      simp [stepTemplate, prevTemplate, extensionTemplate, goalTemplate, Term.iff, Term.conj,
        Term.disj, Term.eval, h0, h1, h2, h3, h4]
  obtain ⟨base, hb, hbt⟩ := derive_list (HilbertCore.complete baseTemplate hbase)
  obtain ⟨step, hs, hst⟩ := derive_list (HilbertCore.complete stepTemplate hstep)
  exact ⟨base, step, hb, hbt, hs, hst⟩

def stageGoal (i : Nat) : Formula := iff (z i) (simplified i)

def stageAtoms (i : Nat) : Nat → Formula
  | 0 => z i
  | 1 => simplified i
  | 2 => z (i + 1)
  | 3 => u i
  | 4 => v i
  | _ => x

def withStageTail (p : List Formula) : List Formula :=
  p ++ [embed extensionTemplate, embed (.imp extensionTemplate goalTemplate), embed goalTemplate]

def expandedScript (base step : List Formula) : Nat → List Formula
  | 0 => base.map (replaceAtoms (fun _ => x))
  | i + 1 => expandedScript base step i ++ (withStageTail step).map (replaceAtoms (stageAtoms i))

private theorem stage_start {base step : List Formula}
    (hb : IsProof [] base) (ht : embed baseTemplate ∈ base) (P : List Formula) :
    IsProof P (expandedScript base step 0) ∧ stageGoal 0 ∈ expandedScript base step 0 := by
  constructor
  · exact proof_mono (by simp) (proof_replace _ hb)
  · exact List.mem_map.mpr ⟨_, ht, rfl⟩

private theorem stage_append {P prevProof step : List Formula} {i : Nat}
    (hp : IsProof P prevProof) (hprev : stageGoal i ∈ prevProof)
    (hExt : extension i ∈ P) (hs : IsProof [] step) (ht : embed stepTemplate ∈ step) :
    IsProof P (prevProof ++ (withStageTail step).map (replaceAtoms (stageAtoms i))) ∧
      stageGoal (i + 1) ∈ prevProof ++ (withStageTail step).map (replaceAtoms (stageAtoms i)) := by
  let rendered := step.map (replaceAtoms (stageAtoms i))
  let middle := Formula.imp (extension i) (stageGoal (i + 1))
  have hproof : IsProof P (prevProof ++ rendered ++ [extension i]) :=
    proof_append (proof_append hp (proof_mono (by simp) (proof_replace _ hs)))
      (proof_single (Or.inr hExt))
  have hmImp : Formula.imp (stageGoal i) middle ∈ rendered :=
    List.mem_map.mpr ⟨_, ht, rfl⟩
  have hmid : IsProof P ((prevProof ++ rendered ++ [extension i]) ++ [middle]) :=
    proof_snoc_mp (a := stageGoal i) hproof (by simp [hprev]) (by simp [hmImp])
  have hout : IsProof P (((prevProof ++ rendered ++ [extension i]) ++ [middle]) ++ [stageGoal (i + 1)]) :=
    proof_snoc_mp (a := extension i) hmid (by simp) (by simp [middle])
  have he : prevProof ++ (withStageTail step).map (replaceAtoms (stageAtoms i)) =
      (((prevProof ++ rendered ++ [extension i]) ++ [middle]) ++ [stageGoal (i + 1)]) := by
    rw [withStageTail, List.map_append]
    change prevProof ++ (rendered ++ [extension i, middle, stageGoal (i + 1)]) = _
    simp [List.append_assoc]
  rw [he]
  exact ⟨hout, by simp⟩

theorem expandedScript_sound {base step : List Formula}
    (hb : IsProof [] base) (hbt : embed baseTemplate ∈ base)
    (hs : IsProof [] step) (hst : embed stepTemplate ∈ step) (P : List Formula) (n : Nat)
    (hExt : ∀ i < n, extension i ∈ P) :
    IsProof P (expandedScript base step n) ∧
      ∀ i ≤ n, stageGoal i ∈ expandedScript base step n := by
  induction n with
  | zero =>
    obtain ⟨h, hm⟩ := stage_start (step := step) hb hbt P
    exact ⟨h, fun i hi => by simpa [Nat.eq_zero_of_le_zero hi] using hm⟩
  | succ n ih =>
    obtain ⟨hp, hm⟩ := ih (fun i hi => hExt i (by omega))
    obtain ⟨hq, hgoal⟩ := stage_append hp (hm n le_rfl) (hExt n (by omega)) hs hst
    refine ⟨hq, fun i hi => ?_⟩
    by_cases he : i = n + 1
    · subst i
      exact hgoal
    · exact List.mem_append.mpr (Or.inl (hm i (by omega)))

end ExpandedEFDAGShortSimplification

-- Source module: ExpandedCost
namespace ExpandedEFDAGShortSimplification

private def logCharge (n : Nat) : Nat := Nat.log2 (n + 2) + 1
private def stageLimit (n : Nat) : Nat := (n + 1) * 40 * logCharge n

private theorem charge_pos (n : Nat) : 0 < logCharge n := by simp [logCharge]
private theorem stageLimit_pos (n : Nat) : 0 < stageLimit n :=
  Nat.mul_pos (Nat.mul_pos (by omega) (by decide)) (charge_pos n)

private theorem varBits {i n : Nat} (hi : i ≤ 3 * n + 3) :
    formulaBits (.var i) ≤ 9 * logCharge n := by
  have h : Nat.log2 (i + 1) ≤ Nat.log2 (2 * (2 * (n + 2))) :=
    (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le (by omega)).trans (by omega))
  rw [Nat.log2_two_mul (by omega), Nat.log2_two_mul (by omega)] at h
  simp only [formulaBits, logCharge]
  omega

private theorem simplified_bits (n i : Nat) (hi : i ≤ n) :
    formulaBits (simplified i) ≤ (i + 1) * 40 * logCharge n := by
  induction i with
  | zero =>
    have hx := varBits (i := 0) (n := n) (by omega)
    simp only [simplified, x, Nat.zero_add, Nat.one_mul]
    omega
  | succ i ih =>
    have ha := ih (by omega)
    have hu := varBits (i := 3 * i + 2) (n := n) (by omega)
    have hv := varBits (i := 3 * i + 3) (n := n) (by omega)
    have hl := charge_pos n
    rw [show (i + 1 + 1) * 40 * logCharge n =
      (i + 1) * 40 * logCharge n + 40 * logCharge n by ring]
    simp only [simplified, conj, disj, formulaBits, u, v]
    simp only [formulaBits] at hu hv
    omega

private theorem x_bits (n : Nat) : formulaBits x ≤ stageLimit n := by
  have h := varBits (i := 0) (n := n) (by omega)
  have a : 9 * logCharge n ≤ 40 * logCharge n := Nat.mul_le_mul_right _ (by decide)
  have b : 40 * logCharge n ≤ stageLimit n := by
    unfold stageLimit
    exact Nat.mul_le_mul_right _ (by omega)
  exact h.trans (a.trans b)

private theorem z_bits (n i : Nat) (hi : i ≤ n + 1) :
    formulaBits (z i) ≤ 9 * logCharge n := by
  cases i with
  | zero => exact varBits (i := 0) (n := n) (by omega)
  | succ i => exact varBits (i := 3 * i + 1) (n := n) (by omega)

private theorem stage_atoms_bits {i n : Nat} (hi : i ≤ n) (j : Nat) :
    formulaBits (stageAtoms i j) ≤ stageLimit n := by
  have big : 9 * logCharge n ≤ stageLimit n := by
    unfold stageLimit
    apply Nat.mul_le_mul_right
    omega
  obtain _ | _ | _ | _ | _ | j := j
  · exact (z_bits n i (by omega)).trans big
  · exact (simplified_bits n i hi).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  · exact (z_bits n (i + 1) (by omega)).trans big
  · exact (varBits (i := 3 * i + 2) (n := n) (by omega)).trans big
  · exact (varBits (i := 3 * i + 3) (n := n) (by omega)).trans big
  · exact x_bits n

private theorem replace_bits (σ : Nat → Formula) (B : Nat) (hB : 0 < B)
    (hσ : ∀ i, formulaBits (σ i) ≤ B) (f : Formula) :
    formulaBits (replaceAtoms σ f) ≤ formulaBits f * B := by
  induction f with
  | var i =>
    apply (hσ i).trans
    simpa using Nat.mul_le_mul_right B (show 1 ≤ formulaBits (.var i) by
      simp only [formulaBits]; omega)
  | neg f ih =>
    simp only [replaceAtoms, formulaBits, Nat.add_mul]
    exact Nat.add_le_add (by omega) ih
  | imp f g ihf ihg =>
    simp only [replaceAtoms, formulaBits, Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (by omega) ihf) ihg

private def maxFormulaBits : List Formula → Nat
  | [] => 1
  | f :: fs => max (formulaBits f) (maxFormulaBits fs)

private theorem bits_le_max {p : List Formula} {f : Formula} (h : f ∈ p) :
    formulaBits f ≤ maxFormulaBits p := by
  induction p with
  | nil => simp at h
  | cons g p ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

private theorem script_line_bits (base step : List Formula) (n k : Nat) (hk : k ≤ n)
    {f : Formula} (hf : f ∈ expandedScript base step k) :
    formulaBits f ≤ maxFormulaBits (base ++ withStageTail step) * stageLimit n := by
  induction k with
  | zero =>
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    apply (replace_bits _ _ (stageLimit_pos n) (fun _ => x_bits n) g).trans
    exact Nat.mul_le_mul_right _ (bits_le_max (List.mem_append.mpr (Or.inl hg)))
  | succ k ih =>
    rcases List.mem_append.mp hf with hf | hf
    · exact ih (by omega) hf
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      apply (replace_bits _ _ (stageLimit_pos n) (stage_atoms_bits (i := k) (by omega)) g).trans
      exact Nat.mul_le_mul_right _ (bits_le_max (List.mem_append.mpr (Or.inr hg)))

private theorem script_length (base step : List Formula) (n : Nat) :
    (expandedScript base step n).length ≤ (base.length + (withStageTail step).length) * (n + 1) := by
  induction n with
  | zero => simp [expandedScript]
  | succ n ih =>
    simp only [expandedScript, List.length_append, List.length_map]
    rw [Nat.mul_succ]
    exact Nat.add_le_add ih (by omega)

private theorem fold_bits_start (p : List Formula) (a : Nat) :
    p.foldl (fun b f => b + formulaBits f) a =
      a + p.foldl (fun b f => b + formulaBits f) 0 := by
  induction p generalizing a with
  | nil => simp
  | cons f p ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + formulaBits f), ih (formulaBits f), Nat.add_assoc]

private theorem fold_bits_le (p : List Formula) (B : Nat) (h : ∀ f ∈ p, formulaBits f ≤ B) :
    p.foldl (fun b f => b + formulaBits f) 0 ≤ p.length * B := by
  induction p with
  | nil => simp
  | cons f p ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.zero_add, Nat.add_mul, Nat.one_mul]
    rw [fold_bits_start]
    simpa [Nat.add_comm] using Nat.add_le_add
      (h f (by simp)) (ih (fun g hg => h g (by simp [hg])))

theorem expandedScript_cost (base step : List Formula) :
    ∃ C, ∀ n, proofBits (expandedScript base step n) ≤ C * (n + 1) ^ 2 * logCharge n := by
  let κ := base.length + (withStageTail step).length
  let β := maxFormulaBits (base ++ withStageTail step)
  refine ⟨κ * β * 40 + 10 * κ * (κ + 2), fun n => ?_⟩
  let p := expandedScript base step n
  have hLen : p.length ≤ κ * (n + 1) := script_length base step n
  have hLine := fold_bits_le p (β * stageLimit n) (fun _ hf => script_line_bits base step n n le_rfl hf)
  have hRef : Nat.log2 (p.length + 1) + 1 ≤ (κ + 2) * (n + 1) := by
    have h₁ := Nat.log2_le_self (p.length + 1)
    rw [Nat.add_mul]
    omega
  have hRefCost := Nat.mul_le_mul (Nat.mul_le_mul_left 10 hLen) hRef
  have hLog : 1 ≤ logCharge n := charge_pos n
  calc
    _ ≤ (κ * (n + 1)) * (β * stageLimit n) + 10 * (κ * (n + 1)) * ((κ + 2) * (n + 1)) :=
      Nat.add_le_add (hLine.trans (Nat.mul_le_mul_right _ hLen)) hRefCost
    _ ≤ (κ * (n + 1)) * (β * stageLimit n) +
        (10 * (κ * (n + 1)) * ((κ + 2) * (n + 1))) * logCharge n := by
      apply Nat.add_le_add_left
      simpa using Nat.mul_le_mul_left (10 * (κ * (n + 1)) * ((κ + 2) * (n + 1))) hLog
    _ = _ := by simp only [stageLimit]; ring

theorem fullClaim_complete : FullClaim := by
  obtain ⟨base, step, hb, hbt, hs, hst⟩ := templates_exist
  obtain ⟨C, hc⟩ := expandedScript_cost base step
  refine ⟨fullyExpanded_occurrences_zero, C, fun n => ?_⟩
  obtain ⟨hProof, hGoals⟩ := expandedScript_sound hb hbt hs hst ((List.range n).map extension) n
    (fun _ hi => extension_mem_stage_premises hi)
  refine ⟨expandedScript base step n, hProof, fun i _ => ?_, hc n⟩
  exact hGoals i.val (by have := i.isLt; omega)

end ExpandedEFDAGShortSimplification

theorem solution : ExpandedEFDAGShortSimplification.FullClaim :=
  ExpandedEFDAGShortSimplification.fullClaim_complete

#print axioms solution
