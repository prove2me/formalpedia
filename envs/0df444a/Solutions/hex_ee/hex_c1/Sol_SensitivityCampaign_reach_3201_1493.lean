-- Prove2me | solution 1 for SensitivityCampaign.reach_3201_1493
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:48:53.934092+00:00
-- url     : https://prove2.me/submissions/dc70af39-b6b1-421e-af45-2640def85ca3

import Definitions.hex_d9.hex_7f.Def_SensitivityUnaryCertificate2144
import Theorems.hex_66.hex_59.Thm_SensitivityCampaign_unaryNumerics2144
import Definitions.hex_80.hex_fd.Def_SensitivityPairedCertificate2144
import Theorems.hex_03.hex_f2.Thm_SensitivityCampaign_pairedNumeric2144_first
import Theorems.hex_60.hex_59.Thm_SensitivityCampaign_pairedNumeric2144_second
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Mathlib.Data.List.Pairwise
import Init.Data.Nat.Bitwise.Lemmas
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Positivity
import Theorems.hex_5c.hex_4f.Thm_SensitivityCampaign_signedOrdinary145
import Theorems.hex_8b.hex_8f.Thm_SensitivityCampaign_signedSources145
import Theorems.hex_8f.hex_db.Thm_SensitivityCampaign_signedOrdinary181
import Theorems.hex_5c.hex_5e.Thm_SensitivityCampaign_signedSources181
import Std
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.GCongr
import Definitions.hex_03.hex_e4.Def_SensitivityCampaign
import Mathlib.Order.Fin.Basic
import Theorems.hex_0f.hex_39.Thm_SensitivityCampaign_paleyBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 0


-- Source module: Graph144Signed
namespace Lean214.Graph144

/- A cyclic tournament whose arcs carry the quiet socket at their head. -/
structure Signed (G : ℕ) [NeZero G] where
  label : ZMod G → Option Bool
  label_zero : label 0 = none
  label_isSome_flip : ∀ {d : ZMod G}, d ≠ 0 → (label d).isSome = !(label (-d)).isSome
  label_degree : (Finset.univ.filter fun d => (label d).isSome).card = (G - 1) / 2

namespace Signed

variable {G : ℕ} [NeZero G] (g : Signed G)

def arrows (x : ZMod G) : Finset (ZMod G) :=
  Finset.univ.filter fun y => (g.label (y - x)).isSome

@[simp] theorem mem_arrows {x y : ZMod G} : y ∈ g.arrows x ↔ (g.label (y - x)).isSome = true := by
  simp [arrows]

theorem degree (x : ZMod G) : (g.arrows x).card = (G - 1) / 2 := by
  rw [← g.label_degree]
  exact Finset.card_equiv (Equiv.addRight (-x)) (by intro i; simp [sub_eq_add_neg])

theorem arrows_irrefl (x : ZMod G) : x ∉ g.arrows x := by simp [g.label_zero]

theorem arrows_asymm {x y : ZMod G} (h : y ∈ g.arrows x) : x ∉ g.arrows y := by
  have ne : y - x ≠ 0 := by
    intro he
    simp [he, g.label_zero] at h
  have f := g.label_isSome_flip ne
  rw [neg_sub, g.mem_arrows.mp h] at f
  cases hh : g.label (x - y) with
  | none => simp [hh]
  | some b => simp [hh] at f

theorem arrows_total {x y : ZMod G} (h : x ≠ y) : y ∈ g.arrows x ∨ x ∈ g.arrows y := by
  have f := g.label_isSome_flip (sub_ne_zero.mpr h.symm)
  rw [neg_sub] at f
  simp only [mem_arrows]
  cases hy : (g.label (x-y)).isSome <;> simp [hy] at f ⊢
  exact f

/- The signed vertices of a cross-group quiet configuration. -/
def linked (x y : ZMod G × Bool) : Prop :=
  g.label (y.1 - x.1) = some y.2 ∨ g.label (x.1 - y.1) = some x.2

def coherent (S : Finset (ZMod G × Bool)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → g.linked x y

def sourced (X : Finset (ZMod G)) (S : Finset (ZMod G × Bool)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ S, g.label (y.1 - x) = some y.2

theorem linked_groups_ne {x y : ZMod G × Bool} (h : g.linked x y) : x.1 ≠ y.1 := by
  intro he
  simp [linked, he, g.label_zero] at h

theorem linked_symm {x y : ZMod G × Bool} : g.linked x y ↔ g.linked y x := or_comm

end Signed

end Lean214.Graph144

-- Source module: Graph144FastLog
namespace Lean214.Graph144

/- Find the highest bit by halving its position range at each step. -/
def logBound : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, x =>
      let mid := 2^k
      let b := 2^mid
      if b ≤ x then mid + logBound k (x/b) else logBound k x

theorem logBound_eq (k x : Nat) (hx : x < 2^(2^k)) : logBound k x = x.log2 := by
  induction k generalizing x with
  | zero =>
    have hx' : x < 2 := hx
    have h : x = 0 ∨ x = 1 := by omega
    rcases h with rfl | rfl <;> rfl
  | succ k ih =>
    let mid : Nat := 2^k
    let b : Nat := 2^mid
    have bpos : 0 < b := by positivity
    have twice : 2^(2^(k+1)) = b*b := by
      change 2^(2^(k+1)) = 2^mid * 2^mid
      rw [← pow_add, pow_succ, Nat.mul_two]
    by_cases short : x < b
    · change (if b ≤ x then mid + logBound k (x/b) else logBound k x) = x.log2
      rw [if_neg (not_le.mpr short)]
      exact ih x short
    · have long : b ≤ x := Nat.le_of_not_gt short
      have divbound : x/b < b := (Nat.div_lt_iff_lt_mul bpos).mpr (twice ▸ hx)
      have hne : x/b ≠ 0 := by
        have h1 : 1 ≤ x/b := (Nat.le_div_iff_mul_le bpos).mpr (by simpa using long)
        omega
      have xne : x ≠ 0 := by omega
      obtain ⟨lo,hi⟩ := (Nat.log2_eq_iff hne).mp rfl
      change (if b≤x then mid + logBound k (x/b) else logBound k x) = x.log2
      rw [if_pos long, ih _ divbound, eq_comm, Nat.log2_eq_iff xne]
      constructor
      · rw [pow_add, Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le bpos).mp lo
      · rw [Nat.add_assoc, pow_add, Nat.mul_comm]
        exact (Nat.div_lt_iff_lt_mul bpos).mp hi

set_option exponentiation.threshold 4096 in
def fastLog (x : Nat) : Nat :=
  if x < 2^1024 then logBound 10 x else x.log2

theorem fastLog_eq (x : Nat) : fastLog x = x.log2 := by
  unfold fastLog
  split
  · exact logBound_eq 10 x ‹_›
  · rfl

end Lean214.Graph144

-- Source module: Graph144Clique
namespace Lean214.Graph144.CliqueCheck
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096

/- Candidate sets and adjacency rows are packed into natural-number bitsets. -/
def In (s v : Nat) : Prop := s.testBit v = true

def Sub (s t : Nat) : Prop := ∀ ⦃i⦄, In s i → In t i

def Clique (adj : Nat → Nat) (S : Finset Nat) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → In (adj x) y

private theorem in_and {s t v : Nat} : In (s &&& t) v ↔ In s v ∧ In t v := by
  simp only [In, Nat.testBit_and, Bool.and_eq_true]

private def clear (s v : Nat) : Nat := s ^^^ 2^v

private theorem in_clear {s v i : Nat} (h : In s v) :
    In (clear s v) i ↔ In s i ∧ i ≠ v := by
  unfold In clear at *
  simp only [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases eq : i = v
  · subst i; simp [h]
  · simp [eq, Ne.symm eq]

private def without (s t : Nat) : Nat := s ^^^ (s &&& t)

private theorem in_without {s t i : Nat} : In (without s t) i ↔ In s i ∧ ¬In t i := by
  simp only [In, without, Nat.testBit_xor, Nat.testBit_and]
  cases s.testBit i <;> cases t.testBit i <;> decide

private theorem in_log {s : Nat} (h : s ≠ 0) : In s (fastLog s) := by simpa only [In,fastLog_eq] using Nat.testBit_log2 h

/- Greedily remove one independent class, maintaining eligibility under all
selected adjacency rows. Fuel bounds the number of selected vertices. -/
private def selectClass (adj : Nat → Nat) : Nat → Nat → Nat → List Nat × Nat
  | 0, _, rem => ([], rem)
  | fuel + 1, avail, rem =>
      if avail = 0 then ([], rem) else
        let v := fastLog avail
        let out := selectClass adj fuel (without (clear avail v) (adj v)) (clear rem v)
        (v :: out.1, out.2)

private theorem select_sound (adj : Nat → Nat) (fuel avail rem : Nat) (sub : Sub avail rem) :
    let out := selectClass adj fuel avail rem
    (∀ v ∈ out.1, In avail v) ∧
    (∀ v, In rem v ↔ v ∈ out.1 ∨ In out.2 v) ∧
    out.1.Pairwise (fun x y => ¬In (adj x) y) := by
  induction fuel generalizing avail rem with
  | zero => simp [selectClass]
  | succ fuel ih =>
    by_cases h : avail = 0
    · simp [selectClass, h]
    · simp only [selectClass, if_neg h]
      let v := fastLog avail
      have hv : In avail v := in_log h
      have hr : In rem v := sub hv
      have subs : Sub (without (clear avail v) (adj v)) (clear rem v) := by
        intro i hi
        obtain ⟨hx, hn⟩ := in_clear hv |>.mp (in_without.mp hi).1
        exact (in_clear hr).mpr ⟨sub hx, hn⟩
      obtain ⟨mem, cover, pair⟩ := ih _ _ subs
      refine ⟨?_, ?_, List.pairwise_cons.mpr ⟨?_, pair⟩⟩
      · intro i hi
        rcases List.mem_cons.mp hi with (rfl | hi)
        · exact hv
        · exact ((in_clear hv).mp (in_without.mp (mem _ hi)).1).1
      · intro i
        have eq : In rem i ↔ i = v ∨ In (clear rem v) i := by
          rw [in_clear hr]
          by_cases hi : i = v
          · simpa [hi] using hr
          · simp [hi]
        rw [eq, cover, List.mem_cons, or_assoc]
      · intro i hi
        exact (in_without.mp (mem _ hi)).2

/- Greedy coloring in descending order, as required by the branching test. -/
private def color (adj : Nat → Nat) (perClass : Nat) : Nat → Nat → Option (List (List Nat))
  | 0, rem => if rem = 0 then some [] else none
  | fuel + 1, rem =>
      if rem = 0 then some [] else
        let out := selectClass adj perClass rem rem
        (color adj perClass fuel out.2).map fun colors => colors ++ [out.1]

private def Coloring (adj : Nat → Nat) (colors : List (List Nat)) : Prop :=
  ∀ cls ∈ colors, cls.Pairwise (fun x y => ¬In (adj x) y)

private def Covered (colors : List (List Nat)) (x : Nat) : Prop :=
  ∃ cls ∈ colors, x ∈ cls

private theorem color_sound (adj : Nat → Nat) (perClass fuel rem : Nat) (cs : List (List Nat))
    (h : color adj perClass fuel rem = some cs) :
    Coloring adj cs ∧ ∀ x, In rem x → Covered cs x := by
  induction fuel generalizing rem cs with
  | zero =>
    by_cases hrem : rem = 0 <;> simp_all [color, Coloring, In]
  | succ fuel ih =>
    by_cases hrem : rem = 0
    · simp_all [color, Coloring, In]
    · let out := selectClass adj perClass rem rem
      have he : (color adj perClass fuel out.2).map (fun colors => colors ++ [out.1]) = some cs :=
        by simpa [color, hrem, out] using h
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.mp he
      have tailGood := ih out.2 xs hx
      have own := select_sound adj perClass rem rem (fun _ h => h)
      refine ⟨?_, ?_⟩
      · intro cls hc
        rcases List.mem_append.mp hc with (hc | hc)
        · exact tailGood.1 _ hc
        · simpa [List.mem_singleton.mp hc] using own.2.2
      · intro x hx
        rcases (own.2.1 _).mp hx with (hfirst | hr)
        · exact ⟨out.1, by simp, hfirst⟩
        · obtain ⟨cls, hc, hv⟩ := tailGood.2 x hr
          exact ⟨cls, List.mem_append_left _ hc, hv⟩

private theorem class_inter_card (adj : Nat → Nat) (cls : List Nat) (S : Finset Nat)
    (p : cls.Pairwise (fun x y => ¬In (adj x) y)) (cl : Clique adj S) :
    (S ∩ cls.toFinset).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxS, hxC⟩ := Finset.mem_inter.mp hx
  obtain ⟨hyS, hyC⟩ := Finset.mem_inter.mp hy
  rw [List.mem_toFinset] at hxC hyC
  by_contra hn
  obtain ⟨i, hi, ex⟩ := List.getElem_of_mem hxC
  obtain ⟨j, hj, ey⟩ := List.getElem_of_mem hyC
  have hij : i ≠ j := by
    intro he
    subst j
    exact hn (ex.symm.trans ey)
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · have hz := List.pairwise_iff_getElem.mp p i j hi hj hlt
    rw [ex, ey] at hz
    exact hz (cl x hxS y hyS hn)
  · have hz := List.pairwise_iff_getElem.mp p j i hj hi hgt
    rw [ex, ey] at hz
    exact hz (cl y hyS x hxS (Ne.symm hn))

private theorem coloring_card (adj : Nat → Nat) (cs : List (List Nat)) (S : Finset Nat)
    (C : Coloring adj cs) (cl : Clique adj S) (cover : ∀ x ∈ S, Covered cs x) :
    S.card ≤ cs.length := by
  induction cs generalizing S with
  | nil =>
    by_contra h
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < S.card by simpa only [List.length_nil, not_le] using h)
    obtain ⟨_,hno,_⟩ := cover v hv
    exact List.not_mem_nil hno
  | cons head rest ih =>
    let T := S \ head.toFinset
    have sub : T ⊆ S := Finset.sdiff_subset
    have trunc : T.card ≤ rest.length := by
      apply ih T (fun a h => C a (List.mem_cons_of_mem _ h))
      · exact fun v hv w hw ne => cl v (sub hv) w (sub hw) ne
      · intro v hv
        obtain ⟨hc,hn⟩ := Finset.mem_sdiff.mp hv
        obtain ⟨cls, hcls, hvcls⟩ := cover v hc
        rcases List.mem_cons.mp hcls with (rfl | hh)
        · exact (hn (List.mem_toFinset.mpr hvcls)).elim
        · exact ⟨cls,hh,hvcls⟩
    have hin := class_inter_card adj head S (C _ (by simp)) cl
    have split : T.card + (S ∩ head.toFinset).card = S.card := by
      change (S \ head.toFinset).card + (S ∩ head.toFinset).card = S.card
      rw [Finset.card_sdiff_add_card_inter]
    simp only [List.length_cons]
    omega

/- Check each branch for vertices in a single color class. -/
private def explore (child : Nat → Bool) (adj : Nat → Nat) : List Nat → Nat → Option Nat
  | [], rem => some rem
  | v :: more, rem =>
      if rem.testBit v then
        if child (rem &&& adj v) then explore child adj more (clear rem v) else none
      else explore child adj more rem

private theorem explore_sound (child : Nat → Bool) (adj : Nat → Nat) (k : Nat)
    (ih : ∀ b, child b = true → ∀ S, Clique adj S → (∀ x ∈ S, In b x) → S.card < k)
    (vs : List Nat) (rem res : Nat) (run : explore child adj vs rem = some res)
    (S : Finset Nat) (cl : Clique adj S) (bits : ∀ x ∈ S, In rem x) (size : k+1 ≤ S.card) :
    (∀ x ∈ S, In res x) ∧ ∀ x ∈ S, x ∉ vs := by
  induction vs generalizing rem with
  | nil =>
    simp only [explore, Option.some.injEq] at run
    subst res
    exact ⟨bits, by simp⟩
  | cons v more rec =>
    by_cases hb : In rem v
    · have hb' : rem.testBit v = true := hb
      simp only [explore, hb', if_true] at run
      split at run
      next h =>
        have absent : v ∉ S := by
          intro hv
          let T := S.erase v
          have incl : T ⊆ S := Finset.erase_subset _ _
          have bound := ih _ h T (fun i hi j hj hn => cl i (incl hi) j (incl hj) hn) (by
            intro i hi
            have aux := Finset.mem_erase.mp hi
            exact in_and.mpr ⟨bits i aux.2, cl v hv i aux.2 aux.1.symm⟩)
          have hs := Finset.card_erase_of_mem hv
          change T.card = S.card - 1 at hs
          omega
        have tail := rec _ run (by
          intro i hi
          exact (in_clear hb).mpr ⟨bits _ hi, fun e => absent (e ▸ hi)⟩)
        exact ⟨tail.1, fun i hi hc => (List.mem_cons.mp hc).elim (fun he => absent (he ▸ hi)) (tail.2 i hi)⟩
      next => contradiction
    · have hb' : rem.testBit v = false := Bool.eq_false_iff.mpr hb
      simp only [explore, hb', Bool.false_eq_true, ↓reduceIte] at run
      have tail := rec _ run bits
      exact ⟨tail.1, fun i hi hc => (List.mem_cons.mp hc).elim (fun he => hb (he ▸ bits _ hi)) (tail.2 i hi)⟩

private def searchColors (child : Nat → Bool) (adj : Nat → Nat) (need : Nat) :
    List (List Nat) → Nat → Bool
  | [], _ => true
  | cls :: more, rem =>
      if more.length + 1 < need then true
      else match explore child adj cls rem with
      | none => false
      | some next => searchColors child adj need more next

private theorem search_sound (child : Nat → Bool) (adj : Nat → Nat) (k : Nat)
    (ih : ∀ b, child b = true → ∀ S, Clique adj S → (∀ x ∈ S, In b x) → S.card < k)
    (cs : List (List Nat)) (rem : Nat) (run : searchColors child adj (k+1) cs rem = true)
    (S : Finset Nat) (cl : Clique adj S) (bits : ∀ x ∈ S, In rem x)
    (C : Coloring adj cs) (cover : ∀ x ∈ S, Covered cs x) : S.card < k+1 := by
  induction cs generalizing rem with
  | nil =>
    have h := coloring_card adj [] S C cl cover
    simp only [List.length_nil] at h
    omega
  | cons cls more rec =>
    by_cases hsize : more.length + 1 < k+1
    · exact (coloring_card adj (cls :: more) S C cl cover).trans_lt hsize
    · simp only [searchColors, if_neg hsize] at run
      split at run
      next => contradiction
      next res hres =>
        by_contra hn
        have hs := explore_sound child adj k ih cls rem res hres S cl bits (by omega)
        exact hn (rec _ run hs.1 (fun c hc => C _ (List.mem_cons_of_mem _ hc)) (by
          intro x hx
          obtain ⟨y, hy, hxy⟩ := cover x hx
          rcases List.mem_cons.mp hy with (rfl | hh)
          · exact (hs.2 x hx hxy).elim
          · exact ⟨y, hh, hxy⟩))

/- `check adj fuel k candidates` certifies that candidates contain no `k`-clique. -/
def check (adj : Nat → Nat) (fuel : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | k+1, rem =>
      match color adj fuel fuel rem with
      | none => false
      | some cs => searchColors (check adj fuel k) adj (k+1) cs rem

theorem sound (adj : Nat → Nat) (fuel k rem : Nat) (run : check adj fuel k rem = true)
    (S : Finset Nat) (cl : Clique adj S) (bits : ∀ x ∈ S, In rem x) : S.card < k := by
  induction k generalizing rem S with
  | zero => contradiction
  | succ k ih =>
    change (match color adj fuel fuel rem with
      | none => false
      | some cs => searchColors (check adj fuel k) adj (k+1) cs rem) = true at run
    split at run
    next => contradiction
    next cs hc =>
      have good := color_sound adj fuel fuel rem cs hc
      exact search_sound _ _ _ ih cs rem run S cl bits good.1 (fun x hx => good.2 x (bits x hx))

/- Check that a deterministic greedy coloring covers all the candidates
within the given number of classes. -/
def colorOnly (adj : Nat → Nat) (perClass classes rem : Nat) : Bool :=
  (color adj perClass classes rem).isSome

private theorem color_length (adj : Nat → Nat) (perClass fuel rem : Nat)
    (cs : List (List Nat)) (h : color adj perClass fuel rem = some cs) :
    cs.length ≤ fuel := by
  induction fuel generalizing rem cs with
  | zero =>
    by_cases hz : rem = 0 <;> simp_all [color]
  | succ f ih =>
    by_cases hz : rem = 0
    · simp_all [color]
    · simp only [color, if_neg hz] at h
      obtain ⟨pre,hpre,rfl⟩ := Option.map_eq_some_iff.mp h
      simpa using Nat.succ_le_succ (ih _ _ hpre)

theorem colorOnly_sound (adj : Nat → Nat) (perClass k rem : Nat)
    (h : colorOnly adj perClass k rem = true) (S : Finset Nat) (cl : Clique adj S)
    (incl : ∀ x ∈ S, In rem x) : S.card ≤ k := by
  obtain ⟨cs,hcs⟩ := Option.isSome_iff_exists.mp h
  have hc := color_sound adj perClass k rem cs hcs
  exact (coloring_card adj cs S hc.1 cl (fun v hv => hc.2 v (incl v hv))).trans
    (color_length adj perClass k rem cs hcs)

/- Compute only the residual candidates of one greedy class. -/
private def stripClass (adj : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, rem => rem
  | fuel+1, avail, rem =>
    if avail = 0 then rem else
      let v := fastLog avail
      let bit := 1 <<< v
      let keep := avail ^^^ bit
      stripClass adj fuel (keep ^^^ (keep &&& adj v)) (rem ^^^ bit)

private theorem stripClass_eq (adj : Nat → Nat) (fuel avail rem : Nat) :
    stripClass adj fuel avail rem = (selectClass adj fuel avail rem).2 := by
  induction fuel generalizing avail rem with
  | zero => rfl
  | succ fuel ih =>
    simp only [stripClass,selectClass]
    split
    · simp_all
    · simp only [clear,without,Nat.shiftLeft_eq,Nat.one_mul,ih]

/- Test the same greedy coloring by discarding each class once it is complete. -/
def colorOnlyFast (adj : Nat → Nat) (perClass : Nat) : Nat → Nat → Bool
  | 0, rem => rem == 0
  | n+1, rem =>
    if rem = 0 then true else colorOnlyFast adj perClass n (stripClass adj perClass rem rem)

private theorem colorOnlyFast_eq (adj : Nat → Nat) (perClass n rem : Nat) :
    colorOnlyFast adj perClass n rem = colorOnly adj perClass n rem := by
  induction n generalizing rem with
  | zero => by_cases h : rem = 0 <;> simp [h,colorOnlyFast,colorOnly,color]
  | succ n ih =>
    by_cases h : rem = 0
    · simp [h,colorOnlyFast,colorOnly,color]
    · simp only [colorOnlyFast,colorOnly,color,if_neg h,stripClass_eq,ih,Option.isSome_map]

theorem colorOnlyFast_sound (adj : Nat → Nat) (perClass k rem : Nat)
    (h : colorOnlyFast adj perClass k rem = true) (S : Finset Nat) (cl : Clique adj S)
    (incl : ∀ x ∈ S, In rem x) : S.card ≤ k :=
  colorOnly_sound adj perClass k rem ((colorOnlyFast_eq adj perClass k rem) ▸ h) S cl incl

end Lean214.Graph144.CliqueCheck

-- Source module: Graph144Masks
namespace Lean214.Graph144

open CliqueCheck

/- A signed vertex has the canonical dense index `2 * group + socket`. -/
def signedCode {G : ℕ} [NeZero G] (v : ZMod G × Bool) : Nat :=
  2 * v.1.val + v.2.toNat

theorem signedCode_lt {G : ℕ} [NeZero G] (v : ZMod G × Bool) : signedCode v < 2 * G := by
  have h := ZMod.val_lt v.1
  have b := Bool.toNat_lt v.2
  unfold signedCode
  omega

theorem signedCode_inj {G : ℕ} [NeZero G] : Function.Injective (signedCode : ZMod G × Bool → Nat) := by
  intro x y h
  have bx := Bool.toNat_lt x.2
  have by' := Bool.toNat_lt y.2
  change 2*x.1.val+x.2.toNat = 2*y.1.val+y.2.toNat at h
  apply Prod.ext
  · exact ZMod.val_injective G (by omega)
  · have bits : x.2.toNat = y.2.toNat := by omega
    have fromNat (b : Bool) : (b.toNat == 1) = b := by cases b <;> rfl
    rw [← fromNat x.2, ← fromNat y.2, bits]

/- Rotate a width-`n` bitset left by `k` places. -/
def rotate (n k b : Nat) : Nat := 2^k * (b % 2^(n-k)) + b / 2^(n-k)

theorem rotate_bit {n k b j : Nat} (hb : b < 2^n) (hk : k ≤ n) (hj : j < n) :
    (rotate n k b).testBit j = b.testBit (if j < k then j + n - k else j-k) := by
  have hrest : b / 2^(n-k) < 2^k := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    rw [Nat.mul_comm, Nat.pow_sub_mul_pow _ hk]
    exact hb
  unfold rotate
  rw [Nat.testBit_two_pow_mul_add _ hrest, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  split
  next h => rw [show j+(n-k)=j+n-k by omega]
  next h => simp [show j-k<n-k by omega]

theorem val_sub_cases {G : ℕ} [NeZero G] (x y : ZMod G) :
    (y-x).val = if y.val < x.val then y.val+G-x.val else y.val-x.val := by
  split
  next ht =>
    have hn : x ≠ y := by intro e; rw [e] at ht; omega
    let hf : NeZero (x-y) := ⟨sub_ne_zero.mpr hn⟩
    rw [← neg_sub, ZMod.val_neg_of_ne_zero, ZMod.val_sub (by omega)]
    have hx := ZMod.val_lt x
    omega
  next h => apply ZMod.val_sub (by omega)

theorem rotate_signed {G : ℕ} [NeZero G] (x : ZMod G) (v : ZMod G × Bool) {b : Nat}
    (hb : b < 2^(2*G)) :
    (rotate (2*G) (2*x.val) b).testBit (signedCode v) = b.testBit (signedCode (v.1-x,v.2)) := by
  have hx := ZMod.val_lt x
  have hv := signedCode_lt v
  have hs := Bool.toNat_lt v.2
  rw [rotate_bit hb (by omega) hv, signedCode, signedCode, val_sub_cases]
  dsimp only
  by_cases h : v.1.val < x.val
  · rw [if_pos h, if_pos (by omega)]
    congr 1
    omega
  · rw [if_neg h, if_neg (by omega)]
    congr 1
    omega

/- Three bitsets at the origin determine every adjacency and source-neighbor
row by rotation. The bound and correspondence are checked independently. -/
structure Masks {G : ℕ} [NeZero G] (g : Signed G) where
  base : Bool → Nat
  target : Nat
  base_lt : ∀ b, base b < 2^(2*G)
  target_lt : target < 2^(2*G)
  base_eq : ∀ b v, In (base b) (signedCode v) ↔ g.linked (0,b) v
  target_eq : ∀ v, In target (signedCode v) ↔ g.label v.1 = some v.2

namespace Masks

variable {G : ℕ} [NeZero G] {g : Signed G} (M : Masks g)

def adj (i : Nat) : Nat :=
  rotate (2*G) (2*(i/2 % G)) (M.base (i % 2 = 1))

def source (x : ZMod G) : Nat := rotate (2*G) (2*x.val) M.target

theorem adj_code (v : ZMod G × Bool) : M.adj (signedCode v) =
    rotate (2*G) (2*v.1.val) (M.base v.2) := by
  have ht := Bool.toNat_lt v.2
  have hv := ZMod.val_lt v.1
  have h1 : signedCode v / 2 = v.1.val := by unfold signedCode; omega
  have h2 : decide (signedCode v % 2 = 1) = v.2 := by
    rcases v with ⟨a,b⟩
    cases b <;> simp [signedCode]
  unfold adj
  rw [h1, Nat.mod_eq_of_lt hv, h2]

theorem adj_iff (x y : ZMod G × Bool) : In (M.adj (signedCode x)) (signedCode y) ↔ g.linked x y := by
  rw [adj_code, In, rotate_signed _ _ (M.base_lt x.2), ← In, M.base_eq]
  have he : 0 - (y.1 - x.1) = x.1 - y.1 := by rw [zero_sub, neg_sub]
  simp [Signed.linked, he]

theorem source_iff (x : ZMod G) (y : ZMod G × Bool) :
    In (M.source x) (signedCode y) ↔ g.label (y.1-x) = some y.2 := by
  rw [source, In, rotate_signed _ _ M.target_lt, ← In, M.target_eq]

theorem clique_of_coherent {S : Finset (ZMod G × Bool)} (h : g.coherent S) :
    Clique M.adj (S.image signedCode) := by
  intro x hx y hy ne
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  exact (M.adj_iff a b).mpr (h a ha b hb (fun eq => ne (congrArg signedCode eq)))

theorem cap_of_run {S : Finset (ZMod G × Bool)} (h : g.coherent S) {bits need fuel : Nat}
    (run : check M.adj fuel need bits = true) (below : ∀ x ∈ S, In bits (signedCode x)) :
    S.card < need := by
  have b := sound M.adj fuel need bits run (S.image signedCode) (M.clique_of_coherent h) (by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
    exact below v hv)
  rwa [Finset.card_image_of_injective _ signedCode_inj] at b

end Masks

end Lean214.Graph144

-- Source module: Graph144Raw
namespace Lean214.Graph144

open CliqueCheck

/- Binary digit access by reducing a quotient modulo two. -/
def digit (bits i : Nat) : Bool := decide (bits / 2^i % 2 = 1)

theorem digit_eq (bits i : Nat) : digit bits i = bits.testBit i := by
  simp [digit, Nat.testBit_eq_decide_div_mod_eq]

/- A finite presentation records the three adjacency masks rooted at group zero. -/
structure Raw where
  target : Nat
  baseZero : Nat
  baseOne : Nat

def Raw.base (raw : Raw) (b : Bool) : Nat := if b then raw.baseOne else raw.baseZero

def Raw.tag (raw : Raw) (i : Nat) : Option Bool :=
  if digit raw.target (2*i) then some false else
    if digit raw.target (2*i+1) then some true else none

def Raw.flipOK (raw : Raw) (G : Nat) : Prop :=
  ∀ d : Fin G, d.val = 0 ∨ (raw.tag d.val).isSome = !(raw.tag (G-d.val)).isSome

def Raw.degreeOK (raw : Raw) (G : Nat) : Prop :=
  ((Finset.univ : Finset (Fin G)).filter (fun d => (raw.tag d.val).isSome)).card = (G-1)/2

def Raw.baseOK (raw : Raw) (G : Nat) : Prop :=
  ∀ d : Fin G, ∀ a b : Bool, digit (raw.base a) (2*d.val+b.toNat) =
    decide (raw.tag d.val = some b ∨ raw.tag (if d.val = 0 then 0 else G-d.val) = some a)

def Raw.targetOK (raw : Raw) (G : Nat) : Prop :=
  ∀ d : Fin G, ∀ b : Bool, digit raw.target (2*d.val+b.toNat) = decide (raw.tag d.val = some b)

instance (raw : Raw) (G : Nat) : Decidable (raw.flipOK G) := by unfold Raw.flipOK; infer_instance
instance (raw : Raw) (G : Nat) : Decidable (raw.degreeOK G) := by unfold Raw.degreeOK; infer_instance
instance (raw : Raw) (G : Nat) : Decidable (raw.baseOK G) := by unfold Raw.baseOK; infer_instance
instance (raw : Raw) (G : Nat) : Decidable (raw.targetOK G) := by unfold Raw.targetOK; infer_instance

private theorem val_neg_cases {G : Nat} [NeZero G] (v : ZMod G) :
    (-v).val = if v.val = 0 then 0 else G-v.val := by
  split
  next h =>
    have hv : v = 0 := ZMod.val_injective G (by simpa only [ZMod.val_zero] using h)
    simp [hv]
  next h =>
    let hv : NeZero v := ⟨fun eq => h (eq ▸ ZMod.val_zero)⟩
    exact ZMod.val_neg_of_ne_zero v

def Raw.signed {G : Nat} [NeZero G] (raw : Raw)
    (zero : raw.tag 0 = none) (flip : raw.flipOK G) (degree : raw.degreeOK G) : Signed G where
  label d := raw.tag d.val
  label_zero := by simpa only [ZMod.val_zero] using zero
  label_isSome_flip := by
    intro d hd
    have hn : d.val ≠ 0 := fun he => hd (ZMod.val_injective G (by simpa using he))
    rw [val_neg_cases, if_neg hn]
    exact (flip ⟨d.val, ZMod.val_lt d⟩).resolve_left hn
  label_degree := by
    rw [← degree]
    symm
    apply Finset.card_equiv (ZMod.finEquiv G).toEquiv
    intro a
    have he : (ZMod.finEquiv G a).val = a.val := by
      cases G with
      | zero => exact (Fin.elim0 a)
      | succ G => rfl
    simp [he]

def Raw.masks {G : Nat} [NeZero G] (raw : Raw) {z : raw.tag 0 = none} {f : raw.flipOK G} {d : raw.degreeOK G}
    (small : ∀ a, raw.base a < 2^(2*G)) (target : raw.target < 2^(2*G))
    (base : raw.baseOK G) (tar : raw.targetOK G) : Masks (raw.signed z f d) where
  base := raw.base
  target := raw.target
  base_lt := small
  target_lt := target
  base_eq := by
    intro b v
    have h := base ⟨v.1.val, ZMod.val_lt v.1⟩ b v.2
    rw [digit_eq] at h
    unfold In signedCode Signed.linked
    simp only [sub_zero, zero_sub, Raw.signed, val_neg_cases]
    rw [h]
    exact decide_eq_true_iff
  target_eq := by
    intro v
    have h := tar ⟨v.1.val, ZMod.val_lt v.1⟩ v.2
    rw [digit_eq] at h
    unfold In signedCode Raw.signed
    rw [h]
    exact decide_eq_true_iff

end Lean214.Graph144

-- Source module: Graph144Concrete
namespace Lean214.Graph144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def raw145 : Raw := ⟨0x100082984aa4624a1064442a1404116521a025021001245420288809208204008401459a0, 0x10cfbe9b4aa7624a1c64442a17f71d65e1af250e1f3de757e02bbb39e0b23700b4c1459ac, 0x1f3082987aa46e7ad36777ead404d1652da0e5f2d0c124542fe888c92f8ec4ff873d759a0⟩

def signed145 : Signed 145 := raw145.signed (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

def masks145 : Masks signed145 := raw145.masks (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

def raw181 : Raw := ⟨0x26228462021862221a009a018654164024102a0129421112401150192825402800825005a012120421510842200, 0x2622b46efe1b62e2da0f9af18654167f241ceafde972ddd27c1d5019eb2573ebf38e50c5a0d21234e1513b42230, 0x26ee876202d86e2e1af09a0db657d640e7d32a01294e111e43d15fd928e54c280cb25f35af1edec72d5dc87eecc⟩

def signed181 : Signed 181 := raw181.signed (by decide +kernel)
  (by decide +kernel) (by decide +kernel)

def masks181 : Masks signed181 := raw181.masks (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Lean214.Graph144

-- Source module: Graph144SmallCaps
namespace Lean214.Graph144

private theorem remote145 {S : Finset (ZMod 145 × Bool)} (h : signed145.coherent S) :
    S.card ≤ 8 ∧ ∀ X : Finset (ZMod 145), signed145.sourced X S →
      (X.Nonempty → S.card ≤ 7) ∧ (2 ≤ X.card → S.card ≤ 5) ∧ (3 ≤ X.card → S.card ≤ 4) :=
  ⟨SensitivityCampaign.signedOrdinary145 signed145.label (fun _ => rfl) S h,
   SensitivityCampaign.signedSources145 signed145.label (fun _ => rfl) S h⟩

theorem signed145_coherentCap {S : Finset (ZMod 145 × Bool)} (h : signed145.coherent S) :
    S.card ≤ 8 := (remote145 h).1

theorem signed145_sourceCap1 {S : Finset (ZMod 145 × Bool)} {X : Finset (ZMod 145)}
    (h : signed145.coherent S) (src : signed145.sourced X S) (sz : X.Nonempty) : S.card ≤ 7 :=
  ((remote145 h).2 X src).1 sz

theorem signed145_sourceCap2 {S : Finset (ZMod 145 × Bool)} {X : Finset (ZMod 145)}
    (h : signed145.coherent S) (src : signed145.sourced X S) (sz : 2 ≤ X.card) : S.card ≤ 5 :=
  ((remote145 h).2 X src).2.1 sz

theorem signed145_sourceCap3 {S : Finset (ZMod 145 × Bool)} {X : Finset (ZMod 145)}
    (h : signed145.coherent S) (src : signed145.sourced X S) (sz : 3 ≤ X.card) : S.card ≤ 4 :=
  ((remote145 h).2 X src).2.2 sz

private theorem remote181 {S : Finset (ZMod 181 × Bool)} (h : signed181.coherent S) :
    S.card ≤ 9 ∧ ∀ X : Finset (ZMod 181), signed181.sourced X S →
      (X.Nonempty → S.card ≤ 7) ∧ (2 ≤ X.card → S.card ≤ 5) ∧ (3 ≤ X.card → S.card ≤ 4) :=
  ⟨SensitivityCampaign.signedOrdinary181 signed181.label (fun _ => rfl) S h,
   SensitivityCampaign.signedSources181 signed181.label (fun _ => rfl) S h⟩

theorem signed181_coherentCap {S : Finset (ZMod 181 × Bool)} (h : signed181.coherent S) :
    S.card ≤ 9 := (remote181 h).1

theorem signed181_sourceCap1 {S : Finset (ZMod 181 × Bool)} {X : Finset (ZMod 181)}
    (h : signed181.coherent S) (src : signed181.sourced X S) (sz : X.Nonempty) : S.card ≤ 7 :=
  ((remote181 h).2 X src).1 sz

theorem signed181_sourceCap2 {S : Finset (ZMod 181 × Bool)} {X : Finset (ZMod 181)}
    (h : signed181.coherent S) (src : signed181.sourced X S) (sz : 2 ≤ X.card) : S.card ≤ 5 :=
  ((remote181 h).2 X src).2.1 sz

theorem signed181_sourceCap3 {S : Finset (ZMod 181 × Bool)} {X : Finset (ZMod 181)}
    (h : signed181.coherent S) (src : signed181.sourced X S) (sz : 3 ≤ X.card) : S.card ≤ 4 :=
  ((remote181 h).2 X src).2.2 sz

end Lean214.Graph144

-- Source module: NumericData
/-! Integer data for the four-stage 401-group, 15-row separation. Table indices are
zero based. A physical scalar rank `r` reaches level `i` precisely if `i+1 ≤ r`. -/
namespace Lean214.Numeric

structure Profile where
  upData : Nat
  downData : Nat
  deriving Inhabited, Repr

def pairIndex (i j : Nat) : Nat := i*(45-i)/2 + (j-i)
def fieldAt (data width index : Nat) : Nat := ((data >>> (width*index)) &&& ((1 <<< width)-1))
def signedAt (data width index : Nat) : Int := (fieldAt data width index : Int) - ((1 <<< (width-1) : Nat) : Int)
def Profile.up (p : Profile) (i j : Nat) : Nat := fieldAt p.upData 80 (pairIndex i j)
def Profile.down (p : Profile) (i j : Nat) : Nat := fieldAt p.downData 80 (pairIndex i j)

end Lean214.Numeric

-- Source module: Numeric144Data
/-! Integer profiles and recipe data for the ten-stage separation.
The profile entries use zero-based level indices.
Unary cutoffs and targets use physical ranks and have sentinel `11`.
The proof derives all inequalities from Lean computations on these data. -/
namespace Lean214.Numeric144

/- Number of disjoint sensitive blocks supplied by a complete ten-stage cycle. -/
/- Sensitivity multiplier for the two-period cycle. -/
/- Number of groups at each paired stage, with zero at the unary stage. -/
/- Fiber size at each paired stage, with zero at the unary stage. -/
/- The paired-stage entries at absolute stage index `t`, from input stage 0.
The unary stage uses a separate recipe and has no paired entries. -/
/- Original unary recipe, using physical ranks. -/
/- Chosen subinterval for checking an upward transfer. Encoded as `10*a+c`. -/
/- Chosen subinterval for checking a downward transfer. Unary data uses
`10*a+c`, paired data uses `2*(10*a+c)+exact` with an exact-shell flag. -/
end Lean214.Numeric144

-- Source module: Gates
/-! Paired ranked gates. Scalar rank zero means that no level accepts. A level
indexed by `j : Fin k` corresponds to the positive rank `j.val + 1`. -/

namespace Lean214

structure RowSpec where
  guard : Nat
  quota : Nat
  lower : Nat → Nat
  upper : Nat → Nat

structure Arena (N : Nat) where
  arrows : Fin N → Finset (Fin N)
  selector : Fin N → Fin N → Option Bool
  loopless : ∀ v, v ∉ arrows v

def readGuard (selector : Option Bool) (ranks : Bool → Nat) : Nat :=
  match selector with
  | some b => ranks b
  | none => max (ranks false) (ranks true)

def failCount {N : Nat} (a : Arena N) (s : RowSpec) (r : Fin N → Bool → Nat)
    (v : Fin N) : Nat :=
  ((a.arrows v).filter fun w => s.guard ≤ readGuard (a.selector v w) (r w)).card

def rowWins {N : Nat} (a : Arena N) (s : RowSpec) (r : Fin N → Bool → Nat)
    (v : Fin N) : Prop :=
  let d := failCount a s r v
  d ≤ s.quota ∧ s.lower d ≤ min (r v false) (r v true) ∧
    s.upper d ≤ max (r v false) (r v true)

theorem rowWins_iff {N : Nat} (a : Arena N) (s : RowSpec) (r : Fin N → Bool → Nat)
    (v : Fin N) :
    rowWins a s r v ↔ failCount a s r v ≤ s.quota ∧
      s.lower (failCount a s r v) ≤ min (r v false) (r v true) ∧
      s.upper (failCount a s r v) ≤ max (r v false) (r v true) := Iff.rfl

def levelWins {N : Nat} (a : Arena N) (s : RowSpec) (r : Fin N → Bool → Nat) : Prop :=
  ∃ v, rowWins a s r v

noncomputable def gateRank {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (r : Fin N → Bool → Nat) : Nat := by
  classical
  exact ((Finset.univ : Finset (Fin k)).filter fun j => levelWins a (recipe j) r).sup
    fun j => j.val + 1

/- Conditions used for block growth. Stronger monotone recipe hypotheses for
one-bit upper bounds can be imposed separately. -/
structure BlockValid {k : Nat} (s : RowSpec) : Prop where
  guard_pos : 0 < s.guard
  lower_pos : ∀ d, d ≤ s.quota → 0 < s.lower d
  lower_zero_le : s.lower 0 ≤ k
  upper_zero_le : s.upper 0 ≤ k

theorem gateRank_le {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (r : Fin N → Bool → Nat) : gateRank a recipe r ≤ k := by
  classical
  unfold gateRank
  exact Finset.sup_le fun j _ => j.isLt

theorem le_gateRank_of_wins {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (r : Fin N → Bool → Nat) (j : Fin k) (h : levelWins a (recipe j) r) :
    j.val + 1 ≤ gateRank a recipe r := by
  classical
  unfold gateRank
  exact Finset.le_sup (f := fun i : Fin k => i.val + 1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

theorem gateRank_eq_zero_of_no_wins {N k : Nat} (a : Arena N)
    (recipe : Fin k → RowSpec) (r : Fin N → Bool → Nat)
    (h : ∀ j, ¬levelWins a (recipe j) r) : gateRank a recipe r = 0 := by
  classical
  unfold gateRank
  apply Nat.eq_zero_of_le_zero
  exact Finset.sup_le fun j hj => (h j (Finset.mem_filter.mp hj).2).elim

/- The inclusion needed to pass between the rank and a specific winning level. -/
def LevelsNested {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec) : Prop :=
  ∀ (r : Fin N → Bool → Nat) (i j : Fin k), i ≤ j →
    levelWins a (recipe j) r → levelWins a (recipe i) r

/- Pairwise conditions on the numeric tables, including grade monotonicity. -/
structure RecipeOrdered {k : Nat} (recipe : Fin k → RowSpec) : Prop where
  guard_anti : ∀ i j, i ≤ j → (recipe j).guard ≤ (recipe i).guard
  quota_anti : ∀ i j, i ≤ j → (recipe j).quota ≤ (recipe i).quota
  lower_mono : ∀ i j, i ≤ j → ∀ d e, d ≤ e → e ≤ (recipe j).quota →
    (recipe i).lower d ≤ (recipe j).lower e
  upper_mono : ∀ i j, i ≤ j → ∀ d e, d ≤ e → e ≤ (recipe j).quota →
    (recipe i).upper d ≤ (recipe j).upper e

theorem failCount_mono {N : Nat} (a : Arena N) (s t : RowSpec) (h : t.guard ≤ s.guard)
    (r : Fin N → Bool → Nat) (v : Fin N) : failCount a s r v ≤ failCount a t r v := by
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hw, hs⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨hw,h.trans hs⟩

theorem levelsNested_of_ordered {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (h : RecipeOrdered recipe) : LevelsNested a recipe := by
  rintro r i j hij ⟨v,hv⟩
  obtain ⟨hd,hl,hu⟩ := (rowWins_iff _ _ _ _).mp hv
  have le := failCount_mono a _ _ (h.guard_anti i j hij) r v
  exact ⟨v,le.trans (hd.trans (h.quota_anti i j hij)),
    (h.lower_mono i j hij _ _ le hd).trans hl,(h.upper_mono i j hij _ _ le hd).trans hu⟩

theorem levelWins_iff_le_gateRank {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (hn : LevelsNested a recipe) (r : Fin N → Bool → Nat) (j : Fin k) :
    levelWins a (recipe j) r ↔ j.val + 1 ≤ gateRank a recipe r := by
  classical
  refine ⟨le_gateRank_of_wins a recipe r j, ?_⟩
  intro high
  by_contra low
  have bound : gateRank a recipe r ≤ j.val := by
    unfold gateRank
    apply Finset.sup_le
    intro i hi
    have iw := (Finset.mem_filter.mp hi).2
    have hlt : i < j := lt_of_not_ge fun h => low (hn r j i h iw)
    exact hlt
  omega

@[simp] theorem readGuard_zero (sel : Option Bool) :
    readGuard sel (fun _ => 0) = 0 := by cases sel <;> rfl

theorem gateRank_zero {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (ok : ∀ j, BlockValid (k := k) (recipe j)) :
    gateRank a recipe (fun _ _ => 0) = 0 := by
  apply gateRank_eq_zero_of_no_wins
  rintro j ⟨v,h⟩
  obtain ⟨hd, hlo, _⟩ := (rowWins_iff _ _ _ _).mp h
  have hp := (ok j).lower_pos _ hd
  simp at hlo
  omega

theorem isolated_failCount {N : Nat} (a : Arena N) (s : RowSpec) (hs : 0 < s.guard)
    (v : Fin N) (t : Bool → Nat) :
    failCount a s (fun w b => if w = v then t b else 0) v = 0 := by
  classical
  unfold failCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hw
  have hn : w ≠ v := by rintro rfl; exact a.loopless _ ha
  have hz : readGuard (a.selector v w) (fun b => if w = v then t b else 0) = 0 := by
    simp [hn]
  rw [hz] at hb
  omega

theorem gateRank_isolated {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (ok : ∀ j, BlockValid (k := k) (recipe j)) (hk : 0 < k)
    (v : Fin N) (t : Bool → Nat) (ht : ∀ b, t b = 0 ∨ t b = k) :
    gateRank a recipe (fun w b => if w = v then t b else 0) =
      if t false = k ∧ t true = k then k else 0 := by
  classical
  split_ifs with h
  · apply le_antisymm (gateRank_le _ _ _)
    let j : Fin k := ⟨k-1, by omega⟩
    have hj : j.val + 1 = k := by dsimp [j]; omega
    apply hj.ge.trans
    apply le_gateRank_of_wins
    refine ⟨v, ?_⟩
    rw [rowWins_iff, isolated_failCount _ _ (ok j).guard_pos]
    simpa [h.1, h.2] using And.intro (Nat.zero_le (recipe j).quota)
      (And.intro (ok j).lower_zero_le (ok j).upper_zero_le)
  · apply gateRank_eq_zero_of_no_wins
    rintro j ⟨w, hw⟩
    obtain ⟨hd, hlo, _⟩ := (rowWins_iff _ _ _ _).mp hw
    have hp := (ok j).lower_pos _ hd
    by_cases he : w = v
    · subst w
      rcases ht false with h0 | h0
      · simp [h0] at hlo; omega
      rcases ht true with h1 | h1
      · simp [h1] at hlo; omega
      exact h ⟨h0,h1⟩
    · simp [he] at hlo
      omega

end Lean214

-- Source module: TransferCore
/-! Local one-bit repair for a paired row. Ranks and thresholds may all be
shifted by one, so that rank zero denotes the inactive input. -/

namespace Lean214.Transfer

/- A pair meets the two sorted cutoffs. -/
def meets (t u x y : Nat) : Prop :=
  t ≤ x ∧ t ≤ y ∧ (u ≤ x ∨ u ≤ y)

/- A row target, including the guard quota. -/
def target (q : Nat) (lo hi : Nat → Nat) (d x y : Nat) : Prop :=
  d ≤ q ∧ meets (lo d) (hi d) x y

theorem meets_iff_min_max (t u x y : Nat) :
    meets t u x y ↔ t ≤ min x y ∧ u ≤ max x y := by
  simp [meets, le_min_iff, le_max_iff, and_assoc]

theorem meets_comm (t u x y : Nat) : meets t u x y ↔ meets t u y x := by
  simp [meets, and_left_comm, or_comm]

theorem target_mono_count {q : Nat} {lo hi : Nat → Nat}
    (hlo : Monotone lo) (hhi : Monotone hi) {d e x y : Nat} (hde : d ≤ e)
    (h : target q lo hi e x y) : target q lo hi d x y := by
  rcases h with ⟨hq, hx, hy, hxy⟩
  exact ⟨hde.trans hq,(hlo hde).trans hx,(hlo hde).trans hy,
    hxy.imp ((hhi hde).trans ·) ((hhi hde).trans ·)⟩

/- Required value of the changing socket when the mate is fixed, if possible. -/
def needed (t u mate : Nat) : Option Nat :=
  if u ≤ mate then some t else if t ≤ mate then some u else none

theorem meets_iff_needed {t u x y : Nat} (htu : t ≤ u) :
    meets t u x y ↔ ∃ n, needed t u y = some n ∧ n ≤ x := by
  by_cases hu : u ≤ y
  · have ht : t ≤ y := htu.trans hu
    simp [meets, needed, hu, ht]
  · by_cases ht : t ≤ y
    · simp [meets, needed, hu, ht]
      exact fun h => htu.trans h
    · simp [meets, needed, hu, ht]

/- A repair to one target socket must cross its minimal feasible value. -/
theorem own_gain {q d x x' y : Nat} {lo hi : Nat → Nat}
    (htu : lo d ≤ hi d) (before : ¬ target q lo hi d x y)
    (after : target q lo hi d x' y) :
    d ≤ q ∧ lo d ≤ y ∧
      ∃ n, needed (lo d) (hi d) y = some n ∧ x < n ∧ n ≤ x' := by
  obtain ⟨n, hn, hn'⟩ := (meets_iff_needed htu).1 after.2
  refine ⟨after.1, after.2.2.1, n, hn, ?_, hn'⟩
  by_contra! h
  exact before ⟨after.1,(meets_iff_needed htu).2 ⟨n,hn,h⟩⟩

/- If both sockets were already below the guard cutoff then an own-target
repair is impossible, since the unchanged mate would stay too small. -/
theorem own_gain_mate_active {q d x x' y g : Nat} {lo hi : Nat → Nat}
    (hg : g ≤ lo d) (after : target q lo hi d x' y) : g ≤ y :=
  hg.trans after.2.2.1

/- Conversely, a one-socket loss must cross down through its minimal target. -/
theorem own_loss {q d x x' y : Nat} {lo hi : Nat → Nat}
    (htu : lo d ≤ hi d) (before : target q lo hi d x y)
    (after : ¬ target q lo hi d x' y) :
    ∃ n, needed (lo d) (hi d) y = some n ∧ x' < n ∧ n ≤ x := by
  obtain ⟨n, hn, hnx⟩ := (meets_iff_needed htu).1 before.2
  refine ⟨n,hn,?_,hnx⟩
  by_contra! h
  exact after ⟨before.1,(meets_iff_needed htu).2 ⟨n,hn,h⟩⟩

/- Number of currently failing outgoing guards. -/
def failures {V : Type*} (neighbors : Finset V) (threshold : Nat) (read : V → Nat) : Nat :=
  (neighbors.filter (fun v => threshold ≤ read v)).card

theorem failures_congr {V : Type*} {s : Finset V} {g : Nat} {x y : V → Nat}
    (h : ∀ v ∈ s, x v = y v) : failures s g x = failures s g y := by
  unfold failures
  congr 1
  exact Finset.filter_congr (fun v hv => by rw [h v hv])

theorem failures_antitone_cutoff {V : Type*} {s : Finset V} {g h : Nat}
    {x : V → Nat} (hgh : g ≤ h) : failures s h x ≤ failures s g x := by
  apply Finset.card_le_card
  intro v hv
  rcases Finset.mem_filter.mp hv with ⟨hvs, hhv⟩
  exact Finset.mem_filter.mpr ⟨hvs, hgh.trans hhv⟩

theorem failures_split {V : Type*} [DecidableEq V] {s : Finset V} {v : V}
    (hv : v ∈ s) (g : Nat) (x : V → Nat) :
    failures s g x = failures (s.erase v) g x + if g ≤ x v then 1 else 0 := by
  unfold failures
  conv_lhs => rw [← Finset.insert_erase hv, Finset.filter_insert]
  by_cases h : g ≤ x v <;> simp [h]

/- A strict decrease at a fixed row under a change localized to one head
amounts to precisely one removed failure. The changed head crosses the cutoff. -/
theorem failures_drop {V : Type*} [DecidableEq V] {s : Finset V} {z : V}
    {x y : V → Nat} {g : Nat} (away : ∀ v ∈ s, v ≠ z → x v = y v)
    (drop : failures s g y < failures s g x) :
    z ∈ s ∧ g ≤ x z ∧ y z < g ∧ failures s g x = failures s g y + 1 := by
  have hz : z ∈ s := by
    by_contra hz
    have := failures_congr (s := s) (g := g) (x := x) (y := y)
      (fun v hv => away v hv (fun e => hz (e ▸ hv)))
    omega
  have rest : failures (s.erase z) g x = failures (s.erase z) g y := by
    apply failures_congr
    intro v hv
    exact away v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)
  have ex := failures_split hz g x
  have ey := failures_split hz g y
  refine ⟨hz, ?_⟩
  by_cases hx : g ≤ x z <;> by_cases hy : g ≤ y z <;>
    simp only [hx, hy, if_true, if_false] at ex ey <;> omega

/- Winning with unchanged targets forces a guard decrease. -/
theorem guard_gain {V : Type*} [DecidableEq V] {s : Finset V} {z : V}
    {x y : V → Nat} {g q l r : Nat} {lo hi : Nat → Nat}
    (hlo : Monotone lo) (hhi : Monotone hi) (away : ∀ v ∈ s, v ≠ z → x v = y v)
    (before : ¬ target q lo hi (failures s g x) l r)
    (after : target q lo hi (failures s g y) l r) :
    z ∈ s ∧ g ≤ x z ∧ y z < g ∧
      failures s g x = failures s g y + 1 ∧
      1 ≤ failures s g x ∧ failures s g x ≤ q+1 := by
  have hd : failures s g y < failures s g x := by
    by_contra! h
    exact before (target_mono_count hlo hhi h after)
  obtain ⟨hz, hx, hy, eq⟩ := failures_drop away hd
  exact ⟨hz,hx,hy,eq,by omega,by have := after.1; omega⟩

/- A guard repair that enters both the weak and strong levels must fall
from at least the weak cutoff to below the strong cutoff. -/
theorem guard_gain_two_cutoffs {V : Type*} [DecidableEq V] {s : Finset V} {z : V}
    {x y : V → Nat} {g G q Q l r : Nat} {lo hi LO HI : Nat → Nat}
    (hlo : Monotone lo) (hhi : Monotone hi) (hLO : Monotone LO) (hHI : Monotone HI)
    (away : ∀ v ∈ s, v ≠ z → x v = y v)
    (weak0 : ¬ target Q LO HI (failures s G x) l r)
    (weak1 : target Q LO HI (failures s G y) l r)
    (strong0 : ¬ target q lo hi (failures s g x) l r)
    (strong1 : target q lo hi (failures s g y) l r) :
    z ∈ s ∧ G ≤ x z ∧ y z < g ∧
      failures s g x = failures s g y+1 ∧ target q lo hi (failures s g x-1) l r := by
  obtain ⟨_, hx, _, _, _, _⟩ := guard_gain hLO hHI away weak0 weak1
  obtain ⟨hz, _, hy, eq, _, _⟩ := guard_gain hlo hhi away strong0 strong1
  exact ⟨hz,hx,hy,eq,by simpa [eq] using strong1⟩

end Lean214.Transfer

-- Source module: Transfer
namespace Lean214.Transfer

/- Pointwise adjacency after one input-bit flip inside the socket (p,b). -/
def SingleSocket {N : Nat} (x y : Fin N → Bool → Nat) (p : Fin N) (b : Bool) : Prop :=
  ∀ w t, w ≠ p ∨ t ≠ b → x w t = y w t

/- Static numeric monotonicity conditions for a single entry. -/
structure Regular (s : RowSpec) : Prop where
  lower_mono : Monotone s.lower
  upper_mono : Monotone s.upper
  ordered : ∀ d, d ≤ s.quota → s.lower d ≤ s.upper d
  above_guard : ∀ d, d ≤ s.quota → s.guard ≤ s.lower d

/- Weak entry a is nested below strong entry c. -/
structure OrderedEntries (a c : RowSpec) : Prop where
  cutoff : c.guard ≤ a.guard
  quota : c.quota ≤ a.quota
  lower : ∀ d, d ≤ c.quota → a.lower d ≤ c.lower d
  upper : ∀ d, d ≤ c.quota → a.upper d ≤ c.upper d

theorem wins_iff_target {N : Nat} (A : Arena N) (s : RowSpec)
    (x : Fin N → Bool → Nat) (v : Fin N) :
    rowWins A s x v ↔
      target s.quota s.lower s.upper (failCount A s x v) (x v false) (x v true) := by
  rw [rowWins_iff]
  unfold target
  rw [meets_iff_min_max]

theorem target_swap (q : Nat) (lo hi : Nat → Nat) (d x y : Nat) :
    target q lo hi d x y ↔ target q lo hi d y x := by
  unfold target
  rw [meets_comm]

theorem rowWins_weaken {N : Nat} {A : Arena N} {a c : RowSpec}
    (regular : Regular a) (ord : OrderedEntries a c)
    {x : Fin N → Bool → Nat} {v : Fin N} (wins : rowWins A c x v) : rowWins A a x v := by
  rw [wins_iff_target] at wins ⊢
  let d := failCount A c x v
  have hd : failCount A a x v ≤ d := failures_antitone_cutoff ord.cutoff
  rcases wins with ⟨dq, hx, hy, hxy⟩
  exact target_mono_count regular.lower_mono regular.upper_mono hd
    ⟨dq.trans ord.quota, (ord.lower d dq).trans hx, (ord.lower d dq).trans hy,
      hxy.imp ((ord.upper d dq).trans ·) ((ord.upper d dq).trans ·)⟩

theorem own_failures_equal {N : Nat} {A : Arena N} {s : RowSpec}
    {x y : Fin N → Bool → Nat} {v : Fin N} {b : Bool} (one : SingleSocket x y v b) :
    failCount A s x v = failCount A s y v := by
  apply failures_congr
  intro w hw
  have h : w ≠ v := by rintro rfl; exact A.loopless _ hw
  have eq : x w = y w := funext fun t => one w t (Or.inl h)
  rw [eq]

/- A repaired guard reading a maximum also certifies the crossing of
the actual changed socket. All unchanged sockets below the final cutoff
were below that cutoff initially. -/
theorem readGuard_drop {sel : Option Bool} {x y : Bool → Nat} {b : Bool}
    {g G : Nat} (cut : g ≤ G) (h : ∀ t, t ≠ b → x t = y t)
    (old : G ≤ readGuard sel x) (new : readGuard sel y < g) :
    G ≤ x b ∧ y b < g := by
  cases sel with
  | some s =>
    by_cases hs : s = b
    · subst s; exact ⟨old,new⟩
    · change G ≤ x s at old
      change y s < g at new
      have := h s hs
      omega
  | none =>
    change G ≤ max (x false) (x true) at old
    change max (y false) (y true) < g at new
    rw [le_max_iff] at old
    rw [max_lt_iff] at new
    cases b
    · have := h true (by decide)
      omega
    · have := h false (by decide)
      omega

/- The complete dichotomy for a flip that turns a losing row into a winner.
Every field is stated at the actual pre-flip input. -/
theorem row_gain_classification {N : Nat} {A : Arena N} {a c : RowSpec}
    (ra : Regular a) (rc : Regular c) (ord : OrderedEntries a c)
    {x y : Fin N → Bool → Nat} {v p : Fin N} {b : Bool}
    (one : SingleSocket x y p b) (weak0 : ¬rowWins A a x v)
    (strong1 : rowWins A c y v) :
    let d := failCount A c x v
    (v = p ∧ d ≤ c.quota ∧ c.lower d ≤ x v (!b) ∧
      ∃ k, needed (c.lower d) (c.upper d) (x v (!b)) = some k ∧
        x v b < k ∧ k ≤ y v b) ∨
    (v ≠ p ∧ p ∈ A.arrows v ∧ a.guard ≤ x p b ∧ y p b < c.guard ∧
      1 ≤ d ∧ d ≤ c.quota+1 ∧
      target c.quota c.lower c.upper (d-1) (x v false) (x v true)) := by
  dsimp only
  have weak1 := rowWins_weaken ra ord strong1
  have strong0 : ¬rowWins A c x v := fun h => weak0 (rowWins_weaken ra ord h)
  by_cases vp : v = p
  · subst p
    have eq : failCount A c x v = failCount A c y v := own_failures_equal one
    rw [wins_iff_target] at strong0 strong1
    rw [←eq] at strong1
    have horder := rc.ordered _ strong1.1
    left
    cases b with
    | false =>
      have mate := one v true (Or.inr (by decide))
      rw [←mate] at strong1
      exact ⟨rfl,own_gain horder strong0 strong1⟩
    | true =>
      have mate := one v false (Or.inr (by decide))
      rw [←mate] at strong1
      rw [target_swap] at strong0 strong1
      exact ⟨rfl,own_gain horder strong0 strong1⟩
  · right
    have targeteq : x v = y v := funext fun t => one v t (Or.inl vp)
    rw [wins_iff_target] at weak0 weak1 strong0 strong1
    rw [←targeteq] at weak1 strong1
    let X : Fin N → Nat := fun w => readGuard (A.selector v w) (x w)
    let Y : Fin N → Nat := fun w => readGuard (A.selector v w) (y w)
    have away : ∀ w ∈ A.arrows v, w ≠ p → X w = Y w := by
      intro w _ h
      have eq : x w = y w := funext fun t => one w t (Or.inl h)
      simp [X,Y,eq]
    obtain ⟨mem,old,newR,eq,post⟩ := guard_gain_two_cutoffs
      rc.lower_mono rc.upper_mono ra.lower_mono ra.upper_mono away weak0 weak1 strong0 strong1
    obtain ⟨cross0,cross1⟩ := readGuard_drop ord.cutoff (fun t ht => one p t (Or.inr ht)) old newR
    have hz : 1 ≤ failCount A c x v := by change 1 ≤ failures _ _ X; omega
    have hb := post.1
    exact ⟨vp,mem,cross0,cross1,hz,by change failures _ _ X ≤ _; omega,post⟩

/- Pass from a crossing of the parent rank to the same row dichotomy. -/
theorem parent_gain_classification {N k : Nat} {A : Arena N} {recipe : Fin k → RowSpec}
    {i j : Fin k} {x y : Fin N → Bool → Nat} {p : Fin N} {b : Bool}
    (ra : Regular (recipe i)) (rc : Regular (recipe j))
    (ord : OrderedEntries (recipe i) (recipe j)) (hnest : LevelsNested A recipe)
    (one : SingleSocket x y p b)
    (before : gateRank A recipe x < i.val+1) (after : j.val+1 ≤ gateRank A recipe y) :
    ∃ v, let a := recipe i; let c := recipe j; let d := failCount A c x v
      (v = p ∧ d ≤ c.quota ∧ c.lower d ≤ x v (!b) ∧
        ∃ n, needed (c.lower d) (c.upper d) (x v (!b)) = some n ∧
          x v b < n ∧ n ≤ y v b) ∨
      (v ≠ p ∧ p ∈ A.arrows v ∧ a.guard ≤ x p b ∧ y p b < c.guard ∧
        1 ≤ d ∧ d ≤ c.quota+1 ∧
        target c.quota c.lower c.upper (d-1) (x v false) (x v true)) := by
  obtain ⟨v,hv⟩ := (levelWins_iff_le_gateRank A recipe hnest y j).2 after
  have wo : ¬rowWins A (recipe i) x v := fun h => before.not_ge
    (le_gateRank_of_wins A recipe x i ⟨v,h⟩)
  exact ⟨v,row_gain_classification ra rc ord one wo hv⟩

end Lean214.Transfer

-- Source module: Paired144Core
/-! Gates with separate tests of the two sockets on an internal arrow. -/
namespace Lean214.Paired144
open Transfer

structure Arena (N : Nat) where
  slots : Fin N → Finset (Fin N × Bool)
  loopless : ∀ v b, (v,b) ∉ slots v

def arrows {N : Nat} (a : Arena N) (v : Fin N) : Finset (Fin N) :=
  (a.slots v).image Prod.fst

theorem mem_arrows {N : Nat} {a : Arena N} {v w : Fin N} :
    w ∈ arrows a v ↔ ∃ b, (w,b) ∈ a.slots v := by
  simp [arrows, Prod.exists]

def failCount {N : Nat} (a : Arena N) (s : RowSpec) (r : Fin N → Bool → Nat)
    (v : Fin N) : Nat :=
  failures (a.slots v) s.guard (fun w => r w.1 w.2)

def rowWins {N : Nat} (a : Arena N) (s : RowSpec) (r : Fin N → Bool → Nat)
    (v : Fin N) : Prop :=
  let d := failCount a s r v
  d ≤ s.quota ∧ s.lower d ≤ min (r v false) (r v true) ∧
    s.upper d ≤ max (r v false) (r v true)

theorem rowWins_iff {N : Nat} (a : Arena N) (s : RowSpec) (r : Fin N → Bool → Nat)
    (v : Fin N) :
    rowWins a s r v ↔ failCount a s r v ≤ s.quota ∧
      s.lower (failCount a s r v) ≤ min (r v false) (r v true) ∧
      s.upper (failCount a s r v) ≤ max (r v false) (r v true) := Iff.rfl

def levelWins {N : Nat} (a : Arena N) (s : RowSpec) (r : Fin N → Bool → Nat) : Prop :=
  ∃ v, rowWins a s r v

noncomputable def gateRank {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (r : Fin N → Bool → Nat) : Nat := by
  classical
  exact ((Finset.univ : Finset (Fin k)).filter fun j => levelWins a (recipe j) r).sup
    fun j => j.val + 1

theorem gateRank_le {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (r : Fin N → Bool → Nat) : gateRank a recipe r ≤ k := by
  classical
  unfold gateRank
  exact Finset.sup_le fun j _ => j.isLt

theorem le_gateRank_of_wins {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (r : Fin N → Bool → Nat) (j : Fin k) (h : levelWins a (recipe j) r) :
    j.val + 1 ≤ gateRank a recipe r := by
  classical
  unfold gateRank
  exact Finset.le_sup (f := fun i : Fin k => i.val + 1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

theorem gateRank_eq_zero_of_no_wins {N k : Nat} (a : Arena N)
    (recipe : Fin k → RowSpec) (r : Fin N → Bool → Nat)
    (h : ∀ j, ¬levelWins a (recipe j) r) : gateRank a recipe r = 0 := by
  classical
  unfold gateRank
  apply Nat.eq_zero_of_le_zero
  exact Finset.sup_le fun j hj => (h j (Finset.mem_filter.mp hj).2).elim

/- The inclusion needed to pass between the rank and a specific winning level. -/
def LevelsNested {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec) : Prop :=
  ∀ (r : Fin N → Bool → Nat) (i j : Fin k), i ≤ j →
    levelWins a (recipe j) r → levelWins a (recipe i) r

/- Pairwise conditions on the numeric tables, including grade monotonicity. -/
structure RecipeOrdered {k : Nat} (recipe : Fin k → RowSpec) : Prop where
  guard_anti : ∀ i j, i ≤ j → (recipe j).guard ≤ (recipe i).guard
  quota_anti : ∀ i j, i ≤ j → (recipe j).quota ≤ (recipe i).quota
  lower_mono : ∀ i j, i ≤ j → ∀ d e, d ≤ e → e ≤ (recipe j).quota →
    (recipe i).lower d ≤ (recipe j).lower e
  upper_mono : ∀ i j, i ≤ j → ∀ d e, d ≤ e → e ≤ (recipe j).quota →
    (recipe i).upper d ≤ (recipe j).upper e

theorem failCount_mono {N : Nat} (a : Arena N) (s t : RowSpec) (h : t.guard ≤ s.guard)
    (r : Fin N → Bool → Nat) (v : Fin N) : failCount a s r v ≤ failCount a t r v := by
  exact failures_antitone_cutoff h

theorem levelsNested_of_ordered {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (h : RecipeOrdered recipe) : LevelsNested a recipe := by
  rintro r i j hij ⟨v,hv⟩
  obtain ⟨hd,hl,hu⟩ := (rowWins_iff _ _ _ _).mp hv
  have le := failCount_mono a _ _ (h.guard_anti i j hij) r v
  exact ⟨v,le.trans (hd.trans (h.quota_anti i j hij)),
    (h.lower_mono i j hij _ _ le hd).trans hl,(h.upper_mono i j hij _ _ le hd).trans hu⟩

theorem levelWins_iff_le_gateRank {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (hn : LevelsNested a recipe) (r : Fin N → Bool → Nat) (j : Fin k) :
    levelWins a (recipe j) r ↔ j.val + 1 ≤ gateRank a recipe r := by
  classical
  refine ⟨le_gateRank_of_wins a recipe r j, ?_⟩
  intro high
  by_contra low
  have bound : gateRank a recipe r ≤ j.val := by
    unfold gateRank
    apply Finset.sup_le
    intro i hi
    have iw := (Finset.mem_filter.mp hi).2
    have hlt : i < j := lt_of_not_ge fun h => low (hn r j i h iw)
    exact hlt
  omega

theorem gateRank_zero {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (ok : ∀ j, BlockValid (k := k) (recipe j)) :
    gateRank a recipe (fun _ _ => 0) = 0 := by
  apply gateRank_eq_zero_of_no_wins
  rintro j ⟨v,h⟩
  obtain ⟨hd, hlo, _⟩ := (rowWins_iff _ _ _ _).mp h
  have hp := (ok j).lower_pos _ hd
  simp at hlo
  omega

theorem isolated_failCount {N : Nat} (a : Arena N) (s : RowSpec) (hs : 0 < s.guard)
    (v : Fin N) (t : Bool → Nat) :
    failCount a s (fun w b => if w = v then t b else 0) v = 0 := by
  classical
  unfold failCount failures
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hw
  have hn : w.1 ≠ v := by
    intro he
    apply a.loopless v w.2
    convert ha using 1
    exact Prod.ext he.symm rfl
  simp [hn, Nat.ne_of_gt hs] at hb

theorem gateRank_isolated {N k : Nat} (a : Arena N) (recipe : Fin k → RowSpec)
    (ok : ∀ j, BlockValid (k := k) (recipe j)) (hk : 0 < k)
    (v : Fin N) (t : Bool → Nat) (ht : ∀ b, t b = 0 ∨ t b = k) :
    gateRank a recipe (fun w b => if w = v then t b else 0) =
      if t false = k ∧ t true = k then k else 0 := by
  classical
  split_ifs with h
  · apply le_antisymm (gateRank_le _ _ _)
    let j : Fin k := ⟨k-1, by omega⟩
    have hj : j.val + 1 = k := by dsimp [j]; omega
    apply hj.ge.trans
    apply le_gateRank_of_wins
    refine ⟨v, ?_⟩
    rw [rowWins_iff, isolated_failCount _ _ (ok j).guard_pos]
    simpa [h.1, h.2] using And.intro (Nat.zero_le (recipe j).quota)
      (And.intro (ok j).lower_zero_le (ok j).upper_zero_le)
  · apply gateRank_eq_zero_of_no_wins
    rintro j ⟨w, hw⟩
    obtain ⟨hd, hlo, _⟩ := (rowWins_iff _ _ _ _).mp hw
    have hp := (ok j).lower_pos _ hd
    by_cases he : w = v
    · subst w
      rcases ht false with h0 | h0
      · simp [h0] at hlo; omega
      rcases ht true with h1 | h1
      · simp [h1] at hlo; omega
      exact h ⟨h0,h1⟩
    · simp [he] at hlo
      omega


end Lean214.Paired144

-- Source module: TransferLoss
namespace Lean214.Transfer

/- A target pair has capacity d exactly when d is the largest permitted
failure count for its fixed two ranks. -/
def isCapacity (s : RowSpec) (x y d : Nat) : Prop :=
  ∀ e, target s.quota s.lower s.upper e x y ↔ e ≤ d

theorem exists_capacity {s : RowSpec} (reg : Regular s) {x y d : Nat}
    (hd : target s.quota s.lower s.upper d x y) :
    ∃ cap, isCapacity s x y cap ∧ d ≤ cap := by
  classical
  let allowed := (Finset.range (s.quota+1)).filter
    (fun e => target s.quota s.lower s.upper e x y)
  have mem : ∀ e, e ∈ allowed ↔ target s.quota s.lower s.upper e x y := by
    intro e
    simp only [allowed, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact And.right
    · intro h
      exact ⟨by have := h.1; omega,h⟩
  have ne : allowed.Nonempty := ⟨d,(mem d).2 hd⟩
  let cap := allowed.max' ne
  have hit : target s.quota s.lower s.upper cap x y := (mem cap).1 (Finset.max'_mem _ _)
  refine ⟨cap,?_,Finset.le_max' _ _ ((mem d).2 hd)⟩
  intro e
  exact ⟨fun h => Finset.le_max' _ _ ((mem e).2 h),
    fun h => target_mono_count reg.lower_mono reg.upper_mono h hit⟩

theorem singleSocket_symm {N : Nat} {x y : Fin N → Bool → Nat} {p : Fin N} {b : Bool}
    (h : SingleSocket x y p b) : SingleSocket y x p b :=
  fun v c hv => (h v c hv).symm

theorem target_weaken_same {a c : RowSpec} (ord : OrderedEntries a c) {d x y : Nat}
    (h : target c.quota c.lower c.upper d x y) : target a.quota a.lower a.upper d x y := by
  rcases h with ⟨dq,hx,hy,hxy⟩
  exact ⟨dq.trans ord.quota, (ord.lower d dq).trans hx, (ord.lower d dq).trans hy,
    hxy.imp ((ord.upper d dq).trans ·) ((ord.upper d dq).trans ·)⟩

/- Actual weak/strong failure counts can only hit the strong target capacity
when a change at an external neighbor destroys the weak row. The changed
socket goes from below the strong cutoff to at least the weak cutoff. -/
theorem row_loss_classification {N : Nat} {A : Arena N} {a c : RowSpec}
    (ra : Regular a) (rc : Regular c) (ord : OrderedEntries a c)
    {x y : Fin N → Bool → Nat} {v p : Fin N} {b : Bool}
    (one : SingleSocket x y p b) (strong0 : rowWins A c x v)
    (weak1 : ¬rowWins A a y v) {cap : Nat}
    (hcap : isCapacity c (x v false) (x v true) cap) :
    (v = p ∧ ∃ n, needed (a.lower cap) (a.upper cap) (x v (!b)) = some n ∧
        y v b < n ∧ n ≤ x v b) ∨
    (v ≠ p ∧ p ∈ A.arrows v ∧ x p b < c.guard ∧ a.guard ≤ y p b ∧
      failCount A a x v = cap ∧ failCount A c x v = cap ∧
      isCapacity a (x v false) (x v true) cap) := by
  have sole := row_gain_classification ra rc ord (singleSocket_symm one) weak1 strong0
  have target0 := (wins_iff_target _ _ _ _).1 strong0
  have dcle : failCount A c x v ≤ cap := (hcap _).1 target0
  have dac : failCount A a x v ≤ failCount A c x v := failures_antitone_cutoff ord.cutoff
  have pre := target_weaken_same ord ((hcap cap).2 (le_refl _))
  by_cases vp : v = p
  · subst p
    left
    have eq : failCount A a x v = failCount A a y v := own_failures_equal one
    have post : ¬ target a.quota a.lower a.upper cap (y v false) (y v true) := by
      intro h
      apply weak1
      apply (wins_iff_target _ _ _ _).2
      exact target_mono_count ra.lower_mono ra.upper_mono (by omega) h
    have ht := ra.ordered cap pre.1
    cases b with
    | false =>
      have mate := one v true (Or.inr (by decide))
      rw [←mate] at post
      exact ⟨rfl,own_loss ht pre post⟩
    | true =>
      have mate := one v false (Or.inr (by decide))
      rw [←mate] at post
      rw [target_swap] at pre post
      exact ⟨rfl,own_loss ht pre post⟩
  · obtain h | ⟨_,hp,hnew,hold,_,_,_⟩ := sole
    · exact (vp h.1).elim
    right
    have xy : x v = y v := funext fun t => one v t (Or.inl vp)
    have nw := (wins_iff_target _ _ _ _).not.1 weak1
    have w0 := (wins_iff_target _ _ _ _).1 (rowWins_weaken ra ord strong0)
    rw [←xy] at nw
    let X : Fin N → Nat := fun w => readGuard (A.selector v w) (x w)
    let Y : Fin N → Nat := fun w => readGuard (A.selector v w) (y w)
    have away : ∀ w ∈ A.arrows v, w ≠ p → Y w = X w := by
      intro w _ h
      have eq : x w = y w := funext fun t => one w t (Or.inl h)
      simp [X,Y,eq]
    obtain ⟨_,_,_,add,_,_⟩ := guard_gain ra.lower_mono ra.upper_mono away nw w0
    change failCount A a y v = failCount A a x v + 1 at add
    have nc : cap < failCount A a y v := by
      by_contra! h
      exact nw (target_mono_count ra.lower_mono ra.upper_mono h pre)
    have deq : failCount A a x v = cap := by omega
    refine ⟨vp,hp,hold,hnew,deq,by omega,?_⟩
    intro d
    constructor
    · intro hd
      by_contra! hc
      apply nw
      exact target_mono_count ra.lower_mono ra.upper_mono (by omega) hd
    · intro hd
      exact target_mono_count ra.lower_mono ra.upper_mono hd pre

/- The exact-source optimization. A stronger next row with the identical
guard and sufficient capacity would already have won, contradicting exactness. -/
theorem capacity_discard {N : Nat} {A : Arena N} {c next : RowSpec}
    {x : Fin N → Bool → Nat} {v : Fin N} (same : c.guard = next.guard)
    (reg : Regular next) {d : Nat}
    (hc : failCount A c x v ≤ d) (hn : ¬ rowWins A next x v) :
    ¬ target next.quota next.lower next.upper d (x v false) (x v true) := by
  intro h
  apply hn
  apply (wins_iff_target _ _ _ _).2
  apply target_mono_count reg.lower_mono reg.upper_mono _ h
  simpa [failCount,same] using hc

end Lean214.Transfer

-- Source module: Paired144Local
namespace Lean214.Paired144
open Transfer

theorem wins_iff_target {N : Nat} (A : Arena N) (s : RowSpec)
    (x : Fin N → Bool → Nat) (v : Fin N) :
    rowWins A s x v ↔
      target s.quota s.lower s.upper (failCount A s x v) (x v false) (x v true) := by
  rw [rowWins_iff]
  unfold target
  rw [meets_iff_min_max]

theorem target_swap (q : Nat) (lo hi : Nat → Nat) (d x y : Nat) :
    target q lo hi d x y ↔ target q lo hi d y x := by
  unfold target
  rw [meets_comm]

theorem rowWins_weaken {N : Nat} {A : Arena N} {a c : RowSpec}
    (regular : Regular a) (ord : OrderedEntries a c)
    {x : Fin N → Bool → Nat} {v : Fin N} (wins : rowWins A c x v) : rowWins A a x v := by
  rw [wins_iff_target] at wins ⊢
  let d := failCount A c x v
  have hd : failCount A a x v ≤ d := failures_antitone_cutoff ord.cutoff
  rcases wins with ⟨dq, hx, hy, hxy⟩
  exact target_mono_count regular.lower_mono regular.upper_mono hd
    ⟨dq.trans ord.quota, (ord.lower d dq).trans hx, (ord.lower d dq).trans hy,
      hxy.imp ((ord.upper d dq).trans ·) ((ord.upper d dq).trans ·)⟩

theorem own_failures_equal {N : Nat} {A : Arena N} {s : RowSpec}
    {x y : Fin N → Bool → Nat} {v : Fin N} {b : Bool} (one : SingleSocket x y v b) :
    failCount A s x v = failCount A s y v := by
  apply failures_congr
  rintro ⟨w,t⟩ hw
  have h : w ≠ v := by rintro rfl; exact A.loopless w t hw
  exact one w t (Or.inl h)

/- The complete dichotomy for a flip that turns a losing row into a winner.
Every field is stated at the actual pre-flip input. -/
theorem row_gain_classification {N : Nat} {A : Arena N} {a c : RowSpec}
    (ra : Regular a) (rc : Regular c) (ord : OrderedEntries a c)
    {x y : Fin N → Bool → Nat} {v p : Fin N} {b : Bool}
    (one : SingleSocket x y p b) (weak0 : ¬rowWins A a x v)
    (strong1 : rowWins A c y v) :
    let d := failCount A c x v
    (v = p ∧ d ≤ c.quota ∧ c.lower d ≤ x v (!b) ∧
      ∃ k, needed (c.lower d) (c.upper d) (x v (!b)) = some k ∧
        x v b < k ∧ k ≤ y v b) ∨
    (v ≠ p ∧ (p,b) ∈ A.slots v ∧ a.guard ≤ x p b ∧ y p b < c.guard ∧
      1 ≤ d ∧ d ≤ c.quota+1 ∧
      target c.quota c.lower c.upper (d-1) (x v false) (x v true)) := by
  dsimp only
  have weak1 := rowWins_weaken ra ord strong1
  have strong0 : ¬rowWins A c x v := fun h => weak0 (rowWins_weaken ra ord h)
  by_cases vp : v = p
  · subst p
    have eq : failCount A c x v = failCount A c y v := own_failures_equal one
    rw [wins_iff_target] at strong0 strong1
    rw [←eq] at strong1
    have horder := rc.ordered _ strong1.1
    left
    cases b with
    | false =>
      have mate := one v true (Or.inr (by decide))
      rw [←mate] at strong1
      exact ⟨rfl,own_gain horder strong0 strong1⟩
    | true =>
      have mate := one v false (Or.inr (by decide))
      rw [←mate] at strong1
      rw [target_swap] at strong0 strong1
      exact ⟨rfl,own_gain horder strong0 strong1⟩
  · right
    have targeteq : x v = y v := funext fun t => one v t (Or.inl vp)
    rw [wins_iff_target] at weak0 weak1 strong0 strong1
    rw [←targeteq] at weak1 strong1
    let X : Fin N × Bool → Nat := fun w => x w.1 w.2
    let Y : Fin N × Bool → Nat := fun w => y w.1 w.2
    have away : ∀ w ∈ A.slots v, w ≠ (p,b) → X w = Y w := by
      rintro ⟨w,t⟩ _ h
      apply one
      by_cases ht : t = b
      · exact Or.inl (fun hw => h (Prod.ext hw ht))
      · exact Or.inr ht
    obtain ⟨mem,old,newR,eq,post⟩ := guard_gain_two_cutoffs
      rc.lower_mono rc.upper_mono ra.lower_mono ra.upper_mono away weak0 weak1 strong0 strong1
    have hz : 1 ≤ failCount A c x v := by change 1 ≤ failures _ _ X; omega
    have hb := post.1
    exact ⟨vp,mem,old,newR,hz,by change failures _ _ X ≤ _; omega,post⟩

/- Actual weak/strong failure counts can only hit the strong target capacity
when a change at an external neighbor destroys the weak row. The changed
socket goes from below the strong cutoff to at least the weak cutoff. -/
theorem row_loss_classification {N : Nat} {A : Arena N} {a c : RowSpec}
    (ra : Regular a) (rc : Regular c) (ord : OrderedEntries a c)
    {x y : Fin N → Bool → Nat} {v p : Fin N} {b : Bool}
    (one : SingleSocket x y p b) (strong0 : rowWins A c x v)
    (weak1 : ¬rowWins A a y v) {cap : Nat}
    (hcap : isCapacity c (x v false) (x v true) cap) :
    (v = p ∧ ∃ n, needed (a.lower cap) (a.upper cap) (x v (!b)) = some n ∧
        y v b < n ∧ n ≤ x v b) ∨
    (v ≠ p ∧ (p,b) ∈ A.slots v ∧ x p b < c.guard ∧ a.guard ≤ y p b ∧
      failCount A a x v = cap ∧ failCount A c x v = cap ∧
      isCapacity a (x v false) (x v true) cap) := by
  have sole := row_gain_classification ra rc ord (singleSocket_symm one) weak1 strong0
  have target0 := (wins_iff_target _ _ _ _).1 strong0
  have dcle : failCount A c x v ≤ cap := (hcap _).1 target0
  have dac : failCount A a x v ≤ failCount A c x v := failures_antitone_cutoff ord.cutoff
  have pre := target_weaken_same ord ((hcap cap).2 (le_refl _))
  by_cases vp : v = p
  · subst p
    left
    have eq : failCount A a x v = failCount A a y v := own_failures_equal one
    have post : ¬ target a.quota a.lower a.upper cap (y v false) (y v true) := by
      intro h
      apply weak1
      apply (wins_iff_target _ _ _ _).2
      exact target_mono_count ra.lower_mono ra.upper_mono (by omega) h
    have ht := ra.ordered cap pre.1
    cases b with
    | false =>
      have mate := one v true (Or.inr (by decide))
      rw [←mate] at post
      exact ⟨rfl,own_loss ht pre post⟩
    | true =>
      have mate := one v false (Or.inr (by decide))
      rw [←mate] at post
      rw [target_swap] at pre post
      exact ⟨rfl,own_loss ht pre post⟩
  · obtain h | ⟨_,hp,hnew,hold,_,_,_⟩ := sole
    · exact (vp h.1).elim
    right
    have xy : x v = y v := funext fun t => one v t (Or.inl vp)
    have nw := (wins_iff_target _ _ _ _).not.1 weak1
    have w0 := (wins_iff_target _ _ _ _).1 (rowWins_weaken ra ord strong0)
    rw [←xy] at nw
    let X : Fin N × Bool → Nat := fun w => x w.1 w.2
    let Y : Fin N × Bool → Nat := fun w => y w.1 w.2
    have away : ∀ w ∈ A.slots v, w ≠ (p,b) → Y w = X w := by
      rintro ⟨w,t⟩ _ h
      symm
      apply one
      by_cases ht : t = b
      · exact Or.inl (fun hw => h (Prod.ext hw ht))
      · exact Or.inr ht
    obtain ⟨_,_,_,add,_,_⟩ := guard_gain ra.lower_mono ra.upper_mono away nw w0
    change failCount A a y v = failCount A a x v + 1 at add
    have nc : cap < failCount A a y v := by
      by_contra! h
      exact nw (target_mono_count ra.lower_mono ra.upper_mono h pre)
    have deq : failCount A a x v = cap := by omega
    refine ⟨vp,hp,hold,hnew,deq,by omega,?_⟩
    intro d
    constructor
    · intro hd
      by_contra! hc
      apply nw
      exact target_mono_count ra.lower_mono ra.upper_mono (by omega) hd
    · intro hd
      exact target_mono_count ra.lower_mono ra.upper_mono hd pre

/- The exact-source optimization. A stronger next row with the identical
guard and sufficient capacity would already have won, contradicting exactness. -/
theorem capacity_discard {N : Nat} {A : Arena N} {c next : RowSpec}
    {x : Fin N → Bool → Nat} {v : Fin N} (same : c.guard = next.guard)
    (reg : Regular next) {d : Nat}
    (hc : failCount A c x v ≤ d) (hn : ¬ rowWins A next x v) :
    ¬ target next.quota next.lower next.upper d (x v false) (x v true) := by
  intro h
  apply hn
  apply (wins_iff_target _ _ _ _).2
  apply target_mono_count reg.lower_mono reg.upper_mono _ h
  simpa [failCount,same] using hc


end Lean214.Paired144

-- Source module: TransferRows
namespace Lean214.Transfer

/- Socket that reads the maximal input in the initial state; every guard
repair at this head must occur here. -/
def chosen (sel : Option Bool) (x : Bool → Nat) : Bool :=
  match sel with
  | some b => b
  | none => if x false < x true then true else false

theorem chosen_of_drop {sel : Option Bool} {x y : Bool → Nat} {b : Bool} {g : Nat}
    (one : ∀ t, t ≠ b → x t = y t) (before : g ≤ readGuard sel x)
    (after : readGuard sel y < g) : chosen sel x = b := by
  cases sel with
  | some t =>
    change t = b
    by_contra h
    have he := one t h
    change g ≤ x t at before
    change y t < g at after
    omega
  | none =>
    change g ≤ max (x false) (x true) at before
    change max (y false) (y true) < g at after
    rw [le_max_iff] at before
    rw [max_lt_iff] at after
    cases b with
    | false =>
      have he := one true (by decide)
      have h : ¬ x false < x true := by omega
      simp [chosen,h]
    | true =>
      have he := one false (by decide)
      have h : x false < x true := by omega
      simp [chosen,h]

/- Every actual external repair chooses precisely the deterministic frozen
selector at its head, including a within-group test of a maximum. -/
theorem external_repair_chosen {N : Nat} {A : Arena N} {c : RowSpec}
    (rc : Regular c) {x y : Fin N → Bool → Nat} {v p : Fin N} {b : Bool}
    (one : SingleSocket x y p b) (vp : v ≠ p)
    (before : ¬rowWins A c x v) (after : rowWins A c y v) :
    chosen (A.selector v p) (x p) = b := by
  rw [wins_iff_target] at before after
  have eq : x v = y v := funext fun t => one v t (Or.inl vp)
  rw [←eq] at after
  let X : Fin N → Nat := fun w => readGuard (A.selector v w) (x w)
  let Y : Fin N → Nat := fun w => readGuard (A.selector v w) (y w)
  have away : ∀ w ∈ A.arrows v, w ≠ p → X w = Y w := by
    intro w _ h
    have eq : x w = y w := funext fun t => one w t (Or.inl h)
    simp [X,Y,eq]
  obtain ⟨_,hx,hy,_,_,_⟩ := guard_gain rc.lower_mono rc.upper_mono away before after
  exact chosen_of_drop (fun t ht => one p t (Or.inr ht)) hx hy

def isOwn {N : Nat} (A : Arena N) (c : RowSpec) (x : Fin N → Bool → Nat) (v : Fin N) : Prop :=
  let d := failCount A c x v
  d ≤ c.quota ∧ ¬ rowWins A c x v ∧ c.lower d ≤ max (x v false) (x v true)

def isGuard {N : Nat} (A : Arena N) (c : RowSpec) (x : Fin N → Bool → Nat) (v : Fin N) : Prop :=
  let d := failCount A c x v
  1 ≤ d ∧ target c.quota c.lower c.upper (d-1) (x v false) (x v true)

def isHigh {N : Nat} (A : Arena N) (c : RowSpec) (x : Fin N → Bool → Nat) (v : Fin N) : Prop :=
  c.guard ≤ min (x v false) (x v true) ∧ (isOwn A c x v ∨ isGuard A c x v)

theorem guard_high {N : Nat} {A : Arena N} {c : RowSpec} {x : Fin N → Bool → Nat} {v : Fin N}
    (rc : Regular c) (hg : isGuard A c x v) : isHigh A c x v := by
  have ht := hg.2
  have hcut := rc.above_guard _ ht.1
  exact ⟨le_min (hcut.trans ht.2.1) (hcut.trans ht.2.2.1),Or.inr hg⟩

theorem high_active {N : Nat} {A : Arena N} {c : RowSpec} {x : Fin N → Bool → Nat} {v : Fin N}
    (h : isHigh A c x v) (sel : Option Bool) : c.guard ≤ readGuard sel (x v) := by
  obtain ⟨hx,hy⟩ := le_min_iff.mp h.1
  cases sel with
  | none => exact le_trans hx (le_max_left _ _)
  | some b => cases b <;> assumption

/- All arrows with high heads are part of the initial set of failed guards. -/
theorem internal_outdegree_le {N : Nat} {A : Arena N} {c : RowSpec}
    {x : Fin N → Bool → Nat} {H : Finset (Fin N)}
    (hH : ∀ w ∈ H, isHigh A c x w) (v : Fin N) :
    ((A.arrows v) ∩ H).card ≤ failCount A c x v := by
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hv,hh⟩ := Finset.mem_inter.mp hw
  exact Finset.mem_filter.mpr ⟨hv,high_active (hH w hh) _⟩

/- Number of failed guard incidences from a source to rows outside H. -/
theorem external_failure_count {N : Nat} {A : Arena N} {c : RowSpec}
    {x : Fin N → Bool → Nat} {H : Finset (Fin N)}
    (hH : ∀ w ∈ H, isHigh A c x w) (v : Fin N) :
    (((A.arrows v).filter (fun w => c.guard ≤ readGuard (A.selector v w) (x w))) \ H).card =
    failCount A c x v - ((A.arrows v) ∩ H).card := by
  let F := (A.arrows v).filter (fun w => c.guard ≤ readGuard (A.selector v w) (x w))
  change (F \ H).card = F.card - _
  have h : F ∩ H = A.arrows v ∩ H := by
    ext w
    simp only [F,Finset.mem_inter,Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,high_active (hH w h.2) _⟩,h.2⟩⟩
  rw [Finset.card_sdiff, Finset.inter_comm H F, h]

/- Every guard arrow in the set below charges one socket, so the number
of distinct charged sockets at the same head is bounded by its number
of incoming guard-source arrows and by two. -/
theorem charged_sockets_le {N : Nat} (A : Arena N) (x : Fin N → Bool → Nat)
    (G : Finset (Fin N)) (p : Fin N) :
    let incoming := G.filter (fun v => p ∈ A.arrows v)
    let active := incoming.image (fun v => chosen (A.selector v p) (x p))
    active.card ≤ min 2 incoming.card := by
  dsimp only
  apply le_min
  · have bound := Finset.card_le_card (Finset.subset_univ ((G.filter (fun v => p ∈ A.arrows v)).image
       (fun v => chosen (A.selector v p) (x p))))
    have two : (Finset.univ : Finset Bool).card = 2 := by decide
    simpa only [two] using bound
  · exact Finset.card_image_le

/- Fixing a single physical socket partitions all possible rising flips into
its own promotions and the decreasing-guard charge. Each charge in the
second alternative comes from the actual set of incoming guard sources. -/
theorem locate_rise {N k : Nat} {A : Arena N} {recipe : Fin k → RowSpec}
    {i j : Fin k} {x y : Fin N → Bool → Nat} {p : Fin N} {b : Bool}
    (ra : Regular (recipe i)) (rc : Regular (recipe j))
    (ord : OrderedEntries (recipe i) (recipe j)) (hnest : LevelsNested A recipe)
    (one : SingleSocket x y p b)
    (before : gateRank A recipe x < i.val+1) (after : j.val+1 ≤ gateRank A recipe y) :
    let a := recipe i; let c := recipe j
    (isOwn A c x p ∧
      ∃ n, needed (c.lower (failCount A c x p)) (c.upper (failCount A c x p)) (x p (!b)) = some n ∧
        x p b < n ∧ n ≤ y p b) ∨
    (∃ v, isGuard A c x v ∧ p ∈ A.arrows v ∧ chosen (A.selector v p) (x p) = b ∧
      a.guard ≤ x p b ∧ y p b < c.guard) := by
  dsimp only
  obtain ⟨v,hv⟩ := (levelWins_iff_le_gateRank A recipe hnest y j).2 after
  have w0 : ¬rowWins A (recipe i) x v :=
    fun h => before.not_ge (le_gateRank_of_wins A recipe x i ⟨v,h⟩)
  have sn : ¬rowWins A (recipe j) x v := fun h => w0 (rowWins_weaken ra ord h)
  obtain h | h := row_gain_classification ra rc ord one w0 hv
  · rcases h with ⟨rfl,hd,hm,hn⟩
    refine Or.inl ⟨⟨hd,sn,?_⟩,hn⟩
    cases b with
    | false => exact hm.trans (le_max_right _ _)
    | true => exact hm.trans (le_max_left _ _)
  · rcases h with ⟨vp,mem,hx,hy,hd,_,ht⟩
    exact Or.inr ⟨v,⟨hd,ht⟩,mem,external_repair_chosen rc one vp sn hv,hx,hy⟩

end Lean214.Transfer

-- Source module: TransferCover
namespace Lean214.Transfer
open scoped BigOperators Classical

def lowSide {N : Nat} (x : Fin N → Bool → Nat) (v : Fin N) (g : Nat) : Bool :=
  if x v false < g then false else true

theorem needed_lower {t u m n : Nat} (htu : t ≤ u) (h : needed t u m = some n) : t ≤ n := by
  unfold needed at h
  split at h
  · exact le_of_eq (Option.some.inj h)
  · split at h
    · exact htu.trans_eq (Option.some.inj h)
    · contradiction

theorem needed_mate {t u m n : Nat} (htu : t ≤ u) (h : needed t u m = some n) : t ≤ m := by
  unfold needed at h
  split at h
  · exact htu.trans (by assumption)
  · split at h
    · assumption
    · contradiction

theorem only_low_socket {N : Nat} {A : Arena N} {c : RowSpec} (rc : Regular c)
    {x : Fin N → Bool → Nat} {p : Fin N} {b : Bool}
    (own : isOwn A c x p) (low : ¬ isHigh A c x p) {n : Nat}
    (req : needed (c.lower (failCount A c x p)) (c.upper (failCount A c x p)) (x p (!b)) = some n) :
    b = lowSide x p c.guard ∧ x p b < c.guard ∧ c.lower (failCount A c x p) ≤ n := by
  have hd := own.1
  have ord := rc.ordered _ hd
  have lb := needed_lower ord req
  have ma := (rc.above_guard _ hd).trans (needed_mate ord req)
  have below : ¬ c.guard ≤ min (x p false) (x p true) := fun h => low ⟨h,Or.inl own⟩
  have lo : x p b < c.guard := by
    cases b <;> simp only [Bool.not_false,Bool.not_true] at ma <;> rw [le_min_iff] at below <;> omega
  refine ⟨?_,lo,lb⟩
  cases b with
  | false => simp [lowSide,lo]
  | true =>
    have h : ¬x p false < c.guard := by simpa using Nat.not_lt_of_ge ma
    simp [lowSide,h]

theorem chosen_value (s : Option Bool) (x : Bool → Nat) :
    x (chosen s x) = readGuard s x := by
  cases s with
  | some => rfl
  | none =>
    by_cases h : x false < x true
    · simp [chosen,readGuard,h,max_eq_right h.le]
    · simp [chosen,readGuard,h,max_eq_left (Nat.le_of_not_gt h)]

/- A leaf coordinate, tagged by its unique containing socket. -/
def lifted {I : Type*} {N : Nat} (s : Fin N × Bool) (T : Finset I) : Finset ((Fin N × Bool) × I) :=
  T.map ⟨fun k => (s,k), fun _ _ e => congrArg Prod.snd e⟩

theorem mem_lifted {I : Type*} {N : Nat} {s : Fin N × Bool} {T : Finset I} {u : I} (h : u ∈ T) :
    (s,u) ∈ lifted s T := Finset.mem_map.mpr ⟨u,h,rfl⟩

section
variable {N k : Nat} {I : Type*} [Fintype I] [DecidableEq I]
variable (A : Arena N) (R : Fin k → RowSpec) (x : Fin N → Bool → Nat)
variable (future : (Fin N × Bool) → I → Fin N → Bool → Nat)
variable (i j : Fin k)

/- All actual rising parent coordinates in the direct product presentation. -/
noncomputable def parentRises : Finset ((Fin N × Bool) × I) :=
  Finset.univ.filter fun s => j.val+1 ≤ gateRank A R (future s.1 s.2)

noncomputable def lowCandidates (c : RowSpec) : Finset (Fin N) :=
  Finset.univ.filter fun p => isOwn A c x p ∧ ¬ isHigh A c x p

noncomputable def highCandidates (c : RowSpec) : Finset (Fin N) :=
  Finset.univ.filter (isHigh A c x)

noncomputable def guardCandidates (c : RowSpec) : Finset (Fin N) :=
  Finset.univ.filter (isGuard A c x)

noncomputable def downLeaf (a c : RowSpec) (p : Fin N) (b : Bool) : Finset I :=
  Finset.univ.filter fun u => a.guard ≤ x p b ∧ future (p,b) u p b < c.guard

noncomputable def lowLeaf (c : RowSpec) (p : Fin N) : Finset I :=
  let b := lowSide x p c.guard
  Finset.univ.filter fun u => x p b < c.guard ∧
    c.lower (failCount A c x p) ≤ future (p,b) u p b

noncomputable def ownLeaf (c : RowSpec) (p : Fin N) (b : Bool) : Finset I :=
  let d := failCount A c x p
  Finset.univ.filter fun u => isOwn A c x p ∧
    ∃ n, needed (c.lower d) (c.upper d) (x p (!b)) = some n ∧
      x p b < n ∧ n ≤ future (p,b) u p b

noncomputable def hitSockets (c : RowSpec) (p : Fin N) : Finset Bool :=
  ((guardCandidates A x c).filter (fun v => p ∈ A.arrows v)).image
    (fun v => chosen (A.selector v p) (x p))

noncomputable def externalHeads (c : RowSpec) (v : Fin N) : Finset (Fin N) :=
  ((A.arrows v).filter fun w => c.guard ≤ readGuard (A.selector v w) (x w)) \ highCandidates A x c

/- Set containment underlying all high/low/guard incidence accounting. One
family per low row; at most two target and hit sockets per high row; remaining
falls grouped by their guard source, one socket per failed external arrow. -/
theorem gain_cover
    (one : ∀ (p : Fin N) b u, SingleSocket x (future (p,b) u) p b)
    (ra : Regular (R i)) (rc : Regular (R j)) (ord : OrderedEntries (R i) (R j))
    (hnest : LevelsNested A R) (start : gateRank A R x < i.val+1) :
    let a := R i; let c := R j
    let L := lowCandidates A x c; let H := highCandidates A x c; let G := guardCandidates A x c
    parentRises A R future j ⊆
      (L.biUnion fun p => lifted (p,lowSide x p c.guard) (lowLeaf A x future c p)) ∪
      (H.biUnion fun p =>
        ((Finset.univ : Finset Bool).biUnion fun b => lifted (p,b) (ownLeaf A x future c p b)) ∪
        ((hitSockets A x c p).biUnion fun b => lifted (p,b) (downLeaf x future a c p b))) ∪
      (G.biUnion fun v => (externalHeads A x c v).biUnion fun p =>
        let b := chosen (A.selector v p) (x p)
        lifted (p,b) (downLeaf x future a c p b)) := by
  dsimp only
  rintro ⟨⟨p,b⟩,u⟩ hu
  have after := (Finset.mem_filter.mp hu).2
  rcases locate_rise ra rc ord hnest (one p b u) start after with own | guard
  · rcases own with ⟨hp,n,hn,old,newR⟩
    apply Finset.mem_union.mpr
    left
    by_cases hh : isHigh A (R j) x p
    · apply Finset.mem_union.mpr; right
      exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,
        Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,
          mem_lifted (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,n,hn,old,newR⟩)⟩))⟩
    · obtain ⟨be,bl,ltg⟩ := only_low_socket rc hp hh hn
      apply Finset.mem_union.mpr; left
      refine Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,hh⟩,?_⟩
      rw [←be]
      apply mem_lifted
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by simpa [←be] using bl, by simpa [←be] using ltg.trans newR⟩
  · rcases guard with ⟨v,hg,arc,sel,old,newR⟩
    have gg : v ∈ guardCandidates A x (R j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩
    have dmem : u ∈ downLeaf x future (R i) (R j) p b :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,old,newR⟩
    by_cases hh : p ∈ highCandidates A x (R j)
    · apply Finset.mem_union.mpr; left
      apply Finset.mem_union.mpr; right
      apply Finset.mem_biUnion.mpr
      refine ⟨p,hh,Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨b,?_,mem_lifted dmem⟩))⟩
      exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨gg,arc⟩,sel⟩
    · apply Finset.mem_union.mpr; right
      apply Finset.mem_biUnion.mpr
      refine ⟨v,gg, Finset.mem_biUnion.mpr ⟨p,?_,?_⟩⟩
      · apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_filter.mpr ⟨arc,?_⟩,hh⟩
        rw [← chosen_value,sel]
        exact ord.cutoff.trans old
      · rw [sel]
        exact mem_lifted dmem

/- Count the three families without requiring disjointness between charges. -/
theorem gain_card
    (one : ∀ (p : Fin N) b u, SingleSocket x (future (p,b) u) p b)
    (ra : Regular (R i)) (rc : Regular (R j)) (ord : OrderedEntries (R i) (R j))
    (hnest : LevelsNested A R) (start : gateRank A R x < i.val+1) :
    let a := R i; let c := R j
    (parentRises A R future j).card ≤
      (∑ p ∈ lowCandidates A x c, (lowLeaf A x future c p).card) +
      (∑ p ∈ highCandidates A x c,
        ((∑ b : Bool, (ownLeaf A x future c p b).card) +
        (∑ b ∈ hitSockets A x c p, (downLeaf x future a c p b).card))) +
      ∑ v ∈ guardCandidates A x c, ∑ p ∈ externalHeads A x c v,
        (downLeaf x future a c p (chosen (A.selector v p) (x p))).card := by
  dsimp only
  have subset := gain_cover A R x future i j one ra rc ord hnest start
  apply (Finset.card_le_card subset).trans
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add
  · apply (Finset.card_union_le _ _).trans
    apply Nat.add_le_add
    · exact Finset.card_biUnion_le.trans (by simp [lifted])
    · apply Finset.card_biUnion_le.trans
      apply Finset.sum_le_sum
      intro p _
      apply (Finset.card_union_le _ _).trans
      apply Nat.add_le_add <;> exact Finset.card_biUnion_le.trans (by simp [lifted])
  · apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro v _
    exact Finset.card_biUnion_le.trans (by simp [lifted])

end
end Lean214.Transfer

-- Source module: Paired144Cover
namespace Lean214.Paired144
open Transfer
open scoped Classical BigOperators

def isOwn {N : Nat} (A : Arena N) (c : RowSpec) (x : Fin N → Bool → Nat) (v : Fin N) : Prop :=
  let d := failCount A c x v
  d ≤ c.quota ∧ ¬ rowWins A c x v ∧ c.lower d ≤ max (x v false) (x v true)

def isGuard {N : Nat} (A : Arena N) (c : RowSpec) (x : Fin N → Bool → Nat) (v : Fin N) : Prop :=
  let d := failCount A c x v
  1 ≤ d ∧ target c.quota c.lower c.upper (d-1) (x v false) (x v true)

def isHigh {N : Nat} (A : Arena N) (c : RowSpec) (x : Fin N → Bool → Nat) (v : Fin N) : Prop :=
  c.guard ≤ min (x v false) (x v true) ∧ (isOwn A c x v ∨ isGuard A c x v)

theorem guard_high {N : Nat} {A : Arena N} {c : RowSpec} {x : Fin N → Bool → Nat} {v : Fin N}
    (rc : Regular c) (hg : isGuard A c x v) : isHigh A c x v := by
  have ht := hg.2
  have hcut := rc.above_guard _ ht.1
  exact ⟨le_min (hcut.trans ht.2.1) (hcut.trans ht.2.2.1),Or.inr hg⟩

theorem locate_rise {N k : Nat} {A : Arena N} {recipe : Fin k → RowSpec}
    {i j : Fin k} {x y : Fin N → Bool → Nat} {p : Fin N} {b : Bool}
    (ra : Regular (recipe i)) (rc : Regular (recipe j))
    (ord : OrderedEntries (recipe i) (recipe j)) (hnest : LevelsNested A recipe)
    (one : SingleSocket x y p b)
    (before : gateRank A recipe x < i.val+1) (after : j.val+1 ≤ gateRank A recipe y) :
    let a := recipe i; let c := recipe j
    (isOwn A c x p ∧
      ∃ n, needed (c.lower (failCount A c x p)) (c.upper (failCount A c x p)) (x p (!b)) = some n ∧
        x p b < n ∧ n ≤ y p b) ∨
    (∃ v, isGuard A c x v ∧ (p,b) ∈ A.slots v ∧
      a.guard ≤ x p b ∧ y p b < c.guard) := by
  dsimp only
  obtain ⟨v,hv⟩ := (levelWins_iff_le_gateRank A recipe hnest y j).2 after
  have w0 : ¬rowWins A (recipe i) x v :=
    fun h => before.not_ge (le_gateRank_of_wins A recipe x i ⟨v,h⟩)
  have sn : ¬rowWins A (recipe j) x v := fun h => w0 (rowWins_weaken ra ord h)
  obtain h | h := row_gain_classification ra rc ord one w0 hv
  · rcases h with ⟨rfl,hd,hm,hn⟩
    refine Or.inl ⟨⟨hd,sn,?_⟩,hn⟩
    cases b with
    | false => exact hm.trans (le_max_right _ _)
    | true => exact hm.trans (le_max_left _ _)
  · rcases h with ⟨vp,mem,hx,hy,hd,_,ht⟩
    exact Or.inr ⟨v,⟨hd,ht⟩,mem,hx,hy⟩

def lowSide {N : Nat} (x : Fin N → Bool → Nat) (v : Fin N) (g : Nat) : Bool :=
  if x v false < g then false else true

theorem needed_lower {t u m n : Nat} (htu : t ≤ u) (h : needed t u m = some n) : t ≤ n := by
  unfold needed at h
  split at h
  · exact le_of_eq (Option.some.inj h)
  · split at h
    · exact htu.trans_eq (Option.some.inj h)
    · contradiction

theorem needed_mate {t u m n : Nat} (htu : t ≤ u) (h : needed t u m = some n) : t ≤ m := by
  unfold needed at h
  split at h
  · exact htu.trans (by assumption)
  · split at h
    · assumption
    · contradiction

theorem only_low_socket {N : Nat} {A : Arena N} {c : RowSpec} (rc : Regular c)
    {x : Fin N → Bool → Nat} {p : Fin N} {b : Bool}
    (own : isOwn A c x p) (low : ¬ isHigh A c x p) {n : Nat}
    (req : needed (c.lower (failCount A c x p)) (c.upper (failCount A c x p)) (x p (!b)) = some n) :
    b = lowSide x p c.guard ∧ x p b < c.guard ∧ c.lower (failCount A c x p) ≤ n := by
  have hd := own.1
  have ord := rc.ordered _ hd
  have lb := needed_lower ord req
  have ma := (rc.above_guard _ hd).trans (needed_mate ord req)
  have below : ¬ c.guard ≤ min (x p false) (x p true) := fun h => low ⟨h,Or.inl own⟩
  have lo : x p b < c.guard := by
    cases b <;> simp only [Bool.not_false,Bool.not_true] at ma <;> rw [le_min_iff] at below <;> omega
  refine ⟨?_,lo,lb⟩
  cases b with
  | false => simp [lowSide,lo]
  | true =>
    have h : ¬x p false < c.guard := by simpa using Nat.not_lt_of_ge ma
    simp [lowSide,h]

/- A leaf coordinate, tagged by its unique containing socket. -/
def lifted {I : Type*} {N : Nat} (s : Fin N × Bool) (T : Finset I) : Finset ((Fin N × Bool) × I) :=
  T.map ⟨fun k => (s,k), fun _ _ e => congrArg Prod.snd e⟩

theorem mem_lifted {I : Type*} {N : Nat} {s : Fin N × Bool} {T : Finset I} {u : I} (h : u ∈ T) :
    (s,u) ∈ lifted s T := Finset.mem_map.mpr ⟨u,h,rfl⟩

section
variable {N k : Nat} {I : Type*} [Fintype I] [DecidableEq I]
variable (A : Arena N) (R : Fin k → RowSpec) (x : Fin N → Bool → Nat)
variable (future : (Fin N × Bool) → I → Fin N → Bool → Nat)
variable (i j : Fin k)
variable (paid : Fin N → Finset (Fin N × Bool))

/- All actual rising parent coordinates in the direct product presentation. -/
noncomputable def parentRises : Finset ((Fin N × Bool) × I) :=
  Finset.univ.filter fun s => j.val+1 ≤ gateRank A R (future s.1 s.2)

noncomputable def lowCandidates (c : RowSpec) : Finset (Fin N) :=
  Finset.univ.filter fun p => isOwn A c x p ∧ ¬ isHigh A c x p

noncomputable def highCandidates (c : RowSpec) : Finset (Fin N) :=
  Finset.univ.filter (isHigh A c x)

noncomputable def guardCandidates (c : RowSpec) : Finset (Fin N) :=
  Finset.univ.filter (isGuard A c x)

noncomputable def downLeaf (a c : RowSpec) (p : Fin N) (b : Bool) : Finset I :=
  Finset.univ.filter fun u => a.guard ≤ x p b ∧ future (p,b) u p b < c.guard

noncomputable def lowLeaf (c : RowSpec) (p : Fin N) : Finset I :=
  let b := lowSide x p c.guard
  Finset.univ.filter fun u => x p b < c.guard ∧
    c.lower (failCount A c x p) ≤ future (p,b) u p b

noncomputable def ownLeaf (c : RowSpec) (p : Fin N) (b : Bool) : Finset I :=
  let d := failCount A c x p
  Finset.univ.filter fun u => isOwn A c x p ∧
    ∃ n, needed (c.lower d) (c.upper d) (x p (!b)) = some n ∧
      x p b < n ∧ n ≤ future (p,b) u p b

/- Distinct sockets already charged at this high head. -/
noncomputable def hitSockets (c : RowSpec) (p : Fin N) : Finset Bool :=
  Finset.univ.filter fun b => ∃ v ∈ guardCandidates A x c, (p,b) ∈ paid v

def failedSlots (c : RowSpec) (v : Fin N) : Finset (Fin N × Bool) :=
  (A.slots v).filter fun p => c.guard ≤ x p.1 p.2

def residual (c : RowSpec) (v : Fin N) : Finset (Fin N × Bool) :=
  failedSlots A x c v \ paid v

/- Set containment underlying all high/low/guard incidence accounting. One
family per low row; at most two target and hit sockets per high row; remaining
falls grouped by their guard source, one socket per failed external arrow. -/
theorem gain_cover
    (one : ∀ (p : Fin N) b u, SingleSocket x (future (p,b) u) p b)
    (ra : Regular (R i)) (rc : Regular (R j)) (ord : OrderedEntries (R i) (R j))
    (hnest : LevelsNested A R) (start : gateRank A R x < i.val+1)
    (isHighHead : ∀ v, ∀ p ∈ paid v, p.1 ∈ highCandidates A x (R j)) :
    let a := R i; let c := R j
    let L := lowCandidates A x c; let H := highCandidates A x c; let G := guardCandidates A x c
    parentRises A R future j ⊆
      (L.biUnion fun p => lifted (p,lowSide x p c.guard) (lowLeaf A x future c p)) ∪
      (H.biUnion fun p =>
        ((Finset.univ : Finset Bool).biUnion fun b => lifted (p,b) (ownLeaf A x future c p b)) ∪
        ((hitSockets A x paid c p).biUnion fun b => lifted (p,b) (downLeaf x future a c p b))) ∪
      (G.biUnion fun v => (residual A x paid c v).biUnion fun p =>
        lifted p (downLeaf x future a c p.1 p.2)) := by
  dsimp only
  rintro ⟨⟨p,b⟩,u⟩ hu
  have after := (Finset.mem_filter.mp hu).2
  rcases locate_rise ra rc ord hnest (one p b u) start after with own | guard
  · rcases own with ⟨hp,n,hn,old,newR⟩
    apply Finset.mem_union.mpr
    left
    by_cases hh : isHigh A (R j) x p
    · apply Finset.mem_union.mpr; right
      exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,
        Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,
          mem_lifted (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,n,hn,old,newR⟩)⟩))⟩
    · obtain ⟨be,bl,ltg⟩ := only_low_socket rc hp hh hn
      apply Finset.mem_union.mpr; left
      refine Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,hh⟩,?_⟩
      rw [←be]
      apply mem_lifted
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by simpa [←be] using bl, by simpa [←be] using ltg.trans newR⟩
  · rcases guard with ⟨v,hg,mem,old,newR⟩
    have gg : v ∈ guardCandidates A x (R j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩
    have dmem : u ∈ downLeaf x future (R i) (R j) p b :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,old,newR⟩
    by_cases hh : (p,b) ∈ paid v
    · apply Finset.mem_union.mpr; left
      apply Finset.mem_union.mpr; right
      apply Finset.mem_biUnion.mpr
      refine ⟨p,isHighHead v (p,b) hh,Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨b,?_,mem_lifted dmem⟩))⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,gg,hh⟩
    · apply Finset.mem_union.mpr; right
      apply Finset.mem_biUnion.mpr
      refine ⟨v,gg, Finset.mem_biUnion.mpr ⟨(p,b),?_,mem_lifted dmem⟩⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨mem,ord.cutoff.trans old⟩,hh⟩

/- Count the three families without requiring disjointness between charges. -/
theorem gain_card
    (one : ∀ (p : Fin N) b u, SingleSocket x (future (p,b) u) p b)
    (ra : Regular (R i)) (rc : Regular (R j)) (ord : OrderedEntries (R i) (R j))
    (hnest : LevelsNested A R) (start : gateRank A R x < i.val+1)
    (isHighHead : ∀ v, ∀ p ∈ paid v, p.1 ∈ highCandidates A x (R j)) :
    let a := R i; let c := R j
    (parentRises A R future j).card ≤
      (∑ p ∈ lowCandidates A x c, (lowLeaf A x future c p).card) +
      (∑ p ∈ highCandidates A x c,
        ((∑ b : Bool, (ownLeaf A x future c p b).card) +
        (∑ b ∈ hitSockets A x paid c p, (downLeaf x future a c p b).card))) +
      ∑ v ∈ guardCandidates A x c, ∑ p ∈ residual A x paid c v,
        (downLeaf x future a c p.1 p.2).card := by
  dsimp only
  have subset := gain_cover A R x future i j paid one ra rc ord hnest start isHighHead
  apply (Finset.card_le_card subset).trans
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add
  · apply (Finset.card_union_le _ _).trans
    apply Nat.add_le_add
    · exact Finset.card_biUnion_le.trans (by simp [lifted])
    · apply Finset.card_biUnion_le.trans
      apply Finset.sum_le_sum
      intro p _
      apply (Finset.card_union_le _ _).trans
      apply Nat.add_le_add <;> exact Finset.card_biUnion_le.trans (by simp [lifted])
  · apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro v _
    exact Finset.card_biUnion_le.trans (by simp [lifted])

end

end Lean214.Paired144

-- Source module: TransferLossGeometry
namespace Lean214.Transfer

/- All sockets from which a particular guard can take a value. A maximum gate
reads both sockets while a one-sided gate only reads its specified socket. -/
def canRead (sel : Option Bool) (b : Bool) : Prop := sel = none ∨ sel = some b

instance (sel : Option Bool) (b : Bool) : Decidable (canRead sel b) :=
  inferInstanceAs (Decidable (sel = none ∨ sel = some b))

def guardSockets {N : Nat} (A : Arena N) (v : Fin N) : Finset (Fin N × Bool) :=
  ((A.arrows v) ×ˢ Finset.univ).filter (fun s => canRead (A.selector v s.1) s.2)

@[simp] theorem mem_guardSockets {N : Nat} {A : Arena N} {v p : Fin N} {b : Bool} :
    (p,b) ∈ guardSockets A v ↔ p ∈ A.arrows v ∧ canRead (A.selector v p) b := by
  simp [guardSockets]

/- A socket attaining the observed guard value, also in the case of a tie. -/
def witnessSide (sel : Option Bool) (r : Bool → Nat) : Bool :=
  match sel with
  | some b => b
  | none => decide (r false ≤ r true)

theorem witnessSide_canRead (sel : Option Bool) (r : Bool → Nat) :
    canRead sel (witnessSide sel r) := by cases sel <;> simp [witnessSide,canRead]

theorem witnessSide_eq (sel : Option Bool) (r : Bool → Nat) :
    r (witnessSide sel r) = readGuard sel r := by
  cases sel with
  | some b => rfl
  | none =>
    by_cases h : r false ≤ r true
    · simp [witnessSide,readGuard,h]
    · simp [witnessSide,readGuard,h,max_eq_left (Nat.le_of_not_ge h)]

/- Eligible external sockets are those whose original value is strictly
below the strong threshold. Every failed guard removes at least one socket. -/
def coldSockets {N : Nat} (A : Arena N) (s : RowSpec)
    (x : Fin N → Bool → Nat) (v : Fin N) : Finset (Fin N × Bool) :=
  (guardSockets A v).filter (fun p => x p.1 p.2 < s.guard)

theorem card_coldSockets {N : Nat} (A : Arena N) (s : RowSpec)
    (x : Fin N → Bool → Nat) (v : Fin N) :
    (coldSockets A s x v).card + failCount A s x v ≤ (guardSockets A v).card := by
  classical
  let hot := (guardSockets A v).filter fun p => ¬x p.1 p.2 < s.guard
  have inj : failCount A s x v ≤ hot.card := by
    let f (w : Fin N) := (w, witnessSide (A.selector v w) (x w))
    unfold failCount
    apply Finset.card_le_card_of_injOn f
    · intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hv,ha⟩
      refine Finset.mem_filter.mpr ⟨mem_guardSockets.mpr ⟨hv,witnessSide_canRead _ _⟩,?_⟩
      change ¬x w (witnessSide (A.selector v w) (x w)) < s.guard
      rw [witnessSide_eq (A.selector v w) (x w)]
      exact Nat.not_lt.mpr ha
    · intro p _ w _ eq
      exact congrArg Prod.fst eq
  have exactCount : (coldSockets A s x v).card + hot.card = (guardSockets A v).card :=
    Finset.card_filter_add_card_filter_not _
  omega

end Lean214.Transfer

-- Source module: Growth
/-! Recursive paired gates, block amplification, and a concrete AND restriction. -/

namespace Lean214

abbrev RowPath (N d : Nat) := Fin d → Fin N
abbrev SidePath (d : Nat) := Fin d → Bool
abbrev Coord (N d : Nat) := RowPath N d × SidePath d

/- Reindexing from the product used by one-step transfer to the actual tree coordinates. -/
def coordSuccEquiv {N d : Nat} : Coord N (d+1) ≃ (Fin N × Bool) × Coord N d where
  toFun p := ((p.1 0,p.2 0),(Fin.tail p.1,Fin.tail p.2))
  invFun p := (Fin.cons p.1.1 p.2.1,Fin.cons p.1.2 p.2.2)
  left_inv p := by obtain ⟨u,b⟩ := p; simp
  right_inv p := by obtain ⟨⟨v,s⟩,u,b⟩ := p; simp

def childInput {N d : Nat} (x : Coord N (d+1) → Bool) (v : Fin N) (b : Bool)
    (p : Coord N d) : Bool := x (Fin.cons v p.1,Fin.cons b p.2)

/- The empty path is the address of the unique bit at the bottom. -/
def emptyPath {α : Type} : Fin 0 → α := Fin.elim0

noncomputable def rankAt {N k : Nat} (a : Arena N) (recipes : Nat → Fin k → RowSpec) :
    (d : Nat) → (Coord N d → Bool) → Nat
  | 0, x => if x (emptyPath, emptyPath) then k else 0
  | d+1, x => gateRank a (recipes d) fun v b =>
      rankAt a recipes d fun p => x (Fin.cons v p.1, Fin.cons b p.2)

noncomputable def stageFunction {N k : Nat} (a : Arena N) (recipes : Nat → Fin k → RowSpec)
    (d : Nat) (x : Coord N d → Bool) : Bool :=
  decide (0 < rankAt a recipes d x)

theorem rankAt_le {N k : Nat} (a : Arena N) (recipes : Nat → Fin k → RowSpec)
    (d : Nat) (x : Coord N d → Bool) : rankAt a recipes d x ≤ k := by
  cases d with
  | zero => simp [rankAt]; split <;> omega
  | succ d => exact gateRank_le _ _ _

theorem rankAt_zero {N k : Nat} (a : Arena N) (recipes : Nat → Fin k → RowSpec)
    (ok : ∀ d j, BlockValid (k := k) (recipes d j)) (d : Nat) :
    rankAt a recipes d (fun _ => false) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [rankAt,ih]
    exact gateRank_zero a _ (ok d)

/- Retain a single row at each depth, varying its socket paths independently. -/
def slice {N d : Nat} (w : RowPath N d) (z : SidePath d → Bool) (p : Coord N d) : Bool :=
  if p.1 = w then z p.2 else false

private theorem cons_eq_path_iff {α : Type} {d : Nat} (a : α) (p : Fin d → α)
    (w : Fin (d+1) → α) :
    Fin.cons a p = w ↔ a = w 0 ∧ p = Fin.tail w := by
  calc
    _ ↔ Fin.cons a p = Fin.cons (w 0) (Fin.tail w) := by rw [Fin.cons_self_tail]
    _ ↔ _ := Fin.cons_inj

theorem rankAt_slice {N k : Nat} (a : Arena N) (recipes : Nat → Fin k → RowSpec)
    (ok : ∀ d j, BlockValid (k := k) (recipes d j)) (hk : 0 < k)
    (d : Nat) (w : RowPath N d) (z : SidePath d → Bool) :
    rankAt a recipes d (slice w z) = if ∀ b, z b = true then k else 0 := by
  classical
  induction d with
  | zero =>
    have all : (∀ b, z b = true) ↔ z emptyPath = true :=
      ⟨fun h => h _, fun h b => by simpa [Subsingleton.elim b emptyPath] using h⟩
    have ew : (emptyPath : RowPath N 0) = w := Subsingleton.elim _ _
    simp [rankAt,slice,ew,all]
  | succ d ih =>
    let t := fun b : Bool => if ∀ p, z (Fin.cons b p) = true then k else 0
    have table : (fun v b => rankAt a recipes d fun p : Coord N d =>
        slice w z (Fin.cons v p.1, Fin.cons b p.2)) =
        fun v b => if v = w 0 then t b else 0 := by
      funext v b
      by_cases hv : v = w 0
      · have child : (fun p : Coord N d => slice w z (Fin.cons v p.1, Fin.cons b p.2)) =
            slice (Fin.tail w) (fun p => z (Fin.cons b p)) := by
          funext p
          simp [slice,cons_eq_path_iff,hv]
        rw [child, ih]
        simp [hv,t]
      · have child : (fun p : Coord N d => slice w z (Fin.cons v p.1, Fin.cons b p.2)) =
            fun _ => false := by
          funext p
          simp [slice,cons_eq_path_iff,hv]
        rw [child,rankAt_zero a recipes ok]
        simp [hv]
    have th (b : Bool) : t b = 0 ∨ t b = k := by
      dsimp [t]
      split <;> simp
    have tk (b : Bool) : t b = k ↔ ∀ p, z (Fin.cons b p) = true := by
      simp [t, Ne.symm (Nat.ne_of_gt hk)]
    have all : (t false = k ∧ t true = k) ↔ ∀ b, z b = true := by
      rw [tk,tk,Fin.forall_fin_succ_pi]
      exact ⟨fun h b => by cases b <;> first | exact h.1 | exact h.2,
        fun h => ⟨h false,h true⟩⟩
    rw [rankAt,table,gateRank_isolated _ _ (ok d) hk _ t th]
    simp only [all]

def flip {I : Type} [DecidableEq I] (x : I → Bool) (B : Finset I) (i : I) : Bool :=
  if i ∈ B then !(x i) else x i

theorem childInput_flip_singleton {N d : Nat} (x : Coord N (d+1) → Bool)
    (v w : Fin N) (b c : Bool) (p : Coord N d) :
    childInput (flip x {(Fin.cons w p.1, Fin.cons c p.2)}) v b =
      if v = w ∧ b = c then flip (childInput x v b) {p} else childInput x v b := by
  classical
  funext q
  obtain ⟨ur,us⟩ := q
  obtain ⟨wr,ws⟩ := p
  by_cases hv : v = w <;> by_cases hb : b = c <;>
    simp [childInput,flip,hv,hb,Fin.cons_inj,Prod.mk.injEq]

def sensitivityAt {I : Type} [Fintype I] [DecidableEq I] (f : (I → Bool) → Bool)
    (x : I → Bool) : Nat :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → Bool) : Nat := by
  classical
  exact Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → Bool) (x : I → Bool) : Nat := by
  classical
  exact Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x) then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → Bool) : Nat := by
  classical
  exact Finset.univ.sup (blockSensitivityAt f)

def rowBlock {N d : Nat} (w : RowPath N d) : Finset (Coord N d) :=
  Finset.univ.map ⟨fun b => (w,b), fun _ _ h => congrArg Prod.snd h⟩

@[simp] theorem mem_rowBlock {N d : Nat} (w : RowPath N d) (p : Coord N d) :
    p ∈ rowBlock w ↔ p.1 = w := by
  obtain ⟨u,b⟩ := p
  change (u,b) ∈ Finset.map _ Finset.univ ↔ u = w
  constructor
  · intro h
    obtain ⟨t, _, he⟩ := Finset.mem_map.mp h
    exact (congrArg Prod.fst he).symm
  · rintro rfl
    exact Finset.mem_map.mpr ⟨b, Finset.mem_univ _, rfl⟩

theorem card_rowBlock {N d : Nat} (w : RowPath N d) : (rowBlock w).card = 2 ^ d := by
  simp [rowBlock, SidePath]

theorem rowBlock_ne {N d : Nat} {v w : RowPath N d} (hn : v ≠ w) :
    Disjoint (rowBlock v) (rowBlock w) := by
  refine Finset.disjoint_left.mpr fun p hv hw => hn ?_
  exact ((mem_rowBlock _ _).mp hv).symm.trans ((mem_rowBlock _ _).mp hw)

private theorem rowBlock_injective {N d : Nat} : Function.Injective (@rowBlock N d) := by
  intro v w h
  let b : SidePath d := fun _ => false
  have hm : (v,b) ∈ rowBlock v := (mem_rowBlock _ _).mpr rfl
  exact (mem_rowBlock _ _).mp (h ▸ hm)

theorem stageFunction_zero {N k : Nat} (a : Arena N) (recipes : Nat → Fin k → RowSpec)
    (ok : ∀ d j, BlockValid (k := k) (recipes d j)) (d : Nat) :
    stageFunction a recipes d (fun _ => false) = false := by
  simp [stageFunction,rankAt_zero a recipes ok]

theorem flip_zero_rowBlock {N d : Nat} (w : RowPath N d) :
    flip (fun _ => false) (rowBlock w) = slice w (fun _ => true) := by
  funext p
  simp [flip,slice]

theorem stageFunction_blockSensitivityAt {N k : Nat} (a : Arena N)
    (recipes : Nat → Fin k → RowSpec) (ok : ∀ d j, BlockValid (k := k) (recipes d j))
    (hk : 0 < k) (d : Nat) :
    N ^ d ≤ blockSensitivityAt (stageFunction a recipes d) (fun _ => false) := by
  classical
  let blocks := (Finset.univ : Finset (RowPath N d)).image rowBlock
  have hcard : blocks.card = N ^ d := by
    simp [blocks,Finset.card_image_of_injective _ rowBlock_injective,RowPath]
  have disj : ∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B := by
    rintro A hA B hB hab
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hB
    exact rowBlock_ne fun e => hab (congrArg _ e)
  have sensitive : ∀ B ∈ blocks, B.Nonempty ∧
      stageFunction a recipes d (flip (fun _ => false) B) ≠
        stageFunction a recipes d (fun _ => false) := by
    intro B hB
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hB
    refine ⟨⟨(w, fun _ => false), (mem_rowBlock _ _).mpr rfl⟩, ?_⟩
    simp [flip_zero_rowBlock,stageFunction,rankAt_slice a recipes ok hk,hk,rankAt_zero a recipes ok]
  let score (S : Finset (Finset (Coord N d))) := if
      (∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ S, B.Nonempty ∧ stageFunction a recipes d (flip (fun _ => false) B) ≠
          stageFunction a recipes d (fun _ => false)) then S.card else 0
  have hscore : score blocks = blocks.card := if_pos ⟨disj,sensitive⟩
  calc
    N^d = blocks.card := hcard.symm
    _ = score blocks := hscore.symm
    _ ≤ Finset.univ.sup score := Finset.le_sup (f := score) (Finset.mem_univ blocks)
    _ ≤ blockSensitivityAt (stageFunction a recipes d) (fun _ => false) := by
      unfold blockSensitivityAt
      apply Finset.sup_mono_fun
      intro S _
      dsimp only [score]
      split_ifs <;> simp_all

theorem stageFunction_blockSensitivity {N k : Nat} (a : Arena N)
    (recipes : Nat → Fin k → RowSpec) (ok : ∀ d j, BlockValid (k := k) (recipes d j))
    (hk : 0 < k) (d : Nat) :
    N ^ d ≤ blockSensitivity (stageFunction a recipes d) :=
  (stageFunction_blockSensitivityAt a recipes ok hk d).trans
    (Finset.le_sup (s := Finset.univ) (Finset.mem_univ (fun _ => false)))

private theorem flip_on_slice {N d : Nat} (w : RowPath N d) (b : SidePath d) :
    flip (slice w (fun _ => true)) {(w,b)} = slice w (fun c => decide (c ≠ b)) := by
  funext p
  obtain ⟨v,c⟩ := p
  by_cases hv : v = w <;> by_cases hc : c = b <;> simp [flip,slice,hv,hc]

theorem stageFunction_sensitivity {N k : Nat} (a : Arena N)
    (recipes : Nat → Fin k → RowSpec) (ok : ∀ d j, BlockValid (k := k) (recipes d j))
    (hk : 0 < k) (hn : 0 < N) (d : Nat) :
    2 ^ d ≤ sensitivity (stageFunction a recipes d) := by
  classical
  let w : RowPath N d := fun _ => ⟨0,hn⟩
  let x := slice w (fun _ => true)
  have hacc : stageFunction a recipes d x = true := by
    simp [x,stageFunction,rankAt_slice a recipes ok hk,hk]
  have hsub : rowBlock w ⊆ Finset.univ.filter
      (fun i => stageFunction a recipes d (flip x {i}) ≠ stageFunction a recipes d x) := by
    rintro ⟨v,b⟩ hp
    obtain rfl : v = w := (mem_rowBlock _ _).mp hp
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hacc]
    change stageFunction a recipes d (flip (slice w (fun _ => true)) {(w,b)}) ≠ true
    rw [flip_on_slice]
    simp [stageFunction,rankAt_slice a recipes ok hk]
  calc
    2^d = (rowBlock w).card := (card_rowBlock w).symm
    _ ≤ sensitivityAt (stageFunction a recipes d) x := Finset.card_le_card hsub
    _ ≤ sensitivity (stageFunction a recipes d) :=
      Finset.le_sup (s := Finset.univ) (Finset.mem_univ x)


theorem stageFunction_sensitivity_unbounded {N k : Nat} (a : Arena N)
    (recipes : Nat → Fin k → RowSpec) (ok : ∀ d j, BlockValid (k := k) (recipes d j))
    (hk : 0 < k) (hn : 0 < N) (m : Nat) :
    m < sensitivity (stageFunction a recipes m) :=
  m.lt_two_pow_self.trans_le (stageFunction_sensitivity a recipes ok hk hn m)

end Lean214

-- Source module: Profile
namespace Lean214

open scoped Classical

/- Coordinates whose flip takes an input into the indicated rank interval. -/
noncomputable def rising {I : Type} [Fintype I] (rank : (I → Bool) → ℕ)
    (x : I → Bool) (j : ℕ) : Finset I :=
  Finset.univ.filter fun c => j + 1 ≤ rank (flip x {c})

noncomputable def falling {I : Type} [Fintype I] (rank : (I → Bool) → ℕ)
    (x : I → Bool) (i : ℕ) : Finset I :=
  Finset.univ.filter fun c => rank (flip x {c}) < i + 1

/- All profile indices are zero-based; the rank of an input is shifted by one
so that rank zero is the inactive input and level i corresponds to rank i+1. -/
def BoundsProfile {I : Type} [Fintype I] (k : ℕ) (rank : (I → Bool) → ℕ)
    (up down : ℕ → ℕ → ℕ) : Prop :=
  (∀ x i j, i ≤ j → j < k → rank x < i + 1 → (rising rank x j).card ≤ up i j) ∧
  (∀ x i j, i ≤ j → j < k → rank x = j + 1 → (falling rank x i).card ≤ down i j)

theorem rising_antitone {I : Type} [Fintype I] (rank : (I → Bool) → ℕ)
    (x : I → Bool) {c j : ℕ} (hc : c ≤ j) :
    rising rank x j ⊆ rising rank x c := by
  intro p hp
  simp only [rising, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  omega

theorem falling_monotone {I : Type} [Fintype I] (rank : (I → Bool) → ℕ)
    (x : I → Bool) {i a : ℕ} (ha : i ≤ a) :
    falling rank x i ⊆ falling rank x a := by
  intro p hp
  simp only [falling, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  omega

theorem BoundsProfile.mono {I : Type} [Fintype I] {k : ℕ} {rank : (I → Bool) → ℕ}
    {up down up' down' : ℕ → ℕ → ℕ} (H : BoundsProfile k rank up down)
    (hU : ∀ i j, i ≤ j → j < k → up i j ≤ up' i j)
    (hD : ∀ i j, i ≤ j → j < k → down i j ≤ down' i j) :
    BoundsProfile k rank up' down' :=
  ⟨fun x i j hij hj hx => (H.1 x i j hij hj hx).trans (hU i j hij hj),
    fun x i j hij hj hx => (H.2 x i j hij hj hx).trans (hD i j hij hj)⟩

theorem BoundsProfile.up_of_interval {I : Type} [Fintype I] {k : ℕ}
    {rank : (I → Bool) → ℕ} {up down : ℕ → ℕ → ℕ}
    (H : BoundsProfile k rank up down) (x : I → Bool) {i a c j : ℕ}
    (hia : i ≤ a) (hac : a ≤ c) (hcj : c ≤ j) (hj : j < k)
    (hx : rank x < i + 1) : (rising rank x j).card ≤ up a c :=
  (Finset.card_le_card (rising_antitone rank x hcj)).trans
    (H.1 x a c hac (hcj.trans_lt hj) (by omega))

theorem BoundsProfile.down_of_interval {I : Type} [Fintype I] {k : ℕ}
    {rank : (I → Bool) → ℕ} {up down : ℕ → ℕ → ℕ}
    (H : BoundsProfile k rank up down) (x : I → Bool) {i a j : ℕ}
    (hia : i ≤ a) (haj : a ≤ j) (hj : j < k) (hx : rank x = j + 1) :
    (falling rank x i).card ≤ down a j :=
  (Finset.card_le_card (falling_monotone rank x hia)).trans
    (H.2 x a j haj hj hx)

/- A non-exact downward crossing can use any envelope above the exact loss bounds. -/
theorem BoundsProfile.down_of_envelope {I : Type} [Fintype I] {k : ℕ}
    {rank : (I → Bool) → ℕ} {up down : ℕ → ℕ → ℕ}
    (H : BoundsProfile k rank up down) (x : I → Bool) {i a c v : ℕ}
    (hia : i ≤ a) (hac : a ≤ c) (hcv : c + 1 ≤ rank x) (hv : rank x ≤ k)
    (hBound : ∀ t, c ≤ t → t < k → down a t ≤ v) :
    (falling rank x i).card ≤ v := by
  let j := rank x - 1
  have hcj : c ≤ j := by dsimp [j]; omega
  have hj : j < k := by dsimp [j]; omega
  have hEq : rank x = j + 1 := by dsimp [j]; omega
  exact (H.down_of_interval x hia (hac.trans hcj) hj hEq).trans (hBound j hcj hj)

theorem BoundsProfile.of_base {N k : ℕ} (a : Arena N) (recipes : ℕ → Fin k → RowSpec)
    {up down : ℕ → ℕ → ℕ}
    (hu : ∀ i j, i ≤ j → j < k → 1 ≤ up i j)
    (hd : ∀ i, i < k → 1 ≤ down i (k - 1)) :
    BoundsProfile k (rankAt a recipes 0) up down := by
  have hcard (s : Finset (Coord N 0)) : s.card ≤ 1 := by
    have hEq : Fintype.card (Coord N 0) = 1 := by
      simp [Coord, RowPath, SidePath, Fintype.card_prod, Fintype.card_fun]
    exact (Finset.card_le_univ _).trans (le_of_eq hEq)
  constructor
  · intro x i j hij hj _
    exact (hcard _).trans (hu i j hij hj)
  · intro x i j hij hj hr
    simp only [rankAt] at hr
    split at hr
    · have heq : j = k - 1 := by omega
      exact (hcard _).trans (by simpa [heq] using hd i (hij.trans_lt hj))
    · omega

theorem BoundsProfile.sensitivity_le {I : Type} [Fintype I] [decI : DecidableEq I] {rank : (I → Bool) → ℕ}
    {k C : ℕ} {up down : ℕ → ℕ → ℕ}
    (H : BoundsProfile k rank up down) (hk : 0 < k) (hr : ∀ x, rank x ≤ k)
    (hU : up 0 0 ≤ C) (hD : ∀ j < k, down 0 j ≤ C) :
    sensitivity (fun x => decide (0 < rank x)) ≤ C := by
  classical
  unfold sensitivity
  refine Finset.sup_le_iff.mpr fun x _ => ?_
  unfold sensitivityAt
  have hflip (c : I) : @flip I decI x {c} = @flip I (Classical.decEq I) x {c} :=
    congrArg (fun dec => @flip I dec x {c}) (Subsingleton.elim _ _)
  by_cases hx : rank x = 0
  · have heq : (Finset.univ.filter fun c =>
        decide (0 < rank (flip x {c})) ≠ decide (0 < rank x)) = rising rank x 0 := by
      ext c
      simp only [rising, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_add]
      rw [hx]
      simp [Nat.one_le_iff_ne_zero, hflip]
    rw [heq]
    exact (H.1 x 0 0 le_rfl hk (by omega)).trans hU
  · let j := rank x - 1
    have hj : j < k := by dsimp [j]; have h := hr x; omega
    have hEq : rank x = j + 1 := by dsimp [j]; omega
    have hpos : 0 < rank x := by omega
    have heq : (Finset.univ.filter fun c =>
        decide (0 < rank (flip x {c})) ≠ decide (0 < rank x)) = falling rank x 0 := by
      ext c
      simp [falling, hpos, hflip]
    rw [heq]
    exact (H.2 x 0 j (Nat.zero_le _) hj hEq).trans (hD j hj)

/- Taking the positivity test at the root turns a directional profile into a
global sensitivity bound. -/
theorem BoundsProfile.stageFunction_le {N k d C : ℕ} {a : Arena N}
    {recipes : ℕ → Fin k → RowSpec} {up down : ℕ → ℕ → ℕ}
    (H : BoundsProfile k (rankAt a recipes d) up down) (hk : 0 < k)
    (hU : up 0 0 ≤ C) (hD : ∀ j < k, down 0 j ≤ C) :
    sensitivity (stageFunction a recipes d) ≤ C := by
  unfold stageFunction
  exact BoundsProfile.sensitivity_le H hk (rankAt_le a recipes d) hU hD

end Lean214

-- Source module: TransferLossCount
namespace Lean214.Transfer

open scoped BigOperators Classical

private theorem external_reads {N : Nat} {A : Arena N} {a c : RowSpec}
    (ra : Regular a) (ord : OrderedEntries a c)
    {x y : Fin N → Bool → Nat} {v p : Fin N} {b : Bool} (vp : v ≠ p)
    (one : SingleSocket x y p b) (win : rowWins A c x v) (lose : ¬rowWins A a y v) :
    canRead (A.selector v p) b := by
  classical
  by_contra noc
  have pre := (wins_iff_target _ _ _ _).mp (rowWins_weaken ra ord win)
  apply lose
  apply (wins_iff_target _ _ _ _).mpr
  have hown : x v = y v := funext fun t => one v t (Or.inl vp)
  have hguards : failCount A a x v = failCount A a y v := by
    apply failures_congr
    intro w _
    by_cases hw : w = p
    · subst w
      cases hs : A.selector v p with
      | none => exact (noc (Or.inl hs)).elim
      | some bit =>
        have hbit : bit ≠ b := by rintro rfl; exact noc (Or.inr hs)
        simpa only [hs,readGuard] using one p bit (Or.inr hbit)
    · have eq : x w = y w := funext fun t => one w t (Or.inl hw)
      rw [eq]
  rw [←hguards,←hown]
  exact pre

/- Give coordinates of a child socket a unique parent-coordinate tag. -/
private def tag {N : Nat} {I : Type} [DecidableEq I]
    (s : Fin N × Bool) (t : Finset I) : Finset ((Fin N × Bool) × I) :=
  t.map ⟨Prod.mk s,fun _ _ h => congrArg Prod.snd h⟩

private theorem tag_mem {N : Nat} {I : Type} [DecidableEq I]
    (s : Fin N × Bool) {t : Finset I} {i : I} (hi : i ∈ t) :
    (s,i) ∈ tag s t :=
  Finset.mem_map.mpr ⟨i,hi,rfl⟩

def postAt {N : Nat} {I : Type} (rank : (I → Bool) → Nat)
    [DecidableEq I] (input : Fin N → Bool → I → Bool)
    (atSock : Fin N × Bool) (i : I) (w : Fin N) (b : Bool) : Nat :=
  if (w,b) = atSock then rank (flip (input w b) {i}) else rank (input w b)

theorem post_one {N : Nat} {I : Type} (rank : (I → Bool) → Nat)
    [DecidableEq I] (input : Fin N → Bool → I → Bool)
    (p : Fin N) (b : Bool) (i : I) :
    SingleSocket (fun w t => rank (input w t)) (postAt rank input (p,b) i) p b := by
  intro w t other
  have hn : (w,t) ≠ (p,b) := by rintro h; obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; simp at other
  simp [postAt,hn]

/- A fixed initially winning row is killed by at most two child losses and
the number of available guard sockets times a single child gain.
The optional guard charge occurs only when both target capacities coincide.

The row specification and scalar child ranks are shifted by one. The tables
up and down use the zero-based convention of BoundsProfile. -/
theorem row_loss_count {N k : Nat} {I : Type} [Fintype I] [decI : DecidableEq I]
    {rank : (I → Bool) → Nat} {up down : Nat → Nat → Nat}
    (H : BoundsProfile k rank up down) (height : ∀ z, rank z ≤ k)
    (input : Fin N → Bool → I → Bool) {A : Arena N} {a c : RowSpec}
    (ra : Regular a) (rc : Regular c) (ord : OrderedEntries a c)
    (gpos : 0 < c.guard) (gbound : a.guard ≤ k)
    (v : Fin N) (D : Nat) (hD : (guardSockets A v).card ≤ D)
    (wins : rowWins A c (fun w t => rank (input w t)) v)
    (cap : Nat) (hc : isCapacity c (rank (input v false)) (rank (input v true)) cap)
    (req : Bool → Nat)
    (hreq : ∀ b, needed (a.lower cap) (a.upper cap) (rank (input v (!b))) = some (req b)) :
    let x := fun w t => rank (input w t)
    let E := fun b => down (req b-1) (x v b-1)
    let L := (Finset.univ : Finset ((Fin N × Bool) × I)).filter
      (fun z => ¬rowWins A a (postAt rank input z.1 z.2) v)
    L.card ≤ E false + E true +
      (if isCapacity a (x v false) (x v true) cap
       then (D-cap)*up (c.guard-1) (a.guard-1) else 0) := by
  classical
  have eqDec : decI = Classical.decEq I := Subsingleton.elim _ _
  let x : Fin N → Bool → Nat := fun w t => rank (input w t)
  let E := fun b => down (req b-1) (x v b-1)
  let own := fun b => falling rank (input v b) (req b-1)
  let P : Prop := isCapacity a (x v false) (x v true) cap
  let live : Finset (Fin N × Bool) :=
    if P ∧ failCount A c x v = cap then coldSockets A c x v else ∅
  let ext := fun s : Fin N × Bool => rising rank (input s.1 s.2) (a.guard-1)
  let allExt := live.biUnion (fun s => tag s (ext s))
  let events := (Finset.univ : Finset ((Fin N × Bool) × I)).filter
    (fun z => ¬rowWins A a (postAt rank input z.1 z.2) v)
  change events.card ≤ E false + E true + (if P then _ else 0)
  have oldTargets := target_weaken_same ord ((hc cap).2 le_rfl)
  have ng (b : Bool) : 0 < req b ∧ req b ≤ x v b := by
    have ordt := ra.ordered cap oldTargets.1
    have liveg := ra.above_guard cap oldTargets.1
    have needlb : ∀ b, a.lower cap ≤ req b := by
      intro t
      have r := hreq t
      unfold needed at r
      split at r
      · exact le_of_eq (Option.some.inj r)
      · split at r
        · exact ordt.trans (le_of_eq (Option.some.inj r))
        · simp at r
    refine ⟨lt_of_lt_of_le gpos (ord.cutoff.trans (liveg.trans (needlb b))),?_⟩
    have targetPair : meets (a.lower cap) (a.upper cap) (x v b) (x v (!b)) := by
      cases b
      · exact oldTargets.2
      · exact (meets_comm _ _ _ _).mp oldTargets.2
    obtain ⟨n, hn, hle⟩ := (meets_iff_needed ordt).mp targetPair
    have hn' : n = req b := Option.some.inj (hn.symm.trans (hreq b))
    simpa [hn'] using hle
  have ownBound (b : Bool) : (own b).card ≤ E b := by
    have hh := height (input v b)
    have hn := ng b
    apply H.2
    · omega
    · dsimp [x] at hn ⊢; omega
    · change x v b = x v b-1+1; omega
  have cover : events ⊆ (tag (v,false) (own false) ∪ tag (v,true) (own true)) ∪ allExt := by
    rintro ⟨⟨p,b⟩,i⟩ hi
    have lost := (Finset.mem_filter.mp hi).2
    have one := post_one rank input p b i
    rcases row_loss_classification ra rc ord one wins lost hc with h | h
    · obtain ⟨rfl,n,hn,hafter,_⟩ := h
      have heq : n = req b := Option.some.inj (hn.symm.trans (hreq b))
      have hh : i ∈ own b := by
        simp only [own, falling, Finset.mem_filter, Finset.mem_univ, true_and]
        have hp := (ng b).1
        have ee : req b - 1 + 1 = req b := by omega
        rw [ee,←heq]
        simp only [postAt, if_pos rfl, if_true] at hafter
        rw [eqDec] at hafter
        exact hafter
      apply Finset.mem_union_left
      cases b
      · exact Finset.mem_union_left _ (tag_mem _ hh)
      · exact Finset.mem_union_right _ (tag_mem _ hh)
    · obtain ⟨vp,hp,hold,hnew,_,eq,strong⟩ := h
      have can := external_reads ra ord vp one wins lost
      have mem : (p,b) ∈ live := by
        have hp' : P := strong
        simp only [live, if_pos (show P ∧ failCount A c x v = cap from ⟨hp',eq⟩)]
        exact Finset.mem_filter.mpr ⟨mem_guardSockets.mpr ⟨hp,can⟩,hold⟩
      have has : i ∈ ext (p,b) := by
        simp only [ext,rising,Finset.mem_filter,Finset.mem_univ,true_and]
        have eq : a.guard-1+1 = a.guard := by have := ord.cutoff; omega
        rw [eq]
        simp only [postAt, if_pos rfl, if_true] at hnew
        rw [eqDec] at hnew
        exact hnew
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(p,b),mem,tag_mem _ has⟩)
  have boundExt : allExt.card ≤ (if P then (D-cap)*up (c.guard-1) (a.guard-1) else 0) := by
    by_cases full : P ∧ failCount A c x v = cap
    · have lEq : live = coldSockets A c x v := if_pos full
      have sz := card_coldSockets A c x v
      rw [full.2] at sz
      have liveBound : live.card ≤ D-cap := by rw [lEq]; omega
      have mono (s : Fin N × Bool) (hs : s ∈ live) : (tag s (ext s)).card ≤ up (c.guard-1) (a.guard-1) := by
        have cold := (Finset.mem_filter.mp (lEq ▸ hs)).2
        simp only [tag, Finset.card_map]
        apply H.1
        · have := ord.cutoff; omega
        · have := ord.cutoff; omega
        · change rank (input s.1 s.2) < _; change rank (input s.1 s.2) < c.guard at cold; omega
      rw [if_pos full.1]
      calc
        allExt.card ≤ ∑ s ∈ live, (tag s (ext s)).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ live, up (c.guard-1) (a.guard-1) := Finset.sum_le_sum mono
        _ = live.card * _ := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ liveBound
    · have empty : live = ∅ := if_neg full
      simp [allExt,empty]
  have c0 := Finset.card_union_le (tag (v,false) (own false)) (tag (v,true) (own true))
  have c1 := Finset.card_union_le (tag (v,false) (own false) ∪ tag (v,true) (own true)) allExt
  have t0 : (tag (v,false) (own false)).card = _ := Finset.card_map _
  have t1 : (tag (v,true) (own true)).card = _ := Finset.card_map _
  rw [t0,t1] at c0
  have raw := Finset.card_le_card cover
  have b0 := ownBound false
  have b1 := ownBound true
  omega

end Lean214.Transfer

-- Source module: Paired144LossCount
namespace Lean214.Paired144
open Transfer
open scoped BigOperators Classical

/- Give coordinates of a child socket a unique parent-coordinate tag. -/
private def tag {N : Nat} {I : Type} [DecidableEq I]
    (s : Fin N × Bool) (t : Finset I) : Finset ((Fin N × Bool) × I) :=
  t.map ⟨Prod.mk s,fun _ _ h => congrArg Prod.snd h⟩

private theorem tag_mem {N : Nat} {I : Type} [DecidableEq I]
    (s : Fin N × Bool) {t : Finset I} {i : I} (hi : i ∈ t) :
    (s,i) ∈ tag s t :=
  Finset.mem_map.mpr ⟨i,hi,rfl⟩

/- Guard sockets that do not yet meet the given cutoff. -/
def coldSockets {N : Nat} (A : Arena N) (s : RowSpec)
    (x : Fin N → Bool → Nat) (v : Fin N) : Finset (Fin N × Bool) :=
  (A.slots v).filter (fun p => x p.1 p.2 < s.guard)

theorem card_coldSockets {N : Nat} (A : Arena N) (s : RowSpec)
    (x : Fin N → Bool → Nat) (v : Fin N) :
    (coldSockets A s x v).card + failCount A s x v = (A.slots v).card := by
  unfold coldSockets failCount failures
  simpa only [not_lt] using Finset.card_filter_add_card_filter_not (s := A.slots v)
    (fun p => x p.1 p.2 < s.guard)

/- A fixed initially winning row is killed by at most two child losses and
the number of available guard sockets times a single child gain.
The optional guard charge occurs only when both target capacities coincide.

The row specification and scalar child ranks are shifted by one. The tables
up and down use the zero-based convention of BoundsProfile. -/
theorem row_loss_count {N k : Nat} {I : Type} [Fintype I] [decI : DecidableEq I]
    {rank : (I → Bool) → Nat} {up down : Nat → Nat → Nat}
    (H : BoundsProfile k rank up down) (height : ∀ z, rank z ≤ k)
    (input : Fin N → Bool → I → Bool) {A : Arena N} {a c : RowSpec}
    (ra : Regular a) (rc : Regular c) (ord : OrderedEntries a c)
    (gpos : 0 < c.guard) (gbound : a.guard ≤ k)
    (v : Fin N) (D : Nat) (hD : (A.slots v).card ≤ D)
    (wins : rowWins A c (fun w t => rank (input w t)) v)
    (cap : Nat) (hc : isCapacity c (rank (input v false)) (rank (input v true)) cap)
    (req : Bool → Nat)
    (hreq : ∀ b, needed (a.lower cap) (a.upper cap) (rank (input v (!b))) = some (req b)) :
    let x := fun w t => rank (input w t)
    let E := fun b => down (req b-1) (x v b-1)
    let L := (Finset.univ : Finset ((Fin N × Bool) × I)).filter
      (fun z => ¬rowWins A a (postAt rank input z.1 z.2) v)
    L.card ≤ E false + E true +
      (if isCapacity a (x v false) (x v true) cap
       then (D-cap)*up (c.guard-1) (a.guard-1) else 0) := by
  classical
  have eqDec : decI = Classical.decEq I := Subsingleton.elim _ _
  let x : Fin N → Bool → Nat := fun w t => rank (input w t)
  let E := fun b => down (req b-1) (x v b-1)
  let own := fun b => falling rank (input v b) (req b-1)
  let P : Prop := isCapacity a (x v false) (x v true) cap
  let live : Finset (Fin N × Bool) :=
    if P ∧ failCount A c x v = cap then coldSockets A c x v else ∅
  let ext := fun s : Fin N × Bool => rising rank (input s.1 s.2) (a.guard-1)
  let allExt := live.biUnion (fun s => tag s (ext s))
  let events := (Finset.univ : Finset ((Fin N × Bool) × I)).filter
    (fun z => ¬rowWins A a (postAt rank input z.1 z.2) v)
  change events.card ≤ E false + E true + (if P then _ else 0)
  have oldTargets := target_weaken_same ord ((hc cap).2 le_rfl)
  have ng (b : Bool) : 0 < req b ∧ req b ≤ x v b := by
    have ordt := ra.ordered cap oldTargets.1
    have liveg := ra.above_guard cap oldTargets.1
    have needlb : ∀ b, a.lower cap ≤ req b := by
      intro t
      have r := hreq t
      unfold needed at r
      split at r
      · exact le_of_eq (Option.some.inj r)
      · split at r
        · exact ordt.trans (le_of_eq (Option.some.inj r))
        · simp at r
    refine ⟨lt_of_lt_of_le gpos (ord.cutoff.trans (liveg.trans (needlb b))),?_⟩
    have targetPair : meets (a.lower cap) (a.upper cap) (x v b) (x v (!b)) := by
      cases b
      · exact oldTargets.2
      · exact (meets_comm _ _ _ _).mp oldTargets.2
    obtain ⟨n, hn, hle⟩ := (meets_iff_needed ordt).mp targetPair
    have hn' : n = req b := Option.some.inj (hn.symm.trans (hreq b))
    simpa [hn'] using hle
  have ownBound (b : Bool) : (own b).card ≤ E b := by
    have hh := height (input v b)
    have hn := ng b
    apply H.2
    · omega
    · dsimp [x] at hn ⊢; omega
    · change x v b = x v b-1+1; omega
  have cover : events ⊆ (tag (v,false) (own false) ∪ tag (v,true) (own true)) ∪ allExt := by
    rintro ⟨⟨p,b⟩,i⟩ hi
    have lost := (Finset.mem_filter.mp hi).2
    have one := post_one rank input p b i
    rcases row_loss_classification ra rc ord one wins lost hc with h | h
    · obtain ⟨rfl,n,hn,hafter,_⟩ := h
      have heq : n = req b := Option.some.inj (hn.symm.trans (hreq b))
      have hh : i ∈ own b := by
        simp only [own, falling, Finset.mem_filter, Finset.mem_univ, true_and]
        have hp := (ng b).1
        have ee : req b - 1 + 1 = req b := by omega
        rw [ee,←heq]
        simp only [postAt, if_pos rfl, if_true] at hafter
        rw [eqDec] at hafter
        exact hafter
      apply Finset.mem_union_left
      cases b
      · exact Finset.mem_union_left _ (tag_mem _ hh)
      · exact Finset.mem_union_right _ (tag_mem _ hh)
    · obtain ⟨_,hp,hold,hnew,_,eq,strong⟩ := h
      have mem : (p,b) ∈ live := by
        have hp' : P := strong
        simp only [live, if_pos (show P ∧ failCount A c x v = cap from ⟨hp',eq⟩)]
        exact Finset.mem_filter.mpr ⟨hp,hold⟩
      have has : i ∈ ext (p,b) := by
        simp only [ext,rising,Finset.mem_filter,Finset.mem_univ,true_and]
        have eq : a.guard-1+1 = a.guard := by have := ord.cutoff; omega
        rw [eq]
        simp only [postAt, if_pos rfl, if_true] at hnew
        rw [eqDec] at hnew
        exact hnew
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(p,b),mem,tag_mem _ has⟩)
  have boundExt : allExt.card ≤ (if P then (D-cap)*up (c.guard-1) (a.guard-1) else 0) := by
    by_cases full : P ∧ failCount A c x v = cap
    · have lEq : live = coldSockets A c x v := if_pos full
      have sz := card_coldSockets A c x v
      rw [full.2] at sz
      have liveBound : live.card ≤ D-cap := by rw [lEq]; omega
      have mono (s : Fin N × Bool) (hs : s ∈ live) : (tag s (ext s)).card ≤ up (c.guard-1) (a.guard-1) := by
        have cold := (Finset.mem_filter.mp (lEq ▸ hs)).2
        simp only [tag, Finset.card_map]
        apply H.1
        · have := ord.cutoff; omega
        · have := ord.cutoff; omega
        · change rank (input s.1 s.2) < _; change rank (input s.1 s.2) < c.guard at cold; omega
      rw [if_pos full.1]
      calc
        allExt.card ≤ ∑ s ∈ live, (tag s (ext s)).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ live, up (c.guard-1) (a.guard-1) := Finset.sum_le_sum mono
        _ = live.card * _ := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ liveBound
    · have empty : live = ∅ := if_neg full
      simp [allExt,empty]
  have c0 := Finset.card_union_le (tag (v,false) (own false)) (tag (v,true) (own true))
  have c1 := Finset.card_union_le (tag (v,false) (own false) ∪ tag (v,true) (own true)) allExt
  have t0 : (tag (v,false) (own false)).card = _ := Finset.card_map _
  have t1 : (tag (v,true) (own true)).card = _ := Finset.card_map _
  rw [t0,t1] at c0
  have raw := Finset.card_le_card cover
  have b0 := ownBound false
  have b1 := ownBound true
  omega


end Lean214.Paired144

-- Source module: TransferLossNumericDefs
namespace Lean214.Numeric

/- Translate zero-based certificate thresholds to the shifted gate ranks,
with zero the all-inactive rank. -/
def Entry.toRowSpec (e : Entry) : RowSpec :=
  ⟨e.guard+1,e.quota,(fun d => e.lo d+1),(fun d => e.hi d+1)⟩

end Lean214.Numeric

-- Source module: NumericSignatures
/-! The high-row bound is an affine certificate for a one-dimensional integer problem.
Only the sum of the outdegrees is needed. This avoids enumerating tournaments or
using a degree-sequence characterization. -/
namespace Lean214.Numeric

/- `tri n` is the number of unordered pairs of `n` distinct vertices. -/
/- A high-row charge net of any low-tier contribution already reserved for it. -/
/- Summing the affine price inequalities preserves the single shared slope. -/
theorem sum_affine (s : List WeightedHead) (den slope intercept : Int)
    (h : ∀ v ∈ s, den*v.surplus ≤ intercept + slope*(v.degree : Int)) :
    den * totalSurplus s ≤ (s.length : Int)*intercept + slope*totalDegree s := by
  induction s with
  | nil => simp [totalSurplus, totalDegree]
  | cons v vs ih =>
    have hv := h v (by simp)
    have ht := ih (fun w hw => h w (by simp [hw]))
    simp only [totalSurplus, totalDegree, List.map_cons, List.sum_cons,
      List.length_cons, Int.natCast_add, Int.cast_ofNat_Int, Int.add_mul,
      Int.mul_add, Int.one_mul] at *
    omega

/- The certificate is allowed to round its rational upper bound down. The strict
inequality at `limit+1` proves the asserted integral bound. -/
theorem affine_tournament_bound (guards own : List WeightedHead)
    (den : Nat) (slope cG cP base limit : Int) (hd : 0 < den)
    (hg : ∀ v ∈ guards, (den : Int)*v.surplus ≤ cG + slope*(v.degree : Int))
    (hp : ∀ v ∈ own, (den : Int)*v.surplus ≤ cP + slope*(v.degree : Int))
    (ht : totalDegree guards + totalDegree own = (tri (guards.length + own.length) : Int))
    (hv : (den : Int)*base + slope*(tri (guards.length + own.length) : Int) +
      (guards.length : Int)*cG + (own.length : Int)*cP < (den : Int)*(limit+1)) :
    base + totalSurplus guards + totalSurplus own ≤ limit := by
  have A := sum_affine guards (den : Int) slope cG hg
  have B := sum_affine own (den : Int) slope cP hp
  rw [← ht, Int.mul_add] at hv
  have hscaled : (den : Int)*(base+totalSurplus guards+totalSurplus own) < (den : Int)*(limit+1) := by
    simp only [Int.mul_add] at hv ⊢
    omega
  by_cases hn : base + totalSurplus guards + totalSurplus own ≤ limit
  · exact hn
  have hd' : (0 : Int) ≤ den := by omega
  have hrev := Int.mul_le_mul_of_nonneg_left (show limit+1 ≤ base+totalSurplus guards+totalSurplus own by omega) hd'
  omega

end Lean214.Numeric

-- Source module: Numeric
namespace Lean214.Numeric

theorem of_allN {n : Nat} {f : Nat → Bool} (h : allN n f = true) {i : Nat} (hi : i < n) :
    f i = true := List.all_eq_true.mp h i (List.mem_range.mpr hi)


theorem le_foldMax {α : Type} (xs : List α) (f : α → Nat) (a : Nat) :
    a ≤ xs.foldl (fun s x => max s (f x)) a ∧
      ∀ x ∈ xs, f x ≤ xs.foldl (fun s x => max s (f x)) a := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hb, hx⟩ := ih (max a (f x))
    simp only [List.foldl_cons, List.mem_cons]
    constructor
    · exact Nat.le_trans (Nat.le_max_left ..) hb
    · intro y hy
      rcases hy with heq | hs
      · subst y; exact Nat.le_trans (Nat.le_max_right ..) hb
      · exact hx y hs


theorem le_maxN {n i : Nat} (f : Nat → Nat) (hi : i < n) : f i ≤ maxN n f :=
  (le_foldMax (List.range n) f 0).2 i (List.mem_range.mpr hi)


def Profile.tail (p : Profile) (a t : Nat) : Nat :=
  maxN (22-t) (fun s => p.down a (t+s))


def lossAt (p : Profile) (a c : Entry) (cnext : Option Entry) (x y : Nat) : Nat :=
  let cap := c.capacity1 x y
  if cap = 0 || cnext.any (fun e => e.guard == c.guard && cap ≤ e.capacity1 x y) then 0 else
  let d := cap-1
  let owns := p.down (a.need d y) x + p.down (a.need d x) y
  owns + (if a.capacity1 x y == cap then (3014-d)*p.up c.guard a.guard else 0)


def lowFee (p : Profile) (c : Entry) (d : Nat) : Nat :=
  if d ≤ c.quota then p.up c.guard (c.lo d) else 0


end Lean214.Numeric

-- Source module: TransferPrices
namespace Lean214.Transfer

open Numeric
open scoped BigOperators Classical

theorem target_shift {c : Entry} {x y d : Nat} :
    target c.toRowSpec.quota c.toRowSpec.lower c.toRowSpec.upper d (x+1) (y+1) ↔
      c.accepts d x y = true := by
  simp [target,meets,Entry.toRowSpec,Entry.accepts,le_min_iff,le_max_iff,and_assoc]

theorem need_shift {c : Entry} {d y n : Nat}
    (hn : needed (c.toRowSpec.lower d) (c.toRowSpec.upper d) (y+1) = some n) :
    c.need d y+1 = n := by
  unfold needed at hn
  simp only [Entry.toRowSpec,Nat.add_le_add_iff_right] at hn
  by_cases h : c.hi d ≤ y
  · simpa [h,Entry.need] using hn
  · by_cases t : c.lo d ≤ y
    · simpa [h,t,Entry.need] using hn
    · simp [h,t] at hn

/- Scalar rise term in Numeric.localHead. -/
def promoFee (p : Profile) (c : Entry) (pos : Bool) (own mate d : Nat) : Nat :=
  let dest := c.need d mate
  if pos && own < dest && dest < 22 then p.up (own+1) dest else 0

/- Scalar drop term in Numeric.localHead. -/
def dropFee (p : Profile) (a c : Entry) (own : Nat) : Nat :=
  if a.guard ≤ own then p.down c.guard own else 0

section
variable {I : Type} [Fintype I] [decI : DecidableEq I] {N : Nat}
variable {A : Arena N} {rank : (I → Bool) → Nat}
variable (input : Fin N → Bool → I → Bool)
variable (p : Profile) (C : Nat)
variable (H : BoundsProfile 22 rank (fun i j => C*p.up i j) (fun i j => C*p.down i j))
variable (height : ∀ w, rank w ≤ 22)
local notation "X" => (fun v b => rank (input v b))
local notation "Y" => (postAt rank input)
include H height

theorem lowLeaf_price (c : Entry) (v : Fin N) (rc : Regular c.toRowSpec)
    (hh : v ∈ lowCandidates A X c.toRowSpec) :
    (lowLeaf A X Y c.toRowSpec v).card ≤ C*lowFee p c (failCount A c.toRowSpec X v) := by
  classical
  have decEqSame : decI = Classical.decEq I := Subsingleton.elim _ _
  subst decI
  let b := lowSide X v c.toRowSpec.guard
  let d := failCount A c.toRowSpec X v
  let F := lowLeaf A X Y c.toRowSpec v
  change F.card ≤ _
  by_cases ne : F.Nonempty
  · obtain ⟨u,hu⟩ := ne
    have hv := (Finset.mem_filter.mp hh).2.1
    have dq : d ≤ c.quota := hv.1
    have hc : c.guard ≤ c.lo d := by exact Nat.le_of_succ_le_succ (rc.above_guard d dq)
    have mem : ∀ w ∈ F, rank (input v b) < c.guard+1 ∧ c.lo d+1 ≤ rank (flip (input v b) {w}) := by
      intro w hw
      simpa only [F,lowLeaf,postAt,if_pos rfl,if_true,Finset.mem_filter,Finset.mem_univ,true_and,b,d,
        Entry.toRowSpec] using hw
    have hlow := (mem u hu).1
    have hdest := (mem u hu).2.trans (height _)
    have sub : F ⊆ rising rank (input v b) (c.lo d) := by
      intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem t ht).2⟩
    have bd := (Finset.card_le_card sub).trans (H.1 _ _ _ hc (by omega) hlow)
    change F.card ≤ C*lowFee p c d
    simpa [lowFee,dq] using bd
  · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
    simp [empty]

theorem downLeaf_price (a c : Entry) (v : Fin N) (b : Bool)
    (ord : OrderedEntries a.toRowSpec c.toRowSpec)
    {z : Nat} (hz : rank (input v b) = z+1) :
    (downLeaf X Y a.toRowSpec c.toRowSpec v b).card ≤ C*dropFee p a c z := by
  classical
  have decEqSame : decI = Classical.decEq I := Subsingleton.elim _ _
  subst decI
  let F := downLeaf X Y a.toRowSpec c.toRowSpec v b
  change F.card ≤ _
  have mem : ∀ t ∈ F, a.guard ≤ z ∧ rank (flip (input v b) {t}) < c.guard+1 := by
    intro w hw
    simpa only [F,downLeaf,postAt,if_pos rfl,if_true,Finset.mem_filter,Finset.mem_univ,true_and,
      Entry.toRowSpec,hz,Nat.add_le_add_iff_right] using hw
  by_cases ne : F.Nonempty
  · obtain ⟨w,hw⟩ := ne
    have ha := (mem w hw).1
    have hid : c.guard ≤ z := (Nat.le_of_succ_le_succ ord.cutoff).trans ha
    have sub : F ⊆ falling rank (input v b) c.guard := by
      intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem t ht).2⟩
    have hbound := height (input v b)
    have bd := (Finset.card_le_card sub).trans (H.2 _ _ _ hid (by omega) hz)
    simpa [dropFee,ha] using bd
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

/- The generic outside guard charge uses the tail supremum of the exact loss profile. -/
theorem downLeaf_tail (a c : Entry) (v : Fin N) (b : Bool)
    (ord : OrderedEntries a.toRowSpec c.toRowSpec) :
    (downLeaf X Y a.toRowSpec c.toRowSpec v b).card ≤ C*p.tail c.guard a.guard := by
  classical
  have decEqSame : decI = Classical.decEq I := Subsingleton.elim _ _
  subst decI
  let F := downLeaf X Y a.toRowSpec c.toRowSpec v b
  change F.card ≤ _
  by_cases ne : F.Nonempty
  · obtain ⟨u,hu⟩ := ne
    have act : a.guard+1 ≤ rank (input v b) := (Finset.mem_filter.mp hu).2.1
    let z := rank (input v b)-1
    have eqz : rank (input v b) = z+1 := by dsimp [z]; omega
    have ha : a.guard ≤ z := by omega
    have zmax := height (input v b)
    have bd := downLeaf_price input p C H height a c v b ord eqz
    change F.card ≤ C*dropFee p a c z at bd
    rw [dropFee,if_pos ha] at bd
    apply bd.trans (Nat.mul_le_mul_left _ ?_)
    unfold Profile.tail
    have ht := le_maxN (fun t => p.down c.guard (a.guard+t)) (n := 22-a.guard)
      (i := z-a.guard) (by omega)
    simpa only [Nat.add_sub_of_le ha] using ht
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

theorem ownLeaf_price (c : Entry) (v : Fin N) (b : Bool) {own mate : Nat}
    (ho : rank (input v b) = own+1) (hm : rank (input v (!b)) = mate+1)
    (pos : Bool) (elig : isOwn A c.toRowSpec X v → pos = true) :
    (ownLeaf A X Y c.toRowSpec v b).card ≤
      C*promoFee p c pos own mate (failCount A c.toRowSpec X v) := by
  classical
  have decEqSame : decI = Classical.decEq I := Subsingleton.elim _ _
  subst decI
  let F := ownLeaf A X Y c.toRowSpec v b
  let d := failCount A c.toRowSpec X v
  change F.card ≤ C*promoFee p c pos own mate d
  have mem : ∀ t ∈ F, pos = true ∧ own < c.need d mate ∧
      c.need d mate+1 ≤ rank (flip (input v b) {t}) := by
    intro w hw
    obtain ⟨isP,n,hn,hx,hy⟩ := (Finset.mem_filter.mp hw).2
    change needed (c.toRowSpec.lower d) (c.toRowSpec.upper d) (rank (input v (!b))) = some n at hn
    rw [hm] at hn
    have eqn : c.need d mate+1 = n := need_shift hn
    change rank (input v b) < n at hx
    have hy' : n ≤ rank (flip (input v b) {w}) := by simpa only [postAt,if_pos rfl,if_true] using hy
    exact ⟨elig isP,by omega,by omega⟩
  by_cases ne : F.Nonempty
  · obtain ⟨w,hw⟩ := ne
    obtain ⟨flag,hlo,hhi⟩ := mem w hw
    have endRank := hhi.trans (height _)
    have sub : F ⊆ rising rank (input v b) (c.need d mate) :=
      fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem t ht).2.2⟩
    have bd := (Finset.card_le_card sub).trans (H.1 _ _ _ (show own+1 ≤ c.need d mate by omega)
      (by omega) (by omega))
    simpa [promoFee,flag,hlo,show c.need d mate < 22 by omega] using bd
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

end
end Lean214.Transfer

-- Source module: Paired144Prices
namespace Lean214.Paired144
open Transfer Numeric
open scoped Classical BigOperators

/- Scalar rise term in Numeric.localHead. -/
/- Scalar drop term in Numeric.localHead. -/
/- Per-low-head upward price at its actual failure count. -/
/- Maximum exact loss price over a suffix of the ten ranks. -/
section
variable {I : Type} [Fintype I] [decI : DecidableEq I] {N : Nat}
variable {A : Arena N} {rank : (I → Bool) → Nat}
variable (input : Fin N → Bool → I → Bool)
variable (up down : Nat → Nat → Nat) (C : Nat)
variable (H : BoundsProfile 10 rank (fun i j => C*up i j) (fun i j => C*down i j))
variable (height : ∀ w, rank w ≤ 10)
local notation "X" => (fun v b => rank (input v b))
local notation "Y" => (postAt rank input)
include H height

theorem lowLeaf_price (c : Entry) (v : Fin N) (rc : Regular c.toRowSpec)
    (hh : v ∈ lowCandidates A X c.toRowSpec) :
    (lowLeaf A X Y c.toRowSpec v).card ≤ C*lowFee up c (failCount A c.toRowSpec X v) := by
  classical
  have decEqSame : decI = Classical.decEq I := Subsingleton.elim _ _
  subst decI
  let b := lowSide X v c.toRowSpec.guard
  let d := failCount A c.toRowSpec X v
  let F := lowLeaf A X Y c.toRowSpec v
  change F.card ≤ _
  by_cases ne : F.Nonempty
  · obtain ⟨u,hu⟩ := ne
    have hv := (Finset.mem_filter.mp hh).2.1
    have dq : d ≤ c.quota := hv.1
    have hc : c.guard ≤ c.lo d := by exact Nat.le_of_succ_le_succ (rc.above_guard d dq)
    have mem : ∀ w ∈ F, rank (input v b) < c.guard+1 ∧ c.lo d+1 ≤ rank (flip (input v b) {w}) := by
      intro w hw
      simpa only [F,lowLeaf,postAt,if_pos rfl,if_true,Finset.mem_filter,Finset.mem_univ,true_and,b,d,
        Entry.toRowSpec] using hw
    have hlow := (mem u hu).1
    have hdest := (mem u hu).2.trans (height _)
    have sub : F ⊆ rising rank (input v b) (c.lo d) := by
      intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem t ht).2⟩
    have bd := (Finset.card_le_card sub).trans (H.1 _ _ _ hc (by omega) hlow)
    change F.card ≤ C*lowFee up c d
    simpa [lowFee,dq] using bd
  · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
    simp [empty]

theorem downLeaf_price (a c : Entry) (v : Fin N) (b : Bool)
    (ord : OrderedEntries a.toRowSpec c.toRowSpec)
    {z : Nat} (hz : rank (input v b) = z+1) :
    (downLeaf X Y a.toRowSpec c.toRowSpec v b).card ≤ C*dropFee down a c z := by
  classical
  have decEqSame : decI = Classical.decEq I := Subsingleton.elim _ _
  subst decI
  let F := downLeaf X Y a.toRowSpec c.toRowSpec v b
  change F.card ≤ _
  have mem : ∀ t ∈ F, a.guard ≤ z ∧ rank (flip (input v b) {t}) < c.guard+1 := by
    intro w hw
    simpa only [F,downLeaf,postAt,if_pos rfl,if_true,Finset.mem_filter,Finset.mem_univ,true_and,
      Entry.toRowSpec,hz,Nat.add_le_add_iff_right] using hw
  by_cases ne : F.Nonempty
  · obtain ⟨w,hw⟩ := ne
    have ha := (mem w hw).1
    have hid : c.guard ≤ z := (Nat.le_of_succ_le_succ ord.cutoff).trans ha
    have sub : F ⊆ falling rank (input v b) c.guard := by
      intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem t ht).2⟩
    have hbound := height (input v b)
    have bd := (Finset.card_le_card sub).trans (H.2 _ _ _ hid (by omega) hz)
    simpa [dropFee,ha] using bd
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

/- The generic outside guard charge uses the tail supremum of the exact loss profile. -/
theorem downLeaf_tail (a c : Entry) (v : Fin N) (b : Bool)
    (ord : OrderedEntries a.toRowSpec c.toRowSpec) (floor : Nat)
    (hx : floor + 1 ≤ rank (input v b)) :
    (downLeaf X Y a.toRowSpec c.toRowSpec v b).card ≤ C*tailFee down c.guard floor := by
  classical
  have decEqSame : decI = Classical.decEq I := Subsingleton.elim _ _
  subst decI
  let F := downLeaf X Y a.toRowSpec c.toRowSpec v b
  change F.card ≤ _
  by_cases ne : F.Nonempty
  · obtain ⟨u,hu⟩ := ne
    have act : a.guard+1 ≤ rank (input v b) := (Finset.mem_filter.mp hu).2.1
    let z := rank (input v b)-1
    have eqz : rank (input v b) = z+1 := by dsimp [z]; omega
    have ha : a.guard ≤ z := by omega
    have zmax := height (input v b)
    have bd := downLeaf_price input up down C H height a c v b ord eqz
    change F.card ≤ C*dropFee down a c z at bd
    rw [dropFee,if_pos ha] at bd
    apply bd.trans (Nat.mul_le_mul_left _ ?_)
    unfold tailFee
    have hf : floor ≤ z := by omega
    have ht := le_maxN (fun t => down c.guard (floor+t)) (n := 10-floor)
      (i := z-floor) (by omega)
    simpa only [Nat.add_sub_of_le hf] using ht
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

theorem downLeaf_generic (a c : Entry) (v : Fin N) (b : Bool)
    (ord : OrderedEntries a.toRowSpec c.toRowSpec) :
    (downLeaf X Y a.toRowSpec c.toRowSpec v b).card ≤ C*tailFee down c.guard a.guard := by
  classical
  let F := downLeaf X Y a.toRowSpec c.toRowSpec v b
  by_cases he : F.Nonempty
  · obtain ⟨u,hu⟩ := he
    exact downLeaf_tail input up down C H height a c v b ord a.guard (Finset.mem_filter.mp hu).2.1
  · change F.card ≤ _
    simp [Finset.not_nonempty_iff_eq_empty.mp he]

theorem ownLeaf_price (c : Entry) (v : Fin N) (b : Bool) {own mate : Nat}
    (ho : rank (input v b) = own+1) (hm : rank (input v (!b)) = mate+1)
    (pos : Bool) (elig : isOwn A c.toRowSpec X v → pos = true) :
    (ownLeaf A X Y c.toRowSpec v b).card ≤
      C*promoFee up c pos own mate (failCount A c.toRowSpec X v) := by
  classical
  have decEqSame : decI = Classical.decEq I := Subsingleton.elim _ _
  subst decI
  let F := ownLeaf A X Y c.toRowSpec v b
  let d := failCount A c.toRowSpec X v
  change F.card ≤ C*promoFee up c pos own mate d
  have mem : ∀ t ∈ F, pos = true ∧ own < c.need d mate ∧
      c.need d mate+1 ≤ rank (flip (input v b) {t}) := by
    intro w hw
    obtain ⟨isP,n,hn,hx,hy⟩ := (Finset.mem_filter.mp hw).2
    change needed (c.toRowSpec.lower d) (c.toRowSpec.upper d) (rank (input v (!b))) = some n at hn
    rw [hm] at hn
    have eqn : c.need d mate+1 = n := need_shift hn
    change rank (input v b) < n at hx
    have hy' : n ≤ rank (flip (input v b) {w}) := by simpa only [postAt,if_pos rfl,if_true] using hy
    exact ⟨elig isP,by omega,by omega⟩
  by_cases ne : F.Nonempty
  · obtain ⟨w,hw⟩ := ne
    obtain ⟨flag,hlo,hhi⟩ := mem w hw
    have endRank := hhi.trans (height _)
    have sub : F ⊆ rising rank (input v b) (c.need d mate) :=
      fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem t ht).2.2⟩
    have bd := (Finset.card_le_card sub).trans (H.1 _ _ _ (show own+1 ≤ c.need d mate by omega)
      (by omega) (by omega))
    simpa [promoFee,flag,hlo,show c.need d mate < 10 by omega] using bd
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

end

end Lean214.Paired144

-- Source module: Paired144HighPrice
namespace Lean214.Paired144
open Transfer Numeric
open scoped Classical BigOperators

/- Check how a sorted pair contributes rises and distinct incoming repairs. -/
/- Feasibility of a token, certified by a pair of attainable child ranks. -/
private theorem support_sorted (up down : Nat → Nat → Nat) (a c : Entry) {x y d : Nat}
    (hx : c.guard ≤ x) (hxy : x ≤ y) (hy : y < 10) (old : a.accepts d x y = false)
    (active : posFlag c d x y = true ∨ guardFlag c d x y = true) :
    LocalFeasible up down a c (guardFlag c d x y) d := by
  let g := guardFlag c d x y
  let pos := posFlag c d x y
  let v : LocalHead := ⟨g,promoFee up c pos x y d+promoFee up c pos y x d,
      dropFee down a c x,dropFee down a c y⟩
  refine ⟨⟨x,hxy.trans_lt hy⟩,⟨y,hy⟩,v,hxy,?_,rfl⟩
  have use : (!pos && !g) = false := by
    rcases active with h|h
    · have h' : pos=true := h; simp [h']
    · have h' : g=true := h; simp [h']
  simp [localHead,Nat.not_lt_of_ge hx,old,show posFlag c d x y = pos from rfl,
    show guardFlag c d x y = g from rfl,use,v]

private theorem checker_sorted (up down : Nat → Nat → Nat) (a c : Entry) (charge : Bool → Nat → Nat → Nat)
    (chk : ChargeBound up down a c charge) {x y d h : Nat}
    (hx : c.guard ≤ x) (hxy : x ≤ y) (hy : y < 10) (hd : d ≤ c.quota+1) (hh : h < 3)
    (old : a.accepts d x y = false)
    (active : posFlag c d x y = true ∨ guardFlag c d x y = true) :
    (promoFee up c (posFlag c d x y) x y d + promoFee up c (posFlag c d x y) y x d +
        twoDrops h (dropFee down a c x) (dropFee down a c y)) ≤
      charge (guardFlag c d x y) d h := by
  let g := guardFlag c d x y
  let pos := posFlag c d x y
  let v : LocalHead := ⟨g,promoFee up c pos x y d+promoFee up c pos y x d,
      dropFee down a c x,dropFee down a c y⟩
  have hs : localHead up down a c x y d = some v := by
    have use : (!pos && !g) = false := by
      rcases active with h|h
      · have h' : pos=true := h; simp [h']
      · have h' : g=true := h; simp [h']
    unfold localHead
    simp [Nat.not_lt_of_ge hx,old,show posFlag c d x y = pos from rfl,
      show guardFlag c d x y = g from rfl,use,v]
  have B := chk x y d h v hx hxy hy hd hh hs
  simpa only [v,LocalHead.fee,twoDrops,pos,g] using B

private theorem checker_unsorted (up down : Nat → Nat → Nat) (a c : Entry) (charge : Bool → Nat → Nat → Nat)
    (chk : ChargeBound up down a c charge) {x y d h : Nat}
    (hx : c.guard ≤ x) (hy : c.guard ≤ y) (bx : x<10) (by' : y<10)
    (hd : d ≤ c.quota+1) (hh : h < 3) (old : a.accepts d x y = false)
    (active : posFlag c d x y = true ∨ guardFlag c d x y = true) :
    (promoFee up c (posFlag c d x y) x y d + promoFee up c (posFlag c d x y) y x d +
        twoDrops h (dropFee down a c x) (dropFee down a c y)) ≤
      charge (guardFlag c d x y) d h := by
  rcases le_total x y with hxy|hyx
  · exact checker_sorted up down a c charge chk hx hxy by' hd hh old active
  · have acc (e : Entry) (r : Nat) : e.accepts r y x = e.accepts r x y := by
      simp only [Entry.accepts,min_comm y x,max_comm y x]
    have pos : posFlag c d y x = posFlag c d x y := by simp only [posFlag,acc,max_comm y x]
    have guard : guardFlag c d y x = guardFlag c d x y := by simp only [guardFlag,acc]
    have hcharge := checker_sorted up down a c charge chk hy hyx bx hd hh (by simpa only [acc] using old)
      (by simpa only [pos,guard] using active)
    rw [pos,guard] at hcharge
    simpa only [twoDrops,max_comm (dropFee down a c y),Nat.add_comm (dropFee down a c y),
      Nat.add_comm (promoFee up c (posFlag c d x y) y x d)] using hcharge

private theorem hit_price (S : Finset Bool) (h : Nat) (hc : S.card ≤ h)
    (f : Bool → Nat) : (∑ b ∈ S, f b) ≤ twoDrops h (f false) (f true) := by
  classical
  by_cases hf : false ∈ S <;> by_cases ht : true ∈ S
  · have he : S = {false,true} := by ext b; cases b <;> simp [hf,ht]
    subst S; simp at hc
    simp [twoDrops,show h≠0 by omega,show h≠1 by omega]
  · have he : S = {false} := by ext b; cases b <;> simp [hf,ht]
    subst S; simp at hc
    simp only [Finset.sum_singleton,twoDrops,if_neg (by omega : h≠0)]
    split <;> omega
  · have he : S = {true} := by ext b; cases b <;> simp [hf,ht]
    subst S; simp at hc
    simp only [Finset.sum_singleton,twoDrops,if_neg (by omega : h≠0)]
    split <;> omega
  · have he : S = ∅ := by ext b; cases b <;> simp [hf,ht]
    simp [he]

private theorem sum_bool_nat (f : Bool → Nat) : ∑ b : Bool, f b = f false+f true := by
  have h : (Finset.univ : Finset Bool) = {false,true} := by ext b; cases b <;> simp
  rw [h]; simp

section
variable {N : Nat} {I : Type} [Fintype I] [DecidableEq I] {A : Arena N}
variable {rank : (I → Bool) → Nat} (input : Fin N → Bool → I → Bool)
variable (up down : Nat → Nat → Nat) (C : Nat)
variable (H : BoundsProfile 10 rank (fun i j => C*up i j) (fun i j => C*down i j))
variable (height : ∀ w, rank w ≤ 10)
local notation "X" => (fun v b => rank (input v b))
local notation "Y" => (postAt rank input)
include H height

/- The positive numerical charge covers both own-socket leaf families and all
distinct incoming guard-hit sockets. This bound depends only on the row grade,
its guard-repair flag, and the upper bound on the number of hit sockets. -/
theorem high_row_price (a c : Entry) (charge : Bool → Nat → Nat → Nat)
    (paid : Fin N → Finset (Fin N × Bool)) (v : Fin N) (h : Nat)
    (ra : Regular a.toRowSpec) (ord : OrderedEntries a.toRowSpec c.toRowSpec)
    (chk : ChargeBound up down a c charge) (old : ¬rowWins A a.toRowSpec X v)
    (high : isHigh A c.toRowSpec X v)
    (hit : (hitSockets A X paid c.toRowSpec v).card ≤ h) (hh : h < 3) :
    let d := failCount A c.toRowSpec X v
    let guard := decide (isGuard A c.toRowSpec X v)
    LocalFeasible up down a c guard d ∧
      ((∑ b : Bool, (ownLeaf A X Y c.toRowSpec v b).card) +
       (∑ b ∈ hitSockets A X paid c.toRowSpec v, (downLeaf X Y a.toRowSpec c.toRowSpec v b).card)) ≤
      C*charge guard d h := by
  classical
  dsimp only
  let d := failCount A c.toRowSpec X v
  let u (b : Bool) := rank (input v b)-1
  have strong (b : Bool) : c.guard+1 ≤ rank (input v b) := by
    have hs := le_min_iff.mp high.1
    cases b <;> first | exact hs.1 | exact hs.2
  have value (b : Bool) : rank (input v b) = u b + 1 := by
    have := strong b; dsimp [u]; omega
  have lower (b : Bool) : c.guard ≤ u b := by have := strong b; have := value b; omega
  have upper (b : Bool) : u b < 10 := by have := height (input v b); have := value b; omega
  have compat (e : Entry) (t : Nat) :
      e.accepts t (u false) (u true) = true ↔
      target e.quota e.toRowSpec.lower e.toRowSpec.upper t (rank (input v false)) (rank (input v true)) := by
    rw [value false,value true]; exact target_shift.symm
  have weakBad : a.accepts d (u false) (u true) = false := by
    cases e : a.accepts d (u false) (u true) with
    | false => rfl
    | true =>
      exfalso; apply old; apply (wins_iff_target _ _ _ _).mpr
      exact target_mono_count ra.lower_mono ra.upper_mono
        (failures_antitone_cutoff ord.cutoff) ((compat a d).mp e)
  let pos := posFlag c d (u false) (u true)
  let gu := guardFlag c d (u false) (u true)
  have ownpos (ho : isOwn A c.toRowSpec X v) : pos = true := by
    obtain ⟨dq,en,tar⟩ := ho
    have cneg : c.accepts d (u false) (u true) = false := by
      cases e : c.accepts d (u false) (u true) with
      | false => rfl
      | true => exact (en ((wins_iff_target _ _ _ _).mpr ((compat c d).mp e))).elim
    change d ≤ c.quota at dq
    change c.lo d+1 ≤ max (rank (input v false)) (rank (input v true)) at tar
    rw [value false,value true] at tar
    have htar : c.lo d ≤ max (u false) (u true) := by omega
    simp [pos,posFlag,dq,cneg,htar]
  have guardiff : gu = true ↔ isGuard A c.toRowSpec X v := by
    unfold isGuard
    change (decide (0<d) && c.accepts (d-1) (u false) (u true)) = true ↔ _
    rw [Bool.and_eq_true,decide_eq_true_eq,compat]
    rfl
  have geq : gu = decide (isGuard A c.toRowSpec X v) := by
    by_cases g : isGuard A c.toRowSpec X v
    · simpa [g] using guardiff.mpr g
    · cases eh : gu <;> simp_all
  have flags : pos = true ∨ gu = true := high.2.imp ownpos guardiff.mpr
  have hd : d ≤ c.quota+1 := by
    rcases high.2 with ho | hg
    · exact ho.1.trans (Nat.le_succ _)
    · have hn : 1≤d := hg.1
      have hq : d-1≤c.quota := hg.2.1
      omega
  let advance (b : Bool) := promoFee up c pos (u b) (u (!b)) d
  let drop (b : Bool) := dropFee down a c (u b)
  let pairFee := advance false + advance true + twoDrops h (drop false) (drop true)
  have fee : pairFee ≤ charge gu d h :=
    checker_unsorted up down a c charge chk (lower false) (lower true) (upper false) (upper true) hd hh weakBad flags
  rw [geq] at fee
  refine ⟨?_,?_⟩
  · rw [←geq]
    rcases le_total (u false) (u true) with h|h
    · exact support_sorted up down a c (lower false) h (upper true) weakBad flags
    · have acc (e : Entry) (r : Nat) : e.accepts r (u true) (u false) = e.accepts r (u false) (u true) := by
        simp only [Entry.accepts,min_comm (u true) (u false),max_comm (u true) (u false)]
      have ps : posFlag c d (u true) (u false) = pos := by
        simp only [pos,posFlag,acc,max_comm (u true) (u false)]
      have gs : guardFlag c d (u true) (u false) = gu := by simp only [gu,guardFlag,acc]
      rw [←gs]
      exact support_sorted up down a c (lower true) h (upper false) (by simpa only [acc] using weakBad)
        (by simpa only [ps,gs] using flags)
  have ownall : (∑ b : Bool, (ownLeaf A X Y c.toRowSpec v b).card) ≤ C*(advance false+advance true) := by
    calc
      _ ≤ ∑ b : Bool, C*advance b := Finset.sum_le_sum
        (fun b _ => ownLeaf_price input up down C H height c v b (value b) (value (!b)) pos ownpos)
      _ = _ := by rw [←Finset.mul_sum,sum_bool_nat]
  have fallall : (∑ b ∈ hitSockets A X paid c.toRowSpec v, (downLeaf X Y a.toRowSpec c.toRowSpec v b).card)
      ≤ C*twoDrops h (drop false) (drop true) := by
    calc
      _ ≤ ∑ b ∈ hitSockets A X paid c.toRowSpec v, C*drop b := Finset.sum_le_sum
        (fun b _ => downLeaf_price input up down C H height a c v b ord (value b))
      _ ≤ _ := by rw [←Finset.mul_sum]; exact Nat.mul_le_mul_left _ (hit_price _ _ hit _)
  apply (Nat.add_le_add ownall fallall).trans
  rw [←Nat.mul_add]
  exact Nat.mul_le_mul_left _ fee

end

end Lean214.Paired144

-- Source module: Numeric144PairedFees
namespace Lean214.Numeric144
open Numeric

theorem highChargeOK_bound {t : Nat} {a c : Fin 10} {fee : Bool → Nat → Nat → Option Nat}
    (h : highChargeOK t a c fee = true) {x y d k : Nat} {u : LocalHead}
    (hx : (entries t c).guard ≤ x) (hxy : x ≤ y) (hy : y < 10)
    (hd : d ≤ (entries t c).quota+1) (hk : k < 3)
    (hu : Paired144.localHead (up t) (down t) (entries t a) (entries t c) x y d = some u) :
    ∃ b ∈ fee u.isGuard d k, u.fee k ≤ b := by
  unfold highChargeOK at h
  have v := of_allN h (i := x-(entries t c).guard) (by omega)
  dsimp only at v
  rw [show (entries t c).guard+(x-(entries t c).guard)=x by omega] at v
  have z := of_allN (of_allN v (i := y-x) (by omega)) (i := d) (by omega)
  rw [show x+(y-x)=y by omega, hu] at z
  have w := of_allN z hk
  cases hf : fee u.isGuard d k with
  | none => simp [hf] at w
  | some b =>
    rw [hf] at w
    exact ⟨b, by simp, of_decide_eq_true w⟩

theorem highChargeOK_plain {t : Nat} {a c : Fin 10} {fee : Bool → Nat → Nat → Option Nat}
    (h : highChargeOK t a c fee = true) :
    Paired144.ChargeBound (up t) (down t) (entries t a) (entries t c) fun b d k =>
      (fee b d k).getD 0 := by
  intro x y d k u hx hxy hy hd hk hu
  obtain ⟨z,hz,hv⟩ := highChargeOK_bound h hx hxy hy hd hk hu
  have eq : fee u.isGuard d k = some z := by simpa [eq_comm] using hz
  simpa [eq] using hv

theorem highChargeOK_present {t : Nat} {a c : Fin 10} {fee : Bool → Nat → Nat → Option Nat}
    (h : highChargeOK t a c fee = true) {b : Bool} {d k : Nat}
    (dBound : d ≤ (entries t c).quota+1) (hBound : k < 3)
    (active : Paired144.LocalFeasible (up t) (down t) (entries t a) (entries t c) b d) :
    (fee b d k).isSome := by
  obtain ⟨x,y,v,hxy,hv,rfl⟩ := active
  have hx : (entries t c).guard ≤ x.val := by
    by_contra h
    simp [Paired144.localHead,show x.val < (entries t c).guard by omega] at hv
  obtain ⟨q,hq,_⟩ := highChargeOK_bound h hx hxy y.isLt dBound hBound hv
  have eq : fee v.isGuard d k = some q := by simpa [eq_comm] using hq
  simp [eq]

end Lean214.Numeric144

-- Source module: Concrete144PairedCaps
namespace Lean214.Concrete144

open Graph144 Numeric144

/- The ordinary and three source-restricted packing bounds for a signed graph. -/
structure PairedCaps144 {G : Nat} [NeZero G] (g : Signed G) (t : Nat) : Prop where
  ordinary : ∀ S, g.coherent S → S.card ≤ pack t
  first : ∀ M S, g.coherent S → g.sourced M S → M.Nonempty → S.card ≤ source1 t
  second : ∀ M S, g.coherent S → g.sourced M S → 2 ≤ M.card → S.card ≤ source2 t
  third : ∀ M S, g.coherent S → g.sourced M S → 3 ≤ M.card → S.card ≤ source3 t

theorem PairedCaps144.bySourceCount {G : Nat} [NeZero G] {g : Signed G} {t : Nat}
    (cap : PairedCaps144 g t) (a c : Fin 10) (fee : Bool → Nat → Nat → Option Nat)
    (M : Finset (ZMod G)) (S : Finset (ZMod G × Bool)) :
    M.card ≤ 3 → g.coherent S → g.sourced M S → S.card ≤ (pairedFees t a c fee).cap M.card := by
  intro size coherent sourced
  rcases (show M.card = 0 ∨ M.card = 1 ∨ M.card = 2 ∨ M.card = 3 by omega) with e|e|e|e
  · rw [e]
    exact cap.ordinary _ coherent
  · rw [e]
    exact cap.first _ _ coherent sourced (Finset.card_pos.mp (by omega))
  · rw [e]
    exact cap.second _ _ coherent sourced (by omega)
  · rw [e]
    exact cap.third _ _ coherent sourced (by omega)

theorem PairedCaps144.singleton {G : Nat} [NeZero G] {g : Signed G} {t : Nat}
    (cap : PairedCaps144 g t) (m : ZMod G) (S : Finset (ZMod G × Bool)) :
    g.coherent S → g.sourced {m} S → S.card ≤ source1 t :=
  fun h src => cap.first _ _ h src (Finset.singleton_nonempty _)

theorem pairedCaps181First (t : Nat) (phase : t % 5 = 1) : PairedCaps144 signed181 t := by
  have k : pack t = 9 := by simp [pack, phase]
  have j1 : source1 t = 7 := by simp [source1, phase]
  have j2 : source2 t = 5 := by simp [source2, phase]
  have j3 : source3 t = 4 := by simp [source3, phase]
  exact ⟨fun _ h => k.symm ▸ signed181_coherentCap h,
    fun _ _ h src n => j1.symm ▸ signed181_sourceCap1 h src n,
    fun _ _ h src n => j2.symm ▸ signed181_sourceCap2 h src n,
    fun _ _ h src n => j3.symm ▸ signed181_sourceCap3 h src n⟩

theorem pairedCaps145 (t : Nat) (phase : t % 5 = 2) : PairedCaps144 signed145 t := by
  have k : pack t = 8 := by simp [pack, phase]
  have j1 : source1 t = 7 := by simp [source1, phase]
  have j2 : source2 t = 5 := by simp [source2, phase]
  have j3 : source3 t = 4 := by simp [source3, phase]
  exact ⟨fun _ h => k.symm ▸ signed145_coherentCap h,
    fun _ _ h src n => j1.symm ▸ signed145_sourceCap1 h src n,
    fun _ _ h src n => j2.symm ▸ signed145_sourceCap2 h src n,
    fun _ _ h src n => j3.symm ▸ signed145_sourceCap3 h src n⟩

theorem pairedCaps181Last (t : Nat) (phase : t % 5 = 3) : PairedCaps144 signed181 t := by
  have k : pack t = 9 := by simp [pack, phase]
  have j1 : source1 t = 7 := by simp [source1, phase]
  have j2 : source2 t = 5 := by simp [source2, phase]
  have j3 : source3 t = 4 := by simp [source3, phase]
  exact ⟨fun _ h => k.symm ▸ signed181_coherentCap h,
    fun _ _ h src n => j1.symm ▸ signed181_sourceCap1 h src n,
    fun _ _ h src n => j2.symm ▸ signed181_sourceCap2 h src n,
    fun _ _ h src n => j3.symm ▸ signed181_sourceCap3 h src n⟩

theorem pairedCaps181Final (t : Nat) (phase : t % 5 = 4) : PairedCaps144 signed181 t := by
  have k : pack t = 9 := by simp [pack, phase]
  have j1 : source1 t = 7 := by simp [source1, phase]
  have j2 : source2 t = 5 := by simp [source2, phase]
  have j3 : source3 t = 4 := by simp [source3, phase]
  exact ⟨fun _ h => k.symm ▸ signed181_coherentCap h,
    fun _ _ h src n => j1.symm ▸ signed181_sourceCap1 h src n,
    fun _ _ h src n => j2.symm ▸ signed181_sourceCap2 h src n,
    fun _ _ h src n => j3.symm ▸ signed181_sourceCap3 h src n⟩

end Lean214.Concrete144

-- Source module: Reindex
namespace Lean214

/- Change the coordinate type of a Boolean function by an equivalence. -/
def reindex {I J : Type} (e : I ≃ J) (f : (I → Bool) → Bool) : (J → Bool) → Bool :=
  fun y => f (y ∘ e)

theorem flip_map {I J : Type} [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (y : J → Bool) (A : Finset I) :
    flip y (A.map e.toEmbedding) ∘ e = flip (y ∘ e) A := by
  funext i
  simp [flip, Function.comp_def]

theorem sensitivityAt_reindex {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (f : (I → Bool) → Bool) (y : J → Bool) :
    sensitivityAt (reindex e f) y = sensitivityAt f (y ∘ e) := by
  classical
  have hf : ∀ i, reindex e f (flip y {e i}) = f (flip (y ∘ e) {i}) := by
    intro i
    simpa [reindex] using congrArg f (flip_map e y {i})
  unfold sensitivityAt
  rw [← Finset.map_univ_equiv e, Finset.filter_map, Finset.card_map]
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, Equiv.toEmbedding_apply]
  rw [hf]
  rfl

theorem sensitivity_reindex {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (f : (I → Bool) → Bool) :
    sensitivity (reindex e f) = sensitivity f := by
  classical
  unfold sensitivity
  apply le_antisymm
  · refine Finset.sup_le_iff.mpr fun y _ => ?_
    rw [sensitivityAt_reindex]
    exact Finset.le_sup (Finset.mem_univ (y ∘ e))
  · refine Finset.sup_le_iff.mpr fun x _ => ?_
    have h := Finset.le_sup
      (s := Finset.univ) (f := sensitivityAt (reindex e f))
      (Finset.mem_univ (x ∘ e.symm))
    rw [sensitivityAt_reindex] at h
    simpa [Function.comp_def] using h

theorem blockSensitivity_reindex_ge {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) (f : (I → Bool) → Bool) :
    blockSensitivity f ≤ blockSensitivity (reindex e f) := by
  classical
  unfold blockSensitivity
  refine Finset.sup_le_iff.mpr fun x _ => ?_
  let y : J → Bool := x ∘ e.symm
  have hxy : y ∘ e = x := by funext i; simp [y]
  have h : blockSensitivityAt (reindex e f) y ≤
      Finset.univ.sup (blockSensitivityAt (reindex e f)) :=
    Finset.le_sup (Finset.mem_univ y)
  apply le_trans _ h
  unfold blockSensitivityAt
  refine Finset.sup_le_iff.mpr fun blocks _ => ?_
  split
  next good =>
    let em : Finset I ↪ Finset J :=
      ⟨Finset.map e.toEmbedding, Finset.map_injective _⟩
    let mapped := blocks.map em
    have hmapped : (∀ A ∈ mapped, ∀ B ∈ mapped, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ mapped, B.Nonempty ∧ reindex e f (flip y B) ≠ reindex e f y) := by
      constructor
      · intro A hA B hB hne
        obtain ⟨A', hA', rfl⟩ := Finset.mem_map.mp hA
        obtain ⟨B', hB', rfl⟩ := Finset.mem_map.mp hB
        apply (Finset.disjoint_map e.toEmbedding).mpr
        exact good.1 A' hA' B' hB' (fun h => hne (congrArg em h))
      · intro B hB
        obtain ⟨B', hB', rfl⟩ := Finset.mem_map.mp hB
        obtain ⟨ne, diff⟩ := good.2 B' hB'
        refine ⟨ne.map, ?_⟩
        simpa [em, reindex, flip_map, hxy] using diff
    have hcount := Finset.le_sup
      (s := (Finset.univ : Finset (Finset (Finset J))))
      (f := fun sets => if (∀ A ∈ sets, ∀ B ∈ sets, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ sets, B.Nonempty ∧ reindex e f (flip y B) ≠ reindex e f y)
        then sets.card else 0) (Finset.mem_univ mapped)
    simpa only [if_pos hmapped, mapped, Finset.card_map] using hcount
  next => exact Nat.zero_le _

end Lean214

-- Source module: Growth144
namespace Lean214

open scoped Classical
noncomputable section

/- A ranked gate has finitely many rows, each with the same finitely many sockets.
The isolated-row condition identifies the restriction to a single row as an AND. -/
structure Gate144 (k : ℕ) where
  Row : Type
  Socket : Type
  [rowFintype : Fintype Row]
  [socketFintype : Fintype Socket]
  [rowNonempty : Nonempty Row]
  [socketNonempty : Nonempty Socket]
  rank : (Row → Socket → ℕ) → ℕ
  rank_le : ∀ r, rank r ≤ k
  rank_zero : rank (fun _ _ => 0) = 0
  rank_isolated : ∀ (v : Row) (r : Socket → ℕ),
    (∀ s, r s = 0 ∨ r s = k) →
    rank (fun w s => if w = v then r s else 0) = if ∀ s, r s = k then k else 0

attribute [instance] Gate144.rowFintype Gate144.socketFintype
  Gate144.rowNonempty Gate144.socketNonempty

def Gate144.compose {k : ℕ} (g : Gate144 k) {I : Type}
    (child : (I → Bool) → ℕ) (x : (g.Row × g.Socket) × I → Bool) : ℕ :=
  g.rank (fun v s => child (fun i => x ((v,s),i)))

/- Transport a rank profile across a change of coordinate names. -/
theorem BoundsProfile.reindex_rank {I J : Type} [Fintype I] [Fintype J]
    {k : ℕ} {rank : (I → Bool) → ℕ} {up down : ℕ → ℕ → ℕ}
    (H : BoundsProfile k rank up down) (e : I ≃ J) :
    BoundsProfile k (fun y => rank (y ∘ e)) up down := by
  classical
  have hf (y : J → Bool) (i : I) : flip y {e i} ∘ e = flip (y ∘ e) {i} := by
    simpa using flip_map e y {i}
  have hRise (y : J → Bool) (j : ℕ) :
      (rising (fun y => rank (y ∘ e)) y j).card = (rising rank (y ∘ e) j).card := by
    unfold rising
    rw [← Finset.map_univ_equiv e, Finset.filter_map, Finset.card_map]
    congr 1
    ext i
    simp [hf]
  have hFall (y : J → Bool) (i : ℕ) :
      (falling (fun y => rank (y ∘ e)) y i).card = (falling rank (y ∘ e) i).card := by
    unfold falling
    rw [← Finset.map_univ_equiv e, Finset.filter_map, Finset.card_map]
    congr 1
    ext j
    simp [hf]
  exact ⟨fun y i j hij hj hy => (hRise y j).le.trans (H.1 (y ∘ e) i j hij hj hy),
    fun y i j hij hj hy => (hFall y i).le.trans (H.2 (y ∘ e) i j hij hj hy)⟩

/- The directional-profile transfer may be applied to any ranked child. -/
def Gate144.StageTransfer {k : ℕ} (g : Gate144 k)
    (up down up' down' : ℕ → ℕ → ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] (child : (I → Bool) → ℕ) (C : ℕ),
    (∀ x, child x ≤ k) →
    BoundsProfile k child (fun i j => C * up i j) (fun i j => C * down i j) →
    BoundsProfile k (g.compose child) (fun i j => C * up' i j) (fun i j => C * down' i j)

namespace Mixed144

variable {k : ℕ} (gates : ℕ → Gate144 k)

abbrev Coord : ℕ → Type
  | 0 => Unit
  | d+1 => ((gates d).Row × (gates d).Socket) × Coord d

abbrev RowPath : ℕ → Type
  | 0 => Unit
  | d+1 => (gates d).Row × RowPath d

abbrev SocketPath : ℕ → Type
  | 0 => Unit
  | d+1 => (gates d).Socket × SocketPath d

instance coordFintype : (d : ℕ) → Fintype (Coord gates d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d+1 => letI := coordFintype d
           inferInstanceAs (Fintype (((gates d).Row × (gates d).Socket) × Coord gates d))

instance rowPathFintype : (d : ℕ) → Fintype (RowPath gates d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d+1 => letI := rowPathFintype d
           inferInstanceAs (Fintype ((gates d).Row × RowPath gates d))

instance socketPathFintype : (d : ℕ) → Fintype (SocketPath gates d)
  | 0 => inferInstanceAs (Fintype Unit)
  | d+1 => letI := socketPathFintype d
           inferInstanceAs (Fintype ((gates d).Socket × SocketPath gates d))

instance rowPathNonempty : (d : ℕ) → Nonempty (RowPath gates d)
  | 0 => inferInstanceAs (Nonempty Unit)
  | d+1 => letI := rowPathNonempty d
           inferInstanceAs (Nonempty ((gates d).Row × RowPath gates d))

instance socketPathNonempty : (d : ℕ) → Nonempty (SocketPath gates d)
  | 0 => inferInstanceAs (Nonempty Unit)
  | d+1 => letI := socketPathNonempty d
           inferInstanceAs (Nonempty ((gates d).Socket × SocketPath gates d))

def coordEquiv : (d : ℕ) → Coord gates d ≃ RowPath gates d × SocketPath gates d
  | 0 => { toFun := fun _ => ((), ()), invFun := fun _ => (),
           left_inv := by rintro ⟨⟩; rfl, right_inv := by rintro ⟨⟨⟩,⟨⟩⟩; rfl }
  | d+1 =>
    { toFun := fun ((v,s),p) =>
        ((v, (coordEquiv d p).1), (s, (coordEquiv d p).2))
      invFun := fun ((v,w),s,t) =>
        ((v,s), (coordEquiv d).symm (w,t))
      left_inv := by rintro ⟨⟨v,s⟩,p⟩; simp
      right_inv := by
        rintro ⟨⟨v,w⟩,s,t⟩
        have h := (coordEquiv d).apply_symm_apply (w,t)
        simp [h] }

def rowCount : ℕ → ℕ
  | 0 => 1
  | d+1 => Fintype.card (gates d).Row * rowCount d

def socketCount : ℕ → ℕ
  | 0 => 1
  | d+1 => Fintype.card (gates d).Socket * socketCount d

theorem card_rowPath (d : ℕ) : Fintype.card (RowPath gates d) = rowCount gates d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change Fintype.card ((gates d).Row × RowPath gates d) = _
    rw [Fintype.card_prod, ih, rowCount]

theorem card_socketPath (d : ℕ) : Fintype.card (SocketPath gates d) = socketCount gates d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change Fintype.card ((gates d).Socket × SocketPath gates d) = _
    rw [Fintype.card_prod, ih, socketCount]

def rankAt : (d : ℕ) → (Coord gates d → Bool) → ℕ
  | 0, x => if x () then k else 0
  | d+1, x => (gates d).compose (rankAt d) x

theorem rankAt_le (d : ℕ) (x : Coord gates d → Bool) : rankAt gates d x ≤ k := by
  cases d with
  | zero => simp [rankAt]; split <;> omega
  | succ d => exact (gates d).rank_le _

theorem rankAt_zero (d : ℕ) : rankAt gates d (fun _ => false) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simpa only [rankAt, Gate144.compose, ih] using (gates d).rank_zero

def slice {d : ℕ} (w : RowPath gates d) (z : SocketPath gates d → Bool)
    (p : Coord gates d) : Bool :=
  if (coordEquiv gates d p).1 = w then z (coordEquiv gates d p).2 else false

theorem rankAt_slice (hk : 0 < k) (d : ℕ) (w : RowPath gates d)
    (z : SocketPath gates d → Bool) :
    rankAt gates d (slice gates w z) = if ∀ s, z s = true then k else 0 := by
  induction d with
  | zero =>
    have h : (∀ s, z s = true) ↔ z () = true := ⟨fun f => f (), fun f s => by cases s; exact f⟩
    cases w
    simp [rankAt, slice, coordEquiv, h]
  | succ d ih =>
    change (gates d).Row × RowPath gates d at w
    obtain ⟨v,w⟩ := w
    let t : (gates d).Socket → ℕ := fun b => if ∀ s : SocketPath gates d, z (b,s) = true then k else 0
    have htable : (fun u b => rankAt gates d (fun p => slice gates (d := d+1) (v,w) z ((u,b),p))) =
        fun u b => if u = v then t b else 0 := by
      funext u b
      by_cases hu : u = v
      · subst u
        simp only [if_true, t]
        have hchild :
            (fun p => slice gates (d := d+1) (v,w) z ((v,b),p)) =
              slice gates w (fun s => z (b,s)) := by
          funext p
          simp [slice, coordEquiv, Prod.mk.injEq]
        rw [hchild, ih]
      · have hchild :
            (fun p => slice gates (d := d+1) (v,w) z ((u,b),p)) =
              fun _ => false := by
          funext p
          simp [slice, coordEquiv, Prod.mk.injEq, hu]
        simp [hchild, hu, rankAt_zero]
    have h01 (b : (gates d).Socket) : t b = 0 ∨ t b = k := by
      dsimp [t]
      split <;> simp
    have hiff : (∀ b, t b = k) ↔ ∀ s, z s = true := by
      have hb (b : (gates d).Socket) : t b = k ↔ ∀ s : SocketPath gates d, z (b,s) = true := by
        simp [t, Ne.symm (Nat.ne_of_gt hk)]
      simp_rw [hb]
      exact ⟨fun h ⟨b,s⟩ => h b s, fun h b s => h (b,s)⟩
    rw [rankAt]
    unfold Gate144.compose
    rw [htable, (gates d).rank_isolated _ _ h01]
    simp only [hiff]

def func (d : ℕ) (x : Coord gates d → Bool) : Bool :=
  decide (0 < rankAt gates d x)

theorem func_zero (d : ℕ) : func gates d (fun _ => false) = false := by
  simp [func, rankAt_zero]

def rowBlock {d : ℕ} (w : RowPath gates d) : Finset (Coord gates d) :=
  Finset.univ.map
    ⟨fun b => (coordEquiv gates d).symm (w,b),
      fun _ _ h => congrArg Prod.snd ((coordEquiv gates d).symm.injective h)⟩

@[simp] theorem mem_rowBlock {d : ℕ} (w : RowPath gates d) (p : Coord gates d) :
    p ∈ rowBlock gates w ↔ (coordEquiv gates d p).1 = w := by
  unfold rowBlock
  constructor
  · intro hp
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hp
    change (coordEquiv gates d).symm (w,b) = p at hb
    simpa using (congrArg (fun q => (coordEquiv gates d q).1) hb).symm
  · intro hp
    apply Finset.mem_map.mpr
    refine ⟨(coordEquiv gates d p).2, Finset.mem_univ _, ?_⟩
    change (coordEquiv gates d).symm (w, (coordEquiv gates d p).2) = p
    rw [← hp, Prod.eta, (coordEquiv gates d).symm_apply_apply]

theorem card_rowBlock {d : ℕ} (w : RowPath gates d) :
    (rowBlock gates w).card = socketCount gates d := by
  simp [rowBlock, card_socketPath]

theorem rowBlock_nonempty {d : ℕ} (w : RowPath gates d) : (rowBlock gates w).Nonempty := by
  obtain ⟨s⟩ := (inferInstance : Nonempty (SocketPath gates d))
  refine ⟨(coordEquiv gates d).symm (w,s), (mem_rowBlock _ _ _).2 ?_⟩
  simp

theorem rowBlock_ne {d : ℕ} {v w : RowPath gates d} (hne : v ≠ w) :
    Disjoint (rowBlock gates v) (rowBlock gates w) := by
  exact Finset.disjoint_left.mpr fun p hv hw =>
    hne (((mem_rowBlock gates v p).mp hv).symm.trans ((mem_rowBlock gates w p).mp hw))

theorem rowBlock_injective (d : ℕ) : Function.Injective (@rowBlock k gates d) := by
  intro v w h
  obtain ⟨p,hp⟩ := rowBlock_nonempty gates v
  exact ((mem_rowBlock _ _ _).mp hp).symm.trans ((mem_rowBlock _ _ _).mp (h ▸ hp))

theorem flip_zero_rowBlock {d : ℕ} (w : RowPath gates d) :
    flip (fun _ => false) (rowBlock gates w) = slice gates w (fun _ => true) := by
  funext p
  simp [flip, slice]

theorem func_blockSensitivityAt (hk : 0 < k) (d : ℕ) :
    rowCount gates d ≤ blockSensitivityAt (func gates d) (fun _ => false) := by
  classical
  let blocks := (Finset.univ : Finset (RowPath gates d)).image (rowBlock gates)
  have hcard : blocks.card = rowCount gates d := by
    simp [blocks, Finset.card_image_of_injective _ (rowBlock_injective gates d), card_rowPath]
  have disj : ∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B := by
    rintro A hA B hB hab
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hB
    exact rowBlock_ne gates fun e => hab (congrArg _ e)
  have sensitive : ∀ B ∈ blocks, B.Nonempty ∧
      func gates d (flip (fun _ => false) B) ≠ func gates d (fun _ => false) := by
    intro B hB
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hB
    refine ⟨rowBlock_nonempty _ _, ?_⟩
    simp [flip_zero_rowBlock, func, rankAt_slice gates hk, rankAt_zero, hk]
  let score (S : Finset (Finset (Coord gates d))) := if
      (∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ S, B.Nonempty ∧ func gates d (flip (fun _ => false) B) ≠
          func gates d (fun _ => false)) then S.card else 0
  have hscore : score blocks = blocks.card := if_pos ⟨disj,sensitive⟩
  calc
    rowCount gates d = blocks.card := hcard.symm
    _ = score blocks := hscore.symm
    _ ≤ Finset.univ.sup score := Finset.le_sup (f := score) (Finset.mem_univ blocks)
    _ ≤ blockSensitivityAt (func gates d) (fun _ => false) := by
      unfold blockSensitivityAt
      apply Finset.sup_mono_fun
      intro S _
      dsimp only [score]
      split_ifs <;> simp_all

theorem func_blockSensitivity (hk : 0 < k) (d : ℕ) :
    rowCount gates d ≤ blockSensitivity (func gates d) :=
  (func_blockSensitivityAt gates hk d).trans
    (Finset.le_sup (s := Finset.univ) (Finset.mem_univ (fun _ => false)))

private theorem flip_on_slice {d : ℕ} (w : RowPath gates d) (b : SocketPath gates d) :
    flip (slice gates w (fun _ => true)) {(coordEquiv gates d).symm (w,b)} =
      slice gates w (fun c => decide (c ≠ b)) := by
  funext p
  cases hp : coordEquiv gates d p with
  | mk v c =>
    have he : p = (coordEquiv gates d).symm (v,c) := by
      rw [← hp, (coordEquiv gates d).symm_apply_apply]
    rw [he]
    by_cases hv : v = w <;> by_cases hc : c = b <;> simp [flip, slice, hv, hc]

theorem func_sensitivity (hk : 0 < k) (d : ℕ) :
    socketCount gates d ≤ sensitivity (func gates d) := by
  classical
  obtain ⟨w⟩ := (inferInstance : Nonempty (RowPath gates d))
  let x := slice gates w (fun _ => true)
  have hacc : func gates d x = true := by
    simp [x, func, rankAt_slice gates hk, hk]
  have hsub : rowBlock gates w ⊆ Finset.univ.filter
      (fun i => func gates d (flip x {i}) ≠ func gates d x) := by
    intro p hp
    let b := (coordEquiv gates d p).2
    have hph := (mem_rowBlock _ _ _).mp hp
    have hpb : p = (coordEquiv gates d).symm (w,b) := by
      rw [← hph]
      simp [b]
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hacc, hpb]
    change func gates d (flip (slice gates w (fun _ => true)) { _ }) ≠ true
    rw [flip_on_slice]
    simp [func, rankAt_slice gates hk]
  calc
    socketCount gates d = (rowBlock gates w).card := (card_rowBlock gates w).symm
    _ ≤ sensitivityAt (func gates d) x := Finset.card_le_card hsub
    _ ≤ sensitivity (func gates d) :=
      Finset.le_sup (s := Finset.univ) (Finset.mem_univ x)

theorem bounds_base {up down : ℕ → ℕ → ℕ}
    (hu : ∀ i j, i ≤ j → j < k → 1 ≤ up i j)
    (hd : ∀ i, i < k → 1 ≤ down i (k - 1)) :
    BoundsProfile k (rankAt gates 0) up down := by
  have hcard (s : Finset (Coord gates 0)) : s.card ≤ 1 := by
    exact (Finset.card_le_univ _).trans (by simp)
  constructor
  · intro x i j hij hj _
    exact (hcard _).trans (hu i j hij hj)
  · intro x i j hij hj hr
    simp only [rankAt] at hr
    split at hr
    · have heq : j = k - 1 := by omega
      exact (hcard _).trans (by simpa [heq] using hd i (hij.trans_lt hj))
    · omega

end Mixed144

end

end Lean214

-- Source module: Exponent
namespace Lean214

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/- The integer comparison witnessing the strict rate gap. -/
theorem strict_power_gap :
    11582027 ^ (764 : ℕ) < (6015 ^ (4 : ℕ)) ^ (357 : ℕ) := by
  decide +kernel

/- The constant in the sensitivity estimate is absorbed at a sufficiently
large depth. This statement also records divergence of sensitivity explicitly. -/
theorem gap_from_periodic_bounds (s bs : ℕ → ℕ) (C : ℕ)
    (hlower : ∀ m, 16 ^ m ≤ s m)
    (hupper : ∀ m, s m ≤ C * 11582027 ^ m)
    (hblock : ∀ m, (6015 ^ 4) ^ m ≤ bs m)
    (S : ℕ) (hS : 2 ≤ S) :
    ∃ m, S ≤ s m ∧ (s m : ℝ) ^ (2.14001 : ℝ) ≤ (bs m : ℝ) := by
  let r : ℝ := (11582027 : ℝ) ^ (764 : ℕ)
  let b : ℝ := ((6015 : ℝ) ^ (4 : ℕ)) ^ (357 : ℕ)
  have rpos : 0 < r := by positivity
  have hrb : r < b := by
    change (11582027 : ℝ) ^ (764 : ℕ) < ((6015 : ℝ) ^ (4 : ℕ)) ^ (357 : ℕ)
    exact_mod_cast strict_power_gap
  have hratio : 1 < b / r := (one_lt_div rpos).mpr hrb
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ((C : ℝ) ^ (764 : ℕ)) hratio
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (S : ℝ) (show 1 < (16 : ℝ) by norm_num)
  let m := max M N
  have habsorb : (C : ℝ) ^ (764 : ℕ) ≤ (b / r) ^ m :=
    hM.le.trans (pow_le_pow_right₀ hratio.le (le_max_left _ _))
  have hv : (C : ℝ) ^ (764 : ℕ) * r ^ m ≤ b ^ m := by
    exact (le_div_iff₀ (pow_pos rpos m)).mp (by simpa only [div_pow] using habsorb)
  have hm : S ≤ s m := by
    have L : (S : ℝ) ≤ (16 : ℝ) ^ m :=
      hN.le.trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
    exact le_trans (by exact_mod_cast L) (hlower m)
  have hs1 : 1 ≤ (s m : ℝ) :=
    le_trans (by norm_num : (1 : ℝ) ≤ (2 : ℝ)) (by exact_mod_cast hS.trans hm)
  have hs : (s m : ℝ) ≤ (C : ℝ) * (11582027 : ℝ) ^ m := by exact_mod_cast hupper m
  have hb : ((6015 : ℝ) ^ (4 : ℕ)) ^ m ≤ (bs m : ℝ) := by exact_mod_cast hblock m
  have hp : (s m : ℝ) ^ (764 : ℕ) ≤ (bs m : ℝ) ^ (357 : ℕ) := by
    calc
      (s m : ℝ) ^ (764 : ℕ) ≤ ((C : ℝ) * (11582027 : ℝ) ^ m) ^ (764 : ℕ) := by
        gcongr
      _ = (C : ℝ) ^ (764 : ℕ) * r ^ m := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm m 764, pow_mul]
      _ ≤ b ^ m := hv
      _ = (((6015 : ℝ) ^ (4 : ℕ)) ^ m) ^ (357 : ℕ) := by
        dsimp only [b]
        rw [← pow_mul, Nat.mul_comm 357 m, pow_mul]
      _ ≤ (bs m : ℝ) ^ (357 : ℕ) := by gcongr
  have hx : (s m : ℝ) ^ ((764 : ℝ) / 357) ≤ (bs m : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ (s m : ℝ) ^ (764 : ℕ))
      hp (by positivity : 0 ≤ ((357 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by decide : (357 : ℕ) ≠ 0)] at h
    simpa only [← Real.rpow_natCast_mul (by positivity : 0 ≤ (s m : ℝ)),
      div_eq_mul_inv, Nat.cast_ofNat] using h
  exact ⟨m, hm, (Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)).trans hx⟩

end Lean214

-- Source module: CampaignBridge
namespace Lean214

private theorem flip_campaign {I : Type} [DecidableEq I] (x : I → Bool) (A : Finset I) :
    OAI.Paper320.flip x A = flip x A := by
  funext i
  by_cases h : i ∈ A <;> simp [OAI.Paper320.flip, flip, h]

theorem sensitivity_campaign {I : Type} [Fintype I] [DecidableEq I] (f : (I → Bool) → Bool) :
    OAI.Paper320.sensitivity f = sensitivity f := by
  classical
  unfold OAI.Paper320.sensitivity sensitivity
  refine Finset.sup_congr (by ext; simp) ?_
  intro x _
  unfold OAI.Paper320.sensitivityAt sensitivityAt
  simp only [flip_campaign]

theorem blockSensitivity_campaign {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → Bool) : OAI.Paper320.blockSensitivity f = blockSensitivity f := by
  classical
  unfold OAI.Paper320.blockSensitivity blockSensitivity
  refine Finset.sup_congr (by ext; simp) ?_
  intro x _
  unfold OAI.Paper320.blockSensitivityAt blockSensitivityAt
  refine Finset.sup_congr (by ext; simp) ?_
  intro C _
  simp only [flip_campaign]

end Lean214

-- Source module: Numeric144Reset
namespace Lean214.Numeric144

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem resetChecked : ∀ i j : Fin 10, i ≤ j →
    1 ≤ up 0 i j ∧ (if j.val = 9 then 1 else 0) ≤ down 0 i j ∧
    up 10 i j ≤ resetFactor * up 0 i j ∧ down 10 i j ≤ resetFactor * down 0 i j := by
  decide +kernel

theorem reset_entries {i j : Nat} (hij : i ≤ j) (hj : j < 10) :
    1 ≤ up 0 i j ∧ (if j = 9 then 1 else 0) ≤ down 0 i j ∧
    up 10 i j ≤ resetFactor * up 0 i j ∧ down 10 i j ≤ resetFactor * down 0 i j :=
  resetChecked ⟨i, hij.trans_lt hj⟩ ⟨j, hj⟩ hij

theorem reset_positive : 1 < resetFactor := by decide +kernel

theorem power_comparison : resetFactor ^ 268 < blockFactor ^ 125 := by decide +kernel

def seedSensitivity : Nat := 37732059075669322956049

theorem seed_up_le : up 0 0 0 ≤ seedSensitivity := by decide +kernel

theorem seed_down_le : ∀ j : Fin 10, down 0 0 j ≤ seedSensitivity := by decide +kernel

end Lean214.Numeric144

-- Source module: Endpoint144
namespace Lean214

open scoped Classical
noncomputable section

namespace Mixed144

/- Extending a prefix by a shifted repetition multiplies the number of rows. -/
theorem rowCount_shift {k : ℕ} (gates : ℕ → Gate144 k) (p d : ℕ)
    (shift : ∀ i, gates (p+i) = gates i) :
    rowCount gates (p+d) = rowCount gates d * rowCount gates p := by
  induction d with
  | zero => simp [rowCount]
  | succ d ih =>
    have hcard : Fintype.card (gates (p+d)).Row = Fintype.card (gates d).Row :=
      congrArg (fun g : Gate144 k => Fintype.card g.Row) (shift d)
    rw [← Nat.add_assoc, rowCount, rowCount, hcard, ih, Nat.mul_assoc]

/- Extending a prefix by a shifted repetition multiplies the number of sockets. -/
theorem socketCount_shift {k : ℕ} (gates : ℕ → Gate144 k) (p d : ℕ)
    (shift : ∀ i, gates (p+i) = gates i) :
    socketCount gates (p+d) = socketCount gates d * socketCount gates p := by
  induction d with
  | zero => simp [socketCount]
  | succ d ih =>
    have hcard : Fintype.card (gates (p+d)).Socket = Fintype.card (gates d).Socket :=
      congrArg (fun g : Gate144 k => Fintype.card g.Socket) (shift d)
    rw [← Nat.add_assoc, socketCount, socketCount, hcard, ih, Nat.mul_assoc]

end Mixed144

/- Number of block choices in two periods. -/
abbrev blockFactor144 : ℕ := Numeric144.blockFactor

/- Integer envelope of the profile scaling after two periods. -/
abbrev sensitivityFactor144 : ℕ := Numeric144.resetFactor

set_option exponentiation.threshold 512 in
theorem strict_power_gap144 : sensitivityFactor144 ^ (268 : ℕ) < blockFactor144 ^ (125 : ℕ) :=
  Numeric144.power_comparison

open Mixed144 in
/- Sound profile transitions for two repeats of a five-gate period. -/
structure Certificate144 where
  stages : Fin 5 → Gate144 10
  up : ℕ → ℕ → ℕ → ℕ
  down : ℕ → ℕ → ℕ → ℕ
  seedUp : ∀ i j, i ≤ j → j < 10 → 1 ≤ up 0 i j
  seedDown : ∀ i, i < 10 → 1 ≤ down 0 i 9
  transfers : ∀ t : Fin 10,
    (stages ⟨t.val % 5, Nat.mod_lt _ (by decide)⟩).StageTransfer
      (up t.val) (down t.val) (up (t.val+1)) (down (t.val+1))
  resetUp : ∀ i j, i ≤ j → j < 10 → up 10 i j ≤ sensitivityFactor144 * up 0 i j
  resetDown : ∀ i j, i ≤ j → j < 10 → down 10 i j ≤ sensitivityFactor144 * down 0 i j
  rows : blockFactor144 ≤ rowCount (fun d => stages ⟨d % 5, Nat.mod_lt _ (by decide)⟩) 10
  sockets : 2 ≤ socketCount (fun d => stages ⟨d % 5, Nat.mod_lt _ (by decide)⟩) 10

namespace Certificate144

open Mixed144

def gates (cert : Certificate144) (d : ℕ) : Gate144 10 :=
  cert.stages ⟨d % 5, Nat.mod_lt d (by decide)⟩

theorem gates_periodic (cert : Certificate144) (m d : ℕ) :
    cert.gates (10*m+d) = cert.gates d := by
  unfold gates
  congr 1
  apply Fin.ext
  change (10*m+d) % 5 = d % 5
  omega

theorem step (cert : Certificate144) (d C : ℕ)
    (before : BoundsProfile 10 (Mixed144.rankAt cert.gates d)
      (fun i j => C * cert.up (d%10) i j) (fun i j => C * cert.down (d%10) i j)) :
    BoundsProfile 10 (Mixed144.rankAt cert.gates (d+1))
      (fun i j => C * cert.up (d%10+1) i j) (fun i j => C * cert.down (d%10+1) i j) := by
  let t : Fin 10 := ⟨d % 10, Nat.mod_lt d (by decide)⟩
  have T : (cert.gates d).StageTransfer
      (cert.up (d%10)) (cert.down (d%10)) (cert.up (d%10+1)) (cert.down (d%10+1)) := by
    have h : (d % 10) % 5 = d % 5 := by omega
    have ht : (cert.stages ⟨(d % 10) % 5, by omega⟩).StageTransfer
        (cert.up (d%10)) (cert.down (d%10)) (cert.up (d%10+1)) (cert.down (d%10+1)) :=
      cert.transfers t
    unfold gates
    simp only [← h]
    exact @ht
  exact T (Mixed144.rankAt cert.gates d) C (Mixed144.rankAt_le cert.gates d) before

theorem bounds_at_period (cert : Certificate144) (m : ℕ) :
    BoundsProfile 10 (Mixed144.rankAt cert.gates (10*m))
      (fun i j => sensitivityFactor144 ^ m * cert.up 0 i j)
      (fun i j => sensitivityFactor144 ^ m * cert.down 0 i j) := by
  induction m with
  | zero => simpa using bounds_base cert.gates cert.seedUp (by simpa using cert.seedDown)
  | succ m ih =>
    let C := sensitivityFactor144 ^ m
    have iterate (t : ℕ) (ht : t ≤ 10) :
        BoundsProfile 10 (Mixed144.rankAt cert.gates (10*m+t))
          (fun i j => C * cert.up t i j) (fun i j => C * cert.down t i j) := by
      induction t with
      | zero => simpa [C] using ih
      | succ t iH =>
        have hm : (10*m+t) % 10 = t := by omega
        have st := cert.step (10*m+t) C
        rw [hm] at st
        exact st (iH (by omega))
    have h := iterate 10 (by decide)
    rw [show 10*m+10 = 10*(m+1) by omega] at h
    apply h.mono
    · intro i j hij hj
      simpa [C, pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_left C (cert.resetUp i j hij hj)
    · intro i j hij hj
      simpa [C, pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_left C (cert.resetDown i j hij hj)

def prefactor (cert : Certificate144) : ℕ :=
  max (cert.up 0 0 0) ((Finset.range 10).sup (cert.down 0 0))

theorem sensitivity_upper (cert : Certificate144) (m : ℕ) :
    sensitivity (func cert.gates (10*m)) ≤ cert.prefactor * sensitivityFactor144 ^ m := by
  have hu : sensitivityFactor144 ^ m * cert.up 0 0 0 ≤ cert.prefactor * sensitivityFactor144 ^ m := by
    rw [Nat.mul_comm cert.prefactor]
    exact Nat.mul_le_mul_left _ (le_max_left _ _)
  have hd : ∀ j < 10, sensitivityFactor144 ^ m * cert.down 0 0 j ≤
      cert.prefactor * sensitivityFactor144 ^ m := by
    intro j hj
    have hb : cert.down 0 0 j ≤ (Finset.range 10).sup (cert.down 0 0) :=
      Finset.le_sup (f := cert.down 0 0) (Finset.mem_range.mpr hj)
    rw [Nat.mul_comm cert.prefactor]
    exact Nat.mul_le_mul_left _ (hb.trans (le_max_right _ _))
  exact BoundsProfile.sensitivity_le (cert.bounds_at_period m) (by decide)
    (Mixed144.rankAt_le cert.gates _) hu hd

theorem rows_at_period (cert : Certificate144) (m : ℕ) :
    blockFactor144 ^ m ≤ rowCount cert.gates (10*m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 10*(m+1) = 10*m+10 by omega, rowCount_shift _ _ _ (cert.gates_periodic m), pow_succ']
    exact Nat.mul_le_mul cert.rows ih

theorem sockets_at_period (cert : Certificate144) (m : ℕ) :
    2 ^ m ≤ socketCount cert.gates (10*m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 10*(m+1) = 10*m+10 by omega, socketCount_shift _ _ _ (cert.gates_periodic m), pow_succ']
    exact Nat.mul_le_mul cert.sockets ih

end Certificate144

/- The constant prefactor in a sensitivity bound is absorbed by the strict rate gap. -/
theorem gap_from_periodic_bounds144 (s bs : ℕ → ℕ) (C : ℕ)
    (hlower : ∀ m, 2 ^ m ≤ s m)
    (hupper : ∀ m, s m ≤ C * sensitivityFactor144 ^ m)
    (hblock : ∀ m, blockFactor144 ^ m ≤ bs m)
    (S : ℕ) :
    ∃ m, S ≤ s m ∧ (s m : ℝ) ^ (2.144 : ℝ) ≤ (bs m : ℝ) := by
  let r : ℝ := (sensitivityFactor144 : ℝ) ^ (268 : ℕ)
  let b : ℝ := (blockFactor144 : ℝ) ^ (125 : ℕ)
  have rpos : 0 < r := by dsimp [r, sensitivityFactor144, Numeric144.resetFactor]; positivity
  have hrb : r < b := by
    change (sensitivityFactor144 : ℝ) ^ (268 : ℕ) < (blockFactor144 : ℝ) ^ (125 : ℕ)
    exact_mod_cast strict_power_gap144
  have hratio : 1 < b / r := (one_lt_div rpos).mpr hrb
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ((C : ℝ) ^ (268 : ℕ)) hratio
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (S : ℝ) (show 1 < (2 : ℝ) by norm_num)
  let m := max M N
  have habsorb : (C : ℝ) ^ (268 : ℕ) ≤ (b / r) ^ m :=
    hM.le.trans (pow_le_pow_right₀ hratio.le (le_max_left _ _))
  have hv : (C : ℝ) ^ (268 : ℕ) * r ^ m ≤ b ^ m :=
    (le_div_iff₀ (pow_pos rpos m)).mp (by simpa only [div_pow] using habsorb)
  have hm : S ≤ s m := by
    have L : (S : ℝ) ≤ (2 : ℝ) ^ m :=
      hN.le.trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
    exact le_trans (by exact_mod_cast L) (hlower m)
  have hs : (s m : ℝ) ≤ (C : ℝ) * (sensitivityFactor144 : ℝ) ^ m := by
    exact_mod_cast hupper m
  have hb : (blockFactor144 : ℝ) ^ m ≤ (bs m : ℝ) := by exact_mod_cast hblock m
  have hp : (s m : ℝ) ^ (268 : ℕ) ≤ (bs m : ℝ) ^ (125 : ℕ) := by
    calc
      (s m : ℝ) ^ (268 : ℕ) ≤ ((C : ℝ) * (sensitivityFactor144 : ℝ) ^ m) ^ (268 : ℕ) := by
        gcongr
      _ = (C : ℝ) ^ (268 : ℕ) * r ^ m := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm m 268, pow_mul]
      _ ≤ b ^ m := hv
      _ = ((blockFactor144 : ℝ) ^ m) ^ (125 : ℕ) := by
        dsimp only [b]
        rw [← pow_mul, Nat.mul_comm 125 m, pow_mul]
      _ ≤ (bs m : ℝ) ^ (125 : ℕ) := by gcongr
  refine ⟨m, hm, ?_⟩
  have hsn : 0 ≤ (s m : ℝ) := Nat.cast_nonneg _
  have hbs : 0 ≤ (bs m : ℝ) := Nat.cast_nonneg _
  have h := Real.rpow_le_rpow (pow_nonneg hsn 268) hp
    (by norm_num : 0 ≤ ((125 : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast hbs (by decide : (125 : ℕ) ≠ 0)] at h
  have expEq : (2.144 : ℝ) = (268 : ℝ) * (125 : ℝ)⁻¹ := by norm_num
  rw [expEq]
  simpa only [← Real.rpow_natCast_mul hsn, Nat.cast_ofNat] using h

/- The campaign conclusion for exponent 2.144 follows from the verified
periodic sensitivity certificate and the mixed-gate block construction. -/
theorem achieve_of_certificate144 (cert : Certificate144) :
    SensitivityCampaign.AchievesExponent (2.144 : ℝ) := by
  intro ε εpos S hS
  let s := fun m => sensitivity (Mixed144.func cert.gates (10*m))
  let bs := fun m => blockSensitivity (Mixed144.func cert.gates (10*m))
  have sl : ∀ m, 2 ^ m ≤ s m := fun m =>
    (cert.sockets_at_period m).trans (Mixed144.func_sensitivity cert.gates (by decide) _)
  have bl : ∀ m, blockFactor144 ^ m ≤ bs m := fun m =>
    (cert.rows_at_period m).trans (Mixed144.func_blockSensitivity cert.gates (by decide) _)
  obtain ⟨m, hm, hx⟩ := gap_from_periodic_bounds144 s bs cert.prefactor sl cert.sensitivity_upper bl S
  let e := Fintype.equivFin (Mixed144.Coord cert.gates (10*m))
  let f := Lean214.reindex e (Mixed144.func cert.gates (10*m))
  have hs_eq : sensitivity f = s m := sensitivity_reindex _ _
  have hb_ge : bs m ≤ blockSensitivity f := blockSensitivity_reindex_ge _ _
  have hs : S ≤ sensitivity f := hs_eq.symm ▸ hm
  have hbase : 1 ≤ (sensitivity f : ℝ) := by exact_mod_cast (show 1 ≤ sensitivity f by omega)
  have hex : (sensitivity f : ℝ) ^ (2.144 : ℝ) ≤ (blockSensitivity f : ℝ) := by
    rw [hs_eq]
    exact hx.trans (by exact_mod_cast hb_ge)
  have hpow := (Real.rpow_le_rpow_of_exponent_le hbase (by linarith : 2.144 - ε ≤ (2.144 : ℝ))).trans hex
  exact ⟨_, f, by simpa [Lean214.sensitivity_campaign] using hs,
    by simpa [Lean214.sensitivity_campaign, Lean214.blockSensitivity_campaign] using hpow⟩

end

end Lean214

-- Source module: ProfileCount
namespace Lean214

open scoped BigOperators

noncomputable def childRanks {N k d : ℕ} (a : Arena N) (recipes : ℕ → Fin k → RowSpec)
    (x : Coord N (d + 1) → Bool) (v : Fin N) (b : Bool) : ℕ :=
  rankAt a recipes d (childInput x v b)

theorem rankAt_succ_eq {N k d : ℕ} (a : Arena N) (recipes : ℕ → Fin k → RowSpec)
    (x : Coord N (d + 1) → Bool) :
    rankAt a recipes (d + 1) x = gateRank a (recipes d) (childRanks a recipes x) := rfl

/- Flipping a tree coordinate affects exactly one child input. -/
theorem childRanks_flip {N k d : ℕ} (a : Arena N) (recipes : ℕ → Fin k → RowSpec)
    (x : Coord N (d + 1) → Bool) (w v : Fin N) (c b : Bool) (p : Coord N d) :
    childRanks a recipes (flip x {(coordSuccEquiv (N := N) (d := d)).symm ((w,c),p)}) v b =
      if v = w ∧ b = c then rankAt a recipes d (flip (childInput x v b) {p})
      else childRanks a recipes x v b := by
  unfold childRanks
  change rankAt a recipes d (childInput (flip x {(Fin.cons w p.1, Fin.cons c p.2)}) v b) = _
  rw [childInput_flip_singleton]
  split <;> rfl

/- Charge the coordinates of an event through a finite collection of local
event sets. Several charges may cover the same coordinate. -/
theorem card_le_sum_of_cover {I L : Type*} [DecidableEq I] (events : Finset I)
    (labels : Finset L) (charge : L → Finset I)
    (cover : ∀ p ∈ events, ∃ l ∈ labels, p ∈ charge l) :
    events.card ≤ ∑ l ∈ labels, (charge l).card := by
  have h : events ⊆ labels.biUnion charge := fun p hp => Finset.mem_biUnion.mpr (cover p hp)
  exact (Finset.card_le_card h).trans Finset.card_biUnion_le

/- Counting an event after assigning a cost set of leaf flips to each socket. -/
theorem card_le_socket_sum {N d : ℕ} (events : Finset (Coord N (d + 1)))
    (charge : (Fin N × Bool) → Finset (Coord N d))
    (cover : ∀ v b p, (coordSuccEquiv (N := N) (d := d)).symm ((v,b),p) ∈ events →
      p ∈ charge (v,b)) :
    events.card ≤ ∑ s : Fin N × Bool, (charge s).card := by
  let e := coordSuccEquiv (N := N) (d := d)
  let embed (s : Fin N × Bool) : Coord N d ↪ Coord N (d + 1) :=
    ⟨fun p => e.symm (s,p), fun p q h => congrArg Prod.snd (e.symm.injective h)⟩
  have h := card_le_sum_of_cover events Finset.univ (fun s => (charge s).map (embed s)) ?_
  · simpa only [Finset.card_map] using h
  · intro p hp
    rcases hEq : e p with ⟨⟨v,b⟩,q⟩
    have hp' : e.symm ((v,b),q) = p := by rw [← hEq]; exact e.symm_apply_apply _
    refine ⟨(v,b), Finset.mem_univ _, Finset.mem_map.mpr ?_⟩
    exact ⟨q, cover v b q (hp' ▸ hp), hp'⟩

end Lean214

-- Source module: Unary144
namespace Lean214.Unary144

open scoped Classical BigOperators

/- Unary predicates use positive thresholds, with the inactive input at rank zero. -/
structure Graph (V : Type) where
  out : V → Finset V
  loopless : ∀ v, v ∉ out v

def countAt {V : Type} (g : Graph V) (t : Nat) (r : V → Nat) (v : V) : Nat :=
  Transfer.failures (g.out v) t r

abbrev softCount {V : Type} (g : Graph V) (s : Spec) := countAt g s.soft

abbrev hardCount {V : Type} (g : Graph V) (s : Spec) := countAt g s.hard

def rowWins {V : Type} (g : Graph V) (s : Spec) (r : V → Nat) (v : V) : Prop :=
  hardCount g s r v = 0 ∧ softCount g s r v ≤ s.quota ∧
    s.target (softCount g s r v) ≤ r v

def levelWins {V : Type} (g : Graph V) (s : Spec) (r : V → Nat) : Prop :=
  ∃ v, rowWins g s r v

noncomputable def rank {V : Type} [Fintype V] {ko : Nat} (g : Graph V)
    (recipe : Fin ko → Spec) (r : V → Nat) : Nat :=
  ((Finset.univ : Finset (Fin ko)).filter (fun j => levelWins g (recipe j) r)).sup
    fun j => j.val + 1

structure Valid (ki : Nat) (s : Spec) : Prop where
  soft_pos : 0 < s.soft
  soft_le_hard : s.soft ≤ s.hard
  target_pos : ∀ d, d ≤ s.quota → 0 < s.target d
  target_le : ∀ d, d ≤ s.quota → s.target d ≤ ki
  target_mono : ∀ d e, d ≤ e → e ≤ s.quota → s.target d ≤ s.target e

structure Ordered (weak strong : Spec) : Prop where
  soft_anti : strong.soft ≤ weak.soft
  hard_anti : strong.hard ≤ weak.hard
  quota_anti : strong.quota ≤ weak.quota
  target : ∀ b m, b ≤ (if weak.soft < strong.hard then m else 0) → m ≤ strong.quota →
    weak.target b ≤ strong.target m

def Nested {V : Type} {ko : Nat} (g : Graph V) (recipe : Fin ko → Spec) : Prop :=
  ∀ (r : V → Nat) (i j : Fin ko), i ≤ j → levelWins g (recipe j) r → levelWins g (recipe i) r

theorem countAt_antitone {V : Type} (g : Graph V) {s t : Nat} (h : s ≤ t)
    (r : V → Nat) (v : V) : countAt g t r v ≤ countAt g s r v :=
  Transfer.failures_antitone_cutoff h

theorem countAt_eq_zero {V : Type} (g : Graph V) {t : Nat} {r : V → Nat} {v : V} :
    countAt g t r v = 0 ↔ ∀ w ∈ g.out v, r w < t := by
  unfold countAt Transfer.failures
  simp [Finset.card_eq_zero, Finset.filter_eq_empty_iff]

theorem countAt_congr {V : Type} (g : Graph V) (t : Nat) {x y : V → Nat} (v : V)
    (h : ∀ w ∈ g.out v, x w = y w) :
    countAt g t x v = countAt g t y v :=
  Transfer.failures_congr h

theorem countAt_update_self {V : Type} [DecidableEq V] (g : Graph V) (t : Nat)
    (r : V → Nat) (v : V) (a : Nat) :
    countAt g t (Function.update r v a) v = countAt g t r v := by
  apply countAt_congr
  intro w hw
  have hn : w ≠ v := by rintro rfl; exact g.loopless _ hw
  simp [Function.update_of_ne hn]

theorem rowWins_congr {V : Type} (g : Graph V) (s : Spec) {x y : V → Nat} (v : V)
    (hv : x v = y v) (h : ∀ w ∈ g.out v, x w = y w) :
    rowWins g s x v ↔ rowWins g s y v := by
  simp only [rowWins, countAt_congr g s.soft v h, countAt_congr g s.hard v h, hv]

theorem rowWins_update_self {V : Type} [DecidableEq V] (g : Graph V) (s : Spec)
    (r : V → Nat) (v : V) (a : Nat) :
    rowWins g s (Function.update r v a) v ↔
      hardCount g s r v = 0 ∧ softCount g s r v ≤ s.quota ∧
        s.target (softCount g s r v) ≤ a := by
  simp [rowWins, countAt_update_self]

theorem rowWins_update_of_no_arc {V : Type} [DecidableEq V] (g : Graph V) (s : Spec)
    (r : V → Nat) {v w : V} (a : Nat) (hne : v ≠ w) (h : w ∉ g.out v) :
    rowWins g s (Function.update r w a) v ↔ rowWins g s r v := by
  refine rowWins_congr g s v (Function.update_of_ne hne _ _) ?_
  intro u hu
  have hne' : u ≠ w := by rintro rfl; exact h hu
  exact Function.update_of_ne hne' _ _

theorem rowWins_of_ordered {V : Type} (g : Graph V) {weak strong : Spec}
    (h : Ordered weak strong) {r : V → Nat} {v : V}
    (win : rowWins g strong r v) : rowWins g weak r v := by
  obtain ⟨hard, count, target⟩ := win
  have hb : softCount g weak r v ≤ softCount g strong r v :=
    countAt_antitone g h.soft_anti r v
  have hc : softCount g weak r v ≤ (if weak.soft < strong.hard then softCount g strong r v else 0) := by
    split
    · exact hb
    · exact (countAt_antitone g (by omega) r v).trans hard.le
  exact ⟨Nat.eq_zero_of_le_zero ((countAt_antitone g h.hard_anti r v).trans hard.le),
    hb.trans (count.trans h.quota_anti), (h.target _ _ hc count).trans target⟩

theorem nested_of_ordered {V : Type} {ko : Nat} (g : Graph V) (recipe : Fin ko → Spec)
    (ordered : ∀ i j, i ≤ j → Ordered (recipe i) (recipe j)) : Nested g recipe :=
  fun _ i j h ⟨v, win⟩ => ⟨v, rowWins_of_ordered g (ordered i j h) win⟩

theorem rank_le {V : Type} [Fintype V] {ko : Nat} (g : Graph V)
    (recipe : Fin ko → Spec) (r : V → Nat) : rank g recipe r ≤ ko :=
  Finset.sup_le fun j _ => j.isLt

theorem le_rank_of_wins {V : Type} [Fintype V] {ko : Nat} (g : Graph V)
    (recipe : Fin ko → Spec) (r : V → Nat) (j : Fin ko) (h : levelWins g (recipe j) r) :
    j.val + 1 ≤ rank g recipe r :=
  Finset.le_sup (f := fun i : Fin ko => i.val + 1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

theorem rank_eq_zero_of_no_wins {V : Type} [Fintype V] {ko : Nat} (g : Graph V)
    (recipe : Fin ko → Spec) (r : V → Nat) (h : ∀ j, ¬ levelWins g (recipe j) r) :
    rank g recipe r = 0 :=
  Nat.eq_zero_of_le_zero (Finset.sup_le fun j hj => (h j (Finset.mem_filter.mp hj).2).elim)

theorem levelWins_iff_le_rank {V : Type} [Fintype V] {ko : Nat} (g : Graph V)
    (recipe : Fin ko → Spec) (hn : Nested g recipe) (r : V → Nat) (j : Fin ko) :
    levelWins g (recipe j) r ↔ j.val + 1 ≤ rank g recipe r := by
  refine ⟨le_rank_of_wins g recipe r j, fun high => ?_⟩
  by_contra low
  have bound : rank g recipe r ≤ j.val := by
    apply Finset.sup_le
    intro i hi
    exact lt_of_not_ge fun h => low (hn r j i h (Finset.mem_filter.mp hi).2)
  omega

theorem rank_zero {V : Type} [Fintype V] {ki ko : Nat} (g : Graph V)
    (recipe : Fin ko → Spec) (ok : ∀ j, Valid ki (recipe j)) :
    rank g recipe (fun _ => 0) = 0 := by
  apply rank_eq_zero_of_no_wins
  rintro j ⟨v, _, hq, ht⟩
  exact (Nat.not_le_of_lt ((ok j).target_pos _ hq)) ht

theorem rank_isolated {V : Type} [Fintype V] {ki ko : Nat} (g : Graph V)
    (recipe : Fin ko → Spec) (ok : ∀ j, Valid ki (recipe j)) (hk : 0 < ko)
    (v : V) (t : Nat) (ht : t = 0 ∨ t = ki) :
    rank g recipe (fun w => if w = v then t else 0) = if t = ki ∧ 0 < ki then ko else 0 := by
  classical
  by_cases h : t = ki ∧ 0 < ki
  · rw [if_pos h]
    refine le_antisymm (rank_le _ _ _) ?_
    let j : Fin ko := ⟨ko-1, by omega⟩
    have hj : j.val + 1 = ko := by dsimp [j]; omega
    apply hj.ge.trans (le_rank_of_wins _ _ _ j ?_)
    have hc (n : Nat) (hn : 0 < n) :
        countAt g n (fun w => if w = v then t else 0) v = 0 := by
      apply (countAt_eq_zero g).mpr
      intro w hw
      have ne : w ≠ v := by rintro rfl; exact g.loopless _ hw
      simp [ne, hn]
    refine ⟨v, ?_⟩
    have hs := hc (recipe j).soft (ok j).soft_pos
    have hh := hc (recipe j).hard ((ok j).soft_pos.trans_le (ok j).soft_le_hard)
    change countAt g (recipe j).hard _ v = 0 ∧ countAt g (recipe j).soft _ v ≤ _ ∧
      (recipe j).target (countAt g (recipe j).soft _ v) ≤ _
    rw [hh, hs]
    exact ⟨rfl, Nat.zero_le _, by simpa [h.1] using (ok j).target_le 0 (Nat.zero_le _)⟩
  · rw [if_neg h]
    have hz : t = 0 := by rcases ht with h0 | h0 <;> omega
    simp [hz, rank_zero g recipe ok]

def socketInput {V I : Type} (x : V × I → Bool) (v : V) (p : I) : Bool := x (v,p)

def socketRanks {V I : Type} (child : (I → Bool) → Nat) (x : V × I → Bool) (v : V) : Nat :=
  child (socketInput x v)

noncomputable def compose {V I : Type} [Fintype V] {ko : Nat} (g : Graph V)
    (recipe : Fin ko → Spec) (child : (I → Bool) → Nat) (x : V × I → Bool) : Nat :=
  rank g recipe (socketRanks child x)

theorem socketRanks_flip {V I : Type} [DecidableEq V] (child : (I → Bool) → Nat)
    (x : V × I → Bool) (v : V) (p : I) :
    socketRanks child (flip x {(v,p)}) =
      Function.update (socketRanks child x) v (child (flip (socketInput x v) {p})) := by
  funext w
  by_cases h : w = v
  · subst w
    rw [Function.update_self]
    unfold socketRanks
    congr 1
    funext q
    simp [flip, socketInput]
  · rw [Function.update_of_ne h]
    unfold socketRanks
    congr 1
    funext q
    simp [flip, socketInput, h]

theorem card_le_socket_sum {V I : Type} [Fintype V] (events : Finset (V × I))
    (charge : V → Finset I) (cover : ∀ v p, (v,p) ∈ events → p ∈ charge v) :
    events.card ≤ ∑ v : V, (charge v).card := by
  let embed (v : V) : I ↪ V × I := ⟨fun p => (v,p), fun p q h => congrArg Prod.snd h⟩
  have h := Lean214.card_le_sum_of_cover events Finset.univ (fun v => (charge v).map (embed v)) ?_
  · simpa only [Finset.card_map] using h
  · rintro ⟨v,p⟩ hp
    exact ⟨v, Finset.mem_univ _, Finset.mem_map.mpr ⟨p, cover v p hp, rfl⟩⟩

theorem profile_of_local {V I : Type} [Fintype V] [Fintype I] {ko : Nat} (g : Graph V)
    (recipe : Fin ko → Spec) (child : (I → Bool) → Nat) (up down : Nat → Nat → Nat)
    (hUp : ∀ (x : V × I → Bool) (i j : Fin ko), i ≤ j → ¬ levelWins g (recipe i) (socketRanks child x) →
      (rising (compose g recipe child) x j).card ≤ up i j)
    (hDown : ∀ (x : V × I → Bool) (i j : Fin ko), i ≤ j → rank g recipe (socketRanks child x) = j.val + 1 →
      (falling (compose g recipe child) x i).card ≤ down i j)
    : BoundsProfile ko (compose g recipe child) up down := by
  constructor
  · intro x i j hij hj hx
    exact hUp x ⟨i, hij.trans_lt hj⟩ ⟨j, hj⟩ hij
      (fun h => (Nat.not_le_of_lt hx) (le_rank_of_wins _ _ _ _ h))
  · intro x i j hij hj hx
    exact hDown x ⟨i, hij.trans_lt hj⟩ ⟨j, hj⟩ hij hx

end Lean214.Unary144

-- Source module: Growth144Unary
namespace Lean214

open scoped Classical

namespace Gate144

/- Treat a unary row as a row with one socket. -/
noncomputable def ofUnary {V : Type} [Fintype V] [Nonempty V] {k : ℕ}
    (g : Unary144.Graph V) (recipe : Fin k → Unary144.Spec)
    (hk : 0 < k) (valid : ∀ j, Unary144.Valid k (recipe j)) : Gate144 k where
  Row := V
  Socket := Unit
  rank := fun r => Unary144.rank g recipe (fun v => r v ())
  rank_le := fun r => Unary144.rank_le g recipe _
  rank_zero := Unary144.rank_zero g recipe valid
  rank_isolated := by
    intro v r h
    have hUnit : (∀ s : Unit, r s = k) ↔ r () = k :=
      ⟨fun f => f (), fun f s => by cases s; exact f⟩
    simpa [hk, hUnit] using Unary144.rank_isolated g recipe valid hk v (r ()) (h ())

theorem stageTransfer_ofUnary {V : Type} [Fintype V] [Nonempty V] {k : ℕ}
    (g : Unary144.Graph V) (recipe : Fin k → Unary144.Spec)
    (hk : 0 < k) (valid : ∀ j, Unary144.Valid k (recipe j))
    {up down up' down' : ℕ → ℕ → ℕ}
    (transfer : ∀ {I : Type} [Fintype I] (child : (I → Bool) → ℕ) (C : ℕ),
      (∀ x, child x ≤ k) →
      BoundsProfile k child (fun i j => C * up i j) (fun i j => C * down i j) →
      BoundsProfile k (Unary144.compose g recipe child)
        (fun i j => C * up' i j) (fun i j => C * down' i j)) :
    (ofUnary g recipe hk valid).StageTransfer up down up' down' := by
  intro I _ child C hchild before
  let e : V × I ≃ (V × Unit) × I :=
    { toFun := fun (v,i) => ((v,()),i)
      invFun := fun ((v,_),i) => (v,i)
      left_inv := by rintro ⟨v,i⟩; rfl
      right_inv := by rintro ⟨⟨v,⟨⟩⟩,i⟩; rfl }
  exact (transfer child C hchild before).reindex_rank e

end Gate144

end Lean214

-- Source module: Growth144Paired
namespace Lean214.Gate144

open scoped Classical

/- A paired gate has one socket selected by each Boolean value. -/
noncomputable def ofPaired {N k : ℕ} [Nonempty (Fin N)]
    (a : Paired144.Arena N) (recipe : Fin k → RowSpec)
    (hk : 0 < k) (valid : ∀ j, BlockValid (k := k) (recipe j)) : Gate144 k where
  Row := Fin N
  Socket := Bool
  rank := Paired144.gateRank a recipe
  rank_le := Paired144.gateRank_le a recipe
  rank_zero := Paired144.gateRank_zero a recipe valid
  rank_isolated := by
    intro v r h
    have hBool : (∀ b : Bool, r b = k) ↔ r false = k ∧ r true = k :=
      ⟨fun f => ⟨f _, f _⟩, fun f b => by cases b; exact f.1; exact f.2⟩
    simp only [hBool]
    have he : (fun (w : Fin N) s => if w = v then r s else 0) =
        (fun w s => @ite ℕ (w = v) (Classical.propDecidable _) (r s) 0) := by
      funext w s
      by_cases hw : w = v <;> simp [hw]
    rw [← he]
    exact Paired144.gateRank_isolated a recipe valid hk v r h

end Lean214.Gate144

-- Source module: Graph144PaleyBase
/-! The order-2659 graph and the properties used by the unary stage. -/
namespace Lean214.Graph144

abbrev Paley := ZMod 2659

def squareMask : Nat := 0x30af6610c6d3a8fa4fd31db4626a05229b011ce1bd0831de87e68322afd9b3b23835aefda95f06a8754cba6eb1bc49573b9153977fe0f3b23741596934b461b7e57fb08d2246000c76789940eec6326fc0d9db0e7172d20321b8300b9a798d84f4352cf898f179d4d40012eb15e130a7a481deec8d39d32ca08a20ced2ec7495468dd01430bf7a59a6e78ac7faeabe5a9497c13e3d388aaf02171e83a5a283045baf4c2d4970af16d4bcd0a25df3eba5a3e8717bf0aaee343837c16d6a582a8a01cae189a65a102f3d7f44e9d56d1c8b48cfbaefacb34634ec8847eda1af3785728b7ffd4d46170e6e0cb53d0de4e61a62ff3e27b3fb4b1718f2464fc09b39c88fd66e191cfff9dbb4ef201581279d2d369657d13b230f80116357623156dc27289a2cd51ea9f056a408a53e3b232640abb3e981e8473ef4278c77f26bb5fa9b9d247340da0ea349cf7990af2

private def paleyEdge (x y : Paley) : Prop := squareMask.testBit (y-x).val = true

private instance : DecidableRel paleyEdge :=
  fun x y => inferInstanceAs (Decidable (squareMask.testBit (y-x).val = true))

def paleyOut (x : Paley) : Finset Paley := Finset.univ.filter (paleyEdge x)

private theorem paleyGiven (x y : Paley) :
    y ∈ paleyOut x ↔ squareMask.testBit (y-x).val = true := by
  simp [paleyOut,paleyEdge]

theorem paleyOut_loopless (x : Paley) : x ∉ paleyOut x :=
  (SensitivityCampaign.paleyBounds paleyOut paleyGiven).1 x

theorem paleyOut_card (x : Paley) : (paleyOut x).card = 1329 :=
  (SensitivityCampaign.paleyBounds paleyOut paleyGiven).2.1 x

theorem paleyTournament (x y : Paley) (h : x ≠ y) :
    y ∈ paleyOut x ↔ x ∉ paleyOut y :=
  (SensitivityCampaign.paleyBounds paleyOut paleyGiven).2.2.1 x y h

theorem paleyRemoteMoments (H : Finset Paley) (h : H.card ≤ 3) :
    (Finset.univ.filter (fun v => ∀ w ∈ H, v ∈ paleyOut w)).card ≤
      (match H.card with | 0 => 2659 | 1 => 1329 | 2 => 664 | _ => 344) :=
  (SensitivityCampaign.paleyBounds paleyOut paleyGiven).2.2.2.1 H h

theorem paleyRemoteTriangle (H : Finset Paley) (h : H.card = 3)
    (hout : ∀ v ∈ H, (paleyOut v ∩ H).card ≤ 1) :
    (Finset.univ.filter (fun v => v ∉ H ∧ (paleyOut v ∩ H).card ≤ 1)).card ≤ 1352 :=
  (SensitivityCampaign.paleyBounds paleyOut paleyGiven).2.2.2.2 H h hout

end Lean214.Graph144

-- Source module: Packing
/-
The fixed-coordinate equivalence and the arc-cardinality argument below adapt
code copyright (c) 2026 OpenAI and Samuel Schlesinger, licensed under the
Apache License, Version 2.0. The source modules are FixedCoordinates.lean and
TournamentCounts.lean in CslibFrontier.Computability.QueryComplexity.
SensitivitySeparation.Internal, derived from OpenAI revision
adc7f1241b42e322a6451854ab7e4b4c146bf78a.
-/

/-! A first-moment packing bound on 401 groups and its directed-graph lift.
The fixed-coordinate equivalence and arc-counting calculation adapt the OpenAI /
cslib sensitivity-separation development (Apache 2.0). -/

set_option maxRecDepth 8192

namespace Lean214

open scoped BigOperators

section ArcCount
variable {V : Type*} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

def internalArcs (S : Finset V) : Finset (V × V) :=
  (S ×ˢ S).filter (fun p => R p.1 p.2)

theorem card_arcs (S : Finset V)
    (hasym : ∀ ⦃v w⦄, R v w → ¬ R w v)
    (htotal : ∀ ⦃v w⦄, v ≠ w → R v w ∨ R w v) :
    (internalArcs R S).card = S.card.choose 2 := by
  classical
  let U := internalArcs R S
  let W := (S ×ˢ S).filter fun p => R p.2 p.1
  have hd : Disjoint U W := Finset.disjoint_left.mpr fun _ hp hq =>
    hasym (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  have hu : U.disjUnion W hd = S.offDiag := by
    ext ⟨i, j⟩
    simp only [Finset.mem_disjUnion, U, W, internalArcs, Finset.mem_filter,
      Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨hi,hj⟩,h⟩ | ⟨⟨hi,hj⟩,h⟩)
      · exact ⟨hi,hj,fun he => by subst j; exact hasym h h⟩
      · exact ⟨hi,hj,fun he => by subst j; exact hasym h h⟩
    · exact fun ⟨hi,hj,hne⟩ => (htotal hne).imp (⟨⟨hi,hj⟩, ·⟩) (⟨⟨hi,hj⟩, ·⟩)
  have hs : U.card = W.card := Finset.card_equiv (Equiv.prodComm V V) fun p => by
    simp only [U, W, internalArcs, Finset.mem_filter, Finset.mem_product, Equiv.prodComm_apply]
    tauto
  have hc := congrArg Finset.card hu
  rw [Finset.card_disjUnion, ← hs, Finset.offDiag_card] at hc
  rw [Nat.choose_two_right, Nat.mul_sub_one]
  change U.card = _
  omega

theorem sum_outdegree (S : Finset V) :
    ∑ v ∈ S, (S.filter (R v)).card = (internalArcs R S).card := by
  simp only [internalArcs, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

end ArcCount

private noncomputable def fixedEquiv {α β : Type*} [DecidableEq α] (s : Finset α)
    (v : α → β) : {f : α → β // ∀ i ∈ s, f i = v i} ≃ ({i : α // i ∉ s} → β) where
  toFun f i := f.val i.val
  invFun f := ⟨fun i => if h : i ∈ s then v i else f ⟨i,h⟩, by
    intro i hi; simp [hi]⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · simp [hi, f.property i hi]
    · simp [hi]
  right_inv f := by funext i; simp [i.property]

private theorem card_fixed {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (s : Finset α) (v : α → β) [DecidablePred (fun f : α → β => ∀ i ∈ s, f i = v i)] :
    (Finset.univ.filter fun f : α → β => ∀ i ∈ s, f i = v i).card =
      Fintype.card β ^ (Fintype.card α - s.card) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (fixedEquiv s v),
    Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe]

abbrev Macro := Fin 401

/- A color is independently chosen for each unordered pair. For every 15 groups
and every assignment of target socket identities, some edge disagrees at its head. -/
private theorem head_label_exists {X : Type*} [Fintype X] [DecidableEq X] (cardX : Fintype.card X = 401) (head : Finset X → X)
    (head_mem : ∀ e : Finset X, e.card = 2 → head e ∈ e) :
    ∃ L : Finset X → Bool, ∀ (S : Finset X) (c : X → Bool),
      (∀ e ∈ S.powersetCard 2, L e = c (head e)) → S.card ≤ 14 := by
  classical
  letI : DecidableEq (Finset X → Bool) := Classical.decEq _
  let I := (Finset.univ : Finset X).powersetCard 15
  let E := Fintype.card (Finset X)
  let allLabels : Finset (Finset X → Bool) := Finset.univ
  let event (s : Finset X) (c : s → Bool) :=
    allLabels.filter fun L : Finset X → Bool =>
      ∀ e ∈ s.powersetCard 2, L e = (if h : head e ∈ s then c ⟨head e,h⟩ else false)
  let bad := I.biUnion fun s => Finset.univ.biUnion (event s)
  have hcount (s : Finset X) (hs : s ∈ I) (c : s → Bool) :
      (event s c).card = 2 ^ (E-105) := by
    have h15 := (Finset.mem_powersetCard.mp hs).2
    change (Finset.univ.filter _).card = _
    rw [card_fixed]
    simp only [Fintype.card_bool, Finset.card_powersetCard, h15]
    rfl
  have hbad : bad.card ≤ (Nat.choose 401) 15 * 2^15 * 2^(E-105) := by
    calc
      bad.card ≤ ∑ s ∈ I, (Finset.univ.biUnion (event s)).card := Finset.card_biUnion_le
      _ ≤ ∑ s ∈ I, ∑ _c : s → Bool, 2^(E-105) := by
        apply Finset.sum_le_sum; intro s hs
        exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ => (hcount s hs c).le)
      _ = ∑ _s ∈ I, 2^15 * 2^(E-105) := by
        apply Finset.sum_congr rfl; intro s hs
        simp [Fintype.card_fun, Fintype.card_coe, (Finset.mem_powersetCard.mp hs).2]
      _ = _ := by simp [I, cardX, Nat.mul_assoc]
  have hbase : (Nat.choose 401) 15 * 2^15 < 2^105 := by
    have hb := Nat.descFactorial_le_pow 401 15
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hb
    have hfac : (Nat.factorial 15) = 1307674368000 := by decide
    rw [hfac] at hb
    norm_num1 at hb ⊢
    omega
  have hE : 105 ≤ E := by
    change 105 ≤ Fintype.card (Finset X)
    rw [Fintype.card_finset, cardX]; decide
  have htotal : bad.card < allLabels.card := by
    apply hbad.trans_lt
    calc
      (Nat.choose 401) 15 * 2^15 * 2^(E-105) < 2^105 * 2^(E-105) :=
        Nat.mul_lt_mul_of_pos_right hbase (by positivity)
      _ = 2^E := by rw [← pow_add]; exact congrArg (fun e : Nat => 2^e) (show 105+(E-105)=E by omega)
      _ = _ := by simp [allLabels, E]
  obtain ⟨L,hLuniv,hL⟩ := Finset.exists_mem_notMem_of_card_lt_card htotal
  refine ⟨L,?_⟩
  intro S c hc
  by_contra! hlarge
  obtain ⟨s,hsub,h15⟩ := Finset.exists_subset_card_eq (show 15 ≤ S.card by omega)
  apply hL
  have hsI : s ∈ I := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h15⟩
  unfold bad
  rw [Finset.mem_biUnion]
  refine ⟨s, hsI, ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨fun x : s => c x,Finset.mem_univ _,?_⟩
  unfold event
  rw [Finset.mem_filter]
  refine And.intro hLuniv ?_
  intro e he
  obtain ⟨hes,he2⟩ := Finset.mem_powersetCard.mp he
  have hh := hes (head_mem e he2)
  simpa [hh] using hc e (Finset.mem_powersetCard.mpr ⟨hes.trans hsub,he2⟩)


theorem macro_label_exists (head : Finset Macro → Macro)
    (head_mem : ∀ e : Finset Macro, e.card = 2 → head e ∈ e) :
    ∃ L : Finset Macro → Bool, ∀ (S : Finset Macro) (c : Macro → Bool),
      (∀ e ∈ S.powersetCard 2, L e = c (head e)) → S.card ≤ 14 :=
  head_label_exists (Fintype.card_fin 401) head head_mem

/- A subset of at most b outgoing failures per vertex has a (2b+1)-fold
packing loss. The argument greedily takes a vertex with at most b incoming
failures on the current subset and discards its immediate neighborhood. -/
theorem directed_packing {V : Type*} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
    (K b : Nat) (S : Finset V)
    (out : ∀ v ∈ S, (S.filter (R v)).card ≤ b)
    (ind : ∀ I ⊆ S, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ R x y) → I.card ≤ K) :
    S.card ≤ K * (2*b+1) := by
  classical
  induction K generalizing S with
  | zero =>
    by_contra! h
    have hpos : 0 < S.card := by simpa using h
    obtain ⟨v,hv⟩ := Finset.card_pos.mp hpos
    have H := ind {v} (Finset.singleton_subset_iff.mpr hv) (by simp)
    simp at H
  | succ K ih =>
    by_cases hn : S.Nonempty
    · have transposed :
          ∑ v ∈ S, (S.filter fun x => R x v).card = ∑ v ∈ S, (S.filter (R v)).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_comm
      have hinc : ∃ v ∈ S, (S.filter fun x => R x v).card ≤ b := by
        by_contra! hh
        have hl := Finset.sum_lt_sum_of_nonempty hn hh
        have hu := Finset.sum_le_sum out
        omega
      obtain ⟨v,hv,hin⟩ := hinc
      let D := insert v (S.filter (R v) ∪ S.filter (fun u => R u v))
      let T := S \ D
      have hTS : T ⊆ S := Finset.sdiff_subset
      have quiet {x : V} (hx : x ∈ T) : x ≠ v ∧ ¬ R v x ∧ ¬ R x v := by
        have h := (Finset.mem_sdiff.mp hx).2
        have hxS := hTS hx
        simpa [D, hxS] using h
      have hnot : v ∉ T := fun hvT => (quiet hvT).1 rfl
      have hTI (I : Finset V) (hi : I ⊆ T) (indI : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ R x y) :
          I.card ≤ K := by
        have hI : v ∉ I := fun hvI => hnot (hi hvI)
        have hcap := ind (insert v I) (Finset.insert_subset hv (hi.trans hTS)) (by
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with hxx|hxi <;> rcases Finset.mem_insert.mp hy with hyy|hyi
          · exact (hxy (hxx.trans hyy.symm)).elim
          · subst x; exact (quiet (hi hyi)).2.1
          · subst y; exact (quiet (hi hxi)).2.2
          · exact indI _ hxi _ hyi hxy)
        rw [Finset.card_insert_of_notMem hI] at hcap
        omega
      have ht := ih T (fun x hx => (Finset.card_le_card (Finset.filter_subset_filter _ hTS)).trans
        (out x (hTS hx))) hTI
      have hD : D.card ≤ 2*b+1 :=
        (Finset.card_insert_le _ _).trans (by
          have hU := Finset.card_union_le (S.filter (R v)) (S.filter fun x => R x v)
          have ho := out v hv
          omega)
      have htotal : S.card ≤ T.card+D.card := Finset.card_le_card_sdiff_add_card
      rw [Nat.succ_mul]
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]


abbrev Physical := Fin 6015
abbrev Fiber := Fin 15

/- Half-circle tournament in the natural ordering of an odd-sized fiber. -/
def halfArc {n : Nat} (d : Nat) (x y : Fin n) : Prop :=
  (x.val < y.val ∧ y.val-x.val ≤ d) ∨ (y.val < x.val ∧ d < x.val-y.val)

instance {n d} (x y : Fin n) : Decidable (halfArc d x y) := by unfold halfArc; infer_instance

theorem halfArc_asymm {n d} {x y : Fin n} (h : halfArc d x y) : ¬halfArc d y x := by
  unfold halfArc at *; omega

theorem halfArc_total {n d} {x y : Fin n} (h : x ≠ y) : halfArc d x y ∨ halfArc d y x := by
  have hne : x.val ≠ y.val := fun hx => h (Fin.ext hx)
  unfold halfArc; omega

theorem halfArc_irrefl {n d} (x : Fin n) : ¬halfArc d x x := by simp [halfArc]

noncomputable def macroHead (e : Finset Macro) : Macro := by
  classical
  exact if h : ∃ z ∈ e, ∀ u ∈ e, u ≠ z → halfArc 200 u z then h.choose else 0

theorem macroHead_pair {x y : Macro} (h : halfArc 200 x y) : macroHead {x,y} = y := by
  classical
  have hx : x ≠ y := by rintro rfl; exact halfArc_irrefl _ h
  have H : ∃ z ∈ ({x,y} : Finset Macro), ∀ u ∈ ({x,y} : Finset Macro), u ≠ z → halfArc 200 u z := by
    refine ⟨y,by simp,?_⟩
    intro z hz hn; simp at hz; rcases hz with rfl|rfl
    · exact h
    · contradiction
  rw [macroHead, dif_pos H]
  rcases Finset.mem_insert.mp H.choose_spec.1 with he | he
  · have ht := H.choose_spec.2 y (by simp) (fun k => hx.symm (k.trans he))
    rw [he] at ht; exact (halfArc_asymm h ht).elim
  · exact Finset.mem_singleton.mp he

theorem macroHead_mem (e : Finset Macro) (he : e.card = 2) : macroHead e ∈ e := by
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp he
  rcases halfArc_total (d:=200) hxy with h|h
  · rw [macroHead_pair h]; simp
  · rw [Finset.pair_comm x y,macroHead_pair h]; simp

noncomputable def packingLabel : Finset Macro → Bool :=
  Classical.choose (macro_label_exists macroHead macroHead_mem)

theorem packingLabel_bound (S : Finset Macro) (c : Macro → Bool)
    (quiet : ∀ x ∈ S, ∀ y ∈ S, halfArc 200 x y → packingLabel {x,y} = c y) : S.card ≤ 14 := by
  apply (Classical.choose_spec (macro_label_exists macroHead macroHead_mem)) S c
  intro e he
  obtain ⟨hes,hecard⟩ := Finset.mem_powersetCard.mp he
  obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp hecard
  have hx : x ∈ S := hes (by simp)
  have hy : y ∈ S := hes (by simp)
  rcases halfArc_total (d:=200) hxy with h|h
  · rw [macroHead_pair h]; exact quiet x hx y hy h
  · rw [Finset.pair_comm x y, macroHead_pair h]; exact quiet y hy x hx h

def rowEquiv : Macro × Fiber ≃ Physical := finProdFinEquiv
def rowMacro (v : Physical) : Macro := (rowEquiv.symm v).1
def rowFiber (v : Physical) : Fiber := (rowEquiv.symm v).2
def outerNeighbors (v : Physical) : Finset (Macro × Fiber) :=
  (Finset.univ.filter (halfArc 200 (rowMacro v))) ×ˢ Finset.univ
def innerNeighbors (v : Physical) : Finset (Macro × Fiber) :=
  {rowMacro v} ×ˢ (Finset.univ.filter (halfArc 7 (rowFiber v)))
noncomputable def arena401 : Arena 6015 where
  arrows v := (outerNeighbors v ∪ innerNeighbors v).map rowEquiv.toEmbedding
  selector v w := if rowMacro v = rowMacro w then none else some (packingLabel {rowMacro v,rowMacro w})
  loopless v := by
    intro h
    rcases Finset.mem_union.mp (Finset.mem_map_equiv.mp h) with ho|hi
    · exact halfArc_irrefl _ (Finset.mem_filter.mp (Finset.mem_product.mp ho).1).2
    · exact halfArc_irrefl _ (Finset.mem_filter.mp (Finset.mem_product.mp hi).2).2

theorem arena401_arc (v w : Physical) : w ∈ arena401.arrows v ↔
    halfArc 200 (rowMacro v) (rowMacro w) ∨
      rowMacro w = rowMacro v ∧ halfArc 7 (rowFiber v) (rowFiber w) := by
  constructor
  · intro hm
    rcases Finset.mem_union.mp (Finset.mem_map_equiv.mp hm) with ho|hi
    · exact Or.inl (Finset.mem_filter.mp (Finset.mem_product.mp ho).1).2
    · obtain ⟨he,hf⟩ := Finset.mem_product.mp hi
      exact Or.inr ⟨Finset.mem_singleton.mp he,(Finset.mem_filter.mp hf).2⟩
  · intro h
    apply Finset.mem_map_equiv.mpr
    apply Finset.mem_union.mpr
    rcases h with ho|⟨he,hf⟩
    · exact Or.inl (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho⟩,Finset.mem_univ _⟩)
    · exact Or.inr (Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr he,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩⟩)

theorem arena401_asymm {v w : Physical} (h : w ∈ arena401.arrows v) : v ∉ arena401.arrows w := by
  rw [arena401_arc] at *
  rintro (hra | ⟨he,hr⟩) <;> rcases h with h | ⟨he',h'⟩
  · exact halfArc_asymm h hra
  · rw [he'] at hra; exact halfArc_irrefl _ hra
  · rw [he] at h; exact halfArc_irrefl _ h
  · exact halfArc_asymm h' hr

theorem arena401_total {v w : Physical} (h : v ≠ w) :
    w ∈ arena401.arrows v ∨ v ∈ arena401.arrows w := by
  rw [arena401_arc, arena401_arc]
  by_cases hm : rowMacro v = rowMacro w
  · have hf : rowFiber v ≠ rowFiber w := by
      intro he; apply h; apply rowEquiv.symm.injective; exact Prod.ext hm he
    rcases halfArc_total (d:=7) hf with h|h
    · exact Or.inl (Or.inr ⟨hm.symm,h⟩)
    · exact Or.inr (Or.inr ⟨hm,h⟩)
  · rcases halfArc_total (d:=200) hm with h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)

theorem halfArc_card {d : Nat} (v : Fin (2*d+1)) :
    (Finset.univ.filter (halfArc d v)).card = d := by
  let f : Fin d → Fin (2*d+1) := fun t => ⟨(v.val+t.val+1) % (2*d+1), Nat.mod_lt _ (by omega)⟩
  have hval (x : Nat) (hx : x < 2*(2*d+1)) :
      x % (2*d+1) = (if x < 2*d+1 then x else x-(2*d+1)) := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega : 2*d+1 ≤ x), Nat.mod_eq_of_lt (by omega)]
  have hf (t : Fin d) : (f t).val =
      if v.val+t.val+1 < 2*d+1 then v.val+t.val+1 else v.val+t.val+1-(2*d+1) :=
    hval _ (by omega)
  have finj : Function.Injective f := by
    intro t u he
    have hv := congrArg Fin.val he
    rw [hf,hf] at hv
    split_ifs at hv <;> apply Fin.ext <;> omega
  have hr : (Finset.univ.filter (halfArc d v)) = Finset.univ.image f := by
    ext u
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,exists_true_left]
    constructor
    · rintro (⟨hu,hb⟩|⟨hu,hb⟩)
      · refine ⟨⟨u.val-v.val-1,by omega⟩,?_⟩
        apply Fin.ext; rw [hf]; split_ifs <;> simp_all <;> omega
      · refine ⟨⟨2*d+u.val-v.val,by omega⟩,?_⟩
        apply Fin.ext; rw [hf]; split_ifs <;> simp_all <;> omega
    · rintro ⟨t,rfl⟩; unfold halfArc; rw [hf]; split_ifs <;> omega
  rw [hr, Finset.card_image_of_injective _ finj, Finset.card_univ, Fintype.card_fin]

theorem arena401_slots (v : Physical) :
    (arena401.arrows v).card + ((arena401.arrows v).filter fun w => arena401.selector v w = none).card ≤ 3014 := by
  classical
  have ho : (outerNeighbors v).card = 3000 := by
    simp [outerNeighbors, halfArc_card (d:=200), Fiber]
  have hi : (innerNeighbors v).card = 7 := by
    simp [innerNeighbors, halfArc_card (d:=7)]
  have hd : (arena401.arrows v).card ≤ 3007 := by
    change ((outerNeighbors v ∪ innerNeighbors v).map _).card ≤ 3007
    rw [Finset.card_map]; have H := Finset.card_union_le (outerNeighbors v) (innerNeighbors v); omega
  have hm : ((arena401.arrows v).filter fun w => arena401.selector v w = none) ⊆
      (innerNeighbors v).map rowEquiv.toEmbedding := by
    intro w hw
    obtain ⟨hmem,hsel⟩ := Finset.mem_filter.mp hw
    have hsame : rowMacro v = rowMacro w := by
      by_contra hn
      simp [arena401, hn] at hsel
    rw [arena401_arc] at hmem
    rcases hmem with h | ⟨_,h⟩
    · rw [hsame] at h; exact (halfArc_irrefl _ h).elim
    · exact Finset.mem_map_equiv.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_singleton.mpr hsame.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
  have hb := Finset.card_le_card hm
  rw [Finset.card_map,hi] at hb
  omega


private theorem chosen_quiet {r : Bool → Nat} {g : Nat} (hi : g ≤ max (r false) (r true))
    {a : Bool} (ha : r a < g) : a = (if g ≤ r false then true else false) := by
  cases a <;> split_ifs <;> simp_all <;> omega

/- Every active row on a low-failure prefix can contribute at most once to a
coherent class. The OR on internal arrows prevents two representatives in one
group; the one selected socket on a cross arrow fixes the quiet sign. -/
theorem arena401_pack (s : RowSpec) (r : Physical → Bool → Nat) (S : Finset Physical) (b : Nat)
    (active : ∀ x ∈ S, s.guard ≤ max (r x false) (r x true))
    (low : ∀ x ∈ S, failCount arena401 s r x ≤ b) :
    S.card ≤ 14 * (2*b+1) := by
  classical
  let R (v w : Physical) := w ∈ arena401.arrows v ∧ s.guard ≤ readGuard (arena401.selector v w) (r w)
  apply directed_packing R 14 b S
  · intro v hv
    apply (Finset.card_le_card ?_).trans (low v hv)
    intro w hw
    exact Finset.mem_filter.mpr (Finset.mem_filter.mp hw).2
  intro I hI nonconflict
  have hinj : Set.InjOn rowMacro (I : Set Physical) := by
    intro x hx y hy he
    by_contra hn
    rcases arena401_total hn with h|h
    · apply nonconflict x hx y hy hn
      exact ⟨h,by simpa [arena401,he,readGuard] using active y (hI hy)⟩
    · apply nonconflict y hy x hx (Ne.symm hn)
      exact ⟨h,by simpa [arena401,he,readGuard] using active x (hI hx)⟩
  let G := I.image rowMacro
  let rep (g : Macro) := if hg : g ∈ G then (Finset.mem_image.mp hg).choose else (0 : Physical)
  have rep_val {g : Macro} (hg : g ∈ G) : rep g ∈ I ∧ rowMacro (rep g) = g := by
    simp only [rep,dif_pos hg]; exact (Finset.mem_image.mp hg).choose_spec
  let c (g : Macro) := if s.guard ≤ r (rep g) false then true else false
  have bound := packingLabel_bound G c (by
    intro x hx y hy hxy
    have rx := rep_val hx
    have ry := rep_val hy
    have ne : x ≠ y := by rintro rfl; exact halfArc_irrefl _ hxy
    have rne : rep x ≠ rep y := by intro eq; exact ne (rx.2.symm.trans ((congrArg rowMacro eq).trans ry.2))
    have har : rep y ∈ arena401.arrows (rep x) :=
      (arena401_arc _ _).mpr (Or.inl (by simpa [rx.2,ry.2] using hxy))
    have no := nonconflict (rep x) rx.1 (rep y) ry.1 rne
    have hquiet : r (rep y) (packingLabel {x,y}) < s.guard := by
      by_contra! hf
      apply no
      refine ⟨har,?_⟩
      simpa [arena401,rx.2,ry.2,ne,readGuard] using hf
    exact chosen_quiet (active (rep y) (hI ry.1)) hquiet)
  simpa only [G, Finset.card_image_of_injOn hinj] using bound

end Lean214

-- Source module: Paired144Arena
namespace Lean214.Paired144

open Graph144

section Physical
variable {G d : Nat} [NeZero G]

abbrev Rows (G d : Nat) := Fin (G * (2*d+1))

def rowEquiv : (ZMod G × Fin (2*d+1)) ≃ Rows G d :=
  (Equiv.prodCongr (ZMod.finEquiv G).toEquiv.symm (Equiv.refl _)).trans finProdFinEquiv

def rowGroup (v : Rows G d) : ZMod G := ((rowEquiv (G:=G) (d:=d)).symm v).1

def fiber (v : Rows G d) : Fin (2*d+1) := ((rowEquiv (G:=G) (d:=d)).symm v).2

def inner (v : Rows G d) : Finset (Rows G d × Bool) :=
  (({rowGroup v} ×ˢ Finset.univ.filter (halfArc d (fiber v))).map
    (rowEquiv (G:=G) (d:=d)).toEmbedding) ×ˢ Finset.univ

/- The external guard reads the socket indexed by the edge label. -/
def outer (g : Signed G) (v : Rows G d) : Finset (Rows G d × Bool) :=
  ((g.arrows (rowGroup v)) ×ˢ (Finset.univ : Finset (Fin (2*d+1)))).map
    ⟨fun w => (rowEquiv w, (g.label (w.1 - rowGroup v)).getD false),
      fun _ _ h => rowEquiv.injective (congrArg Prod.fst h)⟩

@[simp] theorem mem_inner {v w : Rows G d} {b : Bool} :
    (w,b) ∈ inner v ↔ rowGroup w = rowGroup v ∧ halfArc d (fiber v) (fiber w) := by
  simp only [inner, Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_map_equiv,
    Finset.mem_singleton, rowGroup, fiber]
  exact and_congr_right fun _ => ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

@[simp] theorem mem_outer {g : Signed G} {v w : Rows G d} {b : Bool} :
    (w,b) ∈ outer g v ↔ g.label (rowGroup w - rowGroup v) = some b := by
  let p := (rowEquiv (G:=G) (d:=d)).symm w
  have hrow : rowEquiv p = w := Equiv.apply_symm_apply _ _
  constructor
  · intro h
    obtain ⟨u,hu,he⟩ := Finset.mem_map.mp h
    have hp : u = p := rowEquiv.injective ((congrArg Prod.fst he).trans hrow.symm)
    subst u
    have hb : (g.label (p.1 - rowGroup v)).getD false = b := congrArg Prod.snd he
    have hs : (g.label (p.1 - rowGroup v)).isSome = true := g.mem_arrows.mp (Finset.mem_product.mp hu).1
    cases h : g.label (p.1 - rowGroup v) with
    | none => simp [h] at hs
    | some t =>
      change g.label (p.1 - rowGroup v) = _
      rw [h]
      simp only [h, Option.getD_some] at hb
      cases t <;> cases b <;> simp_all
  · intro h
    change g.label (p.1 - rowGroup v) = some b at h
    apply Finset.mem_map.mpr
    refine ⟨p, Finset.mem_product.mpr ⟨g.mem_arrows.mpr (by simp [h]), Finset.mem_univ _⟩, ?_⟩
    exact Prod.ext hrow (by
      change (g.label (p.1 - rowGroup v)).getD false = b
      simp [h])

def arena (g : Signed G) : Arena (G*(2*d+1)) where
  slots v := outer g v ∪ inner v
  loopless v b := by simp [g.label_zero, halfArc_irrefl]

@[simp] theorem mem_slots {g : Signed G} {v w : Rows G d} {b : Bool} :
    (w,b) ∈ (arena g).slots v ↔
      g.label (rowGroup w - rowGroup v) = some b ∨
        rowGroup w = rowGroup v ∧ halfArc d (fiber v) (fiber w) := by
  simp [arena]

theorem mem_arena_arrows {g : Signed G} {v w : Rows G d} :
    w ∈ arrows (arena g) v ↔
      rowGroup w ∈ g.arrows (rowGroup v) ∨
        rowGroup w = rowGroup v ∧ halfArc d (fiber v) (fiber w) := by
  rw [mem_arrows]
  simp only [mem_slots, Signed.mem_arrows]
  constructor
  · rintro ⟨b,h|h⟩
    · exact Or.inl (by simp [h])
    · exact Or.inr h
  · rintro (h|h)
    · cases h : g.label (rowGroup w - rowGroup v) with
      | none => simp_all
      | some b => exact ⟨b,Or.inl rfl⟩
    · exact ⟨false,Or.inr h⟩

theorem arena_arrows_total {g : Signed G} {v w : Rows G d} (h : v ≠ w) :
    w ∈ arrows (arena g) v ∨ v ∈ arrows (arena g) w := by
  rw [mem_arena_arrows, mem_arena_arrows]
  by_cases eq : rowGroup v = rowGroup w
  · have hf : fiber v ≠ fiber w := by
      intro hf; exact h (rowEquiv.symm.injective (Prod.ext eq hf))
    rcases halfArc_total (d:=d) hf with ha|ha
    · exact Or.inl (Or.inr ⟨eq.symm, ha⟩)
    · exact Or.inr (Or.inr ⟨eq, ha⟩)
  · rcases g.arrows_total eq with h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)

theorem arena_arrows_asymm {g : Signed G} {v w : Rows G d}
    (h : w ∈ arrows (arena g) v) : v ∉ arrows (arena g) w := by
  rw [mem_arena_arrows] at h ⊢
  rintro (h'|⟨h',a'⟩)
  · rcases h with h | ⟨he,_⟩
    · exact g.arrows_asymm h h'
    · rw [he] at h'; exact g.arrows_irrefl _ h'
  · rcases h with h | ⟨_,a⟩
    · rw [h'] at h; exact g.arrows_irrefl _ h
    · exact halfArc_asymm a a'

theorem arena_slots_card (g : Signed G) (v : Rows G d) :
    ((arena g).slots v).card = (G-1)/2 * (2*d+1) + 2*d := by
  change (outer g v ∪ inner v).card = _
  have dis : Disjoint (outer g v) (inner v) := by
    rw [Finset.disjoint_left]
    rintro ⟨w,b⟩ hw hi
    have he := (mem_inner.mp hi).1
    have hz := mem_outer.mp hw
    simp [he,g.label_zero] at hz
  rw [Finset.card_union_of_disjoint dis]
  simp [outer, inner, g.degree, halfArc_card, Nat.mul_comm]

end Physical

end Lean214.Paired144

-- Source module: Paired144Recipes
namespace Lean214.Paired144

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private abbrev ent (t : Fin 5) (i : Fin 10) := Numeric144.entries t.val i

def recipe (t : Nat) (i : Fin 10) : RowSpec := (Numeric144.entries t i).toRowSpec

theorem recipe_mod (t : Nat) : recipe (t % 5) = recipe t := by
  funext i
  simp only [recipe, Numeric144.entries, Nat.mod_mod]

private theorem sizes : ∀ t : Fin 5, t.val ≠ 0 → ∀ i : Fin 10,
    (ent t i).lower.size ≤ 5 ∧ (ent t i).upper.size ≤ 5 ∧
    (ent t i).lo 0 < 10 ∧ (ent t i).hi 0 < 10 := by decide +kernel

private theorem rowFacts : ∀ t : Fin 5, t.val ≠ 0 → ∀ (i : Fin 10) (d : Fin 5),
    let e := ent t i
    e.lo d ≤ e.lo (d.val+1) ∧ e.hi d ≤ e.hi (d.val+1) ∧
      e.guard ≤ e.lo d ∧ e.lo d ≤ e.hi d := by decide +kernel

private theorem stepFacts : ∀ t : Fin 5, t.val ≠ 0 → ∀ i : Fin 9,
    let a := ent t i.castSucc
    let c := ent t i.succ
    c.guard ≤ a.guard ∧ c.quota ≤ a.quota ∧
    ∀ d : Fin 5, a.lo d ≤ c.lo d ∧ a.hi d ≤ c.hi d := by decide +kernel

private theorem lo_after (e : Numeric.Entry) {d : Nat} (h : e.lower.size ≤ d) :
    e.lo d = 22 := dif_neg (Nat.not_lt.mpr h)

private theorem hi_after (e : Numeric.Entry) {d : Nat} (h : e.upper.size ≤ d) :
    e.hi d = 22 := dif_neg (Nat.not_lt.mpr h)

private theorem quota_lt (t : Fin 5) (ht : t.val ≠ 0) (i : Fin 10) : (ent t i).quota < 5 := by
  have hh := (sizes t ht i).1
  change (ent t i).lower.size - 1 < 5
  omega

private theorem grade_mono (t : Fin 5) (ht : t.val ≠ 0) (i : Fin 10) :
    Monotone (ent t i).lo ∧ Monotone (ent t i).hi := by
  have along (d : Nat) : (ent t i).lo d ≤ (ent t i).lo (d+1) ∧
      (ent t i).hi d ≤ (ent t i).hi (d+1) := by
    by_cases h : d < 5
    · exact ⟨(rowFacts t ht i ⟨d,h⟩).1,(rowFacts t ht i ⟨d,h⟩).2.1⟩
    · have h1 : (ent t i).lower.size ≤ d := (sizes t ht i).1.trans (by omega)
      have h2 : (ent t i).upper.size ≤ d := (sizes t ht i).2.1.trans (by omega)
      rw [lo_after _ h1, lo_after _ (h1.trans (Nat.le_succ _)),
        hi_after _ h2, hi_after _ (h2.trans (Nat.le_succ _))]
      exact ⟨le_rfl,le_rfl⟩
  exact ⟨monotone_nat_of_le_succ fun d => (along d).1,
         monotone_nat_of_le_succ fun d => (along d).2⟩

theorem recipe_valid (d : Nat) (hd : d % 5 ≠ 0) (i : Fin 10) :
    BlockValid (k := 10) (recipe d i) := by
  let t : Fin 5 := ⟨d%5, Nat.mod_lt _ (by decide)⟩
  rw [← recipe_mod d]
  exact ⟨Nat.zero_lt_succ _, fun _ _ => Nat.zero_lt_succ _,
    (sizes t hd i).2.2.1, (sizes t hd i).2.2.2⟩

theorem recipe_regular (d : Nat) (hd : d % 5 ≠ 0) (i : Fin 10) :
    Transfer.Regular (recipe d i) := by
  let t : Fin 5 := ⟨d%5,Nat.mod_lt _ (by decide)⟩
  rw [← recipe_mod d]
  refine ⟨fun x y h => Nat.succ_le_succ ((grade_mono t hd i).1 h),
    fun x y h => Nat.succ_le_succ ((grade_mono t hd i).2 h),?_,?_⟩
  · intro e he
    exact Nat.succ_le_succ (rowFacts t hd i ⟨e,he.trans_lt (quota_lt t hd i)⟩).2.2.2
  · intro e he
    exact Nat.succ_le_succ (rowFacts t hd i ⟨e,he.trans_lt (quota_lt t hd i)⟩).2.2.1

theorem recipe_ordered (d : Nat) (hd : d % 5 ≠ 0) : RecipeOrdered (recipe d) := by
  let t : Fin 5 := ⟨d%5,Nat.mod_lt _ (by decide)⟩
  rw [← recipe_mod d]
  have mg : Antitone (fun i => (ent t i).guard) :=
    Fin.antitone_iff_succ_le.mpr fun i => (stepFacts t hd i).1
  have mq : Antitone (fun i => (ent t i).quota) :=
    Fin.antitone_iff_succ_le.mpr fun i => (stepFacts t hd i).2.1
  have ml (e : Fin 5) : Monotone (fun i => (ent t i).lo e) :=
    Fin.monotone_iff_le_succ.mpr fun i => ((stepFacts t hd i).2.2 e).1
  have mu (e : Fin 5) : Monotone (fun i => (ent t i).hi e) :=
    Fin.monotone_iff_le_succ.mpr fun i => ((stepFacts t hd i).2.2 e).2
  refine ⟨fun i j h => Nat.succ_le_succ (mg h), fun i j h => mq h, ?_, ?_⟩
  · intro i j hij x y hxy hy
    exact Nat.succ_le_succ (((grade_mono t hd i).1 hxy).trans
      (ml ⟨y,hy.trans_lt (quota_lt t hd j)⟩ hij))
  · intro i j hij x y hxy hy
    exact Nat.succ_le_succ (((grade_mono t hd i).2 hxy).trans
      (mu ⟨y,hy.trans_lt (quota_lt t hd j)⟩ hij))

theorem recipe_nested {N : Nat} (a : Arena N) (d : Nat) (hd : d % 5 ≠ 0) :
    LevelsNested a (recipe d) := levelsNested_of_ordered a _ (recipe_ordered d hd)

theorem recipe_entries (d : Nat) (hd : d % 5 ≠ 0) (i j : Fin 10) (hij : i ≤ j) :
    Transfer.OrderedEntries (recipe d i) (recipe d j) := by
  let h := recipe_ordered d hd
  exact ⟨h.guard_anti _ _ hij,h.quota_anti _ _ hij,
    fun e he => h.lower_mono _ _ hij e e le_rfl he,
    fun e he => h.upper_mono _ _ hij e e le_rfl he⟩

end Lean214.Paired144

-- Source module: Unary144LossData
namespace Lean214.Unary144

/- Look up a crossing bound at positive physical thresholds. An out-of-range
threshold yields no crossing. -/
theorem lossIntervals_nonempty {ko : Nat} {i j : Fin ko} (h : i ≤ j) :
    (lossIntervals i j).Nonempty :=
  ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, h, le_rfl⟩⟩

/- Minimize over rank intervals contained in the outer interval. -/
def loss {ko : Nat} (k D : Nat) (up down : Nat → Nat → Nat)
    (recipe : Fin ko → Spec) (i j : Fin ko) : Nat :=
  if h : i ≤ j then (lossIntervals i j).inf' (lossIntervals_nonempty h)
    (fun (a,b) => lossRaw k D up down (recipe a) (recipe b))
  else 0

end Lean214.Unary144

-- Source module: Graph144Caps
/-! Explicit numerical bounds for outneighborhood moments in the Paley tournament. -/
namespace Lean214.Graph144

end Lean214.Graph144

-- Source module: Numeric144Unary
namespace Lean214.Numeric144

open Numeric (maxN le_maxN)

/- Unary gate recipe with positive target ranks. -/
/- Promotion from exact old rank `r` to at least physical rank `target`. -/
/- Loss below a positive physical threshold from a fixed physical rank. -/
/- Loss below a physical threshold from any rank at least `base`. -/
theorem unaryDrop_le_tail {t threshold base r : Nat} (hb : base ≤ r) (hr : r ≤ 10) :
    unaryDrop t threshold r ≤ unaryTail t threshold base := by
  unfold unaryTail
  have h := le_maxN (fun off => unaryDrop t threshold (base + off)) (i := r-base) (by omega : r-base < 11-base)
  simpa only [show base+(r-base)=r by omega] using h

/- All own repairs below the strong soft cutoff. -/
/- All own repairs at or above the strong soft cutoff. -/
/- High own repairs that can be charged for one incoming soft failure. -/
theorem ordinaryLow_le {t : Nat} {a c : Unary144.Spec} {r : Nat}
    (hr : r < min (a.target 0) (c.target 0)) (hs : r < c.soft) :
    unaryRise t r (c.target 0) ≤ ordinaryLow t a c := by
  unfold ordinaryLow
  simpa only [if_pos hs] using
    (le_maxN (fun r => if r < c.soft then unaryRise t r (c.target 0) else 0) hr)

theorem ordinaryHigh_le {t : Nat} {a c : Unary144.Spec} {r : Nat}
    (hr : r < min (a.target 0) (c.target 0)) (hs : c.soft ≤ r) :
    unaryRise t r (c.target 0) ≤ ordinaryHigh t a c := by
  unfold ordinaryHigh
  simpa only [if_pos hs] using
    (le_maxN (fun r => if c.soft ≤ r then unaryRise t r (c.target 0) else 0) hr)

theorem ordinaryMarked_le {t : Nat} {a c : Unary144.Spec} {r : Nat}
    (hr : r < min (a.target 0) (c.target 0)) (hs : c.soft ≤ r)
    (hn : unaryRise t r (c.target 0) ≠ 0) :
    unaryRise t r (c.target 0) + (if a.soft ≤ r then unaryDrop t c.soft r else 0) ≤
      ordinaryMarked t a c := by
  unfold ordinaryMarked
  have h := le_maxN (fun r =>
    let fee := unaryRise t r (c.target 0)
    if c.soft ≤ r ∧ fee ≠ 0 then fee + (if a.soft ≤ r then unaryDrop t c.soft r else 0) else 0) hr
  simpa only [if_pos (show c.soft ≤ r ∧ unaryRise t r (c.target 0) ≠ 0 from ⟨hs,hn⟩)] using h

/- Normalized low-head cap with the special directed-triangle majority case. -/
/- Fee in a feasible ordinary state after charging each head and each donor. -/
/- Maximize the fee over the small integer parameters of the counting bound. -/
theorem ordinaryState_le_ordinaryRaw {t m u e : Nat} {a c : Unary144.Spec}
    (h : OrdinaryFeasible a.quota c.quota (ordinaryHigh t a c) m u e) :
    ordinaryState t a c m u e ≤ ordinaryRaw t a c := by
  have hm : m < 2*c.quota+4 := by have hh := h.1; omega
  have hu : u < 2*c.quota+2 := by have hh := h.2.2.1; omega
  have he : e < m*(c.quota+1)-m.choose 2+1 := by have hh := h.2.2.2.2.2.2.1; omega
  unfold ordinaryRaw
  dsimp only
  apply le_trans _ (le_maxN _ hm)
  apply le_trans _ (le_maxN _ hu)
  simpa only [if_pos h] using
    (le_maxN (fun e => if OrdinaryFeasible a.quota c.quota (ordinaryHigh t a c) m u e
                        then ordinaryState t a c m u e else 0) he)

end Lean214.Numeric144

-- Source module: Assemble144
namespace Lean214.Concrete144

open Graph144
open scoped Classical

set_option maxRecDepth 10000
set_option maxHeartbeats 0

/- The unary graph used in phases zero and five. -/
def unaryGraph : Unary144.Graph Paley := ⟨paleyOut, paleyOut_loopless⟩

private theorem unary_facts : ∀ (i : Fin 10),
    let s := Numeric144.unarySpecs i
    0 < s.soft ∧ s.soft ≤ s.hard ∧ s.quota < 5 ∧
    ∀ d e : Fin 5, d ≤ e → e.val ≤ s.quota →
      0 < s.target e.val ∧ s.target e.val ≤ 10 ∧ s.target d.val ≤ s.target e.val := by
  decide +kernel

theorem unary_valid (i : Fin 10) : Unary144.Valid 10 (Numeric144.unarySpecs i) := by
  have h := unary_facts i
  refine ⟨h.1,h.2.1,?_,?_,?_⟩
  · intro d hd
    exact (h.2.2.2 ⟨d,hd.trans_lt h.2.2.1⟩ ⟨d,hd.trans_lt h.2.2.1⟩ le_rfl hd).1
  · intro d hd
    exact (h.2.2.2 ⟨d,hd.trans_lt h.2.2.1⟩ ⟨d,hd.trans_lt h.2.2.1⟩ le_rfl hd).2.1
  · intro d e hde he
    exact (h.2.2.2 ⟨d,(hde.trans he).trans_lt h.2.2.1⟩
      ⟨e,he.trans_lt h.2.2.1⟩ hde he).2.2

noncomputable def unaryGate : Gate144 10 :=
  Gate144.ofUnary unaryGraph Numeric144.unarySpecs (by decide) unary_valid

noncomputable def pairedGate {G : ℕ} [NeZero G] (g : Signed G)
    (d t : ℕ) (ht : t % 5 ≠ 0) : Gate144 10 :=
  letI : NeZero (G*(2*d+1)) := ⟨Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne G)) (by omega))⟩
  Gate144.ofPaired (Paired144.arena (d := d) g) (Paired144.recipe t)
    (by decide) (Paired144.recipe_valid t ht)

/- The two signed cyclic tournaments used by the four paired stages. -/
structure SignedStages where
  g181 : Signed 181
  g145 : Signed 145

def signedStages : SignedStages := ⟨signed181,signed145⟩

noncomputable def stages (gs : SignedStages) (t : Fin 5) : Gate144 10 :=
  match t.val with
  | 0 => unaryGate
  | 1 => pairedGate gs.g181 8 1 (by decide)
  | 2 => pairedGate gs.g145 20 2 (by decide)
  | 3 => pairedGate gs.g181 15 3 (by decide)
  | _ => pairedGate gs.g181 15 4 (by decide)

/- The directional profiles for a single transition in the ten-stage certificate. -/
def StageBounds (g : Gate144 10) (t : ℕ) : Prop :=
  g.StageTransfer (Numeric144.up t) (Numeric144.down t)
    (Numeric144.up (t+1)) (Numeric144.down (t+1))

private theorem block_factor (gs : SignedStages) :
    blockFactor144 ≤ Mixed144.rowCount
      (fun d => stages gs ⟨d % 5, Nat.mod_lt _ (by decide)⟩) 10 := by
  norm_num [Mixed144.rowCount, stages, unaryGate, pairedGate, Gate144.ofUnary,
    Gate144.ofPaired, ZMod.card, Numeric144.blockFactor]

private theorem socket_factor (gs : SignedStages) :
    2 ≤ Mixed144.socketCount
      (fun d => stages gs ⟨d % 5, Nat.mod_lt _ (by decide)⟩) 10 := by
  norm_num [Mixed144.socketCount, stages, unaryGate, pairedGate, Gate144.ofUnary,
    Gate144.ofPaired]

noncomputable def certificate (gs : SignedStages)
    (transfer : ∀ t : Fin 10,
      StageBounds (stages gs ⟨t.val % 5, Nat.mod_lt _ (by decide)⟩) t.val) : Certificate144 where
  stages := stages gs
  up := Numeric144.up
  down := Numeric144.down
  transfers := transfer
  seedUp _ _ hij hj := (Numeric144.reset_entries hij hj).1
  seedDown i hi := by
    have h := (Numeric144.reset_entries (i := i) (j := 9) (by omega) (by decide)).2.1
    simpa using h
  resetUp _ _ hij hj := (Numeric144.reset_entries hij hj).2.2.1
  resetDown _ _ hij hj := (Numeric144.reset_entries hij hj).2.2.2
  rows := block_factor gs
  sockets := socket_factor gs

theorem achieve (gs : SignedStages)
    (transfer : ∀ t : Fin 10,
      StageBounds (stages gs ⟨t.val % 5, Nat.mod_lt _ (by decide)⟩) t.val) :
    SensitivityCampaign.AchievesExponent (2.144 : ℝ) :=
  achieve_of_certificate144 (certificate gs transfer)

end Lean214.Concrete144

-- Source module: Unary144Loss
namespace Lean214.Unary144

open scoped Classical BigOperators

theorem card_rising_le_entry {I : Type} [Fintype I] {k : Nat} {child : (I → Bool) → Nat}
    {up down : Nat → Nat → Nat} (P : BoundsProfile k child up down) (K : ∀ z, child z ≤ k)
    (x : I → Bool) {i j : Nat} (ipos : 0 < i) (ij : i ≤ j) (hx : child x < i) :
    (rising child x (j-1)).card ≤ intervalEntry k up i j := by
  by_cases hj : j ≤ k
  · have h := P.1 x (i-1) (j-1) (by omega) (by omega) (by omega)
    simpa [intervalEntry, ipos, ij, hj] using h
  · have hz : rising child x (j-1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      have pK := K (flip x {p})
      omega
    simp [hz]

theorem card_falling_le_entry {I : Type} [Fintype I] {k : Nat} {child : (I → Bool) → Nat}
    {up down : Nat → Nat → Nat} (P : BoundsProfile k child up down) (K : ∀ z, child z ≤ k)
    (x : I → Bool) {i : Nat} (ipos : 0 < i) (hx : i ≤ child x) :
    (falling child x (i-1)).card ≤ intervalEntry k down i (child x) := by
  have hj := K x
  have h := P.2 x (i-1) (child x-1) (by omega) (by omega) (by omega)
  simpa [intervalEntry, ipos, hx, hj] using h

private theorem countAt_update_split {V : Type} [DecidableEq V] (g : Graph V)
    {v w : V} (hw : w ∈ g.out v) (t : Nat) (r : V → Nat) (a : Nat) :
    countAt g t (Function.update r w a) v =
      Transfer.failures ((g.out v).erase w) t r + (if t ≤ a then 1 else 0) := by
  unfold countAt
  rw [Transfer.failures_split hw, Function.update_self]
  congr 1
  apply Transfer.failures_congr
  intro u hu
  exact Function.update_of_ne (Finset.ne_of_mem_erase hu) _ _

private theorem weak_update_wins {V : Type} [DecidableEq V] {k : Nat} (g : Graph V) (weak : Spec)
    (ok : Valid k weak) {r : V → Nat} {v w : V} {a : Nat} (hw : w ∈ g.out v)
    (win : rowWins g weak r v)
    (ha : a < if weak.soft ≤ r w then weak.hard
      else lossCutoff weak (r v) (softCount g weak r v)) :
    rowWins g weak (Function.update r w a) v := by
  obtain ⟨oldHard, oldQuota, oldTarget⟩ := win
  have hn : v ≠ w := by rintro rfl; exact g.loopless _ hw
  have hr : Function.update r w a v = r v := Function.update_of_ne hn _ _
  have haHard : a < weak.hard := by
    by_cases hs : weak.soft ≤ r w
    · simpa [hs] using ha
    · simp only [hs, if_false, lossCutoff] at ha
      split at ha
      · exact ha.trans_le ok.soft_le_hard
      · exact ha
  have hard : hardCount g weak (Function.update r w a) v = 0 := by
    apply (countAt_eq_zero g).mpr
    intro u hu
    by_cases h : u = w
    · simpa [h] using haHard
    · rw [Function.update_of_ne h]
      exact (countAt_eq_zero g).mp oldHard _ hu
  have oldSoft := Transfer.failures_split hw weak.soft r
  change softCount g weak r v = _ at oldSoft
  have newSoft := countAt_update_split g hw weak.soft r a
  change softCount g weak (Function.update r w a) v = _ at newSoft
  refine ⟨hard, ?_⟩
  rw [hr]
  by_cases hs : weak.soft ≤ r w
  · simp only [hs, if_true] at oldSoft
    have hle : softCount g weak (Function.update r w a) v ≤ softCount g weak r v := by
      split at newSoft <;> omega
    exact ⟨hle.trans oldQuota, (ok.target_mono _ _ hle oldQuota).trans oldTarget⟩
  · simp only [hs, if_false] at oldSoft ha
    by_cases haSoft : weak.soft ≤ a
    · simp only [haSoft, if_true] at newSoft
      have hStep : softCount g weak (Function.update r w a) v = softCount g weak r v + 1 := by omega
      rw [hStep]
      have htight : ¬ (softCount g weak r v = weak.quota ∨
          r v < weak.target (softCount g weak r v + 1)) := by
        intro h
        rw [lossCutoff, if_pos h] at ha
        omega
      exact ⟨by omega, by omega⟩
    · simp only [haSoft, if_false] at newSoft
      have hEq : softCount g weak (Function.update r w a) v = softCount g weak r v := by omega
      rw [hEq]
      exact ⟨oldQuota, oldTarget⟩

private theorem lossState_of_win {V : Type} (g : Graph V) {weak strong : Spec}
    (o : Ordered weak strong) {r : V → Nat} {v : V}
    (win : rowWins g strong r v) :
    lossState weak strong (r v) (softCount g strong r v) (softCount g weak r v) := by
  obtain ⟨_, _, weakTarget⟩ := rowWins_of_ordered g o win
  obtain ⟨hard, _, target⟩ := win
  refine ⟨target, ?_, weakTarget, countAt_antitone g o.soft_anti r v, ?_, ?_⟩
  · intro h
    change countAt g strong.soft r v = 0
    rw [h]
    exact hard
  · intro h
    change countAt g weak.soft r v = countAt g strong.soft r v
    rw [h]
  · intro h
    exact Nat.eq_zero_of_le_zero ((countAt_antitone g h r v).trans hard.le)

private theorem guard_sum {V : Type} (g : Graph V) (weak strong : Spec)
    (o : Ordered weak strong) (r : V → Nat) (v : V) {D : Nat}
    (Dg : (g.out v).card = D) (A B C : Nat) :
    (∑ w ∈ g.out v, if r w < strong.soft then A else if r w < weak.soft then B else C) =
      (D - softCount g strong r v) * A +
      (softCount g strong r v - softCount g weak r v) * B +
      softCount g weak r v * C := by
  let soft := (g.out v).filter fun w => strong.soft ≤ r w
  let low := (g.out v).filter fun w => r w < strong.soft
  let mid := soft.filter fun w => r w < weak.soft
  let high := (g.out v).filter fun w => weak.soft ≤ r w
  have hlow : low.card = D - soft.card := by
    have h := Finset.card_filter_add_card_filter_not (s := g.out v) (fun w => strong.soft ≤ r w)
    simp only [not_le] at h
    change soft.card + low.card = (g.out v).card at h
    omega
  have hhigh : soft.filter (fun w => ¬ r w < weak.soft) = high := by
    ext w
    simp only [soft, high, Finset.mem_filter, not_lt]
    exact ⟨fun ⟨⟨hw,_⟩,hs⟩ => ⟨hw,hs⟩,
      fun ⟨hw,hs⟩ => ⟨⟨hw,o.soft_anti.trans hs⟩,hs⟩⟩
  have hmid : mid.card = soft.card - high.card := by
    have h := Finset.card_filter_add_card_filter_not (s := soft) (fun w => r w < weak.soft)
    rw [hhigh] at h
    change mid.card + high.card = soft.card at h
    omega
  calc
    _ = low.card * A + (mid.card * B + high.card * C) := by
      rw [Finset.sum_ite, Finset.sum_const]
      simp only [not_lt, Nat.nsmul_eq_mul]
      change low.card * A + (∑ w ∈ soft, if r w < weak.soft then B else C) = _
      rw [Finset.sum_ite, hhigh]
      simp [mid, Nat.nsmul_eq_mul]
    _ = _ := by
      rw [hlow, hmid, ← Nat.add_assoc]
      rfl

/- A single row that wins the upper level accounts for every loss of the lower
level. Other winning rows can only reduce the cost of losing that level. -/
theorem falling_le_lossRaw {V I : Type} [Fintype V] [Fintype I] {ki ko D : Nat}
    (g : Graph V) (reg : ∀ v, (g.out v).card = D) (recipe : Fin ko → Spec)
    {child : (I → Bool) → Nat} {up down : Nat → Nat → Nat}
    (P : BoundsProfile ki child up down) (K : ∀ z, child z ≤ ki)
    (ok : ∀ i, Valid ki (recipe i)) (o : ∀ i j, i ≤ j → Ordered (recipe i) (recipe j))
    (x : V × I → Bool) {i j : Fin ko} (ij : i ≤ j)
    (wins : levelWins g (recipe j) (socketRanks child x)) :
    (falling (compose g recipe child) x i).card ≤ lossRaw ki D up down (recipe i) (recipe j) := by
  classical
  let weak := recipe i
  let strong := recipe j
  let r := socketRanks child x
  obtain ⟨v, wStrong⟩ := wins
  have oWS : Ordered weak strong := o i j ij
  have okW : Valid ki weak := ok i
  have okS : Valid ki strong := ok j
  have wWeak : rowWins g weak r v := rowWins_of_ordered g oWS wStrong
  let m := softCount g strong r v
  let b := softCount g weak r v
  let cutoff := lossCutoff weak (r v) b
  have cutoff_ge : weak.soft ≤ cutoff := by
    unfold cutoff lossCutoff
    split
    · exact le_rfl
    · exact okW.soft_le_hard
  let charge (w : V) : Finset I :=
    if w = v then falling child (socketInput x v) (weak.target b-1)
    else if w ∈ g.out v then
      rising child (socketInput x w) ((if weak.soft ≤ r w then weak.hard else cutoff)-1)
    else ∅
  have chargeCover : ∀ w p, (w,p) ∈ falling (compose g recipe child) x i → p ∈ charge w := by
    intro w p hp
    have hDrop := (Finset.mem_filter.mp hp).2
    change rank g recipe (socketRanks child _) < i.val + 1 at hDrop
    have hDrop' : rank g recipe (socketRanks child (flip x {(w,p)})) < i.val + 1 := by
      convert hDrop using 2
      congr 1
      exact congrArg (fun inst => @flip (V × I) inst x {(w,p)}) (Subsingleton.elim _ _)
    rw [socketRanks_flip] at hDrop'
    let a := child (flip (socketInput x w) {p})
    have noWin : ¬ rowWins g weak (Function.update r w a) v :=
      fun h => (Nat.not_le_of_lt hDrop') (le_rank_of_wins g recipe _ i ⟨v,h⟩)
    by_cases heq : w = v
    · subst w
      have ha : a < weak.target b := by
        by_contra! h
        exact noWin ((rowWins_update_self g weak r v a).mpr ⟨wWeak.1,wWeak.2.1,h⟩)
      have ht := okW.target_pos b wWeak.2.1
      simp only [charge, if_pos rfl, falling, Finset.mem_filter, Finset.mem_univ, true_and]
      change a < weak.target b - 1 + 1
      omega
    · by_cases hw : w ∈ g.out v
      · have ha : (if weak.soft ≤ r w then weak.hard else cutoff) ≤ a := by
          by_contra! h
          exact noWin (weak_update_wins g weak okW hw wWeak h)
        have ht : 0 < if weak.soft ≤ r w then weak.hard else cutoff := by
          split
          · exact okW.soft_pos.trans_le okW.soft_le_hard
          · exact okW.soft_pos.trans_le cutoff_ge
        simp only [charge, if_neg heq, if_pos hw, rising, Finset.mem_filter, Finset.mem_univ, true_and]
        change _ ≤ a
        omega
      · exact (noWin ((rowWins_update_of_no_arc g weak r a (Ne.symm heq) hw).mpr wWeak)).elim
  have hOwn : (falling child (socketInput x v) (weak.target b-1)).card ≤
      intervalEntry ki down (weak.target b) (r v) :=
    card_falling_le_entry P K _ (okW.target_pos b wWeak.2.1) wWeak.2.2
  let A := intervalEntry ki up strong.soft cutoff
  let B := intervalEntry ki up (min weak.soft strong.hard) cutoff
  let C := intervalEntry ki up strong.hard weak.hard
  let fee (w : V) :=
    if w = v then intervalEntry ki down (weak.target b) (r v)
    else if w ∈ g.out v then
      if r w < strong.soft then A else if r w < weak.soft then B else C
    else 0
  have hpoint : ∀ w : V, (charge w).card ≤ fee w := by
    intro w
    by_cases heq : w = v
    · subst w
      simpa [charge, fee] using hOwn
    by_cases hw : w ∈ g.out v
    · have hwH : r w < strong.hard := (countAt_eq_zero g).mp wStrong.1 w hw
      simp only [charge, fee, if_neg heq, if_pos hw]
      by_cases hA : r w < strong.soft
      · have hCut : ¬ weak.soft ≤ r w := by have := oWS.soft_anti; omega
        simp only [if_pos hA, if_neg hCut, A]
        exact card_rising_le_entry P K _ okS.soft_pos (oWS.soft_anti.trans cutoff_ge) hA
      · by_cases hB : r w < weak.soft
        · have hCut : ¬ weak.soft ≤ r w := Nat.not_le_of_lt hB
          have hMin : r w < min weak.soft strong.hard := lt_min hB hwH
          have hPos : 0 < min weak.soft strong.hard :=
            lt_min okW.soft_pos (okS.soft_pos.trans_le okS.soft_le_hard)
          simp only [if_neg hA, if_pos hB, if_neg hCut, B]
          exact card_rising_le_entry P K _ hPos ((min_le_left _ _).trans cutoff_ge) hMin
        · have hCut : weak.soft ≤ r w := Nat.le_of_not_gt hB
          simp only [if_neg hA, if_neg hB, if_pos hCut, C]
          exact card_rising_le_entry P K _
            (okS.soft_pos.trans_le okS.soft_le_hard) oWS.hard_anti hwH
    · simp [charge, fee, heq, hw]
  have hsum : (∑ w : V, fee w) = lossFee ki D up down weak strong (r v) m b := by
    have hU : ∑ w : V, fee w = ∑ w ∈ insert v (g.out v), fee w := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro w _ hw
      have h : w ≠ v ∧ w ∉ g.out v := by simpa only [Finset.mem_insert, not_or] using hw
      simp [fee, h.1, h.2]
    rw [hU, Finset.sum_insert (g.loopless v)]
    have he : ∑ w ∈ g.out v, fee w =
        ∑ w ∈ g.out v, if r w < strong.soft then A else if r w < weak.soft then B else C := by
      apply Finset.sum_congr rfl
      intro w hw
      have hne : w ≠ v := by rintro rfl; exact g.loopless _ hw
      simp [fee, hne, hw]
    rw [he, guard_sum g weak strong oWS r v (reg v)]
    simp only [fee, if_true, lossFee, A, B, C, m, b, cutoff]
    omega
  refine (card_le_socket_sum _ charge chargeCover).trans
    ((Finset.sum_le_sum fun w _ => hpoint w).trans (hsum.le.trans ?_))
  have hPos : 0 < r v := (okS.target_pos m wStrong.2.1).trans_le wStrong.2.2
  have hLe : r v ≤ ki := K (socketInput x v)
  let R : Fin ki := ⟨r v - 1, by omega⟩
  let M : Fin (strong.quota+1) := ⟨m, Nat.lt_succ_of_le wStrong.2.1⟩
  let F : Fin (weak.quota+1) := ⟨b, Nat.lt_succ_of_le wWeak.2.1⟩
  have hR : R.val + 1 = r v := by dsimp [R]; omega
  have state : lossState weak strong (r v) m b := lossState_of_win g oWS wStrong
  unfold lossRaw
  change lossFee ki D up down weak strong (r v) m b ≤
    (Finset.univ : Finset (Fin ki)).sup _
  apply le_trans _ (Finset.le_sup (b := R) (Finset.mem_univ _))
  apply le_trans _ (Finset.le_sup (b := M) (Finset.mem_univ _))
  apply le_trans _ (Finset.le_sup (b := F) (Finset.mem_univ _))
  rw [hR]
  change lossFee ki D up down weak strong (r v) m b ≤
    if lossState weak strong (r v) m b then _ else 0
  rw [if_pos state]

theorem falling_le_loss {V I : Type} [Fintype V] [Fintype I] {ki ko D : Nat}
    (g : Graph V) (reg : ∀ v, (g.out v).card = D) (recipe : Fin ko → Spec)
    {child : (I → Bool) → Nat} {up down : Nat → Nat → Nat}
    (P : BoundsProfile ki child up down) (K : ∀ z, child z ≤ ki)
    (ok : ∀ i, Valid ki (recipe i)) (o : ∀ i j, i ≤ j → Ordered (recipe i) (recipe j))
    (x : V × I → Bool) {i j : Fin ko} (ij : i ≤ j)
    (wins : levelWins g (recipe j) (socketRanks child x)) :
    (falling (compose g recipe child) x i).card ≤ loss ki D up down recipe i j := by
  rw [loss, dif_pos ij, Finset.le_inf'_iff]
  rintro ⟨a,b⟩ hb
  obtain ⟨_, hia, hab, hbj⟩ := Finset.mem_filter.mp hb
  have hw : levelWins g (recipe b) (socketRanks child x) := (nested_of_ordered g recipe o) _ _ _ hbj wins
  exact (Finset.card_le_card (falling_monotone _ _ hia)).trans
    (falling_le_lossRaw g reg recipe P K ok o x hab hw)

end Lean214.Unary144

-- Source module: Numeric144Warm
namespace Lean214.Numeric144

open Numeric (allN maxN of_allN le_maxN)

/- The number of hard blockers in a list of at most two relevant ranks. -/
/- The promotion target of a possible own-rank repair, or zero if absent. -/
/- The threshold below which a blocker must fall to repair the candidate. -/
/- Local data at an old head and its `d` strong soft blockers.
The unused blocker fields are set to zero for a unique encoding. -/
/- Local price summaries for a fixed pair of unary levels.
Each claimed price is validated at every concrete head and blocker rank. -/
/- Separate bounds for each possible head type and the thresholds for donors. -/
/- Validate the summary at all head ranks and at all possible blocker ranks. -/
theorem warmState_sound {t r d b0 b1 : Nat} {a c : Unary144.Spec} {w : WarmSummary}
    (hok : warmOK t a c w = true) (hr : r ≤ 10) (hd : d ≤ 2) (hb0 : b0 ≤ 10) (hb1 : b1 ≤ 10)
    (hl : (warmState t a c r d b0 b1).live = true) :
    w.Bounds t c r b0 b1 (warmState t a c r d b0 b1) := by
  unfold warmOK at hok
  simp only [Bool.and_eq_true] at hok
  have check := hok.2
  have h := of_allN (of_allN (of_allN (of_allN check (by omega : r < 11)) (by omega : d < 3))
    (by omega : b0 < 11)) (by omega : b1 < 11)
  simpa only [hl, Bool.not_true, Bool.false_or, decide_eq_true_eq] using h

theorem warmDonor_le_rank {t r : Nat} {a c : Unary144.Spec} {w : WarmSummary}
    (hok : warmOK t a c w = true) (hr : r ≤ 10) : w.donorCutoff r ≤ r := by
  unfold warmOK at hok
  simp only [Bool.and_eq_true] at hok
  exact of_decide_eq_true (of_allN hok.1 (by omega : r < 11))

theorem le_warmMidCap {Q heads n : Nat} (hn : n ≤ 2*Q+1)
    (h : (n+heads).choose 2 ≤ Q*n+(Q+1)*heads) : n ≤ warmMidCap Q heads := by
  unfold warmMidCap
  simpa only [if_pos h] using (le_maxN (fun n =>
     if (n+heads).choose 2 ≤ Q*n+(Q+1)*heads then n else 0) (by omega : n < 2*Q+2))

/- The six possible hard-donor arrangements. -/
end Lean214.Numeric144

-- Source module: Numeric144UnaryWitnessData
namespace Lean214.Numeric144

end Lean214.Numeric144

-- Source module: Numeric144UnaryVerify
namespace Lean214.Numeric144

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem gainChecked0 (code : Nat) (h : code ∈ gainCodes 0) :
    unaryGainCert 0 code := SensitivityCampaign.unaryNumerics2144.1.1 code h

private theorem gainChecked5 (code : Nat) (h : code ∈ gainCodes 5) :
    unaryGainCert 5 code := SensitivityCampaign.unaryNumerics2144.2.1 code h

private theorem gainChecked (t code : Nat) (ht : t = 0 ∨ t = 5)
    (hs : code ∈ gainCodes t) : unaryGainCert t code := by
  rcases ht with rfl | rfl
  · exact gainChecked0 code hs
  · exact gainChecked5 code hs

private theorem lossChecked0 (code : Nat) (h : code ∈ lossCodes 0) :
    unaryLossCert 0 code := SensitivityCampaign.unaryNumerics2144.1.2.1 code h

private theorem lossChecked5 (code : Nat) (h : code ∈ lossCodes 5) :
    unaryLossCert 5 code := SensitivityCampaign.unaryNumerics2144.2.2.1 code h

private theorem lossChecked (t code : Nat) (ht : t = 0 ∨ t = 5)
    (hs : code ∈ lossCodes t) : unaryLossCert t code := by
  rcases ht with rfl | rfl
  · exact lossChecked0 code hs
  · exact lossChecked5 code hs


private theorem witness0 : ∀ i j : Fin 10, i ≤ j → unaryWitnessOK 0 i j := SensitivityCampaign.unaryNumerics2144.1.2.2

private theorem witness5 : ∀ i j : Fin 10, i ≤ j → unaryWitnessOK 5 i j := SensitivityCampaign.unaryNumerics2144.2.2.2

private theorem witnessChecked {t : Nat} (ht : t = 0 ∨ t = 5) {i j : Fin 10} (hij : i ≤ j) :
    unaryWitnessOK t i j := by
  rcases ht with rfl | rfl
  · exact witness0 i j hij
  · exact witness5 i j hij

/- One checked subinterval suffices for each upward profile coordinate. -/
theorem unary_gain_witness {t : Nat} (ht : t = 0 ∨ t = 5) {i j : Fin 10} (hij : i ≤ j) :
    ∃ a c : Fin 10, i ≤ a ∧ a ≤ c ∧ c ≤ j ∧
      if (unarySpecs c).hard = 11 then
        ordinaryRaw t (unarySpecs a) (unarySpecs c) ≤ up (t+1) i j
      else
        warmOK t (unarySpecs a) (unarySpecs c) (warmSummary t a c) = true ∧
          warmRaw t (unarySpecs c).quota (warmSummary t a c) ≤ up (t+1) i j := by
  let code := gainWitness t i j
  let a := unaryWeak code
  let c := unaryStrong code
  have W := witnessChecked ht hij
  change i ≤ a ∧ a ≤ c ∧ c ≤ j ∧ code ∈ gainCodes t ∧ _ at W
  obtain ⟨hia,hac,hcj,hm,hb,_⟩ := W
  have raw := gainChecked t code ht hm
  change (if (unarySpecs c).hard = 11 then
      ordinaryRaw t (unarySpecs a) (unarySpecs c) ≤ unaryGainBound t a c
    else warmOK t (unarySpecs a) (unarySpecs c) (warmSummary t a c) = true ∧
      warmRaw t (unarySpecs c).quota (warmSummary t a c) ≤ unaryGainBound t a c) at raw
  refine ⟨a,c,hia,hac,hcj,?_⟩
  split_ifs at raw ⊢
  · exact raw.trans hb
  · exact ⟨raw.1, raw.2.trans hb⟩

/- The computed lower-envelope loss is within the next profile. -/
theorem unary_loss_le {t : Nat} (ht : t = 0 ∨ t = 5) {i j : Fin 10} (hij : i ≤ j) :
    Unary144.loss 10 paleyDegree (up t) (down t) unarySpecs i j ≤ down (t+1) i j := by
  let code := lossWitness t i j
  let a := unaryWeak code
  let c := unaryStrong code
  have W := (witnessChecked ht hij).2.2.2.2.2
  change i ≤ a ∧ a ≤ c ∧ c ≤ j ∧ code ∈ lossCodes t ∧ _ at W
  obtain ⟨hia,hac,hcj,hm,hb⟩ := W
  have hmem : (a,c) ∈ Unary144.lossIntervals i j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hia,hac,hcj⟩
  have raw := lossChecked t code ht hm
  rw [Unary144.loss, dif_pos hij]
  exact (Finset.inf'_le _ hmem).trans (raw.trans hb)

end Lean214.Numeric144

-- Source module: Unary144ConcreteLoss
namespace Lean214.Concrete144

open Lean214.Unary144 Lean214.Graph144 Lean214.Numeric144
open scoped Classical

private theorem orderedData : ∀ a c : Fin 10, a ≤ c →
    let w := unarySpecs a
    let s := unarySpecs c
    s.soft ≤ w.soft ∧ s.hard ≤ w.hard ∧ s.quota ≤ w.quota ∧ s.quota < 5 ∧
      ∀ b m : Fin 5,
        b.val ≤ (if w.soft < s.hard then m.val else 0) → m.val ≤ s.quota →
        w.target b.val ≤ s.target m.val := by decide +kernel

theorem unaryOrdered (a c : Fin 10) (ac : a ≤ c) :
    Ordered (unarySpecs a) (unarySpecs c) := by
  obtain ⟨ss,sh,sq,k,t⟩ := orderedData a c ac
  refine ⟨ss,sh,sq,?_⟩
  intro b m hb hm
  have mb : m < 5 := hm.trans_lt k
  have bb : b < 5 := by split at hb <;> omega
  exact t ⟨b,bb⟩ ⟨m,mb⟩ hb hm

theorem unaryNested : Nested unaryGraph unarySpecs :=
  nested_of_ordered unaryGraph unarySpecs unaryOrdered

private theorem interval_scale (C k : Nat) (table : Nat → Nat → Nat) (i j : Nat) :
    intervalEntry k (fun i j => C*table i j) i j = C * intervalEntry k table i j := by
  unfold intervalEntry
  split <;> simp_all

private theorem fee_scale (C k D : Nat) (U E : Nat → Nat → Nat) (a c : Spec) (r m b : Nat) :
    lossFee k D (fun i j => C*U i j) (fun i j => C*E i j) a c r m b =
      C*lossFee k D U E a c r m b := by
  simp only [lossFee,interval_scale]
  ring

theorem lossRaw_scaled_le (C k D : Nat) (U E : Nat → Nat → Nat) (a c : Spec) :
    lossRaw k D (fun i j => C*U i j) (fun i j => C*E i j) a c ≤ C * lossRaw k D U E a c := by
  unfold lossRaw
  apply Finset.sup_le
  intro r _
  apply Finset.sup_le
  intro m _
  apply Finset.sup_le
  intro b _
  split
  · rename_i h
    rw [fee_scale]
    apply Nat.mul_le_mul_left
    apply le_trans _ (Finset.le_sup (b := r) (Finset.mem_univ _))
    apply le_trans _ (Finset.le_sup (b := m) (Finset.mem_univ _))
    apply le_trans _ (Finset.le_sup (b := b) (Finset.mem_univ _))
    rw [if_pos h]
  · exact Nat.zero_le _

theorem loss_scale (C k D : Nat) (U E : Nat → Nat → Nat) (recipe : Fin 10 → Spec)
    (i j : Fin 10) (ij : i ≤ j) :
    loss k D (fun i j => C*U i j) (fun i j => C*E i j) recipe i j ≤
      C * loss k D U E recipe i j := by
  simp only [loss,dif_pos ij]
  obtain ⟨v,hv,eq⟩ := Finset.exists_mem_eq_inf' (lossIntervals_nonempty ij)
    (fun p : Fin 10 × Fin 10 => lossRaw k D U E (recipe p.1) (recipe p.2))
  rw [eq]
  exact (Finset.inf'_le _ hv).trans (lossRaw_scaled_le C k D U E _ _)

theorem unaryConcreteLoss {I : Type} [Fintype I] (child : (I → Bool) → Nat)
    (child_le : ∀ x, child x ≤ 10) (C t : Nat) (ht : t = 0 ∨ t = 5)
    (P : BoundsProfile 10 child (fun i j => C*up t i j) (fun i j => C*down t i j))
    (x : Paley × I → Bool) (i j : Fin 10) (ij : i ≤ j)
    (rj : rank unaryGraph unarySpecs (socketRanks child x) = j.val+1) :
    (falling (compose unaryGraph unarySpecs child) x i.val).card ≤ C*down (t+1) i j := by
  have w : Unary144.levelWins unaryGraph (unarySpecs j) (socketRanks child x) :=
    (levelWins_iff_le_rank unaryGraph unarySpecs unaryNested (socketRanks child x) j).mpr (by omega)
  have degree : ∀ v, (unaryGraph.out v).card = paleyDegree := paleyOut_card
  exact (falling_le_loss unaryGraph degree unarySpecs P child_le unary_valid unaryOrdered x ij w).trans
    ((loss_scale C 10 paleyDegree (up t) (down t) unarySpecs i j ij).trans
      (Nat.mul_le_mul_left C (Lean214.Numeric144.unary_loss_le ht ij)))

end Lean214.Concrete144

-- Source module: Graph144PaleyMoments
/-! Double counting bounds the rows that point at few elements of a fixed set. -/
namespace Lean214.Graph144

open scoped BigOperators

def commonOut (H : Finset Paley) : Finset Paley :=
  Finset.univ.filter fun v => ∀ w ∈ H, v ∈ paleyOut w

@[simp] theorem mem_commonOut (v : Paley) (H : Finset Paley) :
    v ∈ commonOut H ↔ ∀ w ∈ H, v ∈ paleyOut w := by
  simp [commonOut]

def prefixRows (H : Finset Paley) (q : Nat) : Finset Paley :=
  Finset.univ.filter fun v => v ∉ H ∧ (paleyOut v ∩ H).card ≤ q

@[simp] theorem mem_prefixRows (v : Paley) (H : Finset Paley) (q : Nat) :
    v ∈ prefixRows H q ↔ v ∉ H ∧ (paleyOut v ∩ H).card ≤ q := by
  simp [prefixRows]

def inFrom (H : Finset Paley) (v : Paley) : Finset Paley :=
  H.filter fun w => v ∈ paleyOut w

theorem inFrom_count (H : Finset Paley) {v : Paley} (hv : v ∉ H) :
    (inFrom H v).card + (paleyOut v ∩ H).card = H.card := by
  have he : (H.filter fun w => ¬v ∈ paleyOut w) = paleyOut v ∩ H := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · intro h
      have hn : v ≠ w := fun he => hv (he ▸ h.1)
      exact ⟨(paleyTournament v w hn).mpr h.2,h.1⟩
    · intro h
      have hn : v ≠ w := fun he => hv (he ▸ h.2)
      exact ⟨h.2,(paleyTournament v w hn).mp h.1⟩
  rw [inFrom, ← he, Finset.card_filter_add_card_filter_not]

private theorem prefixRows_moment (H : Finset Paley) (q k : Nat)
    (hm : ∀ U : Finset Paley, U.card = k → (commonOut U).card ≤ paleyMoment k) :
    (prefixRows H q).card * (H.card-q).choose k ≤ H.card.choose k * paleyMoment k := by
  let V := prefixRows H q
  let T := H.powersetCard k
  have hsets (v : Paley) :
      (inFrom H v).powersetCard k = T.filter (fun U => ∀ w ∈ U, v ∈ paleyOut w) := by
    ext U
    simp only [T, Finset.mem_powersetCard, Finset.mem_filter, inFrom]
    constructor
    · rintro ⟨hs,hk⟩
      exact ⟨⟨fun w hw => (Finset.mem_filter.mp (hs hw)).1,hk⟩,
        fun w hw => (Finset.mem_filter.mp (hs hw)).2⟩
    · rintro ⟨⟨hs,hk⟩, hv⟩
      exact ⟨fun w hw => Finset.mem_filter.mpr ⟨hs hw,hv w hw⟩,hk⟩
  calc
    (prefixRows H q).card * (H.card-q).choose k =
      ∑ _ ∈ V, (H.card-q).choose k := by simp [V]
    _ ≤ ∑ v ∈ V, (inFrom H v).card.choose k := by
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨ho,hq⟩ := (mem_prefixRows v H q).mp hv
      have hc := inFrom_count H ho
      exact Nat.choose_le_choose k (by omega)
    _ ≤ ∑ v : Paley, (inFrom H v).card.choose k :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = ∑ v : Paley, ∑ U ∈ T, if ∀ w ∈ U, v ∈ paleyOut w then 1 else 0 := by
      simp_rw [← Finset.card_powersetCard, hsets, Finset.card_filter]
    _ = ∑ U ∈ T, (commonOut U).card := by
      rw [Finset.sum_comm]
      simp only [commonOut, Finset.card_filter]
    _ ≤ ∑ _ ∈ T, paleyMoment k :=
      Finset.sum_le_sum fun U hU => hm U (Finset.mem_powersetCard.mp hU).2
    _ = H.card.choose k * paleyMoment k := by
      simp [T, Finset.card_powersetCard]

private theorem prefixRows_complement (H : Finset Paley) (q : Nat) :
    (prefixRows H q).card ≤ 2659-H.card := by
  have hs : prefixRows H q ⊆ (Finset.univ : Finset Paley) \ H := by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ((mem_prefixRows v H q).mp hv).1⟩
  simpa [Finset.card_sdiff_of_subset (Finset.subset_univ H), ZMod.card] using Finset.card_le_card hs

private theorem prefixRows_direct (H : Finset Paley) (q : Nat)
    (hm : ∀ U : Finset Paley, U.card ≤ 3 → (commonOut U).card ≤ paleyMoment U.card) :
    (prefixRows H q).card ≤ directCap H.card q := by
  have each (k : Nat) (hk : k ≤ 3) :
      (prefixRows H q).card ≤ momentCap H.card q k := by
    unfold momentCap
    split
    · rename_i hi
      apply (Nat.le_div_iff_mul_le (Nat.choose_pos hi)).mpr
      exact prefixRows_moment H q k (fun U e => e ▸ hm U (e.symm ▸ hk))
    · exact (prefixRows_complement H q).trans (Nat.sub_le _ _)
  exact le_min (prefixRows_complement H q)
    (le_min (each 1 (by decide)) (le_min (each 2 (by decide)) (each 3 (by decide))))

theorem prefixRows_mono {S H : Finset Paley} (h : S ⊆ H) (q : Nat) :
    prefixRows H q ⊆ prefixRows S q := by
  intro v hv
  obtain ⟨ho,hq⟩ := (mem_prefixRows v H q).mp hv
  apply (mem_prefixRows v S q).mpr
  refine ⟨fun hs => ho (h hs),?_⟩
  apply le_trans (Finset.card_le_card _) hq
  intro w hw
  exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,h (Finset.mem_inter.mp hw).2⟩

theorem prefixRows_bound_of_moments (H : Finset Paley) (q : Nat)
    (hm : ∀ U : Finset Paley, U.card ≤ 3 → (commonOut U).card ≤ paleyMoment U.card) :
    (prefixRows H q).card ≤ paleyCap H.card q := by
  generalize hh : H.card = n
  induction n generalizing H with
  | zero =>
    have h := prefixRows_direct H q hm
    simpa [hh,paleyCap] using h
  | succ k ih =>
    obtain ⟨S, hs, hsc⟩ := Finset.exists_subset_card_eq (show k ≤ H.card by omega)
    have h1 := prefixRows_direct H q hm
    rw [hh] at h1
    exact le_min h1 ((Finset.card_le_card (prefixRows_mono hs q)).trans (ih S hsc))

end Lean214.Graph144

-- Source module: Graph144Paley
/-! Recover all prefix bounds by double counting from the certified moments. -/
namespace Lean214.Graph144

theorem commonOut_moments (H : Finset Paley) (h : H.card ≤ 3) :
    (commonOut H).card ≤ paleyMoment H.card :=
  paleyRemoteMoments H h

theorem paleyPrefixCap_bound (H : Finset Paley) (q : Nat) :
    (prefixRows H q).card ≤ paleyCap H.card q :=
  prefixRows_bound_of_moments H q commonOut_moments

theorem paleyCycleCap_bound (H : Finset Paley) (hc : H.card = 3)
    (hout : ∀ v ∈ H, (paleyOut v ∩ H).card ≤ 1) :
    (prefixRows H 1).card ≤ paleyCycleCap :=
  paleyRemoteTriangle H hc hout

end Lean214.Graph144

-- Source module: Unary144Ordinary
namespace Lean214.Unary144

open scoped BigOperators
open Lean214.Transfer

variable {V : Type} [DecidableEq V]

/- The number of failed guards of a row at the specified cutoff. -/
def ordinaryCount (out : V → Finset V) (r : V → Nat) (s : Nat) (v : V) : Nat :=
  failures (out v) s r

def ordinaryWins (out : V → Finset V) (r : V → Nat) (s q t : Nat) (v : V) : Prop :=
  ordinaryCount out r s v ≤ q ∧ t ≤ r v

/- Subcounts of the failures may be computed in any subset of the active heads. -/
theorem ordinary_count_subset (out : V → Finset V) (r : V → Nat) {s : Nat}
    (A : Finset V) (hA : ∀ v ∈ A, s ≤ r v) (v : V) :
    ((out v).filter (· ∈ A)).card ≤ ordinaryCount out r s v := by
  apply Finset.card_le_card
  intro w hw
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, hA _ (Finset.mem_filter.mp hw).2⟩

theorem ordinary_repair (out : V → Finset V) (loopless : ∀ v, v ∉ out v)
    {r r' : V → Nat} {z v : V} {s q t S Q T : Nat}
    (hs : S ≤ s) (hq : Q ≤ q) (ht : t ≤ T)
    (away : ∀ w, w ≠ z → r' w = r w)
    (old : ¬ ordinaryWins out r s q t v) (new : ordinaryWins out r' S Q T v) :
    (z = v ∧ r v < t ∧ T ≤ r' v ∧ ordinaryCount out r S v ≤ Q) ∨
    (z ∈ out v ∧ Q = q ∧ ordinaryCount out r S v = Q + 1 ∧
      s ≤ r z ∧ r' z < S ∧ T ≤ r v) := by
  classical
  by_cases heq : z = v
  · subst z
    have hC : ordinaryCount out r S v = ordinaryCount out r' S v := by
      apply failures_congr
      intro w hw
      exact (away w (fun e => loopless v (e ▸ hw))).symm
    have hweak : ordinaryCount out r s v ≤ ordinaryCount out r S v :=
      failures_antitone_cutoff hs
    unfold ordinaryWins at old new
    left
    exact ⟨rfl, by omega, new.2, by omega⟩
  · have hv := away v (Ne.symm heq)
    have ha : ∀ w ∈ out v, w ≠ z → r w = r' w := by
      intro w _ h
      exact (away w h).symm
    have hStrong : ordinaryCount out r' S v < ordinaryCount out r S v := by
      unfold ordinaryWins at old new
      have hweak : ordinaryCount out r s v ≤ ordinaryCount out r S v :=
        failures_antitone_cutoff hs
      omega
    have hWeak : ordinaryCount out r' s v < ordinaryCount out r s v := by
      unfold ordinaryWins at old new
      have hweak : ordinaryCount out r' s v ≤ ordinaryCount out r' S v :=
        failures_antitone_cutoff hs
      omega
    obtain ⟨hz,Hr,Hr',Hc⟩ := failures_drop ha hStrong
    obtain ⟨_,Hw,_,HcWeak⟩ := failures_drop ha hWeak
    change ordinaryCount out r S v = ordinaryCount out r' S v + 1 at Hc
    change ordinaryCount out r s v = ordinaryCount out r' s v + 1 at HcWeak
    have hweak : ordinaryCount out r s v ≤ ordinaryCount out r S v :=
      failures_antitone_cutoff hs
    unfold ordinaryWins at old new
    right
    refine ⟨hz,by omega,by omega,Hw,Hr',by omega⟩

end Lean214.Unary144

-- Source module: Unary144Count
namespace Lean214.Unary144

open scoped BigOperators

variable {V : Type} [DecidableEq V]

def Tournament (out : V → Finset V) : Prop :=
  (∀ v, v ∉ out v) ∧ (∀ u v, u ≠ v → (v ∈ out u ↔ u ∉ out v))

def inside (out : V → Finset V) (A : Finset V) (v : V) : Nat :=
  ((out v).filter (· ∈ A)).card

theorem sum_inside_insert (out : V → Finset V) (T : Tournament out) {A : Finset V}
    {z : V} (hz : z ∉ A) :
    ∑ v ∈ insert z A, inside out (insert z A) v =
      (∑ v ∈ A, inside out A v) + A.card := by
  classical
  have own : inside out (insert z A) z =
      ∑ v ∈ A, (if v ∈ out z then 1 else 0 : Nat) := by
    have equal : (out z).filter (· ∈ insert z A) = A.filter (· ∈ out z) := by
      ext v
      by_cases e : v = z
      · subst v
        simp [T.1 z]
      · simp [e, and_comm]
    unfold inside
    rw [equal, Finset.sum_boole]
    simp
  have add (v : V) (hv : v ∈ A) :
      inside out (insert z A) v =
        inside out A v + if z ∈ out v then 1 else 0 := by
    unfold inside
    by_cases h : z ∈ out v
    · rw [show (out v).filter (· ∈ insert z A) =
            insert z ((out v).filter (· ∈ A)) by
          ext x
          by_cases e : x = z <;> simp [e, h]]
      simp [hz, h]
    · rw [show (out v).filter (· ∈ insert z A) = (out v).filter (· ∈ A) by
          ext x
          by_cases e : x = z <;> simp [e, h]]
      simp [h]
  rw [Finset.sum_insert hz, own, Finset.sum_congr rfl add, Finset.sum_add_distrib]
  have pair : (∑ v ∈ A, (if v ∈ out z then 1 else 0 : Nat)) +
      (∑ v ∈ A, (if z ∈ out v then 1 else 0 : Nat)) = A.card := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ v ∈ A, (1 : Nat) := Finset.sum_congr rfl (by
        intro v hv
        have hneq : z ≠ v := fun h => hz (h.symm ▸ hv)
        by_cases h : v ∈ out z
        · simp [h, (T.2 z v hneq).mp h]
        · have h' : z ∈ out v := by
            by_contra hn
            exact h ((T.2 z v hneq).mpr hn)
          simp [h,h'])
      _ = _ := by simp
  omega

/- Twice the number of internal arcs in a tournament is n(n−1). -/
theorem twice_sum_inside (out : V → Finset V) (T : Tournament out) (A : Finset V) :
    2 * (∑ v ∈ A, inside out A v) + A.card = A.card * A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert z A hz ih =>
    rw [sum_inside_insert out T hz, Finset.card_insert_of_notMem hz]
    calc
      2 * ((∑ v ∈ A, inside out A v) + A.card) + (A.card + 1) =
          (2 * (∑ v ∈ A, inside out A v) + A.card) + (2 * A.card + 1) := by omega
      _ = (A.card + 1) * (A.card + 1) := by rw [ih]; ring

theorem tournament_order_le (out : V → Finset V) (T : Tournament out) (A : Finset V)
    (q : Nat) (h : ∀ v ∈ A, inside out A v ≤ q) :
    A.card ≤ 2*q+1 := by
  have hs : (∑ v ∈ A, inside out A v) ≤ A.card*q := by
    calc
      _ ≤ ∑ _v ∈ A, q := Finset.sum_le_sum h
      _ = _ := by simp [Nat.mul_comm]
  have ht := twice_sum_inside out T A
  by_contra! bad
  have positive : 0 < A.card := by omega
  have ordered : A.card*(2*q+1) < A.card*A.card :=
    Nat.mul_lt_mul_of_pos_left bad positive
  have upper : 2*(∑ v ∈ A, inside out A v)+A.card ≤ A.card*(2*q+1) := by
    calc
      _ ≤ 2*(A.card*q)+A.card := by omega
      _ = _ := by ring
  omega


theorem inside_mono (out : V → Finset V) {A B : Finset V} (h : A ⊆ B) (v : V) :
    inside out A v ≤ inside out B v := by
  apply Finset.card_le_card
  intro w hw
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,h (Finset.mem_filter.mp hw).2⟩

theorem inside_union (out : V → Finset V) {A B : Finset V} (h : Disjoint A B) (v : V) :
    inside out (A ∪ B) v = inside out A v + inside out B v := by
  classical
  unfold inside
  rw [show (out v).filter (· ∈ A ∪ B) =
      (out v).filter (· ∈ A) ∪ (out v).filter (· ∈ B) by
    ext; simp [and_or_left]]
  apply Finset.card_union_of_disjoint
  exact Finset.disjoint_left.mpr fun w hw hb =>
    (Finset.disjoint_left.mp h) (Finset.mem_filter.mp hw).2 (Finset.mem_filter.mp hb).2

theorem sum_inside_le (out : V → Finset V) {A B : Finset V}
    (R : Finset V) (r : V → Nat) {S : Nat}
    (AB : Disjoint A B) (hA : ∀ v ∈ A, S ≤ r v) (hB : ∀ v ∈ B, S ≤ r v) :
    (∑ v ∈ R, inside out A v) + (∑ v ∈ R, inside out B v) ≤
      ∑ v ∈ R, ordinaryCount out r S v := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v hv
  rw [← inside_union out AB]
  apply ordinary_count_subset
  intro x hx
  exact (Finset.mem_union.mp hx).elim (hA x) (hB x)

/- Outside vertices receiving an arc from at least one member of a source cohort. -/
noncomputable def heads (out : V → Finset V) (A B : Finset V) : Finset V := by
  classical
  exact B.filter fun w => ∃ v ∈ A, w ∈ out v

theorem card_heads_le_arcs (out : V → Finset V) (A B : Finset V) :
    (heads out A B).card ≤ ∑ v ∈ A, inside out B v := by
  classical
  have := Lean214.card_le_sum_of_cover (heads out A B) A (fun v => (out v).filter (· ∈ B)) ?_
  · exact this
  · intro v hv
    obtain ⟨hB,w,hw,ho⟩ := Finset.mem_filter.mp hv
    exact ⟨w,hw,Finset.mem_filter.mpr ⟨ho,hB⟩⟩

theorem card_heads_out_subset (out : V → Finset V) (A B : Finset V) :
    heads out A B ⊆ B := by
  classical
  exact Finset.filter_subset _ _

theorem heads_disjoint_compl (out : V → Finset V) [Fintype V] (A H : Finset V) :
    Disjoint H (heads out A (Finset.univ \ H)) := by
  refine Finset.disjoint_left.mpr fun w hw hm => ?_
  exact (Finset.mem_sdiff.mp (card_heads_out_subset out _ _ hm)).2 hw

theorem inside_heads_compl (out : V → Finset V) [Fintype V] {A H : Finset V}
    (r : V → Nat) (S : Nat) (v : V) (hv : v ∈ A) :
    ((out v).filter (fun w => w ∉ H ∧ S ≤ r w)) =
    ((out v).filter (· ∈ heads out A ((Finset.univ \ H).filter (fun w => S ≤ r w)))) := by
  ext w
  simp only [Finset.mem_filter, heads, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ha,hb,hc⟩
    exact ⟨ha,⟨hb,hc⟩,v,hv,ha⟩
  · rintro ⟨ha,⟨hb,hc⟩,_⟩
    exact ⟨ha,hb,hc⟩

end Lean214.Unary144

-- Source module: Unary144GainSets
namespace Lean214.Unary144

open scoped BigOperators Classical

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]

structure Ordinary (k : Nat) (w s : Spec) : Prop where
  weak_hard : k < w.hard
  strong_hard : k < s.hard
  cutoff : s.soft ≤ w.soft
  quota : s.quota ≤ w.quota
  target : w.target 0 ≤ s.target 0
  weak_constant : ∀ d, d ≤ w.quota → w.target d = w.target 0
  strong_constant : ∀ d, d ≤ s.quota → s.target d = s.target 0
  active : s.soft ≤ s.target 0

theorem rowWins_ordinary (g : Graph V) {k : Nat} {w s : Spec}
    (o : Ordinary k w s) (r : V → Nat) (hr : ∀ v, r v ≤ k) (v : V) :
    (rowWins g w r v ↔ ordinaryWins g.out r w.soft w.quota (w.target 0) v) ∧
    (rowWins g s r v ↔ ordinaryWins g.out r s.soft s.quota (s.target 0) v) := by
  have w0 : hardCount g w r v = 0 := (countAt_eq_zero g).mpr fun p _ => (hr p).trans_lt o.weak_hard
  have s0 : hardCount g s r v = 0 := (countAt_eq_zero g).mpr fun p _ => (hr p).trans_lt o.strong_hard
  constructor
  · constructor
    · rintro ⟨_,h,t⟩
      exact ⟨h,o.weak_constant _ h ▸ t⟩
    · rintro ⟨h,t⟩
      exact ⟨w0,h,(o.weak_constant _ h).symm ▸ t⟩
  · constructor
    · rintro ⟨_,h,t⟩
      exact ⟨h,o.strong_constant _ h ▸ t⟩
    · rintro ⟨h,t⟩
      exact ⟨s0,h,(o.strong_constant _ h).symm ▸ t⟩

structure Cohorts (g : Graph V) (w s : Spec) (r : V → Nat) where
  low : Finset V
  high : Finset V
  marker : Finset V
  highEnabled : V → Prop
  low_defs : ∀ v, v ∈ low ↔ r v < s.soft ∧ r v < w.target 0 ∧
    softCount g s r v ≤ s.quota
  high_defs : ∀ v, v ∈ high ↔ s.soft ≤ r v ∧ r v < w.target 0 ∧
    softCount g s r v ≤ s.quota ∧ highEnabled v
  marker_defs : ∀ v, v ∈ marker ↔ s.target 0 ≤ r v ∧
    softCount g s r v = s.quota + 1 ∧
    softCount g w r v = w.quota + 1 ∧ w.quota = s.quota

noncomputable def cohorts (g : Graph V) (w s : Spec) (r : V → Nat) (enabled : V → Prop) :
    Cohorts g w s r where
  low := Finset.univ.filter fun v => r v < s.soft ∧ r v < w.target 0 ∧
    softCount g s r v ≤ s.quota
  high := Finset.univ.filter fun v => s.soft ≤ r v ∧ r v < w.target 0 ∧
    softCount g s r v ≤ s.quota ∧ enabled v
  marker := Finset.univ.filter fun v => s.target 0 ≤ r v ∧
    softCount g s r v = s.quota + 1 ∧
    softCount g w r v = w.quota + 1 ∧ w.quota = s.quota
  highEnabled := enabled
  low_defs := by simp
  high_defs := by simp
  marker_defs := by simp

theorem Cohorts.high_marker_disjoint (g : Graph V) {k : Nat} {w s : Spec} {r : V → Nat}
    (o : Ordinary k w s) (p : Cohorts g w s r) :
    Disjoint p.high p.marker := by
  refine Finset.disjoint_left.mpr fun v hv hw => ?_
  have a := ((p.high_defs v).mp hv).2.1
  have b := ((p.marker_defs v).mp hw).1
  have h := o.target
  omega

theorem old_soft_count_is_exact (g : Graph V) {r r' : V → Nat} {z v : V} {s : Nat}
    (away : ∀ w, w ≠ z → r' w = r w)
    (h : softCount g ⟨s,s,0,fun _ => 0⟩ r' v <
      softCount g ⟨s,s,0,fun _ => 0⟩ r v) :
    countAt g s r v = countAt g s r' v + 1 := by
  exact (Lean214.Transfer.failures_drop (fun w _ h => (away w h).symm) h).2.2.2

/- Each repair either promotes one candidate's target or lowers a marker's guard. -/
theorem repair_in_cohorts (g : Graph V) {k : Nat} {w s : Spec}
    (o : Ordinary k w s) {r r' : V → Nat} (h : ∀ v, r v ≤ k) (h' : ∀ v, r' v ≤ k)
    (p : Cohorts g w s r) {v z : V}
    (away : ∀ u, u ≠ z → r' u = r u) (old : ¬ rowWins g w r v)
    (new : rowWins g s r' v)
    (includeOwn : z = v → r v < w.target 0 → s.target 0 ≤ r' z → p.highEnabled v) :
    (v = z ∧ (v ∈ p.low ∨ v ∈ p.high) ∧ s.target 0 ≤ r' z) ∨
    (v ∈ p.marker ∧ z ∈ g.out v ∧ w.soft ≤ r z ∧ r' z < s.soft) := by
  have orig := (rowWins_ordinary g o r h v).1
  have moved := (rowWins_ordinary g o r' h' v).2
  obtain self | guard := ordinary_repair g.out g.loopless o.cutoff o.quota o.target away
    (fun hx => old (orig.mpr hx)) (moved.mp new)
  · obtain ⟨rfl,small,raised,count⟩ := self
    left
    refine ⟨rfl,?_,raised⟩
    by_cases hr : r z < s.soft
    · exact .inl ((p.low_defs _).mpr ⟨hr,small,count⟩)
    · exact .inr ((p.high_defs _).mpr ⟨by omega,small,count,includeOwn rfl small raised⟩)
  · obtain ⟨hz,he,hC,oldRank,newRank,target⟩ := guard
    right
    refine ⟨(p.marker_defs _).mpr ⟨target,hC,?_,he.symm⟩,hz,oldRank,newRank⟩
    have hle : countAt g w.soft r v ≤ countAt g s.soft r v :=
      countAt_antitone g o.cutoff r v
    change countAt g s.soft r v = s.quota + 1 at hC
    have hn := away v (fun e => g.loopless z (e ▸ hz))
    have fail : w.quota < countAt g w.soft r v := by
      by_contra! hp
      exact old (orig.mpr ⟨hp,o.target.trans target⟩)
    change countAt g w.soft r v = w.quota + 1
    omega

end Lean214.Unary144

-- Source module: Unary144CohortCounts
namespace Lean214.Unary144

open scoped BigOperators Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/- Internal arrows selected for potential guard repair. -/
noncomputable def internalHeads (g : Graph V) (G : Finset V) : Finset V :=
  heads g.out G G

noncomputable def externalHeads (g : Graph V) (w s : Spec) (r : V → Nat)
    (p : Cohorts g w s r) : Finset V :=
  heads g.out p.marker ((Finset.univ \ (p.marker ∪ p.high)).filter (fun v => s.soft ≤ r v))

/- The high own-target rows seen by a marker. -/
noncomputable def simultaneousHeads (g : Graph V) (w s : Spec) (r : V → Nat)
    (p : Cohorts g w s r) : Finset V :=
  heads g.out p.marker p.high

def triangular (m : Nat) : Nat := m*(m-1)/2

theorem sum_inside_eq (out : V → Finset V) (t : Tournament out) (A : Finset V) :
    (∑ v ∈ A, inside out A v) = triangular A.card := by
  have h := twice_sum_inside out t A
  have h2 : A.card * (A.card - 1) = A.card * A.card - A.card := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  unfold triangular
  omega

theorem marker_degrees (g : Graph V) {k : Nat} {w s : Spec} {r : V → Nat}
    (o : Ordinary k w s) (t : Tournament g.out) (p : Cohorts g w s r) :
    p.marker.card ≤ 2*s.quota+3 ∧ p.high.card ≤ 2*s.quota+1 := by
  have first : p.marker.card ≤ 2*(s.quota+1)+1 := by
    apply tournament_order_le g.out t
    intro v hv
    refine (ordinary_count_subset g.out r p.marker
      (fun w hw => o.active.trans ((p.marker_defs w).mp hw).1) v).trans ?_
    exact ((p.marker_defs v).mp hv).2.1.le
  have second : p.high.card ≤ 2*s.quota+1 := by
    apply tournament_order_le g.out t
    intro v hv
    refine (ordinary_count_subset g.out r p.high (fun w hw => ((p.high_defs w).mp hw).1) v).trans ?_
    exact ((p.high_defs v).mp hv).2.2.1
  exact ⟨by omega, second⟩

theorem sum_markers_eq (g : Graph V) {w s : Spec} {r : V → Nat}
    (p : Cohorts g w s r) :
    ∑ v ∈ p.marker, ordinaryCount g.out r s.soft v = p.marker.card*(s.quota+1) := by
  calc
    _ = ∑ v ∈ p.marker, (s.quota + 1) :=
      Finset.sum_congr rfl fun v hv => ((p.marker_defs v).mp hv).2.1
    _ = _ := by simp

theorem sum_high_le (g : Graph V) {w s : Spec} {r : V → Nat}
    (p : Cohorts g w s r) :
    ∑ v ∈ p.high, ordinaryCount g.out r s.soft v ≤ p.high.card*s.quota := by
  calc
    _ ≤ ∑ v ∈ p.high, s.quota := Finset.sum_le_sum fun v hv => ((p.high_defs v).mp hv).2.2.1
    _ = _ := by simp

theorem external_mem (g : Graph V) {w s : Spec} {r : V → Nat}
    (p : Cohorts g w s r) {v : V} (hv : v ∈ externalHeads g w s r p) :
    v ∉ p.marker ∪ p.high ∧ s.soft ≤ r v ∧ ∃ w ∈ p.marker, v ∈ g.out w := by
  unfold externalHeads heads at hv
  simpa only [Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and,and_assoc] using hv

theorem card_internal_le (g : Graph V) (t : Tournament g.out) (G : Finset V) :
    (internalHeads g G).card ≤ min G.card (triangular G.card) := by
  apply le_min
  · exact Finset.card_le_card (card_heads_out_subset _ _ _)
  · exact (card_heads_le_arcs _ _ _).trans_eq (sum_inside_eq _ t _)

theorem count_heads_split (g : Graph V) {k : Nat} {w s : Spec} {r : V → Nat}
    (o : Ordinary k w s) (p : Cohorts g w s r) (v : V) (hv : v ∈ p.marker) :
    ordinaryCount g.out r s.soft v =
      inside g.out p.marker v + inside g.out p.high v + inside g.out (externalHeads g w s r p) v := by
  let A := p.marker
  let B := p.high
  let E := externalHeads g w s r p
  have AB : Disjoint A B := (p.high_marker_disjoint _ o).symm
  have C : Disjoint (A ∪ B) E := Finset.disjoint_left.mpr fun u hu he => (external_mem _ p he).1 hu
  have eq : (g.out v).filter (fun u => s.soft ≤ r u) =
      (g.out v).filter (· ∈ ((A ∪ B) ∪ E)) := by
    ext u
    simp only [Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨ho,high⟩
      by_cases hA : u ∈ A
      · exact ⟨ho,.inl (.inl hA)⟩
      by_cases hB : u ∈ B
      · exact ⟨ho,.inl (.inr hB)⟩
      refine ⟨ho,.inr ?_⟩
      unfold E externalHeads heads
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, by simpa [A,B] using And.intro hA hB⟩,high⟩,v,hv,ho⟩
    · rintro ⟨ho,(h | h) | h⟩
      · exact ⟨ho,o.active.trans ((p.marker_defs u).mp h).1⟩
      · exact ⟨ho,((p.high_defs u).mp h).1⟩
      · exact ⟨ho,(external_mem _ p h).2.1⟩
  change ((g.out v).filter (fun u => s.soft ≤ r u)).card = _
  rw [eq]
  change inside g.out ((A ∪ B) ∪ E) v = _
  rw [inside_union _ C,inside_union _ AB]

theorem marker_cross_count (g : Graph V) {k : Nat} {w s : Spec} {r : V → Nat}
    (o : Ordinary k w s) (t : Tournament g.out) (p : Cohorts g w s r) :
    p.marker.card * (s.quota+1) =
      triangular p.marker.card + (∑ v ∈ p.marker, inside g.out p.high v) +
      (∑ v ∈ p.marker, inside g.out (externalHeads g w s r p) v) := by
  rw [←sum_markers_eq g p]
  calc
    _ = ∑ v ∈ p.marker, (inside g.out p.marker v + inside g.out p.high v +
        inside g.out (externalHeads g w s r p) v) := Finset.sum_congr rfl (count_heads_split g o p)
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,sum_inside_eq _ t _]


theorem binom_two_eq (m : Nat) : m.choose 2 = triangular m := by
  rw [Nat.choose_two_right]
  rfl

theorem cross_spare (g : Graph V) {k : Nat} {w s : Spec} {r : V → Nat}
    (o : Ordinary k w s) (t : Tournament g.out) (p : Cohorts g w s r) :
    triangular (p.marker.card + p.high.card) + (externalHeads g w s r p).card
      ≤ p.marker.card*(s.quota+1) + p.high.card*s.quota := by
  let A := p.marker ∪ p.high
  let E := externalHeads g w s r p
  have hAB := (p.high_marker_disjoint g o).symm
  have hE : Disjoint A E := Finset.disjoint_left.mpr fun u hu he => (external_mem g p he).1 hu
  have hA : ∀ v ∈ A, s.soft ≤ r v := by
    intro v hv
    exact (Finset.mem_union.mp hv).elim (fun p' => o.active.trans ((p.marker_defs v).mp p').1)
      (fun p' => ((p.high_defs v).mp p').1)
  have hc := sum_inside_le g.out A r hE hA (fun v hv => (external_mem g p hv).2.1)
  have hfirst := sum_inside_eq g.out t A
  have hcard : A.card = p.marker.card+p.high.card := Finset.card_union_of_disjoint hAB
  have hhead : heads g.out p.marker E = E := by
    apply Finset.Subset.antisymm (card_heads_out_subset _ _ _)
    intro v hv
    exact Finset.mem_filter.mpr ⟨hv,(external_mem g p hv).2.2⟩
  have hins' : E.card ≤ ∑ v ∈ A, inside g.out E v := by
    have hs := card_heads_le_arcs g.out p.marker E
    rw [hhead] at hs
    refine hs.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _)
    exact Finset.subset_union_left
  have htotal := Finset.sum_union (f := fun v => ordinaryCount g.out r s.soft v) hAB
  change (∑ v ∈ A, ordinaryCount g.out r s.soft v) = _ at htotal
  rw [htotal, sum_markers_eq g p] at hc
  simpa only [←hcard] using (calc
    triangular A.card + E.card ≤ _ := Nat.add_le_add (le_of_eq hfirst.symm) hins'
    _ ≤ _ := hc
    _ ≤ _ := Nat.add_le_add_left (sum_high_le g p) _)

theorem external_number_le (g : Graph V) {k : Nat} {w s : Spec} {r : V → Nat}
    (o : Ordinary k w s) (t : Tournament g.out) (p : Cohorts g w s r) :
    let m := p.marker.card
    let u := p.high.card
    let e := (externalHeads g w s r p).card
    let rem := m*(s.quota+1)-triangular m
    triangular m ≤ m*(s.quota+1) ∧ e ≤ rem ∧ rem ≤ m*(u+e) ∧
      (simultaneousHeads g w s r p).card ≤ min u (rem-e) := by
  dsimp only
  let E := externalHeads g w s r p
  let M := simultaneousHeads g w s r p
  change triangular p.marker.card ≤ p.marker.card*(s.quota+1) ∧
    E.card ≤ p.marker.card*(s.quota+1)-triangular p.marker.card ∧
    p.marker.card*(s.quota+1)-triangular p.marker.card ≤ p.marker.card*(p.high.card+E.card) ∧
    M.card ≤ min p.high.card (p.marker.card*(s.quota+1)-triangular p.marker.card-E.card)
  have count := marker_cross_count g o t p
  change p.marker.card*(s.quota+1) = triangular p.marker.card +
    (∑ v ∈ p.marker, inside g.out p.high v) + (∑ v ∈ p.marker, inside g.out E v) at count
  have hE : heads g.out p.marker E = E := by
    apply Finset.Subset.antisymm (card_heads_out_subset _ _ _)
    intro v hv
    exact Finset.mem_filter.mpr ⟨hv,(external_mem g p hv).2.2⟩
  have he := card_heads_le_arcs g.out p.marker E
  rw [hE] at he
  have hm := card_heads_le_arcs g.out p.marker p.high
  have hu := Finset.card_le_card (card_heads_out_subset g.out p.marker p.high)
  have upper (A : Finset V) :
      (∑ v ∈ p.marker, inside g.out A v) ≤ p.marker.card*A.card := by
    calc
      _ ≤ ∑ _v ∈ p.marker, A.card := Finset.sum_le_sum (fun v _ =>
        Finset.card_le_card (by
          intro z hz
          exact (Finset.mem_filter.mp hz).2))
      _ = _ := by simp
  have rs := upper p.high
  have re := upper E
  change M.card ≤ p.high.card at hu
  change M.card ≤ _ at hm
  rw [Nat.mul_add p.marker.card p.high.card E.card]
  refine ⟨by omega, by omega, by omega,le_min hu (by omega)⟩

end Lean214.Unary144

-- Source module: Unary144OrdinaryBound
namespace Lean214.Unary144

open scoped BigOperators Classical
open Lean214.Numeric144

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

theorem ordinaryMarked_ge_high (t : Nat) (w s : Spec) :
    ordinaryHigh t w s ≤ ordinaryMarked t w s := by
  unfold ordinaryHigh
  generalize hc : min (w.target 0) (s.target 0) = m
  have bound (r : Nat) (hr : r < m) :
      (if s.soft ≤ r then unaryRise t r (s.target 0) else 0) ≤ ordinaryMarked t w s := by
    have hvalid : r < min (w.target 0) (s.target 0) := by omega
    split
    · rename_i active
      by_cases hz : unaryRise t r (s.target 0) = 0
      · simp [hz]
      · exact (Nat.le_add_right _ _).trans (ordinaryMarked_le hvalid active hz)
    · exact Nat.zero_le _
  have run (n : Nat) (hn : n ≤ m) :
      Numeric.maxN n (fun r => if s.soft ≤ r then unaryRise t r (s.target 0) else 0)
        ≤ ordinaryMarked t w s := by
    induction n with
    | zero => simp [Numeric.maxN]
    | succ n ih =>
      simp only [Numeric.maxN,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,max_le_iff]
      change Numeric.maxN n _ ≤ _ ∧ _
      exact ⟨ih (by omega),bound n (by omega)⟩
  exact run m le_rfl

theorem ordinary_input_rise (t : Nat) {child : (I → Bool) → Nat}
    (H : BoundsProfile 10 child (up t) (down t)) {x : I → Bool} {T : Nat}
    (hp : 0 < T) (hb : T ≤ 10) (h : child x < T) :
    (rising child x (T-1)).card ≤ unaryRise t (child x) T := by
  unfold unaryRise
  apply H.1
  · omega
  · omega
  · omega

theorem ordinary_input_drop (t : Nat) {child : (I → Bool) → Nat}
    (H : BoundsProfile 10 child (up t) (down t)) {x : I → Bool} {S : Nat}
    (hp : 0 < S) (hb : child x ≤ 10) (h : S ≤ child x) :
    (falling child x (S-1)).card ≤ unaryDrop t S (child x) := by
  unfold unaryDrop intervalEntry
  have hz : 0 < child x := hp.trans_le h
  have hs : S-1 ≤ child x-1 := by omega
  have hr : child x-1 < 10 := by omega
  have hx : child x = child x-1+1 := by omega
  simp only [if_pos (show 0 < S ∧ S ≤ child x ∧ child x ≤ 10 from ⟨hp,h,hb⟩)]
  exact H.2 x _ _ hs hr hx

/- Two disjoint cohorts and a subset of the second with its additional event charge. -/
theorem sum_marked_fee (A M : Finset V) (subset : M ⊆ A) (f : V → Nat)
    (high marked : Nat) (hle : high ≤ marked)
    (boundM : ∀ x ∈ M, f x ≤ marked)
    (bound : ∀ x ∈ A, x ∉ M → f x ≤ high) :
    ∑ x ∈ A, f x ≤ A.card*high + M.card*(marked-high) := by
  have dis : Disjoint (A \ M) M :=
    Finset.disjoint_left.mpr fun v hv hm => (Finset.mem_sdiff.mp hv).2 hm
  have hSplit : A \ M ∪ M = A := by
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  have sumEq := Finset.sum_union (f := f) dis
  have sizeEq := Finset.card_union_of_disjoint dis
  rw [hSplit] at sumEq sizeEq
  have hs : (∑ v ∈ A \ M, f v) ≤ (A \ M).card*high := by
    calc
      _ ≤ ∑ _v ∈ A \ M, high := Finset.sum_le_sum fun v hv =>
        bound v (Finset.mem_sdiff.mp hv).1 (Finset.mem_sdiff.mp hv).2
      _ = _ := by simp
  have hm : (∑ v ∈ M, f v) ≤ M.card*marked := by
    calc
      _ ≤ ∑ _v ∈ M, marked := Finset.sum_le_sum boundM
      _ = _ := by simp
  calc
    _ ≤ (A \ M).card*high + M.card*marked := by omega
    _ = _ := by
      have he : marked-high+high=marked := by omega
      have hmul := congrArg (M.card * ·) he
      rw [Nat.mul_add] at hmul
      rw [sizeEq,Nat.add_mul]
      omega

end Lean214.Unary144

-- Source module: Unary144OrdinaryGain
namespace Lean214.Unary144

open scoped BigOperators Classical
open Lean214.Numeric144
set_option maxHeartbeats 2000000

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

/- A strict cap on candidates with few outward arcs to a fixed active set.
The second field covers the cycle case where the three active heads have
at most one outgoing failure apiece. -/
structure OrdinaryCaps (g : Graph V) : Prop where
  prefixBound : ∀ (A : Finset V) (q : Nat),
    (Finset.univ.filter fun v => v ∉ A ∧ inside g.out A v ≤ q).card
      ≤ Graph144.paleyCap A.card q
  cycle : ∀ (A : Finset V), A.card = 3 →
    (∀ v ∈ A, inside g.out A v ≤ 1) →
    (Finset.univ.filter fun v => v ∉ A ∧ inside g.out A v ≤ 1).card
      ≤ Graph144.paleyCycleCap

theorem low_card_cap (g : Graph V) {k : Nat} {w s : Spec} {r : V → Nat}
    (o : Ordinary k w s) (caps : OrdinaryCaps g) (p : Cohorts g w s r) :
    p.low.card ≤ ordinaryCap s.quota p.marker.card p.high.card (externalHeads g w s r p).card := by
  let E := externalHeads g w s r p
  let H := p.marker ∪ p.high
  let A := H ∪ E
  have hd : Disjoint p.marker p.high := (p.high_marker_disjoint g o).symm
  have he : Disjoint H E := Finset.disjoint_left.mpr fun v h mem => (external_mem g p mem).1 h
  have cardH : H.card=p.marker.card+p.high.card := Finset.card_union_of_disjoint hd
  have cardA : A.card=p.marker.card+p.high.card+E.card := by
    rw [show A.card = H.card+E.card from Finset.card_union_of_disjoint he,cardH]
  have hactive : ∀ v ∈ A, s.soft ≤ r v := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv|hv
    · rcases Finset.mem_union.mp hv with hv|hv
      · exact o.active.trans ((p.marker_defs v).mp hv).1
      · exact ((p.high_defs v).mp hv).1
    · exact (external_mem g p hv).2.1
  have sub : p.low ⊆ (Finset.univ.filter fun v => v ∉ A ∧ inside g.out A v ≤ s.quota) := by
    intro v hv
    have h := (p.low_defs v).mp hv
    have no : v ∉ A := fun ha => (Nat.not_le_of_lt h.1) (hactive v ha)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,no,
      (ordinary_count_subset g.out r A hactive v).trans h.2.2⟩
  have plain := (Finset.card_le_card sub).trans (caps.prefixBound A s.quota)
  rw [cardA] at plain
  unfold ordinaryCap
  dsimp only
  split
  · rename_i special
    rcases special with ⟨one,zero,three,none⟩
    have emptyM : p.marker = ∅ := Finset.card_eq_zero.mp zero
    have emptyE : E = ∅ := Finset.card_eq_zero.mp none
    have equal : A=p.high := by simp [A,H,emptyM,emptyE]
    have cap3 := caps.cycle A (by rw [equal,three]) (fun v hv => by
      rw [equal] at hv ⊢
      exact (ordinary_count_subset g.out r p.high
        (fun v h => ((p.high_defs v).mp h).1) v).trans (one ▸ ((p.high_defs v).mp hv).2.2.1))
    rw [one] at sub
    exact le_min plain ((Finset.card_le_card sub).trans cap3)
  · exact plain

private noncomputable def relevantMarker (g : Graph V) (w s : Spec) (r : V → Nat)
    (p : Cohorts g w s r) (v : V) : Prop :=
  w.soft ≤ r v ∧ ∃ a ∈ p.marker, v ∈ g.out a

theorem rising_le_ordinaryRaw (g : Graph V) (tournament : Tournament g.out)
    (caps : OrdinaryCaps g) (recipe : Fin 10 → Spec) (hn : Nested g recipe)
    (valid : ∀ j, Valid 10 (recipe j))
    (child : (I → Bool) → Nat) (child_le : ∀ x, child x ≤ 10)
    (t : Nat) (scale : Nat)
    (hp : BoundsProfile 10 child (fun i j => scale*up t i j) (fun i j => scale*down t i j))
    (x : V × I → Bool) (a c : Fin 10) (o : Ordinary 10 (recipe a) (recipe c))
    (old : ¬ levelWins g (recipe a) (socketRanks child x)) :
    (rising (compose g recipe child) x c).card ≤ scale*ordinaryRaw t (recipe a) (recipe c) := by
  classical
  let w := recipe a
  let s := recipe c
  have targetOrder : w.target 0 ≤ s.target 0 := o.target
  let r := socketRanks child x
  let p := cohorts g w s r (fun v => unaryRise t (r v) (s.target 0) ≠ 0)
  let own (v : V) := rising child (socketInput x v) (s.target 0-1)
  let fall (v : V) := falling child (socketInput x v) (s.soft-1)
  let ownActive (v : V) := v ∈ p.low ∨ v ∈ p.high
  let repairActive (v : V) := relevantMarker g w s r p v
  let charge (v : V) := (if ownActive v then own v else ∅) ∪ (if repairActive v then fall v else ∅)
  have cover (v : V) (b : I) (mem : (v,b) ∈ rising (compose g recipe child) x c) : b ∈ charge v := by
    have hh := (Finset.mem_filter.mp mem).2
    unfold compose at hh
    obtain ⟨z,hz⟩ := (levelWins_iff_le_rank g recipe hn _ _).mpr hh
    let next := socketRanks child (flip x {(v,b)})
    have away : ∀ u, u ≠ v → next u = r u := by
      intro u hu
      unfold next
      rw [socketRanks_flip, Function.update_of_ne hu]
    have hs : next v = child (flip (socketInput x v) {b}) := by
      unfold next
      rw [socketRanks_flip,Function.update_self]
    have includeOwn (hEq : v=z) (small : r z < w.target 0) (hit : s.target 0 ≤ next v) :
        p.highEnabled z := by
      subst z
      have pT : 0 < s.target 0 := (valid c).target_pos _ (Nat.zero_le _)
      have top : s.target 0 ≤ 10 := (valid c).target_le _ (Nat.zero_le _)
      have mem : b ∈ own v := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        rw [←hs]
        omega
      have ub := hp.1 (socketInput x v) (r v) (s.target 0-1)
        (by have ht := o.target; omega) (by omega) (by change r v < r v+1; omega)
      change (own v).card ≤ scale*(unaryRise t (r v) (s.target 0)) at ub
      by_contra H0
      change ¬(unaryRise t (r v) (s.target 0) ≠ 0) at H0
      simp only [not_not] at H0
      rw [H0,Nat.mul_zero] at ub
      have hn := Finset.card_pos.mpr ⟨b,mem⟩
      omega
    have hrank (i : V) : r i ≤ 10 := child_le (socketInput x i)
    have hnext (i : V) : next i ≤ 10 := child_le (socketInput (flip x {(v,b)}) i)
    have o' : Ordinary 10 w s := o
    have zold : ¬ rowWins g w r z := fun h => old ⟨z,h⟩
    have znew : rowWins g s next z := by
      change rowWins g (recipe c) (socketRanks child (flip x {(v,b)})) z
      have flipEq (Da Db : DecidableEq (V × I)) :
          @flip _ Da x {(v,b)} = @flip _ Db x {(v,b)} := by
        rw [Subsingleton.elim Da Db]
      convert hz using 2 <;> apply flipEq
    obtain hself|hguard := repair_in_cohorts g o' hrank hnext p away zold znew includeOwn
    · obtain ⟨same,act,imp⟩ := hself
      subst z
      apply Finset.mem_union_left
      have ha : ownActive v := act
      rw [if_pos ha]
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change s.target 0 - 1 + 1 ≤ child (flip (socketInput x v) {b})
      rw [←hs]
      have hT : 0 < s.target 0 := (valid c).target_pos _ (Nat.zero_le _)
      omega
    · obtain ⟨marker,test,act,imp⟩ := hguard
      apply Finset.mem_union_right
      have found : repairActive v := ⟨act,z,marker,test⟩
      simp only [if_pos found]
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      change child (flip (socketInput x v) {b}) < s.soft-1+1
      rw [←hs]
      have spos : 0 < s.soft := (valid c).soft_pos
      omega
  have card := card_le_socket_sum _ charge cover
  let E := externalHeads g w s r p
  let J := internalHeads g p.marker
  let M := simultaneousHeads g w s r p
  let m := p.marker.card
  let u := p.high.card
  let e := E.card
  let high := ordinaryHigh t w s
  let marked := ordinaryMarked t w s
  have posT : 0 < s.target 0 := (valid c).target_pos _ (Nat.zero_le _)
  have topT : s.target 0 ≤ 10 := (valid c).target_le _ (Nat.zero_le _)
  have posS : 0 < s.soft := (valid c).soft_pos
  have rh (v : V) : r v ≤ 10 := child_le _
  have own_bound (v : V) (hv : r v < w.target 0) :
      (own v).card ≤ scale*unaryRise t (r v) (s.target 0) := by
    unfold own
    unfold unaryRise
    have h1 : r v ≤ s.target 0-1 := by omega
    have h2 : s.target 0-1 < 10 := by omega
    have h3 : child (socketInput x v) < r v+1 := by change r v < r v+1; omega
    exact hp.1 _ _ _ h1 h2 h3
  have drop_bound (v : V) (ha : s.soft ≤ r v) :
      (fall v).card ≤ scale*unaryDrop t s.soft (r v) := by
    have h := hp.2 (socketInput x v) (s.soft-1) (r v-1) (by omega) (by have h := rh v; omega)
      (by change r v=r v-1+1; omega)
    simpa [fall,unaryDrop,intervalEntry,posS,ha,rh] using h
  have low_price (v : V) (hv : v ∈ p.low) :
      (own v).card ≤ scale*ordinaryLow t w s := by
    obtain ⟨quiet,small,_⟩ := (p.low_defs v).mp hv
    have hh : r v < min (w.target 0) (s.target 0) := by exact lt_min small (small.trans_le targetOrder)
    exact (own_bound v small).trans (Nat.mul_le_mul_left _ (ordinaryLow_le hh quiet))
  have high_price (v : V) (hv : v ∈ p.high) :
      (own v).card ≤ scale*high := by
    obtain ⟨active,small,_⟩ := (p.high_defs v).mp hv
    have hh : r v < min (w.target 0) (s.target 0) := by exact lt_min small (small.trans_le targetOrder)
    exact (own_bound v small).trans (Nat.mul_le_mul_left _ (ordinaryHigh_le hh active))
  -- Restricting to vertices with a possible positive profile is harmless.
  let extra (v : V) := if repairActive v then (fall v).card else 0
  let highFee (v : V) := (own v).card+extra v
  have high_plain (v : V) (hv : v ∈ p.high) (notM : v ∉ M) : highFee v ≤ scale*high := by
    have impossible : ¬ repairActive v := by
      intro a
      exact notM (Finset.mem_filter.mpr ⟨hv,a.2⟩)
    simpa [highFee,extra,impossible] using high_price v hv
  have hMarked := ordinaryMarked_ge_high t w s
  have high_special (v : V) (hv : v ∈ M) : highFee v ≤ scale*marked := by
    have highMem : v ∈ p.high := card_heads_out_subset _ _ _ hv
    obtain ⟨active,small,_,nz⟩ := (p.high_defs v).mp highMem
    have validR : r v < min (w.target 0) (s.target 0) := by exact lt_min small (small.trans_le targetOrder)
    by_cases act : repairActive v
    · have rankOld : w.soft ≤ r v := act.1
      have nonzero : unaryRise t (r v) (s.target 0) ≠ 0 := nz
      have hh := ordinaryMarked_le (t:=t) validR active nonzero
      simp only [if_pos rankOld] at hh
      have sides := Nat.add_le_add (own_bound v small) (drop_bound v active)
      rw [←Nat.mul_add] at sides
      exact (by simpa [highFee,extra,act] using sides : highFee v ≤ _).trans (Nat.mul_le_mul_left _ hh)
    · simpa [highFee,extra,act] using (high_price v highMem).trans (Nat.mul_le_mul_left scale hMarked)
  have hnonzero : high = 0 → u = 0 := by
    intro zero
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨active,small,_,nz⟩ := (p.high_defs v).mp hv
    have hh : r v < min (w.target 0) (s.target 0) := by exact lt_min small (small.trans_le targetOrder)
    have hp' : unaryRise t (r v) (s.target 0) ≤ high := ordinaryHigh_le hh active
    exact nz (Nat.eq_zero_of_le_zero (zero ▸ hp'))
  have hdis : Disjoint p.marker p.high := (p.high_marker_disjoint g o).symm
  have notLow (v : V) (hv : v ∈ p.low) :
      v ∉ p.high ∧ v ∉ p.marker ∧ v ∉ E ∧ ¬ repairActive v := by
    have hm := ((p.low_defs v).mp hv).1
    refine ⟨fun hm' => ?_,fun hm' => ?_,fun hm' => ?_,fun hm' => ?_⟩
    · exact (Nat.not_le_of_lt hm) ((p.high_defs v).mp hm').1
    · exact (Nat.not_le_of_lt hm) (o.active.trans ((p.marker_defs v).mp hm').1)
    · exact (Nat.not_le_of_lt hm) (external_mem _ p hm').2.1
    · exact (Nat.not_le_of_lt hm) (o.cutoff.trans hm'.1)
  have noOwn (v : V) (hv : repairActive v) (notG : v ∉ p.marker) (notH : v ∉ p.high) :
      v ∈ E := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩,
      o.cutoff.trans hv.1⟩,hv.2⟩
    simpa using And.intro notG notH
  let bill (v : V) :=
    (if v ∈ p.low then (own v).card else 0) +
    (if v ∈ p.high then highFee v else 0) +
    (if v ∈ J then extra v else 0) +
    (if v ∈ E then extra v else 0)
  have charges (v : V) : (charge v).card ≤ bill v := by
    by_cases low : v ∈ p.low
    · have hn := notLow v low
      have hJ : v ∉ J := fun h => hn.2.1 (card_heads_out_subset _ _ _ h)
      have ho : ownActive v := .inl low
      simp [bill,charge,low,hn.1,hn.2.2.1,hn.2.2.2,hJ,ho]
    · by_cases hh : v ∈ p.high
      · have ho : ownActive v := .inr hh
        have union := Finset.card_union_le (own v) (if repairActive v then fall v else ∅)
        have eq : (if repairActive v then fall v else ∅).card = extra v := by
          by_cases act : repairActive v <;> simp [extra,act]
        rw [show charge v = own v ∪ (if repairActive v then fall v else ∅) by simp [charge,ho]]
        refine union.trans ?_
        rw [eq]
        unfold bill highFee
        simp only [if_neg low,if_pos hh,Nat.zero_add]
        omega
      · have oh : ¬ ownActive v := fun x => x.elim low hh
        by_cases act : repairActive v
        · by_cases gm : v ∈ p.marker
          · have hJ : v ∈ J := Finset.mem_filter.mpr ⟨gm,act.2⟩
            simp [charge,oh,act,bill,low,hh,hJ,extra]
          · have hE := noOwn v act gm hh
            simp [charge,oh,act,bill,low,hh,hE,extra]
        · simp [charge,oh,act]
  have lowSum : (∑ v ∈ p.low,(own v).card) ≤
      p.low.card*(scale*ordinaryLow t w s) := by
    simpa using Finset.sum_le_sum (s:=p.low) (fun v hv => low_price v hv)
  have highSum := sum_marked_fee p.high M (card_heads_out_subset _ _ _) highFee
    (scale*high) (scale*marked) (Nat.mul_le_mul_left _ hMarked) high_special high_plain
  have j_price (v : V) (hv : v ∈ J) : extra v ≤ scale*ordinaryInternal t w s := by
    by_cases act : repairActive v
    · have mm : v ∈ p.marker := card_heads_out_subset _ _ _ hv
      have br := ((p.marker_defs v).mp mm).1
      have dd := unaryDrop_le_tail (t:=t) (threshold:=s.soft) (base:=max w.soft (s.target 0))
        (r:=r v) (max_le act.1 br) (rh v)
      simpa [extra,act,ordinaryInternal] using
        (drop_bound v (o.cutoff.trans act.1)).trans (Nat.mul_le_mul_left scale dd)
    · simp [extra,act]
  have e_price (v : V) (_hv : v ∈ E) : extra v ≤ scale*ordinaryExternal t w s := by
    by_cases act : repairActive v
    · have dd := unaryDrop_le_tail (t:=t) (threshold:=s.soft) act.1 (rh v)
      simpa [extra,act,ordinaryExternal] using
        (drop_bound v (o.cutoff.trans act.1)).trans (Nat.mul_le_mul_left scale dd)
    · simp [extra,act]
  have jSum : (∑ v ∈ J,extra v) ≤ J.card*(scale*ordinaryInternal t w s) := by
    simpa using Finset.sum_le_sum (s:=J) (fun v hv => j_price v hv)
  have eSum : (∑ v ∈ E,extra v) ≤ e*(scale*ordinaryExternal t w s) := by
    simpa [e] using Finset.sum_le_sum (s:=E) (fun v hv => e_price v hv)
  have hc := low_card_cap g o caps p
  have hJ := card_internal_le g tournament p.marker
  have hd := marker_degrees g o tournament p
  have hx := external_number_le g o tournament p
  have spare := cross_spare g o tournament p
  have badq : w.quota ≠ s.quota → m = 0 := by
    intro hn
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact hn ((p.marker_defs v).mp hv).2.2.2
  have feasible : OrdinaryFeasible w.quota s.quota high m u e := by
    refine ⟨hd.1,badq,hd.2,hnonzero,?_,?_,?_,?_⟩ <;>
      simp only [binom_two_eq] <;> first | exact hx.1 | exact spare | exact hx.2.1 | exact hx.2.2.1
  have collapse (A : Finset V) (f : V → Nat) :
      (∑ v, if v ∈ A then f v else 0) = ∑ v ∈ A,f v := by
    rw [←Finset.sum_filter]
    simp
  have whole : (∑ v, (charge v).card) ≤
      (∑ v ∈ p.low,(own v).card)+(∑ v ∈ p.high,highFee v)+
      (∑ v ∈ J,extra v)+(∑ v ∈ E,extra v) := by
    refine (Finset.sum_le_sum fun v _ => charges v).trans ?_
    simp only [bill,Finset.sum_add_distrib,collapse, le_refl]
  have lowTerm := lowSum.trans (Nat.mul_le_mul_right _ hc)
  have jTerm := jSum.trans (Nat.mul_le_mul_right _ hJ)
  have highTerm := highSum.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hx.2.2.2) _)
  have terms := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add lowTerm highTerm) jTerm) eSum
  have stated : (∑ v ∈ p.low,(own v).card)+(∑ v ∈ p.high,highFee v)+
      (∑ v ∈ J,extra v)+(∑ v ∈ E,extra v) ≤ scale*ordinaryState t w s m u e := by
    have eq : scale*marked-scale*high = scale*(marked-high) :=
      (Nat.mul_sub_left_distrib scale marked high).symm
    simp only [eq] at terms
    refine terms.trans (le_of_eq ?_)
    unfold ordinaryState
    simp only [binom_two_eq]
    ring
  exact card.trans (whole.trans (stated.trans (Nat.mul_le_mul_left _ (ordinaryState_le_ordinaryRaw feasible))))

end Lean214.Unary144

-- Source module: Unary144ConcreteOrdinary
namespace Lean214.Concrete144

open Lean214.Unary144 Lean214.Graph144 Lean214.Numeric144

private theorem inside_eq (H : Finset Paley) (v : Paley) :
    inside paleyOut H v = (paleyOut v ∩ H).card := by
  unfold inside
  congr 1

theorem unaryCaps : OrdinaryCaps unaryGraph := by
  refine ⟨?_,?_⟩
  · intro A q
    simpa [unaryGraph,inside_eq,prefixRows] using paleyPrefixCap_bound A q
  · intro A h ha
    have hh : ∀ v ∈ A, (paleyOut v ∩ A).card ≤ 1 := by
      simpa [unaryGraph,inside_eq] using ha
    simpa [unaryGraph,inside_eq,prefixRows] using paleyCycleCap_bound A h hh

theorem unaryTournament : Tournament unaryGraph.out :=
  ⟨paleyOut_loopless,paleyTournament⟩

private theorem unary_ord_data :
    ∀ a c : Fin 10, a ≤ c → (unarySpecs c).hard = 11 →
      let w := unarySpecs a
      let s := unarySpecs c
      10 < w.hard ∧ 10 < s.hard ∧ s.soft ≤ w.soft ∧ s.quota ≤ w.quota ∧
        w.target 0 ≤ s.target 0 ∧ s.soft ≤ s.target 0 ∧
        (∀ d : Fin 5, d.val ≤ w.quota → w.target d.val = w.target 0) ∧
        (∀ d : Fin 5, d.val ≤ s.quota → s.target d.val = s.target 0) ∧
        w.quota < 5 ∧ s.quota < 5 := by
  decide +kernel

theorem unaryOrdinary (a c : Fin 10) (hac : a ≤ c) (hc : (unarySpecs c).hard = 11) :
    Ordinary 10 (unarySpecs a) (unarySpecs c) := by
  obtain ⟨hw,hs,cor,quo,tar,act,consW,consS,qW,qS⟩ := unary_ord_data a c hac hc
  exact ⟨hw,hs,cor,quo,tar,fun d h => consW ⟨d,h.trans_lt qW⟩ h,
    fun d h => consS ⟨d,h.trans_lt qS⟩ h,act⟩

end Lean214.Concrete144

-- Source module: Unary144Stage
namespace Lean214.Concrete144

open Lean214.Unary144 Lean214.Graph144 Lean214.Numeric144
open scoped Classical

/- The remaining warm transfer can be checked independently of the ordinary
gain and all loss cases. -/
def WarmTransfer144 : Prop :=
  ∀ {I : Type} [Fintype I] (child : (I → Bool) → Nat) (child_le : ∀ x, child x ≤ 10)
    (scale t : Nat) (ht : t = 0 ∨ t = 5)
    (hp : BoundsProfile 10 child (fun i j => scale*up t i j) (fun i j => scale*down t i j))
    (x : Paley × I → Bool) (a c : Fin 10) (ac : a ≤ c)
    (hc : (unarySpecs c).hard ≠ 11)
    (ok : warmOK t (unarySpecs a) (unarySpecs c) (warmSummary t a c) = true)
    (old : ¬ Unary144.levelWins unaryGraph (unarySpecs a) (socketRanks child x)),
    (rising (compose unaryGraph unarySpecs child) x c).card ≤
      scale * warmRaw t (unarySpecs c).quota (warmSummary t a c)

theorem unaryStageTransfer (warm : WarmTransfer144) (t : Nat) (ht : t = 0 ∨ t = 5) :
    StageBounds unaryGate t := by
  unfold StageBounds unaryGate
  apply Gate144.stageTransfer_ofUnary
  intro I _ child C child_le P
  apply profile_of_local
  · intro x i j ij old
    obtain ⟨a,c,ia,ac,cj,hcalc⟩ := unary_gain_witness ht ij
    have newOld : ¬ Unary144.levelWins unaryGraph (unarySpecs a) (socketRanks child x) :=
      fun h => old (unaryNested _ i a ia h)
    have different := Finset.card_le_card (rising_antitone (compose unaryGraph unarySpecs child) x cj)
    refine different.trans ?_
    by_cases isOrd : (unarySpecs c).hard = 11
    · rw [if_pos isOrd] at hcalc
      have core := rising_le_ordinaryRaw unaryGraph unaryTournament unaryCaps unarySpecs unaryNested
        unary_valid child child_le t C P x a c (unaryOrdinary a c ac isOrd) newOld
      exact core.trans (Nat.mul_le_mul_left _ hcalc)
    · rw [if_neg isOrd] at hcalc
      exact (warm child child_le C t ht P x a c ac isOrd hcalc.1 newOld).trans
        (Nat.mul_le_mul_left _ hcalc.2)
  · intro x i j ij ranks
    exact unaryConcreteLoss child child_le C t ht P x i j ij ranks

end Lean214.Concrete144

-- Source module: Final144
namespace Lean214.Concrete144

/- The graph tuple used by the five-stage profile certificate. -/
def signedStages144 : SignedStages :=
  ⟨Graph144.signed181, Graph144.signed145⟩

/- For integration, isolate the paired-stage transfers from the unary transfer. -/
theorem assembleStages144 (warm : WarmTransfer144)
    (pair :
      ∀ t : Fin 10, t.val % 5 ≠ 0 →
        StageBounds (stages signedStages144 ⟨t.val%5,Nat.mod_lt _ (by decide)⟩) t.val) :
    SensitivityCampaign.AchievesExponent (2.144 : ℝ) := by
  apply achieve signedStages144
  intro t
  by_cases h : t.val % 5 = 0
  · have ts : t.val = 0 ∨ t.val = 5 := by have := t.isLt; omega
    have he : (⟨t.val%5,Nat.mod_lt _ (by decide)⟩ : Fin 5) = 0 := Fin.ext h
    rw [he]
    exact unaryStageTransfer warm t.val ts
  · exact pair t h

end Lean214.Concrete144

-- Source module: Unary144WarmLocal
namespace Lean214.Unary144

open scoped Classical

variable {V : Type} [DecidableEq V]

/- A touched outgoing guard contributes its old or new indicator to the same
remaining count. -/
theorem countAt_change_one (g : Graph V) {r r' : V → Nat} {v w : V} (t : Nat)
    (hw : w ∈ g.out v) (away : ∀ u, u ≠ w → r' u = r u) :
    countAt g t r v = Transfer.failures ((g.out v).erase w) t r + (if t ≤ r w then 1 else 0) ∧
    countAt g t r' v = Transfer.failures ((g.out v).erase w) t r + (if t ≤ r' w then 1 else 0) := by
  constructor
  · exact Transfer.failures_split hw t r
  · unfold countAt
    rw [Transfer.failures_split hw]
    congr 1
    apply Transfer.failures_congr
    intro u hu
    exact away u (Finset.ne_of_mem_erase hu)

theorem repair_self (g : Graph V) (s : Spec) {r r' : V → Nat} {v : V}
    (away : ∀ u, u ≠ v → r' u = r u)
    (old : ¬ rowWins g s r v) (new : rowWins g s r' v) :
    hardCount g s r v = 0 ∧ softCount g s r v ≤ s.quota ∧
      r v < s.target (softCount g s r v) ∧ s.target (softCount g s r v) ≤ r' v := by
  have hc (t : Nat) : countAt g t r' v = countAt g t r v := by
    apply countAt_congr
    intro u hu
    exact away u (fun e => g.loopless v (e ▸ hu))
  obtain ⟨hh, hs, ht⟩ := new
  change countAt g s.hard r' v = 0 at hh
  change countAt g s.soft r' v ≤ s.quota at hs
  change s.target (countAt g s.soft r' v) ≤ r' v at ht
  rw [hc] at hh hs ht
  refine ⟨hh, hs, ?_, ht⟩
  exact lt_of_not_ge (fun h => old ⟨hh,hs,h⟩)

structure GuardRepair (g : Graph V) (s : Spec) (r r' : V → Nat) (v w : V) : Prop where
  edge : w ∈ g.out v
  old_soft : s.soft ≤ r w
  quota : softCount g s r v ≤ s.quota + 1
  hard : hardCount g s r v = if s.hard ≤ r w then 1 else 0
  new_below_hard : r' w < s.hard
  soft_changes : r' w < s.soft →
    0 < softCount g s r v ∧ softCount g s r' v = softCount g s r v - 1
  soft_unchanged : s.soft ≤ r' w →
    hardCount g s r v = 1 ∧ softCount g s r' v = softCount g s r v
  new_quota : softCount g s r' v ≤ s.quota
  new_target : s.target (softCount g s r' v) ≤ r v

theorem repair_guard (g : Graph V) {k : Nat} (s : Spec) (ok : Valid k s)
    {r r' : V → Nat} {v w : V} (ne : v ≠ w) (away : ∀ u, u ≠ w → r' u = r u)
    (old : ¬ rowWins g s r v) (new : rowWins g s r' v) :
    GuardRepair g s r r' v w := by
  have hv := away v ne
  have edge : w ∈ g.out v := by
    by_contra! hn
    have h : rowWins g s r' v ↔ rowWins g s r v :=
      rowWins_congr g s v hv (fun u hu => away u (fun he => hn (he ▸ hu)))
    exact old (h.mp new)
  have ⟨hb₁,hb₂⟩ := countAt_change_one g s.hard edge away
  have ⟨hs₁,hs₂⟩ := countAt_change_one g s.soft edge away
  change hardCount g s r v = _ at hb₁
  change hardCount g s r' v = _ at hb₂
  change softCount g s r v = _ at hs₁
  change softCount g s r' v = _ at hs₂
  obtain ⟨newH, newS, newT⟩ := new
  rw [hv] at newT
  have hhNew := (countAt_eq_zero g).mp newH _ edge
  simp only [Nat.not_le_of_lt hhNew, if_false, Nat.add_zero] at hb₂
  have hHard : hardCount g s r v = if s.hard ≤ r w then 1 else 0 := by omega
  have hSoft : s.soft ≤ r w := by
    by_contra! hl
    have hh := hl.trans_le ok.soft_le_hard
    have hard0 : hardCount g s r v = 0 := by simp [hHard, Nat.not_le_of_lt hh]
    simp only [Nat.not_le_of_lt hl, if_false, Nat.add_zero] at hs₁
    have softle : softCount g s r v ≤ softCount g s r' v := by omega
    exact old ⟨hard0, softle.trans newS, (ok.target_mono _ _ softle newS).trans newT⟩
  simp only [hSoft, if_true] at hs₁
  have hCount : 0 < softCount g s r v := by omega
  refine ⟨edge,hSoft,by omega,hHard,hhNew,?_,?_,newS,newT⟩
  · intro h
    simp only [Nat.not_le_of_lt h, if_false, Nat.add_zero] at hs₂
    exact ⟨hCount, by omega⟩
  · intro h
    simp only [h, if_true] at hs₂
    have he : softCount g s r' v = softCount g s r v := hs₂.trans hs₁.symm
    refine ⟨?_,he⟩
    by_cases h0 : s.hard ≤ r w
    · simp [hHard,h0]
    · have hard0 : hardCount g s r v = 0 := by simp [hHard,h0]
      exact (old ⟨hard0,he ▸ newS,he ▸ newT⟩).elim

/- Guard repairs occur only at a head already satisfying the minimum possible
target for the strong predicate. -/
theorem GuardRepair.head_satisfies_hard {g : Graph V} {s : Spec} {r r' : V → Nat}
    {v w : V} (h : GuardRepair g s r r' v w)
    (targetGe : ∀ d ≤ s.quota, s.hard ≤ s.target d) : s.hard ≤ r v :=
  (targetGe _ h.new_quota).trans h.new_target

end Lean214.Unary144

-- Source module: Unary144WarmEncode
namespace Lean214.Unary144

open Numeric144
open scoped Classical BigOperators

variable {V : Type} [DecidableEq V]

def softBlockers (g : Graph V) (s : Spec) (r : V → Nat) (v : V) : Finset V :=
  (g.out v).filter fun w => s.soft ≤ r w

structure WarmEncoding (g : Graph V) (s : Spec) (r : V → Nat) (v : V) where
  first : V
  second : V
  elems : softBlockers g s r v =
    (if 0 < softCount g s r v then {first} else ∅) ∪
      (if 1 < softCount g s r v then {second} else ∅)
  distinct : 1 < softCount g s r v → first ≠ second

noncomputable def chooseWarmEncoding (g : Graph V) (s : Spec) (r : V → Nat) (v : V)
    (h : softCount g s r v ≤ 2) : WarmEncoding g s r v := by
  have hd : (softBlockers g s r v).card = softCount g s r v := rfl
  by_cases h0 : softCount g s r v = 0
  · refine ⟨v,v,?_,by omega⟩
    have he := Finset.card_eq_zero.mp (hd.trans h0)
    simp [he,h0]
  by_cases h1 : softCount g s r v = 1
  · let u := Classical.choose (Finset.card_eq_one.mp (hd.trans h1))
    refine ⟨u,v,?_,by omega⟩
    have he : softBlockers g s r v = {u} :=
      Classical.choose_spec (Finset.card_eq_one.mp (hd.trans h1))
    simp [he,h1]
  · have h2 : softCount g s r v = 2 := by omega
    let u := Classical.choose (Finset.card_eq_two.mp (hd.trans h2))
    have hu : ∃ w, u ≠ w ∧ softBlockers g s r v = {u,w} :=
      Classical.choose_spec (Finset.card_eq_two.mp (hd.trans h2))
    let w := Classical.choose hu
    have hw : u ≠ w ∧ softBlockers g s r v = {u,w} := Classical.choose_spec hu
    refine ⟨u,w,?_,fun _ => hw.1⟩
    rw [hw.2,h2]
    ext y
    simp

variable {g : Graph V} {s : Spec} {r : V → Nat} {v : V}

def WarmEncoding.rank0 (E : WarmEncoding g s r v) : Nat :=
  if 0 < softCount g s r v then r E.first else 0

def WarmEncoding.rank1 (E : WarmEncoding g s r v) : Nat :=
  if 1 < softCount g s r v then r E.second else 0

theorem WarmEncoding.mem {E : WarmEncoding g s r v} {w : V} :
    w ∈ softBlockers g s r v ↔
      (0 < softCount g s r v ∧ w = E.first) ∨ (1 < softCount g s r v ∧ w = E.second) := by
  rw [E.elems, Finset.mem_union]
  by_cases h0 : 0 < softCount g s r v <;> by_cases h1 : 1 < softCount g s r v <;>
    simp [h0,h1]

theorem WarmEncoding.rank0_spec (E : WarmEncoding g s r v) :
    if 0 < softCount g s r v then s.soft ≤ E.rank0 else E.rank0 = 0 := by
  by_cases hd : 0 < softCount g s r v
  · have h := (Finset.mem_filter.mp (E.mem.mpr (.inl ⟨hd,rfl⟩))).2
    simpa [rank0,hd] using h
  · simp [rank0,hd]

theorem WarmEncoding.rank1_spec (E : WarmEncoding g s r v) :
    if 1 < softCount g s r v then s.soft ≤ E.rank1 else E.rank1 = 0 := by
  by_cases hd : 1 < softCount g s r v
  · have h := (Finset.mem_filter.mp (E.mem.mpr (.inr ⟨hd,rfl⟩))).2
    simpa [rank1,hd] using h
  · simp [rank1,hd]

theorem WarmEncoding.rank0_le (E : WarmEncoding g s r v) {k : Nat} (K : ∀ w, r w ≤ k) :
    E.rank0 ≤ k := by
  unfold rank0
  split
  · exact K _
  · exact Nat.zero_le _

theorem WarmEncoding.rank1_le (E : WarmEncoding g s r v) {k : Nat} (K : ∀ w, r w ≤ k) :
    E.rank1 ≤ k := by
  unfold rank1
  split
  · exact K _
  · exact Nat.zero_le _

theorem WarmEncoding.count (E : WarmEncoding g s r v) {t : Nat} (ht : s.soft ≤ t) :
    countAt g t r v =
      (if 0 < softCount g s r v ∧ t ≤ E.rank0 then 1 else 0) +
      (if 1 < softCount g s r v ∧ t ≤ E.rank1 then 1 else 0) := by
  have he : (g.out v).filter (fun u => t ≤ r u) =
      (softBlockers g s r v).filter (fun u => t ≤ r u) := by
    ext w
    simp only [softBlockers, Finset.mem_filter]
    exact ⟨fun ⟨ho,hr⟩ => ⟨⟨ho,ht.trans hr⟩,hr⟩,fun ⟨⟨ho,_⟩,hr⟩ => ⟨ho,hr⟩⟩
  change ((g.out v).filter _).card = _
  rw [he,E.elems,Finset.filter_union]
  have eq0 : (Finset.filter (fun u => t ≤ r u)
      (if 0 < softCount g s r v then {E.first} else ∅)).card =
      if 0 < softCount g s r v ∧ t ≤ E.rank0 then 1 else 0 := by
    by_cases h : 0 < softCount g s r v
    · by_cases hr : t ≤ r E.first <;> simp [h,hr,rank0,Finset.filter_singleton]
    · simp [h]
  have eq1 : (Finset.filter (fun u => t ≤ r u)
      (if 1 < softCount g s r v then {E.second} else ∅)).card =
      if 1 < softCount g s r v ∧ t ≤ E.rank1 then 1 else 0 := by
    by_cases h : 1 < softCount g s r v
    · by_cases hr : t ≤ r E.second <;> simp [h,hr,rank1,Finset.filter_singleton]
    · simp [h]
  rw [Finset.card_union_of_disjoint,eq0,eq1]
  refine Finset.disjoint_left.mpr fun u hu hv => ?_
  have h0 : 0 < softCount g s r v ∧ u = E.first := by
    by_cases h : 0 < softCount g s r v
    · simpa [h] using (Finset.mem_filter.mp hu).1
    · simp [h] at hu
  have h1 : 1 < softCount g s r v ∧ u = E.second := by
    by_cases h : 1 < softCount g s r v
    · simpa [h] using (Finset.mem_filter.mp hv).1
    · simp [h] at hv
  exact E.distinct h1.1 (h0.2.symm.trans h1.2)

theorem WarmEncoding.hard (E : WarmEncoding g s r v) {a : Spec} (ha : s.soft ≤ a.hard) :
    warmHard a (softCount g s r v) E.rank0 E.rank1 = hardCount g a r v :=
  (E.count ha).symm

theorem WarmEncoding.old (E : WarmEncoding g s r v) {a : Spec} (ha : s.soft ≤ a.soft)
    (ha' : a.soft ≤ a.hard) :
    (let d := softCount g s r v
      let b := (if 0 < d ∧ a.soft ≤ E.rank0 then 1 else 0) +
        (if 1 < d ∧ a.soft ≤ E.rank1 then 1 else 0)
      warmHard a d E.rank0 E.rank1 = 0 ∧ b ≤ a.quota ∧ a.target b ≤ r v) ↔ rowWins g a r v := by
  simp only [rowWins, E.hard (ha.trans ha'), ← E.count ha]

theorem warmOwnTarget_of_self {k : Nat} {r' : V → Nat} (ok : Valid k s)
    (away : ∀ u, u ≠ v → r' u = r u) (old : ¬ rowWins g s r v)
    (new : rowWins g s r' v) :
    let a := warmOwnTarget s (r v) (softCount g s r v) (hardCount g s r v)
    0 < a ∧ r v < a ∧ a ≤ r' v := by
  obtain ⟨hh,hq,hr,hr'⟩ := repair_self g s away old new
  have he : warmOwnTarget s (r v) (softCount g s r v) (hardCount g s r v) =
      s.target (softCount g s r v) := by simp [warmOwnTarget,hh,hq,hr]
  simp only [he]
  exact ⟨ok.target_pos _ hq,hr,hr'⟩

theorem GuardRepair.warmCutoff {r' : V → Nat} {w : V} {k : Nat}
    (h : GuardRepair g s r r' v w) (ok : Valid k s) :
    let a := warmGuardCutoff s (r v) (softCount g s r v) (hardCount g s r v) (r w)
    r' w < a ∧ a ≤ r w := by
  have hd : 0 < softCount g s r v :=
    Finset.card_pos.mpr ⟨w,Finset.mem_filter.mpr ⟨h.edge,h.old_soft⟩⟩
  have hp : 0 < softCount g s r v ∧ (hardCount g s r v = if s.hard ≤ r w then 1 else 0) := ⟨hd,h.hard⟩
  unfold warmGuardCutoff
  simp only [if_pos hp]
  by_cases hh : hardCount g s r v = 1 ∧ softCount g s r v ≤ s.quota ∧
      s.target (softCount g s r v) ≤ r v
  · rw [if_pos hh]
    have hRank : s.hard ≤ r w := by
      by_contra! hlt
      have hz := h.hard
      rw [hh.1,if_neg (Nat.not_le_of_lt hlt)] at hz
      omega
    exact ⟨h.new_below_hard,hRank⟩
  · rw [if_neg hh]
    have hl : r' w < s.soft := by
      by_contra! hge
      obtain ⟨hz,he⟩ := h.soft_unchanged hge
      exact hh ⟨hz,he ▸ h.new_quota,he ▸ h.new_target⟩
    have he := (h.soft_changes hl).2
    have ht := h.new_target
    rw [he] at ht
    simpa [ht] using (show _ ∧ _ from ⟨hl,h.old_soft⟩)

end Lean214.Unary144

-- Source module: Unary144WarmCost
namespace Lean214.Unary144

open Numeric144
open scoped Classical BigOperators

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]

noncomputable def rowRepairs (g : Graph V) (s : Spec) (child : (I → Bool) → Nat)
    (x : V × I → Bool) (v : V) : Finset (V × I) :=
  Finset.univ.filter fun p => rowWins g s (socketRanks child (flip x {p})) v

private def liftSocket (v : V) : I ↪ V × I :=
  ⟨fun p => (v,p), fun _ _ h => congrArg Prod.snd h⟩

noncomputable def ownCharge (child : (I → Bool) → Nat) (x : V × I → Bool)
    (v : V) (p : Nat) : Finset (V × I) :=
  if p = 0 then ∅ else (rising child (socketInput x v) (p-1)).map (liftSocket v)

noncomputable def guardCharge (child : (I → Bool) → Nat) (x : V × I → Bool)
    (w : V) (c : Nat) : Finset (V × I) :=
  if c = 0 ∨ child (socketInput x w) < c then ∅
    else (falling child (socketInput x w) (c-1)).map (liftSocket w)

theorem ownCharge_mem {child : (I → Bool) → Nat} {x : V × I → Bool}
    {v : V} {p : I} {c : Nat} (cpos : 0 < c) (h : c ≤ child (flip (socketInput x v) {p})) :
    (v,p) ∈ ownCharge child x v c := by
  rw [ownCharge,if_neg (Nat.ne_of_gt cpos)]
  refine Finset.mem_map.mpr ⟨p,?_ ,rfl⟩
  unfold rising
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩

theorem guardCharge_mem {child : (I → Bool) → Nat} {x : V × I → Bool}
    {v : V} {p : I} {c : Nat}
    (h : child (flip (socketInput x v) {p}) < c)
    (h' : c ≤ child (socketInput x v)) : (v,p) ∈ guardCharge child x v c := by
  have hn : ¬ (c = 0 ∨ child (socketInput x v) < c) := by omega
  rw [guardCharge,if_neg hn]
  refine Finset.mem_map.mpr ⟨p,?_ ,rfl⟩
  unfold falling
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩

theorem card_guardCharge {t C : Nat} {child : (I → Bool) → Nat} {x : V × I → Bool}
    (B : BoundsProfile 10 child (fun i j => C * up t i j) (fun i j => C * down t i j)) (K : ∀ z, child z ≤ 10)
    (w : V) (c : Nat) :
    (guardCharge child x w c).card ≤ C * unaryDrop t c (child (socketInput x w)) := by
  unfold guardCharge
  split
  · simp
  · rename_i hc
    rw [Finset.card_map]
    have h := card_falling_le_entry B K (socketInput x w) (i := c) (by omega) (by omega)
    simp only [unaryDrop,intervalEntry]
    split <;> simp_all [intervalEntry]

theorem card_ownCharge {t C : Nat} {child : (I → Bool) → Nat} {x : V × I → Bool}
    (B : BoundsProfile 10 child (fun i j => C * up t i j) (fun i j => C * down t i j)) (K : ∀ z, child z ≤ 10)
    (v : V) (s : Spec) (valid : Valid 10 s) (d z : Nat) :
    let c := warmOwnTarget s (child (socketInput x v)) d z
    (ownCharge child x v c).card ≤ C * (if c = 0 then 0 else unaryRise t (child (socketInput x v)) c) := by
  unfold warmOwnTarget
  split
  · rename_i h
    have hp := valid.target_pos d h.2.1
    have hk := valid.target_le d h.2.1
    simp only [ownCharge, if_neg (Nat.ne_of_gt hp), Finset.card_map, unaryRise]
    exact B.1 _ _ _ (by omega) (by omega) (by omega)
  · simp [ownCharge]

theorem rowRepairs_change {g : Graph V} {s : Spec} {child : (I → Bool) → Nat}
    {x : V × I → Bool} {v w : V} {p : I} (hm : (w,p) ∈ rowRepairs g s child x v) :
    rowWins g s (Function.update (socketRanks child x) w (child (flip (socketInput x w) {p}))) v := by
  have hh := (Finset.mem_filter.mp hm).2
  have hh' : rowWins g s (socketRanks child (flip x {(w,p)})) v := by
    convert hh using 2
  rwa [socketRanks_flip] at hh'

/- A candidate head and its exact finite model, with paid repair sets and
an additional shared payment when its sole hard blocker is another head. -/
structure WarmRowBound {g : Graph V} (a s : Spec) (t C : Nat) (w : WarmSummary)
    (child : (I → Bool) → Nat) (x : V × I → Bool) (v : V) where
  enc : WarmEncoding g s (socketRanks child x) v
  quota : softCount g s (socketRanks child x) v ≤ s.quota+1
  hard : hardCount g s (socketRanks child x) v ≤ 1
  bounds : w.Bounds t s (socketRanks child x v) enc.rank0 enc.rank1
    (warmState t a s (socketRanks child x v) (softCount g s (socketRanks child x) v) enc.rank0 enc.rank1)
  bill : (rowRepairs g s child x v).card ≤ C * (warmStateBill t enc.rank0 enc.rank1
    (warmState t a s (socketRanks child x v) (softCount g s (socketRanks child x) v) enc.rank0 enc.rank1))
  quiet :
    socketRanks child x v < s.hard →
      hardCount g s (socketRanks child x) v = 0 ∧ softCount g s (socketRanks child x) v ≤ s.quota ∧
      (rowRepairs g s child x v).card ≤ C * (if socketRanks child x v < s.soft then w.low else w.middle)
  hardBill :
    hardCount g s (socketRanks child x) v = 1 →
    ∀ u ∈ g.out v, s.hard ≤ socketRanks child x u →
      (rowRepairs g s child x v).card ≤
        C * unaryDrop t (w.donorCutoff (socketRanks child x u)) (socketRanks child x u)

theorem warmRowBound {g : Graph V} {a s : Spec} {t C : Nat} {w : WarmSummary}
    {child : (I → Bool) → Nat} {x : V × I → Bool} {v : V}
    (B : BoundsProfile 10 child (fun i j => C * up t i j) (fun i j => C * down t i j)) (K : ∀ z, child z ≤ 10)
    (va : Valid 10 a) (vs : Valid 10 s) (ord : Ordered a s) (smallQ : s.quota ≤ 1)
    (highTarget : ∀ d ≤ s.quota, s.hard ≤ s.target d)
    (summary : warmOK t a s w = true)
    (boundedCut : ∀ r ≤ 10, w.donorCutoff r ≤ r)
    (old : ¬ rowWins g a (socketRanks child x) v)
    (nonempty : (rowRepairs g s child x v).Nonempty) :
    Nonempty (WarmRowBound (g := g) a s t C w child x v) := by
  let r := socketRanks child x
  let d := softCount g s r v
  let z := hardCount g s r v
  have failOld : ¬ rowWins g s r v := fun h => old (rowWins_of_ordered g ord h)
  have localFix (u : V) (p : I) (hm : (u,p) ∈ rowRepairs g s child x v) :
      (u = v ∧ 0 < warmOwnTarget s (r v) d z ∧
        warmOwnTarget s (r v) d z ≤ child (flip (socketInput x u) {p}) ∧ z = 0 ∧ d ≤ s.quota) ∨
      (u ∈ g.out v ∧ s.soft ≤ r u ∧ s.hard ≤ r v ∧ d ≤ s.quota+1 ∧
        z = (if s.hard ≤ r u then 1 else 0) ∧
        child (flip (socketInput x u) {p}) < warmGuardCutoff s (r v) d z (r u) ∧
        warmGuardCutoff s (r v) d z (r u) ≤ r u) := by
    let ru := child (flip (socketInput x u) {p})
    let r' := Function.update r u ru
    have hf : rowWins g s r' v := rowRepairs_change hm
    have away : ∀ y, y ≠ u → r' y = r y := fun y hy => Function.update_of_ne hy _ _
    have hu : r' u = ru := Function.update_self _ _ _
    by_cases he : u = v
    · subst u
      obtain ⟨hp, _, ht⟩ := warmOwnTarget_of_self vs away failOld hf
      obtain ⟨hh,hq,_,_⟩ := repair_self g s away failOld hf
      rw [hu] at ht
      exact .inl ⟨rfl,hp,ht,hh,hq⟩
    · have h := repair_guard g s vs (Ne.symm he) away failOld hf
      obtain ⟨ha,hb⟩ := h.warmCutoff vs
      rw [hu] at ha
      exact .inr ⟨h.edge,h.old_soft,h.head_satisfies_hard highTarget,h.quota,h.hard,ha,hb⟩
  obtain ⟨⟨u,p⟩,hm⟩ := nonempty
  have limits : d ≤ s.quota+1 ∧ z ≤ 1 := by
    obtain h | h := localFix u p hm
    · exact ⟨h.2.2.2.2.trans (Nat.le_succ _),h.2.2.2.1.trans_le (by decide)⟩
    · have hz := h.2.2.2.2.1
      split at hz <;> omega
  let en := chooseWarmEncoding g s r v (by omega : d ≤ 2)
  let b0 := en.rank0
  let b1 := en.rank1
  let state := warmState t a s (r v) d b0 b1
  let own := warmOwnTarget s (r v) d z
  have stateHard : state.hardCount = z := en.hard vs.soft_le_hard
  have stateOwn : state.own = if own = 0 then 0 else unaryRise t (r v) own := by
    unfold state warmState
    dsimp only
    rw [show warmHard s d b0 b1 = z from stateHard]
  have cut0 : state.cut0 = if 0 < d then warmGuardCutoff s (r v) d z b0 else 0 := by
    unfold state warmState
    dsimp only
    rw [show warmHard s d b0 b1 = z from stateHard]
  have cut1 : state.cut1 = if 1 < d then warmGuardCutoff s (r v) d z b1 else 0 := by
    unfold state warmState
    dsimp only
    rw [show warmHard s d b0 b1 = z from stateHard]
  have ownBound : (ownCharge child x v own).card ≤ C * state.own := by
    rw [stateOwn]
    exact card_ownCharge B K v s vs d z
  have cord (u : V) (p : I) (he : (u,p) ∈ rowRepairs g s child x v) :
      (u,p) ∈ ownCharge child x v own ∨
      (u,p) ∈ guardCharge child x en.first state.cut0 ∨
      (u,p) ∈ guardCharge child x en.second state.cut1 := by
    obtain h | h := localFix u p he
    · obtain ⟨rfl,hp,ht,_,_⟩ := h
      exact .inl (ownCharge_mem hp ht)
    · have hs : u ∈ softBlockers g s r v := Finset.mem_filter.mpr ⟨h.1,h.2.1⟩
      obtain ⟨hd,rfl⟩ | ⟨hd,rfl⟩ := en.mem.mp hs
      · right; left
        rw [cut0,if_pos hd]
        have hb : b0 = r en.first := if_pos hd
        rw [hb]
        exact guardCharge_mem h.2.2.2.2.2.1 h.2.2.2.2.2.2
      · right; right
        rw [cut1,if_pos hd]
        have hb : b1 = r en.second := if_pos hd
        rw [hb]
        exact guardCharge_mem h.2.2.2.2.2.1 h.2.2.2.2.2.2
  have live : state.live = true := by
    have hh : state.own ≠ 0 ∨ state.cut0 ≠ 0 ∨ state.cut1 ≠ 0 := by
      obtain h|h|h := cord u p hm
      · left
        have hh := Finset.card_pos.mpr ⟨(u,p),h⟩
        intro hz
        rw [hz,Nat.mul_zero] at ownBound
        exact (Nat.not_le_of_gt hh) ownBound
      · right; left
        intro he
        simp [guardCharge,he] at h
      · right; right
        intro he
        simp [guardCharge,he] at h
    have hn := (en.old ord.soft_anti va.soft_le_hard).not.mpr old
    change decide _ = true
    apply decide_eq_true
    change d ≤ s.quota+1 ∧ warmHard s d b0 b1 ≤ 1 ∧ _ ∧ _ ∧ _ ∧
      (state.own ≠ 0 ∨ state.cut0 ≠ 0 ∨ state.cut1 ≠ 0)
    exact ⟨limits.1, (show warmHard s d b0 b1 = z from stateHard).trans_le limits.2,en.rank0_spec,en.rank1_spec,hn,hh⟩
  have bounds : w.Bounds t s (r v) b0 b1 state :=
    warmState_sound summary (K _) (by omega : d ≤ 2)
      (en.rank0_le (fun _ => K _)) (en.rank1_le (fun _ => K _)) live
  have g0 : (guardCharge child x en.first state.cut0).card ≤ C * unaryDrop t state.cut0 b0 := by
    by_cases hh : 0 < d
    · exact (show b0 = r en.first from if_pos hh) ▸ card_guardCharge B K en.first state.cut0
    · simp [cut0,hh,guardCharge]
  have g1 : (guardCharge child x en.second state.cut1).card ≤ C * unaryDrop t state.cut1 b1 := by
    by_cases hh : 1 < d
    · exact (show b1 = r en.second from if_pos hh) ▸ card_guardCharge B K en.second state.cut1
    · simp [cut1,hh,guardCharge]
  refine ⟨⟨en,limits.1,limits.2,bounds,?_,?_,?_⟩⟩
  · apply le_trans (Finset.card_le_card (t := ownCharge child x v own ∪
        (guardCharge child x en.first state.cut0 ∪ guardCharge child x en.second state.cut1)) ?_)
    · refine (Finset.card_union_le _ _).trans ((Nat.add_le_add ownBound
        ((Finset.card_union_le _ _).trans (Nat.add_le_add g0 g1))).trans ?_)
      rw [← Nat.mul_add, ← Nat.mul_add]
      simp only [warmStateBill,Nat.add_assoc]
      exact le_rfl
    · rintro ⟨u,p⟩ h
      simpa only [Finset.mem_union] using cord u p h
  · intro low
    change r v < s.hard at low
    obtain ⟨h0,h1,hOwn⟩ : state.cut0 = 0 ∧ state.cut1 = 0 ∧
        state.own ≤ if r v < s.soft then w.low else w.middle := by
      by_cases h : r v < s.soft
      · simpa [h] using bounds.1 h
      · simpa [h] using bounds.2.1 (Nat.le_of_not_gt h) low
    have hzq : z = 0 ∧ d ≤ s.quota := by
      obtain hl | hr := localFix u p hm
      · exact ⟨hl.2.2.2.1,hl.2.2.2.2⟩
      · have := hr.2.2.1
        omega
    refine ⟨hzq.1,hzq.2,(Finset.card_le_card (t := ownCharge child x v own) ?_).trans (ownBound.trans (Nat.mul_le_mul_left C hOwn))⟩
    rintro ⟨u,p⟩ he
    simpa [guardCharge,h0,h1] using cord u p he
  · intro hz W hW hrW
    change z = 1 at hz
    have hcut : ∀ {u p}, (u,p) ∈ rowRepairs g s child x v →
        u = W ∧ child (flip (socketInput x u) {p}) < w.donorCutoff (r W) := by
      intro u p he
      obtain hl|hr := localFix u p he
      · have := hl.2.2.2.1; omega
      have hu : s.hard ≤ r u := by
        have he := hr.2.2.2.2.1
        split at he <;> omega
      have equal : W = u := by
        have hcard : ((g.out v).filter (fun u => s.hard ≤ r u)).card ≤ 1 := hz.le
        exact Finset.card_le_one.mp hcard W (Finset.mem_filter.mpr ⟨hW,hrW⟩)
          u (Finset.mem_filter.mpr ⟨hr.1,hu⟩)
      subst u
      have hz' : state.hardCount = 1 := stateHard.trans hz
      have price := bounds.2.2.2.2 hz'
      refine ⟨rfl,?_⟩
      have one : W ∈ softBlockers g s r v := Finset.mem_filter.mpr ⟨hW,hr.2.1⟩
      obtain ⟨hd,hw⟩ | ⟨hd,hw⟩ := en.mem.mp one
      · have hb : b0 = r W := by rw [hw]; exact if_pos hd
        have he : state.cut0 = warmGuardCutoff s (r v) d z (r W) := by rw [cut0,if_pos hd,hb]
        exact hr.2.2.2.2.2.1.trans_le (by simpa [he,hb] using price.1)
      · have hb : b1 = r W := by rw [hw]; exact if_pos hd
        have he : state.cut1 = warmGuardCutoff s (r v) d z (r W) := by rw [cut1,if_pos hd,hb]
        exact hr.2.2.2.2.2.1.trans_le (by simpa [he,hb] using price.2)
    apply le_trans (Finset.card_le_card (t := guardCharge child x W (w.donorCutoff (r W))) ?_)
      (card_guardCharge B K W _)
    rintro ⟨u,p⟩ hp
    obtain ⟨rfl,hh⟩ := hcut hp
    exact guardCharge_mem hh (boundedCut _ (K _))

end Lean214.Unary144

-- Source module: Unary144WarmLower
namespace Lean214.Unary144

open Numeric144
open scoped Classical BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

theorem warmLowerBill_bound (w : WarmSummary) {Q h e l m : Nat}
    (cap : l + m ≤ Graph144.paleyCap (h+e) 0) (mid : m ≤ warmMidCap Q h) :
    l*w.low + m*w.middle ≤ warmLowerBill w Q h e := by
  let C := Graph144.paleyCap (h+e) 0
  have hmain := Nat.mul_le_mul_right w.low cap
  have hmid : m ≤ min (warmMidCap Q h) C := le_min mid (by omega)
  by_cases hx : w.middle ≤ w.low
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left m hx) _) (by
      simp only [warmLowerBill, Nat.sub_eq_zero_of_le hx, Nat.mul_zero, Nat.add_zero]
      simpa only [Nat.add_mul] using hmain)
  · have hx' : w.middle = w.low + (w.middle-w.low) := by omega
    calc
      _ = (l+m)*w.low + m*(w.middle-w.low) := by
        conv_lhs => rw [hx']
        rw [Nat.mul_add, Nat.add_mul, Nat.add_assoc]
      _ ≤ _ := Nat.add_le_add hmain (Nat.mul_le_mul_right _ hmid)

theorem warmLower_counts (g : Graph V) (tour : Tournament g.out)
    (prefixBound : ∀ H : Finset V,
      (Finset.univ.filter fun v => v ∉ H ∧ inside g.out H v = 0).card ≤
        Graph144.paleyCap H.card 0)
    (s : Spec) (hs : s.soft ≤ s.hard) (r : V → Nat)
    (L M H E : Finset V) (lm : Disjoint L M) (he : Disjoint H E)
    (lRank : ∀ v ∈ L, r v < s.hard)
    (mRank : ∀ v ∈ M, s.soft ≤ r v ∧ r v < s.hard)
    (hRank : ∀ v ∈ H, s.hard ≤ r v)
    (eRank : ∀ v ∈ E, s.hard ≤ r v)
    (quiet : ∀ v ∈ L ∪ M, hardCount g s r v = 0)
    (mQuota : ∀ v ∈ M, softCount g s r v ≤ s.quota)
    (hQuota : ∀ v ∈ H, softCount g s r v ≤ s.quota+1) :
    L.card + M.card ≤ Graph144.paleyCap (H.card+E.card) 0 ∧
      M.card ≤ warmMidCap s.quota H.card := by
  have cap : (L ∪ M).card ≤ Graph144.paleyCap (H ∪ E).card 0 := by
    apply (Finset.card_le_card ?_).trans (prefixBound (H∪E))
    intro v hv
    have hr : r v < s.hard := (Finset.mem_union.mp hv).elim (lRank v) (fun hm => (mRank v hm).2)
    have hHE : ∀ u ∈ H ∪ E, s.hard ≤ r u :=
      fun u hu => (Finset.mem_union.mp hu).elim (hRank u) (eRank u)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => (Nat.not_le_of_lt hr) (hHE v h),?_⟩
    exact Nat.eq_zero_of_le_zero ((ordinary_count_subset g.out r (H∪E) hHE v).trans (quiet v hv).le)
  rw [Finset.card_union_of_disjoint lm, Finset.card_union_of_disjoint he] at cap
  have bd : M.card ≤ 2*s.quota+1 := by
    apply tournament_order_le g.out tour
    intro v hv
    exact (ordinary_count_subset g.out r M (fun u hu => (mRank u hu).1) v).trans (mQuota v hv)
  have dm : Disjoint M H :=
    Finset.disjoint_left.mpr (fun v hm hh => (Nat.not_le_of_lt (mRank v hm).2) (hRank v hh))
  let A := M ∪ H
  have hAct : ∀ v ∈ A, s.soft ≤ r v := by
    intro v hv
    exact (Finset.mem_union.mp hv).elim (fun hm => (mRank v hm).1) (fun hh => hs.trans (hRank v hh))
  have hmid : (∑ v ∈ M, inside g.out A v) ≤ M.card*s.quota := by
    calc
      _ ≤ ∑ _v ∈ M, s.quota := Finset.sum_le_sum (fun v hv =>
        (ordinary_count_subset g.out r A hAct v).trans (mQuota v hv))
      _ = _ := by simp
  have hhi : (∑ v ∈ H, inside g.out A v) ≤ H.card*(s.quota+1) := by
    calc
      _ ≤ ∑ _v ∈ H, (s.quota+1) := Finset.sum_le_sum (fun v hv =>
        (ordinary_count_subset g.out r A hAct v).trans (hQuota v hv))
      _ = _ := by simp
  refine ⟨cap, le_warmMidCap bd ?_⟩
  have hEq : (∑ v ∈ A, inside g.out A v) = (M.card+H.card).choose 2 := by
    rw [sum_inside_eq g.out tour A, Nat.choose_two_right]
    simp [triangular,A,Finset.card_union_of_disjoint dm]
  rw [← hEq]
  change (∑ v ∈ M ∪ H, inside g.out A v) ≤ _
  rw [Finset.sum_union dm]
  simpa only [Nat.mul_comm] using Nat.add_le_add hmid hhi

end Lean214.Unary144

-- Source module: Unary144WarmGeometry
namespace Lean214.Unary144

open scoped BigOperators

variable {V : Type} [DecidableEq V]

theorem heads_card_pos_of_pos_arcs (out : V → Finset V) {A B : Finset V}
    (h : 0 < ∑ v ∈ A, inside out B v) : 0 < (heads out A B).card := by
  classical
  by_contra! hn
  have zero (v : V) (hv : v ∈ A) : inside out B v = 0 := by
    unfold inside
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    have hh : w ∈ heads out A B := by
      obtain ⟨hw1, hw2⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hw2, v, hv, hw1⟩
    have hpos := Finset.card_pos.mpr ⟨w,hh⟩
    omega
  have hsum := Finset.sum_eq_zero zero
  omega

/- A zero-outdegree and a one-outdegree cohort have only six possible
configurations. The third number counts distinct external heads. -/
theorem warm_heads_geometry (out : V → Finset V) (T : Tournament out) (S P G : Finset V)
    (hP : P ⊆ S) (hG : G ⊆ S) (dis : Disjoint P G)
    (hPN : ∀ v ∈ P, inside out S v = 0) (hGN : ∀ v ∈ G, inside out S v = 1) :
    let E := heads out G (S \ (P ∪ G))
    ((P.card = 0 ∧ G.card = 0 ∧ E.card = 0) ∨
      (P.card = 1 ∧ G.card = 0 ∧ E.card = 0) ∨
      (P.card = 0 ∧ G.card = 1 ∧ E.card = 1) ∨
      (P.card = 0 ∧ G.card = 2 ∧ E.card = 1) ∨
      (P.card = 0 ∧ G.card = 3 ∧ E.card = 0) ∨
      (P.card = 1 ∧ G.card = 1 ∧ E.card = 0)) ∧
    2*(heads out G G).card+G.card ≤ G.card*G.card ∧
    heads out G P ⊆ P := by
  classical
  dsimp only
  let B := S \ (P ∪ G)
  let e := (heads out G B).card
  have hp : P.card ≤ 1 := by
    have h := tournament_order_le out T P 0 (fun v hv => by
      rw [← hPN v hv]
      exact inside_mono out hP v)
    simpa using h
  have hg : G.card ≤ 3 := by
    have h := tournament_order_le out T G 1 (fun v hv => by
      rw [← hGN v hv]
      exact inside_mono out hG v)
    simpa using h
  have towards_P (v : V) (hv : v ∈ G) : inside out P v = P.card := by
    unfold inside
    congr 1
    ext w
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    intro hw
    have hn : v ≠ w := fun he => Finset.disjoint_left.mp dis hw (he ▸ hv)
    apply (T.2 v w hn).mpr
    intro h
    have hm : v ∈ (out w).filter (· ∈ S) := Finset.mem_filter.mpr ⟨h, hG hv⟩
    have hh : 0 < inside out S w := Finset.card_pos.mpr ⟨v,hm⟩
    rw [hPN w hw] at hh
    omega
  have dB : Disjoint (P ∪ G) B := by
    apply Finset.disjoint_left.mpr
    intro v hv hB
    exact (Finset.mem_sdiff.mp hB).2 hv
  have union : (P ∪ G) ∪ B = S := by
    apply Finset.union_sdiff_of_subset
    exact Finset.union_subset hP hG
  have ownEq (v : V) (hv : v ∈ G) :
      P.card + inside out G v + inside out B v = 1 := by
    rw [← towards_P v hv, ← inside_union out dis, ← inside_union out dB, union, hGN v hv]
  have sumEq : G.card * P.card + (∑ v ∈ G, inside out G v) +
      (∑ v ∈ G, inside out B v) = G.card := by
    calc
      _ = ∑ v ∈ G, (P.card + inside out G v + inside out B v) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        rfl
      _ = ∑ _v ∈ G, 1 := Finset.sum_congr rfl ownEq
      _ = _ := by simp
  have intern := twice_sum_inside out T G
  have e_upper : e ≤ ∑ v ∈ G, inside out B v := card_heads_le_arcs out G B
  have e_pos : 0 < (∑ v ∈ G, inside out B v) → 0 < e := heads_card_pos_of_pos_arcs out
  have hae : (heads out G G).card ≤ ∑ v ∈ G, inside out G v := card_heads_le_arcs out G G
  refine ⟨?_, by omega, card_heads_out_subset _ _ _⟩
  change (P.card = 0 ∧ G.card = 0 ∧ e = 0) ∨
    (P.card = 1 ∧ G.card = 0 ∧ e = 0) ∨
    (P.card = 0 ∧ G.card = 1 ∧ e = 1) ∨
    (P.card = 0 ∧ G.card = 2 ∧ e = 1) ∨
    (P.card = 0 ∧ G.card = 3 ∧ e = 0) ∨
    (P.card = 1 ∧ G.card = 1 ∧ e = 0)
  let a := ∑ v ∈ G, inside out G v
  let b := ∑ v ∈ G, inside out B v
  change G.card * P.card + a + b = G.card at sumEq
  change 2 * a + G.card = G.card * G.card at intern
  change e ≤ b at e_upper
  change 0 < b → 0 < e at e_pos
  have casesP : P.card = 0 ∨ P.card = 1 := by omega
  have casesG : G.card = 0 ∨ G.card = 1 ∨ G.card = 2 ∨ G.card = 3 := by omega
  rcases casesP with hpa | hpa <;> rcases casesG with hga | hga | hga | hga <;>
    rw [hpa, hga] at sumEq <;> rw [hga] at intern <;> norm_num1 at sumEq intern <;>
    omega

end Lean214.Unary144

-- Source module: Unary144WarmBound
namespace Lean214.Unary144

open Numeric144
open scoped Classical BigOperators

set_option maxHeartbeats 1000000

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]

private theorem warmRaw_le0 {w : WarmSummary} {t q : Nat} :
    warmLowerBill w q 0 0 ≤ warmRaw t q w := le_max_left _ _

private theorem warmRaw_leP {w : WarmSummary} {t q : Nat} (P : hasWarmP w = true) :
    warmLowerBill w q 1 0 + warmStandalone w ≤ warmRaw t q w := by
  simp only [warmRaw, P, if_true]
  exact le_max_of_le_right (le_max_left _ _)

private theorem warmRaw_leG {w : WarmSummary} {t q : Nat} (G : hasWarmG w = true) :
    warmLowerBill w q 1 1 + w.external ≤ warmRaw t q w := by
  simp only [warmRaw, G, if_true]
  exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))

private theorem warmRaw_leGG {w : WarmSummary} {t q : Nat} (G : hasWarmG w = true) :
    warmLowerBill w q 2 1 + w.external + warmInternal t w ≤ warmRaw t q w := by
  simp only [warmRaw, G, if_true]
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))

private theorem warmRaw_leGGG {w : WarmSummary} {t q : Nat} (G : hasWarmG w = true) :
    warmLowerBill w q 3 0 + 3*warmInternal t w ≤ warmRaw t q w := by
  simp only [warmRaw, G, if_true]
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))

private theorem warmRaw_lePG {w : WarmSummary} {t q : Nat} (P : hasWarmP w = true) (G : hasWarmG w = true) :
    warmLowerBill w q 2 0 + warmPaired t w ≤ warmRaw t q w := by
  simp only [warmRaw, G, P, if_true]
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))

private theorem warm_high_payment (g : Graph V) (T : Tournament g.out)
    (s : Spec) (r f : V → Nat) (w : WarmSummary) (t : Nat)
    (K : ∀ v, r v ≤ 10) (P G : Finset V) (dis : Disjoint P G)
    (pRank : ∀ v ∈ P, s.hard ≤ r v)
    (gRank : ∀ v ∈ G, s.hard ≤ r v)
    (pQuiet : ∀ v ∈ P, hardCount g s r v = 0)
    (gOne : ∀ v ∈ G, hardCount g s r v = 1)
    (pFee : ∀ v ∈ P, ∃ n, w.noHard (r v) = some n ∧ f v ≤ n)
    (gFee : ∀ v ∈ G, w.oneHard (r v) = true ∧ f v ≤ w.external)
    (gBill : ∀ v ∈ G, ∀ u ∈ g.out v, s.hard ≤ r u →
      f v ≤ unaryDrop t (w.donorCutoff (r u)) (r u))
    (lower : Nat) (lo : lower ≤ warmLowerBill w s.quota (P∪G).card
      (heads g.out G ((Finset.univ.filter fun v => s.hard ≤ r v) \ (P ∪ G))).card) :
    lower + (∑ v ∈ P, f v) + (∑ v ∈ G, f v) ≤ warmRaw t s.quota w := by
  let S := Finset.univ.filter fun v => s.hard ≤ r v
  let E := heads g.out G (S \ (P∪G))
  have pSub : P ⊆ S := fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,pRank v hv⟩
  have gSub : G ⊆ S := fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,gRank v hv⟩
  have eqCount (v : V) : inside g.out S v = hardCount g s r v := by
    simp [inside,S,countAt,Transfer.failures]
  obtain ⟨cases, _,_⟩ := warm_heads_geometry g.out T S P G pSub gSub dis
    (fun v hv => (eqCount v).trans (pQuiet v hv)) (fun v hv => (eqCount v).trans (gOne v hv))
  have lo' : lower ≤ warmLowerBill w s.quota (P.card+G.card) E.card := by
    simpa [Finset.card_union_of_disjoint dis,E,S] using lo
  have oneP (v : V) (hv : v ∈ P) : hasWarmP w = true := by
    obtain ⟨n,h,_⟩ := pFee v hv
    exact List.any_eq_true.mpr ⟨r v, List.mem_range.mpr (by have := K v; omega), by simp [h]⟩
  have oneG (v : V) (hv : v ∈ G) : hasWarmG w = true :=
    List.any_eq_true.mpr ⟨r v,List.mem_range.mpr (by have := K v; omega),(gFee v hv).1⟩
  have int (v : V) (hv : v ∈ G) (u : V) (hu : u ∈ G) (edge : u ∈ g.out v) :
      f v ≤ warmInternal t w := by
    refine (gBill v hv u edge (gRank u hu)).trans ?_
    unfold warmInternal
    have hk : r u < 11 := by have := K u; omega
    simpa only [(gFee u hu).1, if_true] using
      (Numeric.le_maxN (fun n => if w.oneHard n then unaryDrop t (w.donorCutoff n) n else 0) hk)
  rcases cases with empty | one | one | two | three | mixed
  · obtain ⟨hp,hg,he⟩ := empty
    have lo0 : lower ≤ warmLowerBill w s.quota 0 0 := by simpa only [E, hp,hg,he] using lo'
    rw [Finset.card_eq_zero.mp hp, Finset.card_eq_zero.mp hg, Finset.sum_empty, Nat.add_zero, Nat.add_zero]
    exact lo0.trans warmRaw_le0
  · obtain ⟨hp,hg,he⟩ := one
    have loP : lower ≤ warmLowerBill w s.quota 1 0 := by simpa only [E, hp,hg,he] using lo'
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hp
    have hv' : v ∈ P := by simp [hv]
    obtain ⟨n,hn,hf⟩ := pFee v hv'
    have price : n ≤ warmStandalone w := by
      unfold warmStandalone
      have hk : r v < 11 := by have := K v; omega
      simpa [hn] using Numeric.le_maxN (fun a => (w.noHard a).getD 0) hk
    simp only [hv, Finset.card_eq_zero.mp hg,Finset.sum_singleton,Finset.sum_empty,Nat.add_zero]
    exact (Nat.add_le_add loP (hf.trans price)).trans (warmRaw_leP (oneP v hv'))
  · obtain ⟨hp,hg,he⟩ := one
    have loG : lower ≤ warmLowerBill w s.quota 1 1 := by simpa only [E, hp,hg,he] using lo'
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hg
    have hv' : v ∈ G := by simp [hv]
    simp only [hv, Finset.card_eq_zero.mp hp,Finset.sum_singleton,Finset.sum_empty,Nat.add_zero]
    exact (Nat.add_le_add loG (gFee v hv').2).trans (warmRaw_leG (oneG v hv'))
  · obtain ⟨hp,hg,he⟩ := two
    have loG : lower ≤ warmLowerBill w s.quota 2 1 := by simpa only [E, hp,hg,he] using lo'
    obtain ⟨u,v,hn,hG⟩ := Finset.card_eq_two.mp hg
    have hu : u ∈ G := by simp [hG]
    have hv : v ∈ G := by simp [hG]
    have price : f u + f v ≤ w.external + warmInternal t w := by
      by_cases h : v ∈ g.out u
      · rw [Nat.add_comm]
        exact Nat.add_le_add (gFee v hv).2 (int u hu v hv h)
      · exact Nat.add_le_add (gFee u hu).2 (int v hv u hu ((T.2 v u (Ne.symm hn)).mpr h))
    have hIns : u ∉ ({v} : Finset V) := by simpa using hn
    rw [Finset.card_eq_zero.mp hp,Finset.sum_empty,Nat.add_zero,hG,Finset.sum_insert hIns,
      Finset.sum_singleton]
    have paid : lower + f u + f v ≤ warmLowerBill w s.quota 2 1 + w.external + warmInternal t w := by
      simpa only [Nat.add_assoc] using Nat.add_le_add loG price
    simpa only [Nat.add_assoc] using paid.trans (warmRaw_leGG (t := t) (q := s.quota) (oneG u hu))
  · obtain ⟨hp,hg,he⟩ := three
    have loG : lower ≤ warmLowerBill w s.quota 3 0 := by simpa only [E, hp,hg,he] using lo'
    have price : ∑ v ∈ G, f v ≤ 3 * warmInternal t w := by
      calc
        _ ≤ ∑ _v ∈ G, warmInternal t w := by
          apply Finset.sum_le_sum
          intro v hv
          have h1 : 0 < ((g.out v).filter (fun u => u ∈ S)).card := by
            change 0 < inside g.out S v
            rw [eqCount,gOne v hv]
            decide
          obtain ⟨u,hu⟩ := Finset.card_pos.mp h1
          obtain ⟨edge,hS⟩ := Finset.mem_filter.mp hu
          have hG : u ∈ G := by
            by_contra hG
            have hB : u ∈ S \ (P ∪ G) := by
              simp [Finset.card_eq_zero.mp hp,hS,hG]
            have hE : u ∈ E := Finset.mem_filter.mpr ⟨hB,v,hv,edge⟩
            exact (Finset.ne_empty_of_mem hE) (Finset.card_eq_zero.mp he)
          exact int v hv u hG edge
        _ = _ := by simp [hg]
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < G.card)
    rw [Finset.card_eq_zero.mp hp,Finset.sum_empty,Nat.add_zero]
    exact (Nat.add_le_add loG price).trans (warmRaw_leGGG (oneG v hv))
  · obtain ⟨hp,hg,he⟩ := mixed
    have loG : lower ≤ warmLowerBill w s.quota 2 0 := by simpa only [E, hp,hg,he] using lo'
    obtain ⟨u,hU⟩ := Finset.card_eq_one.mp hp
    obtain ⟨v,hV⟩ := Finset.card_eq_one.mp hg
    have hu : u ∈ P := by simp [hU]
    have hv : v ∈ G := by simp [hV]
    have hne : v ≠ u := fun h => Finset.disjoint_left.mp dis hu (h ▸ hv)
    have edge : u ∈ g.out v := by
      apply (T.2 v u hne).mpr
      intro h
      exact ((countAt_eq_zero g).mp (pQuiet u hu) v h).not_ge (gRank v hv)
    obtain ⟨n,hn,hn'⟩ := pFee u hu
    have price : f u + f v ≤ warmPaired t w := by
      refine (Nat.add_le_add hn' (gBill v hv u edge (pRank u hu))).trans ?_
      let fee (a : Nat) := match w.noHard a with
        | none => 0
        | some n => n + unaryDrop t (w.donorCutoff a) a
      have hk : r u < 11 := by have := K u; omega
      have hmax : fee (r u) ≤ warmPaired t w := Numeric.le_maxN fee hk
      have eq : fee (r u) = n + unaryDrop t (w.donorCutoff (r u)) (r u) := by simp [fee,hn]
      exact eq.ge.trans hmax
    rw [hU,hV,Finset.sum_singleton,Finset.sum_singleton,Nat.add_assoc]
    exact (Nat.add_le_add loG price).trans (warmRaw_lePG (oneP u hu) (oneG v hv))

/- Normalize integer fees against a common positive profile scale. -/
private def roundedCharge (C n : Nat) : Nat :=
  if C = 0 then 0 else (n+C-1)/C

private theorem round_le {C n b : Nat} (h : n ≤ C*b) : roundedCharge C n ≤ b := by
  unfold roundedCharge
  split
  · exact Nat.zero_le _
  · rename_i hc
    apply (Nat.div_le_iff_le_mul (by omega : 0 < C)).mpr
    rw [Nat.mul_comm b C]
    omega

private theorem le_scale_round {C n b : Nat} (h : n ≤ C*b) :
    n ≤ C * roundedCharge C n := by
  unfold roundedCharge
  split
  · simp_all
  · rename_i hc
    have hp : 0 < C := by omega
    have h1 := Nat.mod_add_div (n+C-1) C
    have h2 := Nat.mod_lt (n+C-1) hp
    omega

/- The upward crossing bound for unary predicates with an attainable hard
cutoff and strong quota at most one. -/
theorem warm_rise {ko : Nat} (g : Graph V) (T : Tournament g.out)
    (prefixBound : ∀ H : Finset V,
      (Finset.univ.filter fun v => v ∉ H ∧ inside g.out H v = 0).card ≤ Graph144.paleyCap H.card 0)
    (recipe : Fin ko → Spec) {t C : Nat} {w : WarmSummary}
    {child : (I → Bool) → Nat} {x : V × I → Bool} {i j : Fin ko}
    (B : BoundsProfile 10 child (fun i j => C * up t i j) (fun i j => C * down t i j)) (K : ∀ z, child z ≤ 10)
    (valid : ∀ i, Valid 10 (recipe i))
    (ordered : ∀ i j, i ≤ j → Ordered (recipe i) (recipe j))
    (le : i ≤ j) (smallQ : (recipe j).quota ≤ 1)
    (highTarget : ∀ d ≤ (recipe j).quota, (recipe j).hard ≤ (recipe j).target d)
    (summary : warmOK t (recipe i) (recipe j) w = true)
    (boundedCut : ∀ r ≤ 10, w.donorCutoff r ≤ r)
    (old : ¬ levelWins g (recipe i) (socketRanks child x)) :
    (rising (compose g recipe child) x j).card ≤ C * warmRaw t (recipe j).quota w := by
  classical
  let r := socketRanks child x
  let s := recipe j
  let a := recipe i
  let repairs := rowRepairs g s child x
  let fee (v : V) := roundedCharge C (repairs v).card
  let A := Finset.univ.filter fun v => (repairs v).Nonempty
  have bound (v : V) (hv : v ∈ A) : WarmRowBound (g := g) a s t C w child x v :=
    Classical.choice (warmRowBound B K (valid i) (valid j) (ordered i j le) smallQ highTarget
      summary boundedCut (fun h => old ⟨v,h⟩) (Finset.mem_filter.mp hv).2)
  have coverRaw : (rising (compose g recipe child) x j).card ≤ ∑ v ∈ A, (repairs v).card := by
    apply card_le_sum_of_cover (rising (compose g recipe child) x j) A repairs
    intro p hp
    obtain ⟨v,hv⟩ := (levelWins_iff_le_rank g recipe (nested_of_ordered g recipe ordered) _ j).mpr
      (Finset.mem_filter.mp hp).2
    have h : p ∈ repairs v := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      convert hv using 2
      congr 1
      exact Subsingleton.elim _ _
    exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨p,h⟩⟩,h⟩
  have cover : (rising (compose g recipe child) x j).card ≤ C * ∑ v ∈ A, fee v := by
    refine coverRaw.trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun v hv => le_scale_round (bound v hv).bill)
  let L := A.filter fun v => r v < s.soft
  let M := A.filter fun v => s.soft ≤ r v ∧ r v < s.hard
  let P := A.filter fun v => s.hard ≤ r v ∧ hardCount g s r v = 0
  let G := A.filter fun v => s.hard ≤ r v ∧ hardCount g s r v = 1
  let H := P ∪ G
  let S := Finset.univ.filter fun v => s.hard ≤ r v
  let E := heads g.out G (S \ H)
  have lm : Disjoint L M := by
    apply Finset.disjoint_left.mpr
    intro v hl hm
    exact (Finset.mem_filter.mp hl).2.not_ge (Finset.mem_filter.mp hm).2.1
  have pg : Disjoint P G := by
    apply Finset.disjoint_left.mpr
    intro v hp hg
    exact Nat.zero_ne_one ((Finset.mem_filter.mp hp).2.2.symm.trans (Finset.mem_filter.mp hg).2.2)
  have he : Disjoint H E :=
    Finset.disjoint_left.mpr (fun v hh hE => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hE).1).2 hh)
  have hrP : ∀ v ∈ P, s.hard ≤ r v := fun _ h => (Finset.mem_filter.mp h).2.1
  have hrG : ∀ v ∈ G, s.hard ≤ r v := fun _ h => (Finset.mem_filter.mp h).2.1
  have hrH : ∀ v ∈ H, s.hard ≤ r v :=
    fun v h => (Finset.mem_union.mp h).elim (hrP v) (hrG v)
  have hrL : ∀ v ∈ L, r v < s.hard :=
    fun _ h => (Finset.mem_filter.mp h).2.trans_le (valid j).soft_le_hard
  have hrM : ∀ v ∈ M, s.soft ≤ r v ∧ r v < s.hard :=
    fun _ h => (Finset.mem_filter.mp h).2
  have lmH : Disjoint (L ∪ M) H := by
    apply Finset.disjoint_left.mpr
    intro v hv hh
    exact ((Finset.mem_union.mp hv).elim (hrL v) (fun hm => (hrM v hm).2)).not_ge (hrH v hh)
  have subsetH : H ⊆ A := fun _ h =>
    (Finset.mem_union.mp h).elim (fun hp => (Finset.mem_filter.mp hp).1) (fun hg => (Finset.mem_filter.mp hg).1)
  have part : A = (L ∪ M) ∪ H := by
    ext v
    simp only [L,M,H,P,G,Finset.mem_union,Finset.mem_filter]
    refine ⟨fun hv => ?_, fun h => h.elim (fun hom => hom.elim And.left And.left) (fun hpg => hpg.elim And.left And.left)⟩
    by_cases hL : r v < s.soft
    · exact .inl (.inl ⟨hv,hL⟩)
    by_cases hM : r v < s.hard
    · exact .inl (.inr ⟨hv,Nat.le_of_not_gt hL,hM⟩)
    have hb := (bound v hv).hard
    change hardCount g s r v ≤ 1 at hb
    have z : hardCount g s r v = 0 ∨ hardCount g s r v = 1 := by omega
    exact .inr (z.imp (fun h => ⟨hv,Nat.le_of_not_gt hM,h⟩) (fun h => ⟨hv,Nat.le_of_not_gt hM,h⟩))
  have quiet : ∀ v ∈ L ∪ M, hardCount g s r v = 0 := by
    intro v hv
    obtain hl | hm := Finset.mem_union.mp hv
    · exact ((bound v (Finset.mem_filter.mp hl).1).quiet (hrL v hl)).1
    · exact ((bound v (Finset.mem_filter.mp hm).1).quiet (hrM v hm).2).1
  have mQuota : ∀ v ∈ M, softCount g s r v ≤ s.quota :=
    fun v hv => ((bound v (Finset.mem_filter.mp hv).1).quiet (hrM v hv).2).2.1
  have hQuota : ∀ v ∈ H, softCount g s r v ≤ s.quota+1 :=
    fun v hv => (bound v (subsetH hv)).quota
  obtain ⟨hlCap,hMCap⟩ := warmLower_counts g T prefixBound s (valid j).soft_le_hard r L M H E
    lm he hrL hrM hrH (fun v hv => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1).2)
    quiet mQuota hQuota
  have lowFee : ∑ v ∈ L, fee v ≤ L.card*w.low := by
    calc
      _ ≤ ∑ _v ∈ L, w.low := by
        apply Finset.sum_le_sum
        intro v hv
        apply round_le
        simpa only [if_pos (show socketRanks child x v < s.soft from (Finset.mem_filter.mp hv).2)] using
          ((bound v (Finset.mem_filter.mp hv).1).quiet (hrL v hv)).2.2
      _ = _ := by simp
  have midFee : ∑ v ∈ M, fee v ≤ M.card*w.middle := by
    calc
      _ ≤ ∑ _v ∈ M, w.middle := by
        apply Finset.sum_le_sum
        intro v hv
        apply round_le
        simpa only [if_neg (show ¬socketRanks child x v < s.soft from (hrM v hv).1.not_gt)] using
          ((bound v (Finset.mem_filter.mp hv).1).quiet (hrM v hv).2).2.2
      _ = _ := by simp
  have lowTotal := (Nat.add_le_add lowFee midFee).trans (warmLowerBill_bound w hlCap hMCap)
  have pFee : ∀ v ∈ P, ∃ n, w.noHard (r v) = some n ∧ fee v ≤ n := by
    intro v hv
    let b := bound v (Finset.mem_filter.mp hv).1
    have hz : (warmState t a s (r v) (softCount g s r v) b.enc.rank0 b.enc.rank1).hardCount = 0 :=
      (b.enc.hard (valid j).soft_le_hard).trans (Finset.mem_filter.mp hv).2.2
    obtain ⟨n,hn,hp⟩ := b.bounds.2.2.1 (hrP v hv) hz
    exact ⟨n,hn,round_le (b.bill.trans (Nat.mul_le_mul_left C hp))⟩
  have gFee : ∀ v ∈ G, w.oneHard (r v) = true ∧ fee v ≤ w.external := by
    intro v hv
    let b := bound v (Finset.mem_filter.mp hv).1
    have hz : (warmState t a s (r v) (softCount g s r v) b.enc.rank0 b.enc.rank1).hardCount = 1 :=
      (b.enc.hard (valid j).soft_le_hard).trans (Finset.mem_filter.mp hv).2.2
    obtain ⟨hG,hp⟩ := b.bounds.2.2.2.1 (hrG v hv) hz
    exact ⟨hG,round_le (b.bill.trans (Nat.mul_le_mul_left C hp))⟩
  refine cover.trans (Nat.mul_le_mul_left C ?_)
  rw [part,Finset.sum_union lmH,Finset.sum_union lm]
  change _ + (∑ v ∈ P ∪ G, fee v) ≤ _
  rw [Finset.sum_union pg, ← Nat.add_assoc]
  exact warm_high_payment g T s r fee w t (fun _ => K _) P G pg hrP hrG
    (fun v hv => (Finset.mem_filter.mp hv).2.2) (fun v hv => (Finset.mem_filter.mp hv).2.2)
    pFee gFee (fun v hv u hu hr => round_le ((bound v (Finset.mem_filter.mp hv).1).hardBill
      (Finset.mem_filter.mp hv).2.2 u hu hr)) _ lowTotal

end Lean214.Unary144

-- Source module: Unary144ConcreteWarm
namespace Lean214.Concrete144

open Lean214.Unary144 Lean214.Graph144 Lean214.Numeric144
open scoped Classical

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private theorem warmRecipeFacts :
    ∀ c : Fin 10, (unarySpecs c).hard ≠ 11 →
      (unarySpecs c).quota ≤ 1 ∧
      ∀ d : Fin 2, d.val ≤ (unarySpecs c).quota →
        (unarySpecs c).hard ≤ (unarySpecs c).target d.val := by
  decide +kernel

private theorem warmCutsZero : ∀ (i j : Fin 10) (r : Fin 11),
    (warmSummary 0 i j).donorCutoff r ≤ r.val := by
  decide +kernel

private theorem warmCutsFive : ∀ (i j : Fin 10) (r : Fin 11),
    (warmSummary 5 i j).donorCutoff r ≤ r.val := by
  decide +kernel

theorem unaryConcreteWarm : WarmTransfer144 := by
  intro I _ child K C t ht B x i j ij hj summary old
  obtain ⟨small,target⟩ := warmRecipeFacts j hj
  have prefixBound (S : Finset Paley) :
      (Finset.univ.filter fun v => v ∉ S ∧ inside unaryGraph.out S v = 0).card ≤
        paleyCap S.card 0 := by
    simpa only [Nat.le_zero] using unaryCaps.prefixBound S 0
  apply warm_rise unaryGraph unaryTournament prefixBound unarySpecs B K
    unary_valid unaryOrdered ij small (fun d hd => target ⟨d,by omega⟩ hd) summary _ old
  intro r hr
  let z : Fin 11 := ⟨r,by omega⟩
  rcases ht with rfl | rfl
  · exact warmCutsZero i j z
  · exact warmCutsFive i j z

end Lean214.Concrete144

-- Source module: TransferLossNumeric
namespace Lean214.Numeric

open Transfer

theorem accepts_iff_target (e : Entry) (d x y : Nat) :
    e.accepts d x y = true ↔ target e.quota e.toRowSpec.lower e.toRowSpec.upper d (x+1) (y+1) := by
  simp [Entry.accepts, target,meets_iff_min_max,Entry.toRowSpec, and_assoc]

theorem needed_eq_need (e : Entry) (d x : Nat) (h : e.lo d ≤ x) :
    needed (e.toRowSpec.lower d) (e.toRowSpec.upper d) (x+1) = some (e.need d x+1) := by
  by_cases hhi : e.hi d ≤ x <;> simp [needed, Entry.toRowSpec, Entry.need,h,hhi]

private theorem maxN_upper {n : Nat} (f : Nat → Nat) {m : Nat} (h : ∀ i < n, f i ≤ m) :
    maxN n f ≤ m := by
  have aux (xs : List Nat) (g : ∀ i ∈ xs, f i ≤ m) (z : Nat) (hz : z ≤ m) :
      xs.foldl (fun a i => max a (f i)) z ≤ m := by
    induction xs generalizing z with
    | nil => exact hz
    | cons x xs ih =>
      exact ih (fun i hi => g i (by simp [hi])) _ (max_le hz (g x (by simp)))
  exact aux _ (fun i hi => h i (List.mem_range.mp hi)) _ (Nat.zero_le _)

theorem capacity1_eq {e : Entry} {x y d : Nat}
    (h : isCapacity e.toRowSpec (x+1) (y+1) d) : e.capacity1 x y = d+1 := by
  have hd := (h d).2 le_rfl
  have ha := (accepts_iff_target e d x y).2 hd
  apply Nat.le_antisymm
  · apply maxN_upper
    intro i _
    by_cases hi : e.accepts i x y = true
    · simp only [hi,if_true]
      have := (h i).1 ((accepts_iff_target e i x y).1 hi)
      omega
    · simp [hi]
  · have hb := le_maxN (fun i => if e.accepts i x y then i+1 else 0) (show d < e.quota+1 by have := hd.1; exact Nat.lt_succ_of_le this)
    change d+1 ≤ maxN _ _
    simpa only [ha,if_true] using hb

theorem cap_le_next_contradiction {e : Entry} {x y d : Nat} (reg : Regular e.toRowSpec)
    (nt : ¬ target e.quota e.toRowSpec.lower e.toRowSpec.upper d (x+1) (y+1)) :
    e.capacity1 x y ≤ d := by
  apply maxN_upper
  intro i _
  by_cases hi : e.accepts i x y = true
  · simp only [hi,if_true]
    by_contra! hb
    apply nt
    exact target_mono_count reg.lower_mono reg.upper_mono (by omega) ((accepts_iff_target e i x y).1 hi)
  · simp [hi]

theorem capacity1_comm (e : Entry) (x y : Nat) : e.capacity1 x y = e.capacity1 y x := by
  unfold Entry.capacity1
  congr 1
  funext d
  have h : e.accepts d x y = e.accepts d y x := by simp only [Entry.accepts,min_comm x y,max_comm x y]
  rw [h]

theorem lossAt_comm (p : Profile) (a c : Entry) (n : Option Entry) (x y : Nat) :
    lossAt p a c n x y = lossAt p a c n y x := by
  cases n with
  | none => simp [lossAt,capacity1_comm a x y,capacity1_comm c x y,Nat.add_comm]
  | some e => simp [lossAt,capacity1_comm a x y,capacity1_comm c x y,capacity1_comm e x y,Nat.add_comm]

open scoped Classical

/- The exact checker price covers all bit flips that kill a fixed winning row,
including the optional discard at the next level. -/
theorem row_loss_le_lossAt {N : Nat} {I : Type} [Fintype I] [DecidableEq I]
    {rank : (I → Bool) → Nat} {P : Profile} (C : Nat)
    (H : BoundsProfile 22 rank (fun i j => C*P.up i j) (fun i j => C*P.down i j))
    (height : ∀ z, rank z ≤ 22) (input : Fin N → Bool → I → Bool)
    {A : Arena N} {a c : Entry} (ra : Regular a.toRowSpec) (rc : Regular c.toRowSpec)
    (ord : OrderedEntries a.toRowSpec c.toRowSpec) (gb : a.guard < 22)
    (v : Fin N) (hD : (guardSockets A v).card ≤ 3014)
    (wins : rowWins A c.toRowSpec (fun w b => rank (input w b)) v)
    (next : Option Entry) (rn : ∀ e ∈ next, Regular e.toRowSpec)
    (excluded : ∀ e ∈ next, e.guard = c.guard →
      ¬ rowWins A e.toRowSpec (fun w b => rank (input w b)) v) :
    ((Finset.univ : Finset ((Fin N × Bool) × I)).filter
      (fun z : (Fin N × Bool) × I =>
        ¬rowWins A a.toRowSpec (postAt rank input z.1 z.2) v)).card ≤
      C * lossAt P a c next (rank (input v false)-1) (rank (input v true)-1) := by
  classical
  let r := fun w b => rank (input w b)
  let X := r v false-1
  let Y := r v true-1
  have hw := (wins_iff_target _ _ _ _).mp wins
  have positive (b : Bool) : 0 < r v b := by
    have hgl := rc.above_guard _ hw.1
    have hcg : 0 < c.toRowSpec.guard := Nat.zero_lt_succ _
    cases b
    · exact hcg.trans_le (hgl.trans hw.2.1)
    · exact hcg.trans_le (hgl.trans hw.2.2.1)
  have hx : X+1 = r v false := Nat.sub_add_cancel (positive false)
  have hy : Y+1 = r v true := Nat.sub_add_cancel (positive true)
  obtain ⟨d, hs, hd⟩ := exists_capacity rc hw
  have hs' : isCapacity c.toRowSpec (X+1) (Y+1) d := by rw [hx,hy]; exact hs
  have cc : c.capacity1 X Y = d+1 := capacity1_eq hs'
  have ws := target_weaken_same ord ((hs d).2 le_rfl)
  obtain ⟨w, hwc, hwd⟩ := exists_capacity ra ws
  have hwc' : isCapacity a.toRowSpec (X+1) (Y+1) w := by rw [hx,hy]; exact hwc
  have cw : a.capacity1 X Y = w+1 := capacity1_eq hwc'
  have capIff : isCapacity a.toRowSpec (r v false) (r v true) d ↔ w = d := by
    constructor
    · intro h
      have wd := (h w).1 ((hwc w).2 le_rfl)
      omega
    · rintro rfl; exact hwc
  let need := fun b => a.need d (r v (!b)-1)+1
  have hn (b : Bool) :
      needed (a.toRowSpec.lower d) (a.toRowSpec.upper d) (r v (!b)) = some (need b) := by
    have eq := Nat.sub_add_cancel (positive (!b))
    have hlow : a.toRowSpec.lower d ≤ r v (!b) := by cases b <;> first | exact ws.2.1 | exact ws.2.2.1
    have le : a.lo d ≤ r v (!b)-1 := by change a.lo d+1 ≤ r v (!b) at hlow; omega
    have hh := needed_eq_need a d _ le
    rw [eq] at hh
    exact hh
  have old := row_loss_count H height input ra rc ord (Nat.zero_lt_succ _) gb v 3014 hD wins d hs need hn
  have nNext : next.any (fun e => e.guard == c.guard && c.capacity1 X Y ≤ e.capacity1 X Y) = false := by
    cases next with
    | none => rfl
    | some e =>
      simp only [Option.any_some, Bool.and_eq_false_iff]
      by_cases he : e.guard=c.guard
      · right
        have nc := capacity_discard (A:=A) (c:=c.toRowSpec) (next:=e.toRowSpec)
          (show c.toRowSpec.guard = e.toRowSpec.guard by simp [Entry.toRowSpec,he])
          (rn e (by simp)) hd (excluded e (by simp) he)
        have nx := cap_le_next_contradiction (x:=X) (y:=Y) (rn e (by simp))
          (by rw [hx,hy]; exact nc)
        rw [cc]
        simp only [decide_eq_false_iff_not]
        omega
      · left; simpa using he
  change _ ≤ C * lossAt P a c next X Y
  change _ ≤ C * P.down (need false-1) (r v false-1) +
    C * P.down (need true-1) (r v true-1) +
    (if isCapacity a.toRowSpec (r v false) (r v true) d then
      (3014-d)*(C*P.up (c.toRowSpec.guard-1) (a.toRowSpec.guard-1)) else 0) at old
  apply old.trans
  unfold lossAt
  dsimp only
  rw [nNext,cc,cw]
  simp only [Nat.add_sub_cancel, Bool.or_false, beq_iff_eq,
    Nat.add_right_cancel_iff, Nat.add_one_ne_zero]
  change _ ≤ C * (P.down (a.need d Y) X + P.down (a.need d X) Y +
    (if w=d then (3014-d)*P.up c.guard a.guard else 0))
  simp only [capIff]
  by_cases he : w=d <;>
    simp [he,need,X,Y,Entry.toRowSpec,Nat.mul_add,Nat.mul_left_comm,Nat.mul_assoc]

end Lean214.Numeric

-- Source module: Paired144Loss
namespace Lean214.Paired144
open Transfer Numeric

/- Finite upper price of destroying a fixed paired winner. -/
theorem lossAt_comm (up down : Nat → Nat → Nat) (D : Nat) (a c : Entry) (n : Option Entry) (x y : Nat) :
    lossAt up down D a c n x y = lossAt up down D a c n y x := by
  cases n with
  | none => simp [lossAt,capacity1_comm a x y,capacity1_comm c x y,Nat.add_comm]
  | some e => simp [lossAt,capacity1_comm a x y,capacity1_comm c x y,capacity1_comm e x y,Nat.add_comm]

open scoped Classical

/- The exact checker price covers all bit flips that kill a fixed winning row,
including the optional discard at the next level. -/
theorem row_loss_le_lossAt {N : Nat} {I : Type} [Fintype I] [DecidableEq I]
    {rank : (I → Bool) → Nat} (up down : Nat → Nat → Nat) (C D : Nat)
    (H : BoundsProfile 10 rank (fun i j => C*up i j) (fun i j => C*down i j))
    (height : ∀ z, rank z ≤ 10) (input : Fin N → Bool → I → Bool)
    {A : Arena N} {a c : Entry} (ra : Regular a.toRowSpec) (rc : Regular c.toRowSpec)
    (ord : OrderedEntries a.toRowSpec c.toRowSpec) (gb : a.guard < 10)
    (v : Fin N) (hD : (A.slots v).card ≤ D)
    (wins : rowWins A c.toRowSpec (fun w b => rank (input w b)) v)
    (next : Option Entry) (rn : ∀ e ∈ next, Regular e.toRowSpec)
    (excluded : ∀ e ∈ next, e.guard = c.guard →
      ¬ rowWins A e.toRowSpec (fun w b => rank (input w b)) v) :
    ((Finset.univ : Finset ((Fin N × Bool) × I)).filter
      (fun z : (Fin N × Bool) × I =>
        ¬rowWins A a.toRowSpec (postAt rank input z.1 z.2) v)).card ≤
      C * lossAt up down D a c next (rank (input v false)-1) (rank (input v true)-1) := by
  classical
  let r := fun w b => rank (input w b)
  let X := r v false-1
  let Y := r v true-1
  have hw := (wins_iff_target _ _ _ _).mp wins
  have positive (b : Bool) : 0 < r v b := by
    have hgl := rc.above_guard _ hw.1
    have hcg : 0 < c.toRowSpec.guard := Nat.zero_lt_succ _
    cases b
    · exact hcg.trans_le (hgl.trans hw.2.1)
    · exact hcg.trans_le (hgl.trans hw.2.2.1)
  have hx : X+1 = r v false := Nat.sub_add_cancel (positive false)
  have hy : Y+1 = r v true := Nat.sub_add_cancel (positive true)
  obtain ⟨d, hs, hd⟩ := exists_capacity rc hw
  have hs' : isCapacity c.toRowSpec (X+1) (Y+1) d := by rw [hx,hy]; exact hs
  have cc : c.capacity1 X Y = d+1 := capacity1_eq hs'
  have ws := target_weaken_same ord ((hs d).2 le_rfl)
  obtain ⟨w, hwc, hwd⟩ := exists_capacity ra ws
  have hwc' : isCapacity a.toRowSpec (X+1) (Y+1) w := by rw [hx,hy]; exact hwc
  have cw : a.capacity1 X Y = w+1 := capacity1_eq hwc'
  have capIff : isCapacity a.toRowSpec (r v false) (r v true) d ↔ w = d := by
    constructor
    · intro h
      have wd := (h w).1 ((hwc w).2 le_rfl)
      omega
    · rintro rfl; exact hwc
  let need := fun b => a.need d (r v (!b)-1)+1
  have hn (b : Bool) :
      needed (a.toRowSpec.lower d) (a.toRowSpec.upper d) (r v (!b)) = some (need b) := by
    have eq := Nat.sub_add_cancel (positive (!b))
    have hlow : a.toRowSpec.lower d ≤ r v (!b) := by cases b <;> first | exact ws.2.1 | exact ws.2.2.1
    have le : a.lo d ≤ r v (!b)-1 := by change a.lo d+1 ≤ r v (!b) at hlow; omega
    have hh := needed_eq_need a d _ le
    rw [eq] at hh
    exact hh
  have old := row_loss_count H height input ra rc ord (Nat.zero_lt_succ _) gb v D hD wins d hs need hn
  have nNext : next.any (fun e => e.guard == c.guard && c.capacity1 X Y ≤ e.capacity1 X Y) = false := by
    cases next with
    | none => rfl
    | some e =>
      simp only [Option.any_some, Bool.and_eq_false_iff]
      by_cases he : e.guard=c.guard
      · right
        have nc := capacity_discard (A:=A) (c:=c.toRowSpec) (next:=e.toRowSpec)
          (show c.toRowSpec.guard = e.toRowSpec.guard by simp [Entry.toRowSpec,he])
          (rn e (by simp)) hd (excluded e (by simp) he)
        have nx := cap_le_next_contradiction (x:=X) (y:=Y) (rn e (by simp))
          (by rw [hx,hy]; exact nc)
        rw [cc]
        simp only [decide_eq_false_iff_not]
        omega
      · left; simpa using he
  change _ ≤ C * lossAt up down D a c next X Y
  change _ ≤ C * down (need false-1) (r v false-1) +
    C * down (need true-1) (r v true-1) +
    (if isCapacity a.toRowSpec (r v false) (r v true) d then
      (D-d)*(C*up (c.toRowSpec.guard-1) (a.toRowSpec.guard-1)) else 0) at old
  apply old.trans
  unfold lossAt
  dsimp only
  rw [nNext,cc,cw]
  simp only [Nat.add_sub_cancel, Bool.or_false, beq_iff_eq,
    Nat.add_right_cancel_iff, Nat.add_one_ne_zero]
  change _ ≤ C * (down (a.need d Y) X + down (a.need d X) Y +
    (if w=d then (D-d)*up c.guard a.guard else 0))
  simp only [capIff]
  by_cases he : w=d <;>
    simp [he,need,X,Y,Entry.toRowSpec,Nat.mul_add,Nat.mul_left_comm,Nat.mul_assoc]


end Lean214.Paired144

-- Source module: Paired144LossStage
namespace Lean214.Paired144
open Transfer Numeric Numeric144
open scoped Classical

noncomputable def composed {N k : Nat} {I : Type*} (A : Arena N) (R : Fin k → RowSpec)
    (rank : (I → Bool) → Nat) (x : ((Fin N × Bool) × I) → Bool) : Nat :=
  gateRank A R (fun v b => rank (fun w => x ((v,b),w)))

/- A single flip projects to the prescribed socket of the paired gate. -/
theorem composed_flip {N k : Nat} {I : Type} [DecidableEq I] (A : Arena N) (R : Fin k → RowSpec)
    (rank : (I → Bool) → Nat) (x : ((Fin N × Bool) × I) → Bool) (z : (Fin N × Bool) × I) :
    composed A R rank (flip x {z}) =
      gateRank A R (postAt rank (fun v b w => x ((v,b),w)) z.1 z.2) := by
  apply congrArg (gateRank A R)
  funext p b
  rw [postAt]
  split_ifs with h
  · apply congrArg rank
    funext w
    have eq : ((p,b),w) = z ↔ w = z.2 := by
      exact ⟨fun hz => congrArg Prod.snd hz,fun hw => Prod.ext h hw⟩
    simp [flip, eq]
  · apply congrArg rank
    funext w
    have ne : ((p,b),w) ≠ z := fun eq => h (congrArg Prod.fst eq)
    simp [flip, ne]

/- Losing the weak level destroys every row that could witness it. -/
theorem falling_le_row_losses {N k : Nat} {I : Type} [Fintype I] (A : Arena N)
    (R : Fin k → RowSpec) (rank : (I → Bool) → Nat)
    (x : ((Fin N × Bool) × I) → Bool) (i : Fin k) (v : Fin N) :
    (falling (composed A R rank) x i.val).card ≤
      ((Finset.univ : Finset ((Fin N × Bool) × I)).filter fun z =>
        ¬ rowWins A (R i) (postAt rank (fun v b w => x ((v,b),w)) z.1 z.2) v).card := by
  classical
  apply Finset.card_le_card
  intro z hz
  have hz' := (Finset.mem_filter.mp hz).2
  change composed A R rank (@flip _ (Classical.decEq _) x {z}) < _ at hz'
  have he : @flip _ (Classical.decEq _) x {z} = flip x {z} :=
    congrArg (fun dec => @flip _ dec x {z}) (Subsingleton.elim _ _)
  rw [he, composed_flip] at hz' 
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hw => hz'.not_ge
    (le_gateRank_of_wins _ _ _ i ⟨v,hw⟩)⟩

/- Price for either a lower crossing or an exact shell of the strong level. -/
theorem loss_stage {N : Nat} {I : Type} [Fintype I] (A : Arena N)
    (E : Fin 10 → Entry) (regular : ∀ i, Regular (E i).toRowSpec)
    (ordered : ∀ i j, i ≤ j → OrderedEntries (E i).toRowSpec (E j).toRowSpec)
    (nested : LevelsNested A (fun i => (E i).toRowSpec))
    (guard_lt : ∀ i, (E i).guard < 10)
    (rank : (I → Bool) → Nat) (height : ∀ x, rank x ≤ 10)
    (up down : Nat → Nat → Nat) (C D : Nat) (slotBound : ∀ v, (A.slots v).card ≤ D)
    (child : BoundsProfile 10 rank (fun i j => C*up i j) (fun i j => C*down i j))
    (x : ((Fin N × Bool) × I) → Bool) (i j : Fin 10) (hij : i ≤ j)
    (strong : j.val+1 ≤ composed A (fun i => (E i).toRowSpec) rank x)
    (next : Option (Fin 10))
    (excluded : ∀ n ∈ next, composed A (fun i => (E i).toRowSpec) rank x < n.val+1)
    (amount : Nat) (check : ∀ (u v : Fin 10), u ≤ v →
      lossAt up down D (E i) (E j) (next.map E) u.val v.val ≤ amount) :
    (falling (composed A (fun i => (E i).toRowSpec) rank) x i.val).card ≤ C*amount := by
  classical
  let r := fun v b => rank (fun w => x ((v,b),w))
  obtain ⟨v,hv⟩ := (levelWins_iff_le_gateRank A _ nested r j).2 strong
  have validNext : ∀ e ∈ next.map E, Regular e.toRowSpec := by
    intro e he
    obtain ⟨n,hn,rfl⟩ := Option.mem_map.mp he
    exact regular n
  have excludeNext : ∀ e ∈ next.map E, e.guard = (E j).guard → ¬ rowWins A e.toRowSpec r v := by
    intro e he _ hrow
    obtain ⟨n,hn,rfl⟩ := Option.mem_map.mp he
    exact (excluded n hn).not_ge (le_gateRank_of_wins A _ r n ⟨v,hrow⟩)
  let u : Fin 10 := ⟨r v false - 1, by have := height (fun w => x ((v,false),w)); dsimp [r]; omega⟩
  let w : Fin 10 := ⟨r v true - 1, by have := height (fun w => x ((v,true),w)); dsimp [r]; omega⟩
  have verify : lossAt up down D (E i) (E j) (next.map E) u.val w.val ≤ amount := by
    rcases le_total u w with h|h
    · exact check u w h
    · rw [lossAt_comm]; exact check w u h
  have cnt := row_loss_le_lossAt up down C D child height (fun v b w => x ((v,b),w))
    (regular i) (regular j) (ordered i j hij) (guard_lt i) v (slotBound v) hv _ validNext excludeNext
  exact (falling_le_row_losses A _ rank x i v).trans (cnt.trans (Nat.mul_le_mul_left C verify))

end Lean214.Paired144

-- Source module: Numeric144PairedLoss
namespace Lean214.Numeric144

open Transfer Numeric Paired144

theorem pairedLossAt_le_raw (t code : Nat) (x y : Fin 10) (hxy : x ≤ y) :
    Paired144.lossAt (up t) (down t) (slots t) (entries t (pairedLossA code))
      (entries t (pairedLossC code)) ((pairedLossNext code).map (entries t)) x y ≤
    pairedLossRaw t code := by
  unfold pairedLossRaw
  dsimp only
  apply le_trans _ (le_maxN _ x.isLt)
  have hx : x.val ≤ y.val := hxy
  have hy := y.isLt
  have h := le_maxN (fun d => Paired144.lossAt (up t) (down t) (slots t)
    (entries t (pairedLossA code)) (entries t (pairedLossC code))
      ((pairedLossNext code).map (entries t)) x (x + d)) (i := y.val-x.val) (by omega : y.val-x.val < 10-x.val)
  simpa only [Nat.add_sub_of_le hx] using h

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem chk1 : ∀ i j : Fin 10, i ≤ j → pairedLossWitnessOK 1 i j := (SensitivityCampaign.pairedNumeric2144_first.1).2
private theorem chk2 : ∀ i j : Fin 10, i ≤ j → pairedLossWitnessOK 2 i j := (SensitivityCampaign.pairedNumeric2144_first.2.1).2
private theorem chk3 : ∀ i j : Fin 10, i ≤ j → pairedLossWitnessOK 3 i j := (SensitivityCampaign.pairedNumeric2144_first.2.2.1).2
private theorem chk4 : ∀ i j : Fin 10, i ≤ j → pairedLossWitnessOK 4 i j := (SensitivityCampaign.pairedNumeric2144_first.2.2.2).2
private theorem chk6 : ∀ i j : Fin 10, i ≤ j → pairedLossWitnessOK 6 i j := (SensitivityCampaign.pairedNumeric2144_second.1).2
private theorem chk7 : ∀ i j : Fin 10, i ≤ j → pairedLossWitnessOK 7 i j := (SensitivityCampaign.pairedNumeric2144_second.2.1).2
private theorem chk8 : ∀ i j : Fin 10, i ≤ j → pairedLossWitnessOK 8 i j := (SensitivityCampaign.pairedNumeric2144_second.2.2.1).2
private theorem chk9 : ∀ i j : Fin 10, i ≤ j → pairedLossWitnessOK 9 i j := (SensitivityCampaign.pairedNumeric2144_second.2.2.2).2

theorem pairedLossChecked {t : Nat} (ht : t < 10) (hp : t % 5 ≠ 0)
    {i j : Fin 10} (hij : i ≤ j) : pairedLossWitnessOK t i j := by
  have ht' : t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 := by omega
  rcases ht' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact chk1 i j hij
  · exact chk2 i j hij
  · exact chk3 i j hij
  · exact chk4 i j hij
  · exact chk6 i j hij
  · exact chk7 i j hij
  · exact chk8 i j hij
  · exact chk9 i j hij

theorem paired_falling_le {N : Nat} {I : Type} [Fintype I] (A : Paired144.Arena N)
    (t : Nat) (ht : t < 10) (hp : t % 5 ≠ 0)
    (rank : (I → Bool) → Nat) (height : ∀ x, rank x ≤ 10) (C : Nat)
    (slotBound : ∀ v, (A.slots v).card ≤ slots t)
    (child : BoundsProfile 10 rank (fun i j => C*up t i j) (fun i j => C*down t i j))
    (x : ((Fin N × Bool) × I) → Bool) (i j : Fin 10) (hij : i ≤ j)
    (heq : composed A (recipe t) rank x = j.val+1) :
    (falling (composed A (recipe t) rank) x i.val).card ≤ C*down (t+1) i j := by
  let l := lossWitness t i j
  let a := pairedLossA l
  let c := pairedLossC l
  let n := pairedLossNext l
  have W := pairedLossChecked ht hp hij
  change i ≤ a ∧ a ≤ c ∧ c ≤ j ∧
    lossNextOK n j ∧ _ at W
  obtain ⟨hia,hac,hcj,hn,hfee⟩ := W
  have succBound : ∀ p ∈ n, composed A (recipe t) rank x < p.val+1 := by
    intro p hpt
    cases he : n with
    | none => simp [he] at hpt
    | some pp =>
      have E : pp = p := by simpa [he] using hpt
      have ep : pp.val = j.val+1 := by simpa [lossNextOK, he] using hn
      rw [heq, ← E, ep]
      omega
  have st := loss_stage A (entries t) (recipe_regular t hp) (recipe_entries t hp)
    (recipe_nested A t hp) (fun r => by
      have h := (recipe_valid t hp r).lower_zero_le
      change (entries t r).lo 0 + 1 ≤ 10 at h
      exact (show (entries t r).guard ≤ (entries t r).lo 0 from
        Nat.le_of_succ_le_succ ((recipe_regular t hp r).above_guard 0 (Nat.zero_le _))).trans_lt (by omega))
    rank height (up t) (down t) C (slots t) slotBound child x a c hac
    (heq.symm ▸ Nat.succ_le_succ hcj) n succBound (pairedLossRaw t l)
    (fun u v huv => pairedLossAt_le_raw t l u v huv)
  exact (Finset.card_le_card (falling_monotone _ _ hia)).trans
    (st.trans (Nat.mul_le_mul_left _ hfee))

end Lean214.Numeric144

-- Source module: Paired144Stage
namespace Lean214.Concrete144

open Graph144 Numeric144

/- Upward transfer for one of the paired gates on the given finite graph. -/
def PairedRise144 {G d : Nat} [NeZero G] (g : Signed G) (t : Nat) : Prop :=
  ∀ {I : Type} [Fintype I] (rank : (I → Bool) → Nat) (C : Nat)
    (height : ∀ w, rank w ≤ 10)
    (child : BoundsProfile 10 rank (fun i j => C*up t i j) (fun i j => C*down t i j))
    (x : ((Paired144.Rows G d × Bool) × I) → Bool) (i j : Fin 10) (ij : i ≤ j),
    Paired144.composed (Paired144.arena g) (Paired144.recipe t) rank x < i.val+1 →
    (rising (Paired144.composed (Paired144.arena g) (Paired144.recipe t) rank) x j.val).card ≤
      C*up (t+1) i j

theorem pairedStageWithRise {G d t : Nat} [NeZero G] (g : Signed G)
    (ht : t < 10) (hp : t % 5 ≠ 0)
    (slotBound : ∀ v : Paired144.Rows G d, ((Paired144.arena g).slots v).card ≤ slots t)
    (rise : PairedRise144 (d := d) g t) :
    StageBounds (pairedGate g d t hp) t := by
  intro I _ rank C height before
  constructor
  · intro x i j ij jlt old
    exact rise rank C height before x ⟨i,ij.trans_lt jlt⟩ ⟨j,jlt⟩ ij old
  · intro x i j ij jlt old
    exact paired_falling_le (Paired144.arena g) t ht hp rank height C slotBound before x
      ⟨i,ij.trans_lt jlt⟩ ⟨j,jlt⟩ ij old

end Lean214.Concrete144

-- Source module: Concrete144StageCases
namespace Lean214.Concrete144

open Graph144 Numeric144 Paired144

private theorem paired181firstSlot (v : Rows 181 8) :
    ((arena signed181).slots v).card = 1546 := arena_slots_card signed181 v

private theorem paired145Slot (v : Rows 145 20) :
    ((arena signed145).slots v).card = 2992 := arena_slots_card signed145 v

private theorem paired181lastSlot (v : Rows 181 15) :
    ((arena signed181).slots v).card = 2820 := arena_slots_card signed181 v

/- Apply the independently verified upward transfers at the eight paired
stages, and the downward theorem and two unary stages in the same cycle. -/
theorem achieveOfPairedRise
    (up1 : PairedRise144 (d:=8) signed181 1)
    (up2 : PairedRise144 (d:=20) signed145 2)
    (up3 : PairedRise144 (d:=15) signed181 3)
    (up4 : PairedRise144 (d:=15) signed181 4)
    (up6 : PairedRise144 (d:=8) signed181 6)
    (up7 : PairedRise144 (d:=20) signed145 7)
    (up8 : PairedRise144 (d:=15) signed181 8)
    (up9 : PairedRise144 (d:=15) signed181 9) :
    SensitivityCampaign.AchievesExponent (2.144 : ℝ) := by
  apply assembleStages144 unaryConcreteWarm
  intro t ht
  fin_cases t
  · exact (ht rfl).elim
  · exact pairedStageWithRise signed181 (t:=1) (by decide) (by decide)
      (fun v => (paired181firstSlot v).le) up1
  · exact pairedStageWithRise signed145 (t:=2) (by decide) (by decide)
      (fun v => (paired145Slot v).le) up2
  · exact pairedStageWithRise signed181 (t:=3) (by decide) (by decide)
      (fun v => (paired181lastSlot v).le) up3
  · exact pairedStageWithRise signed181 (t:=4) (by decide) (by decide)
      (fun v => (paired181lastSlot v).le) up4
  · exact (ht rfl).elim
  · exact pairedStageWithRise signed181 (t:=6) (by decide) (by decide)
      (fun v => (paired181firstSlot v).le) up6
  · exact pairedStageWithRise signed145 (t:=7) (by decide) (by decide)
      (fun v => (paired145Slot v).le) up7
  · exact pairedStageWithRise signed181 (t:=8) (by decide) (by decide)
      (fun v => (paired181lastSlot v).le) up8
  · exact pairedStageWithRise signed181 (t:=9) (by decide) (by decide)
      (fun v => (paired181lastSlot v).le) up9

end Lean214.Concrete144

-- Source module: TransferGeometry
namespace Lean214.Transfer

open scoped BigOperators Classical

noncomputable abbrev hotRows {N : Nat} (A : Arena N) (c : RowSpec) (x : Fin N → Bool → Nat) :
    Finset (Fin N) := Finset.univ.filter (isHigh A c x)

noncomputable abbrev guardRows {N : Nat} (A : Arena N) (c : RowSpec) (x : Fin N → Bool → Nat) :
    Finset (Fin N) := Finset.univ.filter (isGuard A c x)

structure Tournament {N : Nat} (A : Arena N) : Prop where
  asymmetric : ∀ v w, w ∈ A.arrows v → v ∉ A.arrows w
  complete : ∀ v w, v ≠ w → w ∈ A.arrows v ∨ v ∈ A.arrows w

theorem guards_subset_hot {N : Nat} {A : Arena N} {c : RowSpec} {x : Fin N → Bool → Nat}
    (rc : Regular c) : guardRows A c x ⊆ hotRows A c x :=
  fun _ hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,guard_high rc (Finset.mem_filter.mp hv).2⟩

theorem high_degrees_sum {N : Nat} {A : Arena N} (t : Tournament A) (H : Finset (Fin N)) :
    ∑ v ∈ H, (A.arrows v ∩ H).card = Numeric.tri H.card := by
  let R := fun (v w : Fin N) => w ∈ A.arrows v
  have e : ∀ v, H.filter (R v) = A.arrows v ∩ H := by
    intro v
    ext w
    simp [R,and_comm]
  calc
    _ = ∑ v ∈ H, (H.filter (R v)).card :=
      Finset.sum_congr rfl fun v _ => congrArg Finset.card (e v).symm
    _ = (internalArcs R H).card := sum_outdegree R H
    _ = _ := by
      rw [card_arcs R H (fun {_ _} h => t.asymmetric _ _ h) (fun {_ _} h => t.complete _ _ h)]
      exact Nat.choose_two_right H.card

theorem length_bound {n cap : Nat} (h : Numeric.tri n ≤ n*cap) : n ≤ 2*cap+1 := by
  by_contra! neg
  have a : 2*cap + 1 ≤ n-1 := by omega
  have mul := Nat.mul_le_mul_left n a
  have eq : n*(2*cap+1) = 2*(n*cap)+n := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm]
  rw [eq] at mul
  unfold Numeric.tri at h
  omega

theorem all_lengths {N : Nat} {A : Arena N} (t : Tournament A) (S : Finset (Fin N))
    (L : Nat) (hs : ∀ v ∈ S, ((A.arrows v) ∩ S).card ≤ L) :
    S.card ≤ 2*L + 1 := by
  apply length_bound
  rw [← high_degrees_sum t S]
  calc
    _ ≤ ∑ _v ∈ S, L := Finset.sum_le_sum hs
    _ = S.card*L := by simp

theorem guard_count_bound {N : Nat} {A : Arena N} {c : RowSpec} {x : Fin N → Bool → Nat}
    {v : Fin N} (h : isGuard A c x v) : failCount A c x v ≤ c.quota+1 := by
  have l := h.1
  have u := h.2.1
  omega

theorem hot_non_guard_bound {N : Nat} {A : Arena N} {c : RowSpec} {x : Fin N → Bool → Nat}
    {v : Fin N} (h : isHigh A c x v) (ng : ¬isGuard A c x v) : failCount A c x v ≤ c.quota :=
  (h.2.resolve_right ng).1

theorem incoming_card_limit {N : Nat} {A : Arena N} (t : Tournament A)
    {G H : Finset (Fin N)} (incl : G ⊆ H) {v : Fin N} (hv : v ∈ H) :
    let o := ((A.arrows v) ∩ H).card
    let incoming := (G.filter fun w => v ∈ A.arrows w).card
    incoming ≤ G.card - (if v ∈ G then 1 else 0) ∧ incoming ≤ H.card-1-o := by
  dsimp only
  let I := G.filter fun w => v ∈ A.arrows w
  let O := A.arrows v ∩ H
  have noSelf : ∀ w ∈ I, w ≠ v := by
    intro w hw eq; subst w
    exact A.loopless _ (Finset.mem_filter.mp hw).2
  have ig : I ⊆ G.erase v := by
    intro w hw
    exact Finset.mem_erase.mpr ⟨noSelf w hw,(Finset.mem_filter.mp hw).1⟩
  have oh : O ⊆ H.erase v := by
    intro w hw
    rcases Finset.mem_inter.mp hw with ⟨wo,wh⟩
    exact Finset.mem_erase.mpr ⟨by rintro rfl; exact A.loopless _ wo,wh⟩
  have io : I ⊆ (H.erase v) \ O := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨wg,wa⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨noSelf w hw,incl wg⟩,
      fun h => t.asymmetric _ _ wa (Finset.mem_inter.mp h).1⟩
  constructor
  · have b := Finset.card_le_card ig
    by_cases hg : v ∈ G
    · simpa [hg, Finset.card_erase_of_mem hg] using b
    · simpa [hg] using b
  · have b := Finset.card_le_card io
    rw [Finset.card_sdiff_of_subset oh,Finset.card_erase_of_mem hv] at b
    exact b

/- The actual incoming rows may charge fewer sockets when multiple
guard sources select the same socket; the numeric certificate only needs this cap. -/
theorem hit_limit {N : Nat} {A : Arena N} (t : Tournament A) {G H : Finset (Fin N)}
    (incl : G ⊆ H) {v : Fin N} (hv : v ∈ H) (x : Fin N → Bool → Nat) :
    let active := (G.filter (fun w => v ∈ A.arrows w)).image (fun w => chosen (A.selector w v) (x v))
    active.card ≤ min 2 (min (G.card - (if v ∈ G then 1 else 0))
      (H.card-1-(A.arrows v ∩ H).card)) := by
  have size := charged_sockets_le A x G v
  obtain ⟨a,b⟩ := incoming_card_limit t incl hv
  obtain ⟨two,inc⟩ := le_min_iff.mp size
  exact le_min two (le_min (inc.trans a) (inc.trans b))

end Lean214.Transfer

-- Source module: Paired144Packing
namespace Lean214.Paired144
open Graph144 Transfer
open scoped Classical BigOperators

/- Two rows conflict if an outgoing guard of the first fails at the second. -/
def Conflict {N : Nat} (A : Arena N) (x : Fin N → Bool → Nat) (g : Nat)
    (v w : Fin N) : Prop := ∃ b, (w,b) ∈ A.slots v ∧ g ≤ x w b

instance {N : Nat} (A : Arena N) (x : Fin N → Bool → Nat) (g : Nat) :
    DecidableRel (Conflict A x g) := by unfold Conflict; infer_instance

theorem conflict_irrefl {N : Nat} (A : Arena N) (x : Fin N → Bool → Nat) (g : Nat)
    (v : Fin N) : ¬ Conflict A x g v v := by
  rintro ⟨b, h, _⟩
  exact A.loopless v b h

theorem conflict_arrows {N : Nat} {A : Arena N} {x : Fin N → Bool → Nat} {g : Nat}
    {v w : Fin N} (h : Conflict A x g v w) : w ∈ arrows A v := by
  obtain ⟨b,hb,_⟩ := h
  exact mem_arrows.mpr ⟨b,hb⟩

def active {N : Nat} (x : Fin N → Bool → Nat) (g : Nat) (v : Fin N) : Prop :=
  ∃ b, g ≤ x v b

def full {N : Nat} (x : Fin N → Bool → Nat) (g : Nat) (v : Fin N) : Prop :=
  ∀ b, g ≤ x v b

theorem conflict_of_full {N : Nat} {A : Arena N} {x : Fin N → Bool → Nat} {g : Nat}
    {v w : Fin N} (ha : w ∈ arrows A v) (hh : full x g w) : Conflict A x g v w := by
  obtain ⟨b,hb⟩ := mem_arrows.mp ha
  exact ⟨b,hb,hh b⟩

theorem conflict_image {N : Nat} (A : Arena N) (x : Fin N → Bool → Nat) (c : RowSpec) (v : Fin N) :
    (failedSlots A x c v).image Prod.fst = Finset.univ.filter (Conflict A x c.guard v) := by
  ext w
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Conflict]
  constructor
  · rintro ⟨⟨u,b⟩,h,rfl⟩
    exact ⟨b,(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
  · rintro ⟨b,mem,act⟩
    exact ⟨(w,b),Finset.mem_filter.mpr ⟨mem,act⟩,rfl⟩

theorem conflict_out_le {N : Nat} (A : Arena N) (x : Fin N → Bool → Nat) (c : RowSpec)
    (S : Finset (Fin N)) (v : Fin N) : (S.filter (Conflict A x c.guard v)).card ≤ failCount A c x v := by
  have subs := Finset.filter_subset_filter (Conflict A x c.guard v) (Finset.subset_univ S)
  apply (Finset.card_le_card subs).trans
  rw [← conflict_image]
  exact Finset.card_image_le

theorem conflict_zero {N : Nat} {A : Arena N} {x : Fin N → Bool → Nat} {c : RowSpec}
    {v : Fin N} (h : failCount A c x v = 0) (w : Fin N) : ¬ Conflict A x c.guard v w := by
  intro hc
  have hf := conflict_out_le A x c {w} v
  simp [hc, h] at hf

def quiet {N : Nat} (x : Fin N → Bool → Nat) (g : Nat) (v : Fin N) : Bool :=
  if g ≤ x v false then true else false

theorem quiet_eq {N : Nat} {x : Fin N → Bool → Nat} {g : Nat} {v : Fin N} (ha : active x g v)
    {b : Bool} (h : x v b < g) : quiet x g v = b := by
  obtain ⟨b', hb⟩ := ha
  cases b' <;> cases b <;> simp_all [quiet] <;> omega

section Geometry

variable {G d : Nat} [NeZero G] {g : Signed G} {x : Rows G d → Bool → Nat} {a : Nat}

private theorem same_group_conflict {v w : Rows G d} (eq : rowGroup v = rowGroup w) (ne : v ≠ w)
    (hv : active x a v) (hw : active x a w) :
    Conflict (arena g) x a v w ∨ Conflict (arena g) x a w v := by
  have hf : fiber v ≠ fiber w := fun he => ne (rowEquiv.symm.injective (Prod.ext eq he))
  rcases halfArc_total (d:=d) hf with h | h
  · obtain ⟨b,bh⟩ := hw
    exact Or.inl ⟨b,mem_slots.mpr (Or.inr ⟨eq.symm,h⟩),bh⟩
  · obtain ⟨b,bh⟩ := hv
    exact Or.inr ⟨b,mem_slots.mpr (Or.inr ⟨eq,h⟩),bh⟩

def signedRow (x : Rows G d → Bool → Nat) (a : Nat) (v : Rows G d) : ZMod G × Bool :=
  (rowGroup v, quiet x a v)

theorem group_inj {I : Finset (Rows G d)} (act : ∀ v ∈ I, active x a v)
    (ind : ∀ v ∈ I, ∀ w ∈ I, v ≠ w → ¬ Conflict (arena g) x a v w) :
    Set.InjOn rowGroup (I : Set (Rows G d)) := by
  intro v hv w hw he
  by_contra ne
  rcases same_group_conflict (g:=g) he ne (act v hv) (act w hw) with h|h
  · exact ind v hv w hw ne h
  · exact ind w hw v hv (Ne.symm ne) h

theorem coherent_rows {I : Finset (Rows G d)} (act : ∀ v ∈ I, active x a v)
    (ind : ∀ v ∈ I, ∀ w ∈ I, v ≠ w → ¬ Conflict (arena g) x a v w) :
    (I.image (signedRow x a)).card = I.card ∧ g.coherent (I.image (signedRow x a)) := by
  refine ⟨Finset.card_image_of_injOn (fun v hv w hw e =>
    group_inj (g:=g) act ind hv hw (show rowGroup v = rowGroup w from congrArg (fun s : ZMod G × Bool => s.1) e)),?_⟩
  intro p hp q hq ne
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hq
  have hne : v ≠ w := fun e => ne (congrArg (signedRow x a) e)
  have hgrp : rowGroup v ≠ rowGroup w := fun he => hne (group_inj (g:=g) act ind hv hw he)
  have hy {v w : Rows G d} (hw : active x a w) (hn : ¬ Conflict (arena g) x a v w)
      (edge : rowGroup w ∈ g.arrows (rowGroup v)) :
      g.label (rowGroup w - rowGroup v) = some (quiet x a w) := by
    cases he : g.label (rowGroup w - rowGroup v) with
    | none => simp [he] at edge
    | some b =>
      have hlt : x w b < a := by
        by_contra! hhigh
        exact hn ⟨b,mem_slots.mpr (Or.inl he),hhigh⟩
      have hq := quiet_eq hw hlt
      rw [hq]
  rcases g.arrows_total hgrp with h|h
  · exact Or.inl (hy (act _ hw) (ind _ hv _ hw hne) h)
  · exact Or.inr (hy (act _ hv) (ind _ hw _ hv hne.symm) h)

theorem sourced_rows {I M : Finset (Rows G d)} (act : ∀ v ∈ I, active x a v)
    (src : ∀ v ∈ M, full x a v)
    (diff : Disjoint M I)
    (sep : ∀ v ∈ M, ∀ w ∈ I, ¬ Conflict (arena g) x a v w ∧ ¬ Conflict (arena g) x a w v) :
    g.sourced (M.image rowGroup) (I.image (signedRow x a)) := by
  intro p hp q hq
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hq
  have hne : v ≠ w := by rintro rfl; exact Finset.disjoint_left.mp diff hv hw
  have hw' := act w hw
  have hn := sep v hv w hw
  have hm := src v hv
  have actv : active x a v := ⟨false, hm false⟩
  have hgrp : rowGroup v ≠ rowGroup w := by
    intro he
    exact (same_group_conflict (g:=g) he hne actv hw').elim hn.1 hn.2
  have hdir : rowGroup w ∈ g.arrows (rowGroup v) := (g.arrows_total hgrp).resolve_right (fun har =>
    hn.2 (conflict_of_full (mem_arena_arrows.mpr (Or.inl har)) hm))
  change g.label (rowGroup w - rowGroup v) = some (quiet x a w)
  cases he : g.label (rowGroup w - rowGroup v) with
  | none => simp [he] at hdir
  | some b =>
    have hlt : x w b < a := by
      by_contra! hhigh
      exact hn.1 ⟨b,mem_slots.mpr (Or.inl he),hhigh⟩
    have hq := quiet_eq hw' hlt
    rw [hq]

/- Ordinary cap from the signed group graph. -/
theorem pack_bound (K t : Nat) (hK : ∀ S, g.coherent S → S.card ≤ K)
    {S : Finset (Rows G d)} (act : ∀ v ∈ S, active x a v)
    (out : ∀ v ∈ S, (S.filter (Conflict (arena g) x a v)).card ≤ t) :
    S.card ≤ K * (2*t+1) := by
  apply directed_packing (Conflict (arena g) x a) K t S out
  intro I hs hi
  obtain ⟨eq,hcoh⟩ := coherent_rows (g:=g) (fun v hv => act v (hs hv)) hi
  exact eq ▸ hK _ hcoh

/- Grade zero rows receive no test from a compatible marker into their active socket.
Deleting failing heads makes every retained group compatible with all selected markers. -/
theorem marked_zero_bound {M L : Finset (Rows G d)}
    (J : Nat) (hJ : ∀ S, g.coherent S → g.sourced (M.image rowGroup) S → S.card ≤ J) {c : RowSpec} (act : ∀ v ∈ L, active x c.guard v)
    (src : ∀ v ∈ M, full x c.guard v) (dis : Disjoint M L)
    (hz : ∀ v ∈ L, failCount (arena g) c x v = 0) (price : Rows G d → Nat)
    (hp : ∀ v ∈ M, (L.filter (Conflict (arena g) x c.guard v)).card ≤ price v) :
    L.card ≤ J + ∑ v ∈ M, price v := by
  let B := M.biUnion fun v => L.filter (Conflict (arena g) x c.guard v)
  let I := L \ B
  have inc : I ⊆ L := Finset.sdiff_subset
  have sa : ∀ v ∈ I, active x c.guard v := fun v hv => act v (inc hv)
  have ind : ∀ v ∈ I, ∀ w ∈ I, v ≠ w → ¬ Conflict (arena g) x c.guard v w :=
    fun v hv w _ _ => conflict_zero (hz v (inc hv)) w
  have sep : ∀ v ∈ M, ∀ w ∈ I, ¬ Conflict (arena g) x c.guard v w ∧ ¬ Conflict (arena g) x c.guard w v := by
    intro v hv w hw
    refine ⟨fun hc => (Finset.mem_sdiff.mp hw).2 ?_, conflict_zero (hz w (inc hw)) v⟩
    exact Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_filter.mpr ⟨inc hw,hc⟩⟩
  obtain ⟨he,hc⟩ := coherent_rows (g:=g) sa ind
  have hI := he ▸ hJ _ hc (sourced_rows sa src (dis.mono_right inc) sep)
  have hb := Finset.card_biUnion_le.trans (Finset.sum_le_sum hp)
  exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add hI hb)

end Geometry

end Lean214.Paired144

-- Source module: Paired144Charges
namespace Lean214.Paired144
open Graph144 Transfer Numeric
open scoped Classical BigOperators

section

variable {G d : Nat} [NeZero G] (g : Signed G)
  (x : Rows G d → Bool → Nat) (c : RowSpec)

/- All tested high-row slots at small quota, one representative per edge otherwise. -/
noncomputable def paidSlots (all : Bool) (v : Rows G d) : Finset (Rows G d × Bool) :=
  ((arena g).slots v).filter fun p =>
    p.1 ∈ highCandidates (arena g) x c ∧ (all = true ∨ rowGroup p.1 ≠ rowGroup v ∨ p.2 = false)

theorem paid_high {all : Bool} {v : Rows G d} {p : Rows G d × Bool}
    (hp : p ∈ paidSlots g x c all v) : p.1 ∈ highCandidates (arena g) x c :=
  (Finset.mem_filter.mp hp).2.1

theorem paid_failed {all : Bool} (v : Rows G d) :
    paidSlots g x c all v ⊆ failedSlots (arena g) x c v := by
  intro p hp
  have h := (Finset.mem_filter.mp (paid_high g x c hp)).2.1
  have hh := le_min_iff.mp h
  refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,?_⟩
  rcases p with ⟨w,b⟩
  cases b
  · exact hh.1
  · exact hh.2

@[simp] theorem paid_image (all : Bool) (v : Rows G d) :
    (paidSlots g x c all v).image Prod.fst = arrows (arena g) v ∩ highCandidates (arena g) x c := by
  ext w
  rw [Finset.mem_inter, mem_arrows]
  constructor
  · intro h
    obtain ⟨⟨u,b⟩,hu,rfl⟩ := Finset.mem_image.mp h
    exact ⟨⟨b,(Finset.mem_filter.mp hu).1⟩,paid_high g x c hu⟩
  · rintro ⟨⟨b,hb⟩,hw⟩
    rcases mem_slots.mp hb with hg|⟨he,hf⟩
    · refine Finset.mem_image.mpr ⟨(w,b),Finset.mem_filter.mpr ⟨hb,hw,Or.inr (Or.inl ?_)⟩,rfl⟩
      intro eq
      simp [eq,g.label_zero] at hg
    · exact Finset.mem_image.mpr ⟨(w,false),Finset.mem_filter.mpr
        ⟨mem_slots.mpr (Or.inr ⟨he,hf⟩),hw,Or.inr (Or.inr rfl)⟩,rfl⟩

theorem paid_unique {v : Rows G d} :
    Set.InjOn Prod.fst (paidSlots g x c false v : Set (Rows G d × Bool)) := by
  rintro ⟨w,b⟩ hp ⟨u,e⟩ hq he
  change w = u at he
  subst u
  have h₁ := Finset.mem_filter.mp hp
  have h₂ := Finset.mem_filter.mp hq
  by_cases hg : rowGroup w = rowGroup v
  · have hb : b = false := by simpa [hg] using h₁.2.2
    have he : e = false := by simpa [hg] using h₂.2.2
    exact Prod.ext rfl (hb.trans he.symm)
  · obtain hs | hh := mem_slots.mp h₁.1
    · obtain ht | hh := mem_slots.mp h₂.1
      · exact Prod.ext rfl (Option.some.inj (hs.symm.trans ht))
      · exact (hg hh.1).elim
    · exact (hg hh.1).elim

theorem paid_card_rep (v : Rows G d) :
    (paidSlots g x c false v).card = (arrows (arena g) v ∩ highCandidates (arena g) x c).card := by
  rw [← Finset.card_image_of_injOn (paid_unique g x c), paid_image]

theorem paid_card_le_fail (all : Bool) (v : Rows G d) :
    (paidSlots g x c all v).card ≤ failCount (arena g) c x v :=
  Finset.card_le_card (paid_failed g x c v)

theorem residual_count (all : Bool) (v : Rows G d) :
    (residual (arena g) x (paidSlots g x c all) c v).card =
      failCount (arena g) c x v - (paidSlots g x c all v).card :=
  Finset.card_sdiff_of_subset (paid_failed g x c v)

theorem paid_hit_card (v : Rows G d) :
    (hitSockets (arena g) x (paidSlots g x c false) c v).card ≤
      min 2 ((guardCandidates (arena g) x c).filter (fun w => v ∈ arrows (arena g) w)).card := by
  apply le_min
  · exact Finset.card_le_univ _ |>.trans_eq (by simp)
  · let S := (hitSockets (arena g) x (paidSlots g x c false) c v)
    have hS : ∀ b ∈ S, ∃ u ∈ guardCandidates (arena g) x c, (v,b) ∈ paidSlots g x c false u := by
      intro b hb
      exact (Finset.mem_filter.mp hb).2
    let f (b : Bool) : Rows G d := if hb : b ∈ S then (hS b hb).choose else v
    have hf (b : Bool) (hb : b ∈ S) : f b ∈ guardCandidates (arena g) x c ∧ (v,b) ∈ paidSlots g x c false (f b) := by
      rw [show f b = (hS b hb).choose from dif_pos hb]
      exact (hS b hb).choose_spec
    apply Finset.card_le_card_of_injOn f
    · intro b hb
      have h := hf b hb
      exact Finset.mem_filter.mpr ⟨h.1,mem_arrows.mpr ⟨b,(Finset.mem_filter.mp h.2).1⟩⟩
    · intro b hb e he eq
      have h₁ := (hf b hb).2
      have h₂ := (hf e he).2
      rw [←eq] at h₂
      exact congrArg Prod.snd (paid_unique g x c h₁ h₂ rfl)

noncomputable def lowPrefix (t : Nat) : Finset (Rows G d) :=
  (lowCandidates (arena g) x c).filter fun v => failCount (arena g) c x v ≤ t

theorem low_at_least_target {v : Rows G d} {b : Bool}
    (hL : v ∈ lowCandidates (arena g) x c) (hb : c.guard ≤ x v b) :
    c.lower (failCount (arena g) c x v) ≤ x v b := by
  have ho := (Finset.mem_filter.mp hL).2
  have maxv := ho.1.2.2
  have hn : ¬ c.guard ≤ min (x v false) (x v true) := fun h => ho.2 ⟨h,Or.inl ho.1⟩
  cases b <;> rw [le_min_iff] at hn <;> omega

theorem prefix_active (reg : Regular c) {t : Nat} {v : Rows G d} (hv : v ∈ lowPrefix g x c t) :
    active x c.guard v := by
  have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.1
  have bound := (reg.above_guard _ h.1).trans h.2.2
  rcases le_max_iff.mp bound with h|h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

theorem high_full {v : Rows G d} (hv : v ∈ highCandidates (arena g) x c) :
    full x c.guard v := by
  have hp := le_min_iff.mp ((Finset.mem_filter.mp hv).2.1)
  intro b; cases b <;> first | exact hp.1 | exact hp.2

/- The residual failure slots whose heads are low candidates of grade zero. -/
noncomputable def convertedSlots (all : Bool) (v : Rows G d) : Finset (Rows G d × Bool) :=
  (residual (arena g) x (paidSlots g x c all) c v).filter fun p => p.1 ∈ lowPrefix g x c 0

theorem converted_conflict_le (all : Bool) (v : Rows G d) :
    ((lowPrefix g x c 0).filter (Conflict (arena g) x c.guard v)).card ≤
      (convertedSlots g x c all v).card := by
  have hs : (lowPrefix g x c 0).filter (Conflict (arena g) x c.guard v) ⊆
      (convertedSlots g x c all v).image Prod.fst := by
    intro w hw
    obtain ⟨hL,b,hb,act⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_image.mpr ⟨(w,b),Finset.mem_filter.mpr ⟨?_,hL⟩,rfl⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hb,act⟩,?_⟩
    intro hp
    have hlow := (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2.2
    exact hlow (Finset.mem_filter.mp (paid_high g x c hp)).2
  exact (Finset.card_le_card hs).trans Finset.card_image_le

theorem converted_floor (all : Bool) (v : Rows G d) {p : Rows G d × Bool}
    (h : p ∈ convertedSlots g x c all v) : c.lower 0 ≤ x p.1 p.2 := by
  obtain ⟨hp,hL⟩ := Finset.mem_filter.mp h
  have hh := Finset.mem_filter.mp hL
  have hd : failCount (arena g) c x p.1 = 0 := by omega
  rw [←hd]
  exact low_at_least_target g x c hh.1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2

end

end Lean214.Paired144

-- Source module: Paired144UniformGeometry
namespace Lean214.Paired144

open Graph144 Transfer
open scoped Classical BigOperators

variable {G d : Nat} [NeZero G]

/- The uniform entry requires both sockets at the same fixed target. -/
def UniformEntry (c : RowSpec) (r : Nat) : Prop :=
  ∀ e ≤ c.quota, c.lower e = r ∧ c.upper e = r

theorem uniformEntry_target {c : RowSpec} {r e u v : Nat}
    (hc : UniformEntry c r) :
    target c.quota c.lower c.upper e u v ↔ e ≤ c.quota ∧ r ≤ u ∧ r ≤ v := by
  by_cases he : e ≤ c.quota
  · simp only [target, meets_iff_min_max, Nat.le_min, hc e he |>.1, hc e he |>.2,
      he, true_and]
    omega
  · simp [target, he]

theorem uniformEntry_wins {N : Nat} {A : Arena N} {c : RowSpec} {r : Nat}
    (hc : UniformEntry c r) (x : Fin N → Bool → Nat) (v : Fin N) :
    rowWins A c x v ↔ failCount A c x v ≤ c.quota ∧ full x r v := by
  rw [wins_iff_target, uniformEntry_target hc]
  simp only [full, Bool.forall_bool, and_comm]

theorem uniformGuardFacts {N : Nat} {A : Arena N} {c : RowSpec} {r : Nat}
    (hc : UniformEntry c r) (x : Fin N → Bool → Nat) (v : Fin N)
    (old : ¬ rowWins A c x v) (hv : v ∈ guardCandidates A x c) :
    failCount A c x v = c.quota+1 ∧ full x r v := by
  have hh := (Finset.mem_filter.mp hv).2
  obtain ⟨hp,h⟩ := hh
  obtain ⟨grade,fl,tr⟩ := (uniformEntry_target hc).mp h
  have hfull : full x r v := fun b => by cases b <;> assumption
  have hz : ¬ failCount A c x v ≤ c.quota := fun h => old ((uniformEntry_wins hc x v).mpr ⟨h,hfull⟩)
  exact ⟨by omega,hfull⟩

theorem uniformOwnFacts {N : Nat} {A : Arena N} {c : RowSpec} {r : Nat}
    (hc : UniformEntry c r) (x : Fin N → Bool → Nat) (v : Fin N)
    (hv : isOwn A c x v) :
    ∃ b, x v b < r ∧ r ≤ x v (!b) := by
  have hmax := hv.2.2
  rw [(hc _ hv.1).1] at hmax
  have hn : ¬ full x r v := fun h => hv.2.1 ((uniformEntry_wins hc x v).mpr ⟨hv.1,h⟩)
  have hm : ¬ (r ≤ x v false ∧ r ≤ x v true) := fun h => hn (fun b => by cases b <;> tauto)
  by_cases h : x v false < r
  · exact ⟨false,h,by simp only [Bool.not_false]; omega⟩
  · exact ⟨true,by omega,by simp only [Bool.not_true]; omega⟩

variable (g : Signed G) (x : Rows G d → Bool → Nat) (c : RowSpec)

noncomputable def uniformHighOwn : Finset (Rows G d) :=
  highCandidates (arena g) x c \ guardCandidates (arena g) x c

noncomputable def uniformPaid (v : Rows G d) : Finset (Rows G d × Bool) :=
  (paidSlots g x c false v).filter fun w => w.1 ∈ guardCandidates (arena g) x c

theorem uniformPaid_image (reg : Regular c) (v : Rows G d) :
    (uniformPaid g x c v).image Prod.fst = arrows (arena g) v ∩ guardCandidates (arena g) x c := by
  ext w
  rw [Finset.mem_inter]
  constructor
  · intro hw
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
    refine ⟨?_,h2⟩
    have ha : p.1 ∈ (paidSlots g x c false v).image Prod.fst := Finset.mem_image.mpr ⟨p,h1,rfl⟩
    rw [paid_image] at ha
    exact (Finset.mem_inter.mp ha).1
  · intro hw
    have hg : isGuard (arena g) c x w := (Finset.mem_filter.mp hw.2).2
    have hh : w ∈ highCandidates (arena g) x c :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,guard_high reg hg⟩
    have h' : w ∈ (paidSlots g x c false v).image Prod.fst := by
      rw [paid_image]
      exact Finset.mem_inter.mpr ⟨hw.1,hh⟩
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h'
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hw.2⟩,rfl⟩


theorem uniformPaid_card (reg : Regular c) (v : Rows G d) :
    (uniformPaid g x c v).card = (arrows (arena g) v ∩ guardCandidates (arena g) x c).card := by
  have inj : Set.InjOn Prod.fst (uniformPaid g x c v : Set _) :=
    (paid_unique g x c).mono (Finset.filter_subset _ _)
  rw [← Finset.card_image_of_injOn inj, uniformPaid_image g x c reg]

theorem uniformPaid_failed (v : Rows G d) :
    uniformPaid g x c v ⊆ failedSlots (arena g) x c v :=
  (Finset.filter_subset _ _).trans (paid_failed g x c v)

theorem uniformPaid_head (v : Rows G d) :
    ∀ p ∈ uniformPaid g x c v, p.1 ∈ highCandidates (arena g) x c :=
  fun _ hp => paid_high g x c (Finset.mem_filter.mp hp).1

private theorem directed_sum (S : Finset (Rows G d)) :
    (∑ v ∈ S, (arrows (arena g) v ∩ S).card) = S.card.choose 2 := by
  have e (v : Rows G d) :
      arrows (arena g) v ∩ S = S.filter (fun w => w ∈ arrows (arena g) v) := by
    classical
    ext w
    simp [and_comm]
  simp only [e]
  rw [sum_outdegree]
  exact card_arcs _ S (fun _ _ => arena_arrows_asymm) (fun _ _ => arena_arrows_total)

theorem uniform_candidates {r : Nat} (hc : UniformEntry c r) (reg : Regular c)
    (old : ∀ v, ¬ rowWins (arena g) c x v) :
    let M := guardCandidates (arena g) x c
    let U := uniformHighOwn g x c
    let L := lowCandidates (arena g) x c
    let O := Finset.univ.filter (isOwn (arena g) c x)
    Disjoint M U ∧ highCandidates (arena g) x c = M ∪ U ∧
      Disjoint L U ∧ O = L ∪ U ∧
      (∀ v ∈ U, isOwn (arena g) c x v) := by
  classical
  intro M U L O
  have hg (v : Rows G d) (hv : v ∈ M) : isHigh (arena g) c x v :=
    guard_high reg (Finset.mem_filter.mp hv).2
  have separate (v : Rows G d) :
      isGuard (arena g) c x v → isOwn (arena g) c x v → False := by
    intro Gv Ov
    have h := (uniformGuardFacts hc x v (old v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Gv⟩)).1
    have hh := Ov.1
    omega
  have only (v : Rows G d) (hv : v ∈ U) : isOwn (arena g) c x v := by
    obtain ⟨hv,hM⟩ := Finset.mem_sdiff.mp hv
    exact (Finset.mem_filter.mp hv).2.2.resolve_right
      (fun h => hM (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  refine ⟨Finset.disjoint_left.mpr (fun _ hv hu => (Finset.mem_sdiff.mp hu).2 hv),?_,?_,?_,only⟩
  · ext v
    constructor
    · intro h
      by_cases hv : v ∈ M
      · exact Finset.mem_union_left _ hv
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h,hv⟩)
    · intro h
      rcases Finset.mem_union.mp h with h|h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg v h⟩
      · exact (Finset.mem_sdiff.mp h).1
  · exact Finset.disjoint_left.mpr (fun _ hl hu =>
      (Finset.mem_filter.mp hl).2.2 ((Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2))
  · ext v
    constructor
    · intro ho
      have own := (Finset.mem_filter.mp ho).2
      by_cases hh : isHigh (arena g) c x v
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,hh⟩,?_⟩)
        exact fun h => separate v (Finset.mem_filter.mp h).2 own
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,own,hh⟩)
    · intro h
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rcases Finset.mem_union.mp h with h|h
      · exact (Finset.mem_filter.mp h).2.1
      · exact only v h

theorem uniform_counts {r : Nat} (hc : UniformEntry c r) (reg : Regular c)
    (old : ∀ v, ¬ rowWins (arena g) c x v) :
    let M := guardCandidates (arena g) x c
    let U := uniformHighOwn g x c
    M.card ≤ 2*c.quota+3 ∧ U.card ≤ 2*c.quota+1 ∧
      (M.card+U.card).choose 2 ≤ (c.quota+1)*M.card+c.quota*U.card := by
  classical
  intro M U
  let H := highCandidates (arena g) x c
  obtain ⟨dis,part,_,_,own⟩ := uniform_candidates g x c hc reg old
  change Disjoint M U at dis
  change H = M ∪ U at part
  have subM : M ⊆ H := part ▸ Finset.subset_union_left
  have subU : U ⊆ H := part ▸ Finset.subset_union_right
  have cap {S : Finset (Rows G d)} (sub : S ⊆ H) (v : Rows G d) :
      (arrows (arena g) v ∩ S).card ≤ failCount (arena g) c x v := by
    apply (Finset.card_le_card (t := (paidSlots g x c false v).image Prod.fst) ?_).trans
      (Finset.card_image_le.trans (paid_card_le_fail g x c false v))
    rw [paid_image]
    exact Finset.inter_subset_inter Finset.Subset.rfl sub
  have hdM (v : Rows G d) (hv : v ∈ M) : failCount (arena g) c x v ≤ c.quota+1 := by
    have hh := (Finset.mem_filter.mp hv).2
    have one := hh.1
    have limit := hh.2.1
    omega
  have hdU (v : Rows G d) (hv : v ∈ U) : failCount (arena g) c x v ≤ c.quota := (own v hv).1
  have sumCap {S T : Finset (Rows G d)} (sub : T ⊆ H) (k : Nat)
      (f : ∀ v ∈ S, failCount (arena g) c x v ≤ k) :
      (∑ v ∈ S, (arrows (arena g) v ∩ T).card) ≤ S.card*k := by
    exact (Finset.sum_le_sum (fun v hv => (cap sub v).trans (f v hv))).trans_eq (by simp)
  have limM := sumCap subM _ hdM
  have limU := sumCap subU _ hdU
  rw [directed_sum g] at limM limU
  have mmax := Transfer.length_bound (n := M.card) (cap := c.quota+1)
    (by simpa [Nat.choose_two_right, Numeric.tri] using limM)
  have umax := Transfer.length_bound (n := U.card) (cap := c.quota)
    (by simpa [Nat.choose_two_right, Numeric.tri] using limU)
  refine ⟨by omega,umax,?_⟩
  rw [← Finset.card_union_of_disjoint dis, ← part, ← directed_sum g]
  rw [show (∑ v ∈ H, (arrows (arena g) v ∩ H).card) =
      ∑ v ∈ M ∪ U, (arrows (arena g) v ∩ H).card by
    exact Finset.sum_congr part (fun _ _ => rfl), Finset.sum_union dis]
  simpa [Nat.mul_comm] using Nat.add_le_add (sumCap (fun _ h => h) _ hdM)
    (sumCap (fun _ h => h) _ hdU)

theorem uniform_residual_count {r : Nat} (hc : UniformEntry c r) (reg : Regular c)
    (old : ∀ v, ¬ rowWins (arena g) c x v) :
    let M := guardCandidates (arena g) x c
    ∑ v ∈ M, (residual (arena g) x (uniformPaid g x c) c v).card =
      (c.quota+1)*M.card - M.card.choose 2 := by
  classical
  intro M
  have split (v : Rows G d) (hv : v ∈ M) :
      (residual (arena g) x (uniformPaid g x c) c v).card +
        (uniformPaid g x c v).card = c.quota+1 := by
    rw [residual,Finset.card_sdiff_add_card_eq_card (uniformPaid_failed g x c v)]
    exact (uniformGuardFacts hc x v (old v) hv).1
  have h := Finset.sum_congr rfl split
  rw [Finset.sum_add_distrib] at h
  have cM : ∑ v ∈ M, (uniformPaid g x c v).card = M.card.choose 2 := by
    simp only [uniformPaid_card g x c reg]
    exact directed_sum g M
  simpa only [cM,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm M.card] using (Nat.eq_sub_of_add_eq h)

theorem uniform_hit_count :
    let M := guardCandidates (arena g) x c
    (∑ v ∈ M, (hitSockets (arena g) x (uniformPaid g x c) c v).card) ≤
      min (M.card.choose 2) (2*M.card) := by
  classical
  intro M
  have h (v : Rows G d) :
      (hitSockets (arena g) x (uniformPaid g x c) c v).card ≤
        min 2 (M.filter (fun w => v ∈ arrows (arena g) w)).card := by
    apply le_trans _ (paid_hit_card g x c v)
    apply Finset.card_le_card
    intro b hb
    obtain ⟨_,u,hu,hs⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,hu,(Finset.mem_filter.mp hs).1⟩
  apply le_min
  · calc
      _ ≤ ∑ v ∈ M, (M.filter (fun w => v ∈ arrows (arena g) w)).card :=
        Finset.sum_le_sum (fun v _ => (h v).trans (min_le_right _ _))
      _ = ∑ w ∈ M, (arrows (arena g) w ∩ M).card := by
        have he (w : Rows G d) :
            arrows (arena g) w ∩ M = M.filter (fun v => v ∈ arrows (arena g) w) := by
          ext v; simp [and_comm]
        simp only [he, Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_comm
      _ = M.card.choose 2 := directed_sum g M
  · exact (Finset.sum_le_sum fun v (_ : v ∈ M) => (h v).trans (min_le_left _ _)).trans_eq
      (by simp [Nat.mul_comm])

theorem uniform_own_pack {r K : Nat} (hc : UniformEntry c r) (gr : c.guard ≤ r)
    (cap : ∀ S, g.coherent S → S.card ≤ K) :
    (Finset.univ.filter (isOwn (arena g) c x)).card ≤ K*(2*c.quota+1) := by
  classical
  apply pack_bound K c.quota cap
  · intro v hv
    obtain ⟨b,_,high⟩ := uniformOwnFacts hc x v (Finset.mem_filter.mp hv).2
    exact ⟨!b,gr.trans high⟩
  · intro v hv
    exact (conflict_out_le (arena g) x c _ v).trans (Finset.mem_filter.mp hv).2.1

end Lean214.Paired144

-- Source module: Paired144Uniform
namespace Lean214.Paired144

open Graph144 Transfer Numeric
open scoped Classical BigOperators

set_option maxHeartbeats 2000000

variable {G d : Nat} [NeZero G]

theorem uniformGain {I : Type} [Fintype I] (g : Signed G) (K : Nat)
    (pack : ∀ S, g.coherent S → S.card ≤ K)
    (E : Fin 10 → Entry) (j : Fin 10)
    (uniform : UniformEntry (E j).toRowSpec ((E j).lo 0+1))
    (reg : Regular (E j).toRowSpec) (nested : LevelsNested (arena (d := d) g) (fun k => (E k).toRowSpec))
    (rank : (I → Bool) → Nat) (height : ∀ w, rank w ≤ 10)
    (up down : Nat → Nat → Nat) (C : Nat)
    (child : BoundsProfile 10 rank (fun i j => C*up i j) (fun i j => C*down i j))
    (x : ((Rows G d × Bool) × I) → Bool)
    (start : composed (arena g) (fun k => (E k).toRowSpec) rank x < j.val+1) :
    let c := E j
    let r := fun v b => rank (fun w => x ((v,b),w))
    let q := c.quota
    let m := (guardCandidates (arena g) r c.toRowSpec).card
    let u := (uniformHighOwn g r c.toRowSpec).card
    (rising (composed (arena g) (fun k => (E k).toRowSpec) rank) x j.val).card ≤
      C * (u * up (c.lo 0) (c.lo 0) + (K*(2*q+1)-u)*up c.guard (c.lo 0) +
        ((q+1)*m-m.choose 2)*tailFee down c.guard c.guard +
        min (m.choose 2) (2*m)*tailFee down c.guard (c.lo 0)) := by
  classical
  let c := E j
  let R := fun k => (E k).toRowSpec
  let A := arena (d:=d) g
  let input := fun v b w => x ((v,b),w)
  let r := fun v b => rank (input v b)
  let future := postAt rank input
  let paid := uniformPaid g r c.toRowSpec
  let M := guardCandidates A r c.toRowSpec
  let U := uniformHighOwn g r c.toRowSpec
  let L := lowCandidates A r c.toRowSpec
  let H := highCandidates A r c.toRowSpec
  let D := fun s : Rows G d × Bool => downLeaf r future c.toRowSpec c.toRowSpec s.1 s.2
  let O := fun v b => ownLeaf A r future c.toRowSpec v b
  let low := up c.guard (c.lo 0)
  let high := up (c.lo 0) (c.lo 0)
  let inside := tailFee down c.guard (c.lo 0)
  let outside := tailFee down c.guard c.guard
  have ord : OrderedEntries c.toRowSpec c.toRowSpec := ⟨le_rfl,le_rfl,fun _ _ => le_rfl,fun _ _ => le_rfl⟩
  have gr := reg.above_guard 0 (Nat.zero_le _)
  have old (v : Rows G d) : ¬ rowWins A c.toRowSpec r v := by
    intro h
    exact start.not_ge (le_gateRank_of_wins A R r j ⟨v,h⟩)
  have one (p : Rows G d) (b : Bool) (w : I) : SingleSocket r (future (p,b) w) p b := by
    intro u e h
    have ne : (u,e) ≠ (p,b) := fun eq => h.elim (fun hn => hn (congrArg Prod.fst eq))
      (fun hn => hn (congrArg Prod.snd eq))
    simp [future,postAt,ne,r]
  have hR : rising (composed A R rank) x j.val = parentRises A R future j := by
    ext z
    simp only [rising,parentRises,Finset.mem_filter,Finset.mem_univ,true_and]
    have he : @flip _ (Classical.decEq _) x {z} = flip x {z} :=
      congrArg (fun dec => @flip _ dec x {z}) (Subsingleton.elim _ _)
    rw [he,composed_flip]
  have gain := gain_card A R r future j j paid one reg reg ord nested start
    (uniformPaid_head g r c.toRowSpec)
  rw [hR]
  obtain ⟨_,partition,disjoint,ownSet,getOwn⟩ := uniform_candidates g r c.toRowSpec uniform reg old
  change H = M ∪ U at partition
  change Disjoint L U at disjoint
  have lowCard : L.card ≤ K*(2*c.quota+1)-U.card := by
    have h := uniform_own_pack g r c.toRowSpec uniform gr pack
    rw [ownSet,Finset.card_union_of_disjoint disjoint] at h
    change L.card+U.card ≤ K*(2*c.quota+1) at h
    omega
  have lowPrice : ∑ v ∈ L, (lowLeaf A r future c.toRowSpec v).card ≤
      (K*(2*c.quota+1)-U.card)*(C*low) := by
    refine (Finset.sum_le_sum (g := fun _ => C*low) (fun v hv => ?_)).trans ?_
    · have h := lowLeaf_price input up down C child height c v reg hv
      have dq : failCount A c.toRowSpec r v ≤ c.quota := (Finset.mem_filter.mp hv).2.1.1
      have he : c.lo (failCount A c.toRowSpec r v) = c.lo 0 :=
        Nat.succ.inj (uniform _ dq).1
      change (lowLeaf A r future c.toRowSpec v).card ≤ C*lowFee up c (failCount A c.toRowSpec r v) at h
      simpa only [lowFee,if_pos dq,he] using h
    · simpa only [Finset.sum_const,Nat.nsmul_eq_mul] using Nat.mul_le_mul_right (C*low) lowCard
  have ownMem {v : Rows G d} {b : Bool} {z : I} (hz : z ∈ O v b) :
      r v b < c.lo 0+1 ∧ c.lo 0+1 ≤ r v (!b) ∧
        c.lo 0+1 ≤ rank (flip (input v b) {z}) := by
    obtain ⟨P,n,need,below,above⟩ := (Finset.mem_filter.mp hz).2
    have h := uniform _ P.1
    rw [h.1,h.2] at need
    unfold needed at need
    split at need
    · have eq := (Option.some.inj need).symm
      subst n
      exact ⟨below,by assumption,by simpa [future,postAt] using above⟩
    · cases need
  have ownCard {v : Rows G d} {b : Bool} :
      (O v b).card ≤ C*high := by
    by_cases h : (O v b).Nonempty
    · obtain ⟨z,hz⟩ := h
      have ht := (ownMem hz).2.2.trans (height _)
      have sub : O v b ⊆ rising rank (input v b) (c.lo 0) := by
        intro w hw
        have hm := (ownMem hw).2.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
        exact hm
      exact (Finset.card_le_card sub).trans (child.1 _ _ _ le_rfl (by omega) (ownMem hz).1)
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have ownV (v : Rows G d) :
      (∑ b : Bool, (O v b).card) ≤ C*high := by
    rw [Fintype.sum_bool]
    by_cases h : (O v false).Nonempty
    · obtain ⟨z,hz⟩ := h
      have e : O v true = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro w hw
        exact (ownMem hw).1.not_ge ((ownMem hz).2.1)
      simpa [e] using (ownCard (v:=v) (b:=false))
    · simpa [Finset.not_nonempty_iff_eq_empty.mp h] using (ownCard (v:=v) (b:=true))
  have noOwn (v : Rows G d) (hv : v ∈ M) : ∑ b : Bool, (O v b).card = 0 := by
    have full := (uniformGuardFacts uniform r v (old v) hv).2
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun w hw => (ownMem hw).1.not_ge (full b)
  have ownPrice : ∑ v ∈ H, ∑ b : Bool, (O v b).card ≤ U.card*(C*high) := by
    rw [partition,Finset.sum_union (uniform_candidates g r c.toRowSpec uniform reg old).1]
    have e : ∑ v ∈ M, ∑ b : Bool, (O v b).card = 0 := Finset.sum_eq_zero noOwn
    rw [e,Nat.zero_add]
    exact (Finset.sum_le_sum (fun v (_ : v ∈ U) => ownV v)).trans_eq (by simp)
  have sink (v : Rows G d) (b : Bool) (h : b ∈ hitSockets A r paid c.toRowSpec v) : v ∈ M := by
    obtain ⟨_,s,_,hp⟩ := Finset.mem_filter.mp h
    exact (Finset.mem_filter.mp hp).2
  have hitPrice :
      ∑ v ∈ H, ∑ b ∈ hitSockets A r paid c.toRowSpec v, (D (v,b)).card ≤
      min (M.card.choose 2) (2*M.card)*(C*inside) := by
    rw [partition,Finset.sum_union (uniform_candidates g r c.toRowSpec uniform reg old).1]
    have zero : (∑ v ∈ U, ∑ b ∈ hitSockets A r paid c.toRowSpec v, (D (v,b)).card) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      apply Finset.sum_eq_zero
      intro b hb
      exact False.elim ((Finset.mem_sdiff.mp hv).2 (sink v b hb))
    rw [zero,Nat.add_zero]
    calc
      _ ≤ ∑ v ∈ M, (hitSockets A r paid c.toRowSpec v).card*(C*inside) := by
        apply Finset.sum_le_sum
        intro v hv
        have h := (uniformGuardFacts uniform r v (old v) hv).2
        exact (Finset.sum_le_sum (g := fun _ => C*inside) (fun b _ =>
          downLeaf_tail input up down C child height c c v b ord (c.lo 0) (h b))).trans_eq (by simp)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact Nat.mul_le_mul_right (C*inside) (uniform_hit_count g r c.toRowSpec)
  have extPrice :
      ∑ v ∈ M, ∑ p ∈ residual A r paid c.toRowSpec v, (D p).card ≤
      ((c.quota+1)*M.card-M.card.choose 2)*(C*outside) := by
    calc
      _ ≤ ∑ v ∈ M, (residual A r paid c.toRowSpec v).card * (C*outside) := by
        apply Finset.sum_le_sum
        intro v _
        exact (Finset.sum_le_sum (g := fun _ => C*outside) (fun p _ =>
          downLeaf_generic input up down C child height c c p.1 p.2 ord)).trans_eq (by simp)
      _ = _ := by
        rw [← Finset.sum_mul,uniform_residual_count g r c.toRowSpec uniform reg old]
        rfl
  change (parentRises A R future j).card ≤ _
  refine gain.trans ?_
  change (∑ v ∈ L, (lowLeaf A r future c.toRowSpec v).card) +
    (∑ v ∈ H, ((∑ b : Bool, (O v b).card) +
      (∑ b ∈ hitSockets A r paid c.toRowSpec v, (D (v,b)).card))) +
    (∑ v ∈ M, ∑ p ∈ residual A r paid c.toRowSpec v, (D p).card) ≤ _
  rw [Finset.sum_add_distrib]
  change _ ≤ C * (U.card*high + (K*(2*c.quota+1)-U.card)*low +
    ((c.quota+1)*M.card-M.card.choose 2)*outside + min (M.card.choose 2) (2*M.card)*inside)
  calc
    _ ≤ (K*(2*c.quota+1)-U.card)*(C*low) +
        (U.card*(C*high) + min (M.card.choose 2) (2*M.card)*(C*inside)) +
        ((c.quota+1)*M.card-M.card.choose 2)*(C*outside) :=
      Nat.add_le_add (Nat.add_le_add lowPrice (Nat.add_le_add ownPrice hitPrice)) extPrice
    _ = _ := by
      simp only [Nat.mul_add]
      ac_rfl

end Lean214.Paired144

-- Source module: Numeric144Uniform
namespace Lean214.Numeric144

open Numeric

theorem pairedUniform_bound {t : Nat} {a c : Fin 10} {m u bound : Nat}
    (chk : pairedUniformOK t a c bound = true)
    (hm : m < 2*(entries t c).quota+4) (hu : u < 2*(entries t c).quota+2)
    (hq : 0 < m → (entries t a).quota=(entries t c).quota)
    (hg : 0 < u → (entries t c).guard ≠ (entries t a).lo 0)
    (hdeg : tri (m+u) ≤ m*((entries t c).quota+1)+u*(entries t c).quota) :
    pairedUniformValue t a c m u ≤ bound := by
  unfold pairedUniformOK at chk
  have v := of_allN (of_allN chk hm) hu
  by_cases hm0 : 0 < m <;> by_cases hu0 : 0 < u <;>
    simp_all [Nat.not_lt_of_ge hdeg]

end Lean214.Numeric144

-- Source module: Paired144ConcreteUniform
namespace Lean214.Concrete144

open Graph144 Numeric144 Paired144
open scoped Classical

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem uniformData :
    ∀ (t : Fin 5) (c : Fin 10), t.val ≠ 0 → 4 ≤ (entries t c).quota →
      c = 0 ∧ (entries t c).quota = 4 ∧ (entries t c).guard < (entries t c).lo 0 ∧
      ∀ b : Fin 5, (entries t c).lo b = (entries t c).lo 0 ∧
        (entries t c).hi b = (entries t c).lo 0 := by
  decide +kernel

theorem pairedUniformRise {G d : Nat} [NeZero G] (g : Signed G) (t : Nat) (hp : t%5 ≠ 0)
    (cap : ∀ S, g.coherent S → S.card ≤ pack t)
    {I : Type} [Fintype I] (rank : (I → Bool) → Nat) (height : ∀ w, rank w ≤ 10) (C : Nat)
    (child : BoundsProfile 10 rank (fun i j => C*up t i j) (fun i j => C*down t i j))
    (x : ((Rows G d × Bool) × I) → Bool) {a c : Fin 10} (ac : a ≤ c)
    (quota : 4 ≤ (entries t c).quota)
    {bound : Nat} (chk : pairedUniformOK t a c bound = true)
    (start : composed (arena g) (recipe t) rank x < a.val+1) :
    (rising (composed (arena g) (recipe t) rank) x c.val).card ≤ C*bound := by
  classical
  let phase : Fin 5 := ⟨t%5,Nat.mod_lt _ (by decide)⟩
  have e (i : Fin 10) : entries phase i = entries t i := by
    simp [entries,phase]
  have q : 4 ≤ (entries phase c).quota := by rw [e]; exact quota
  obtain ⟨hc,qe,ge,data⟩ := uniformData phase c hp q
  rw [e] at qe ge
  have ha : a = c := le_antisymm ac (by rw [hc]; exact Fin.zero_le _)
  subst a
  let A := arena (d:=d) g
  let E := entries t c
  let r := fun v b => rank (fun w => x ((v,b),w))
  let m := (guardCandidates A r E.toRowSpec).card
  let u := (uniformHighOwn g r E.toRowSpec).card
  have un : UniformEntry E.toRowSpec (E.lo 0+1) := by
    intro b hb
    have bq : b < 5 := by
      change b ≤ (entries t c).quota at hb
      omega
    have equalities := data ⟨b,bq⟩
    rw [e] at equalities
    exact ⟨congrArg Nat.succ equalities.1,congrArg Nat.succ equalities.2⟩
  have old : ∀ v, ¬ Paired144.rowWins A E.toRowSpec r v := by
    intro v h
    exact start.not_ge (Paired144.le_gateRank_of_wins A (recipe t) r c ⟨v,h⟩)
  have regular := recipe_regular t hp c
  obtain ⟨hm,hu,deg⟩ := uniform_counts g r E.toRowSpec un regular old
  change m ≤ 2*E.quota+3 at hm
  change u ≤ 2*E.quota+1 at hu
  change (m+u).choose 2 ≤ (E.quota+1)*m+E.quota*u at deg
  have value := pairedUniform_bound chk (m:=m) (u:=u) (by change m < 2*E.quota+4; omega)
    (by change u < 2*E.quota+2; omega) (fun _ => rfl) (fun _ => Nat.ne_of_lt ge)
    (by simpa only [Nat.choose_two_right, Numeric.tri, Nat.mul_comm (E.quota+1), Nat.mul_comm E.quota] using deg)
  apply le_trans _ (Nat.mul_le_mul_left C value)
  have rise := uniformGain g (pack t) cap (entries t) c un regular (recipe_nested A t hp)
    rank height (up t) (down t) C child x start
  have triEq : Numeric.tri m = m.choose 2 := by simp only [Numeric.tri, Nat.choose_two_right]
  unfold pairedUniformValue
  dsimp only
  rw [if_pos ge, triEq]
  exact rise

end Lean214.Concrete144

-- Source module: Numeric144Shapes
namespace Lean214.Numeric144

/- Shapes of the small high tournament, grouped by fiber. -/
end Lean214.Numeric144

-- Source module: Numeric144Cluster
namespace Lean214.Numeric144
open Numeric

theorem mem_headOptions {p : PairedFees} {h : ClusterHead} (hh : h.Fits p) :
    h ∈ headOptions p h.code := by
  rcases h with ⟨code,d,e⟩
  have hq : d ≤ p.q + 1 := hh.2.1
  have hd : e ≤ d := hh.2.2.1.trans (Nat.sub_le _ _)
  apply List.mem_flatMap.mpr
  refine ⟨d,List.mem_range.mpr (by omega), List.mem_filterMap.mpr ?_⟩
  exact ⟨e,List.mem_range.mpr (by omega),if_pos hh⟩

private theorem mem_combinations {α β : Type} (f : α → β) (options : β → List α)
    (xs : List α) (hh : ∀ x ∈ xs, x ∈ options (f x)) :
    xs ∈ combinations (xs.map (options ∘ f)) := by
  induction xs with
  | nil => simp [combinations]
  | cons x xs ih =>
    simp only [List.map_cons,combinations,List.mem_flatMap]
    exact ⟨x,hh x (by simp),List.mem_map.mpr ⟨xs,ih (fun v hv => hh v (by simp [hv])),rfl⟩⟩

theorem mem_clusterOptions (p : PairedFees) (groups : List (List ClusterHead))
    (fit : ∀ g ∈ groups, ∀ h ∈ g, h.Fits p) :
    groups ∈ clusterOptions p (groups.map (List.map ClusterHead.code)) := by
  unfold clusterOptions
  rw [List.map_map]
  exact mem_combinations _ _ _ (fun group hg => by
    simpa only [List.map_map] using
      mem_combinations ClusterHead.code (headOptions p) group (fun h hh => mem_headOptions (fit group hg h hh)))

/- All ways of marking up to three groups, taking one head in each.
The pair stores the number of groups and the total of their conversion errors. -/
private theorem le_foldl_min {α : Type} (xs : List α) (f : α → Nat) (b z : Nat)
    (hb : z ≤ b) (hf : ∀ x ∈ xs, z ≤ f x) :
    z ≤ xs.foldl (fun b x => min b (f x)) b := by
  induction xs generalizing b with
  | nil => exact hb
  | cons x xs ih =>
    exact ih _ (le_min hb (hf x (by simp))) (fun y hy => hf y (by simp [hy]))

theorem clusterOK_bound (p : PairedFees) (bound : Nat) (hc : clusterOK p bound = true)
    (groups : List (List ClusterHead)) (z t : Nat)
    (shape : groups.map (List.map ClusterHead.code) ∈ ([] : List (List Nat)) :: clusterShapes p.q)
    (fit : ∀ g ∈ groups, ∀ h ∈ g, h.Fits p)
    (zero : z + zeroHeads groups ≤ p.K)
    (one : p.q = 1 → t + z + zeroHeads groups + oneHeads groups ≤ 3*p.K)
    (marked : ∀ m ∈ markCosts groups, z ≤ p.cap m.1 + m.2)
    (hq : p.q ≤ 1) :
    (groups.flatten.map (highCost p)).sum +
      (if p.q = 0 then z*p.low 0 else z*p.weight 0+t*p.weight 1) ≤ bound := by
  have h := List.all_eq_true.mp hc _ shape
  have checked := of_decide_eq_true (List.all_eq_true.mp h groups (mem_clusterOptions p groups fit))
  have hz : z ≤ zeroCap p groups := le_foldl_min _ _ _ _ (by omega) marked
  have low := le_maxN (lowCost p groups) (show z < zeroCap p groups+1 by omega)
  have hLow : (if p.q = 0 then z*p.low 0 else z*p.weight 0+t*p.weight 1) ≤ lowCost p groups z := by
    by_cases he : p.q = 0
    · simp [lowCost,he]
    · have ho := one (by omega)
      simp only [lowCost, he, if_false]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  exact (Nat.add_le_add_left (hLow.trans low) _).trans checked

end Lean214.Numeric144

-- Source module: Paired144ClusterMarks
namespace Lean214.Paired144
open Numeric144
open scoped BigOperators

/- A list-level mark certificate picks no more than one physical row from
any input group. The projection to groups is therefore injective. -/
theorem cluster_marks_lift {V W : Type*} [DecidableEq V] [DecidableEq W]
    (key : V → W) (f : V → ClusterHead) (blocks : List (List V))
    (apart : blocks.Pairwise (fun a b => ∀ x ∈ a, ∀ y ∈ b, key x ≠ key y))
    {m : Nat × Nat} (hm : m ∈ markCosts (blocks.map (List.map f))) :
    ∃ M : Finset V, (∀ v ∈ M, v ∈ blocks.flatten) ∧
      Set.InjOn key (M : Set V) ∧ M.card = m.1 ∧ m.1 ≤ 3 ∧
        (∑ v ∈ M, (f v).converted) = m.2 := by
  classical
  induction blocks generalizing m with
  | nil =>
    have eq : m = (0,0) := by simpa [markCosts] using hm
    subst m
    exact ⟨∅,by simp⟩
  | cons block blocks ih =>
    obtain ⟨no,dis⟩ := List.pairwise_cons.mp apart
    simp only [List.map_cons,markCosts,List.mem_append] at hm
    rcases hm with h|h
    · obtain ⟨M,sub,inj,hc,hmc,hr⟩ := ih dis h
      exact ⟨M,fun v hv => by simp [sub v hv],inj,hc,hmc,hr⟩
    · obtain ⟨h,hh,hmem⟩ := List.mem_flatMap.mp h
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hh
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hmem
      have hh := List.mem_filter.mp hk
      have small : k.1 < 3 := of_decide_eq_true hh.2
      obtain ⟨M,sub,inj,hc,_,hr⟩ := ih dis hh.1
      have nkey : ∀ w ∈ M, key v ≠ key w := by
        intro w hw
        obtain ⟨group,hg,hwb⟩ := List.mem_flatten.mp (sub w hw)
        exact no group hg v hv w hwb
      have notM : v ∉ M := fun hp => nkey v hp rfl
      refine ⟨insert v M, ?_,?_,by simpa [notM,hc],by omega,?_⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hin
        · simp [hv]
        · simp [sub w hin]
      · intro u hu w hw eq
        change u ∈ insert v M at hu
        change w ∈ insert v M at hw
        rcases Finset.mem_insert.mp hu with hu' | hu' <;>
          rcases Finset.mem_insert.mp hw with hw' | hw'
        · exact hu'.trans hw'.symm
        · exact (nkey _ hw' ((congrArg key hu').symm.trans eq)).elim
        · exact (nkey _ hu' ((congrArg key hw').symm.trans eq.symm)).elim
        · exact inj hu' hw' eq
      · rw [Finset.sum_insert notM, hr]
        exact Nat.add_comm _ _

end Lean214.Paired144

-- Source module: Graph144Coloring
/-! Sparse directed graphs can be colored even when fixed sinks reserve two colors. -/
namespace Lean214.Graph144

open scoped BigOperators

section Coloring
variable {V : Type*} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

private def neighbors (S : Finset V) (v : V) : Finset V :=
  S.filter fun w => R v w ∨ R w v

private theorem neighbors_bound (S : Finset V) (v : V) :
    (neighbors R S v).card ≤ (S.filter (R v)).card + (S.filter (fun w => R w v)).card := by
  have e : neighbors R S v = (S.filter (R v)) ∪ (S.filter (fun w => R w v)) := by
    ext w
    simp only [neighbors, Finset.mem_filter, Finset.mem_union]
    tauto
  rw [e]
  exact Finset.card_union_le _ _

omit [DecidableEq V] in
private theorem transposed (S : Finset V) :
    ∑ v ∈ S, (S.filter fun w => R w v).card = ∑ v ∈ S, (S.filter (R v)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

private theorem has_sparse_vertex (P Z : Finset V) (hP : P.Nonempty) (hD : Disjoint P Z)
    (t : Nat) (hout : ∀ v ∈ P, ((P∪Z).filter (R v)).card ≤ t) :
    ∃ v ∈ P, (neighbors R P v).card + 2*(Z.filter (R v)).card ≤ 2*t := by
  have hsum : (∑ v ∈ P, ((neighbors R P v).card + 2*(Z.filter (R v)).card)) ≤
      ∑ _ ∈ P, 2*t := by
    calc
      _ ≤ ∑ v ∈ P, ((P.filter (R v)).card + (P.filter (fun w => R w v)).card +
          2*(Z.filter (R v)).card) := by
        apply Finset.sum_le_sum
        intro v _
        exact Nat.add_le_add_right (neighbors_bound R P v) _
      _ = ∑ v ∈ P, 2 * ((P∪Z).filter (R v)).card := by
        simp only [Finset.filter_union, Finset.card_union_of_disjoint
          (Finset.disjoint_filter_filter hD), Nat.mul_add, Finset.sum_add_distrib,
          transposed R P]
        simp only [← Finset.mul_sum]
        omega
      _ ≤ _ := Finset.sum_le_sum fun v hv => Nat.mul_le_mul_left 2 (hout v hv)
  by_contra! hn
  exact (not_lt_of_ge hsum) (Finset.sum_lt_sum_of_nonempty hP hn)

/- A fixed subset of sinks may reserve up to two colors each. Every source can
be colored with one of 2*t+1 colors if it has at most t outgoing arcs. -/
private theorem exists_coloring_with_sinks (P Z : Finset V) (t : Nat)
    (hloop : ∀ v, ¬R v v) (hD : Disjoint P Z)
    (hout : ∀ v ∈ P, ((P∪Z).filter (R v)).card ≤ t)
    (C : V → Finset (Fin (2*t+1))) (hC : ∀ z∈Z, (C z).card ≤ 2) :
    ∃ f : V → Fin (2*t+1),
      (∀ v∈P, ∀ w∈P, R v w → f v ≠ f w) ∧
      (∀ v∈P, ∀ z∈Z, R v z → f v ∉ C z) := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hP : P.Nonempty
    · obtain ⟨v,hv,hdeg⟩ := has_sparse_vertex R P Z hP hD t hout
      let P' := P.erase v
      have hs : P' ⊆ P := Finset.erase_subset _ _
      have hs' : P' ⊂ P := Finset.erase_ssubset hv
      obtain ⟨f,hproper,hsinks⟩ := ih P' hs' (hD.mono_left hs) (fun w hw =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.union_subset_union hs (Finset.Subset.refl Z)))).trans
          (hout w (hs hw)))
      let NP := neighbors R P v
      let NZ := Z.filter (R v)
      let F := (NP.image f) ∪ (NZ.biUnion C)
      have hF : F.card ≤ 2*t := by
        have hImage : (NP.image f).card ≤ NP.card := Finset.card_image_le
        have hSink : (NZ.biUnion C).card ≤ 2*NZ.card := by
          apply Finset.card_biUnion_le.trans
          calc
            _ ≤ ∑ _ ∈ NZ, 2 := Finset.sum_le_sum fun z hz => hC z (Finset.mem_filter.mp hz).1
            _ = _ := by simp [Nat.mul_comm]
        have hU := Finset.card_union_le (NP.image f) (NZ.biUnion C)
        have hDeg : NP.card + 2 * NZ.card ≤ 2*t := hdeg
        dsimp only [F]
        omega
      have hmiss : F.card < (Finset.univ : Finset (Fin (2*t+1))).card := by
        simpa using (show F.card < 2*t+1 by omega)
      obtain ⟨c,_,hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hmiss
      have hOther (w : V) (hw : w ∈ P) (ha : R v w ∨ R w v) : c ≠ f w := by
        intro he
        apply hc
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨hw,ha⟩,he.symm⟩)
      refine ⟨fun w => if w=v then c else f w,?_,?_⟩
      · intro a ha b hb hab
        by_cases hav : a = v
        · subst a
          have hbn : b ≠ v := fun he => hloop v (he ▸ hab)
          simpa [hbn] using hOther b hb (Or.inl hab)
        · by_cases hbv : b = v
          · subst b
            simpa [hav] using (hOther a ha (Or.inr hab)).symm
          · simpa [hav,hbv] using hproper a (Finset.mem_erase.mpr ⟨hav,ha⟩)
              b (Finset.mem_erase.mpr ⟨hbv,hb⟩) hab
      · intro a ha z hz haz
        by_cases hav : a = v
        · subst a
          intro hcz
          simp only [if_pos rfl] at hcz
          exact hc (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,haz⟩,hcz⟩))
        · simpa [hav] using hsinks a (Finset.mem_erase.mpr ⟨hav,ha⟩) z hz haz
    · rw [Finset.not_nonempty_iff_eq_empty.mp hP]
      exact ⟨fun _ => ⟨0,by omega⟩,by simp⟩

theorem exists_coloring (S : Finset V) (t : Nat)
    (hloop : ∀ v, ¬R v v) (hout : ∀ v∈S, (S.filter (R v)).card ≤ t) :
    ∃ f : V → Fin (2*t+1), ∀ v∈S, ∀ w∈S, R v w → f v ≠ f w := by
  obtain ⟨f,hf,_⟩ := exists_coloring_with_sinks R S ∅ t hloop
    (by simp) (by simpa using hout) (fun _ => ∅) (by simp)
  exact ⟨f,hf⟩

theorem exists_three_coloring (P Z : Finset V) (hloop : ∀ v, ¬R v v) (hD : Disjoint P Z)
    (hout : ∀ v∈P, ((P∪Z).filter (R v)).card ≤ 1) (C : V → Finset (Fin 3))
    (hC : ∀ z∈Z, (C z).card ≤ 2) :
    ∃ f : V → Fin 3,
      (∀ v∈P, ∀ w∈P, R v w → f v ≠ f w) ∧
      (∀ v∈P, ∀ z∈Z, R v z → f v ∉ C z) :=
  exists_coloring_with_sinks R P Z 1 hloop hD hout C hC

end Coloring
end Lean214.Graph144

-- Source module: Paired144SmallPacking
namespace Lean214.Paired144
open Graph144
open scoped Classical BigOperators

/- When all grades are at most one, the zero-grade rows can each be assigned
 two colors. Each color class is a coherent set of physical rows. -/
theorem weighted_pack {G d : Nat} [NeZero G] {g : Signed G} {x : Rows G d → Bool → Nat}
    {c : RowSpec} (K : Nat) (hK : ∀ S, g.coherent S → S.card ≤ K)
    (S : Finset (Rows G d)) (act : ∀ v ∈ S, active x c.guard v)
    (grade : ∀ v ∈ S, failCount (arena g) c x v ≤ 1) :
    S.card + (S.filter fun v => failCount (arena g) c x v = 0).card ≤ 3*K := by
  classical
  let R := Conflict (arena g) x c.guard
  let Z := S.filter fun v => failCount (arena g) c x v = 0
  let P := S \ Z
  let C : Finset (Fin 3) := {0,1}
  have hZ : Z ⊆ S := Finset.filter_subset _ _
  have hP : P ⊆ S := Finset.sdiff_subset
  have dis : Disjoint P Z := Finset.disjoint_left.mpr fun _ hp hz => (Finset.mem_sdiff.mp hp).2 hz
  have union : P ∪ Z = S := Finset.sdiff_union_of_subset hZ
  have zQuiet : ∀ v ∈ Z, ∀ w, ¬ R v w :=
    fun _ hv w => conflict_zero (Finset.mem_filter.mp hv).2 w
  obtain ⟨f,hPcol,hZcol⟩ := exists_three_coloring R P Z (conflict_irrefl _ _ _) dis
    (fun v hv => by rw [union]; exact (conflict_out_le _ _ _ _ _).trans (grade v (hP hv)))
    (fun _ => C) (fun _ _ => by decide)
  let use (v : Rows G d) : Finset (Fin 3) := if v ∈ Z then C else {f v}
  let Scol (i : Fin 3) := S.filter fun v => i ∈ use v
  have hcol (i : Fin 3) : (Scol i).card ≤ K := by
    have mem : ∀ ⦃v⦄, v ∈ Scol i → v ∈ S ∧ i ∈ use v := fun {_} hv => Finset.mem_filter.mp hv
    have hind : ∀ v ∈ Scol i, ∀ w ∈ Scol i, v ≠ w → ¬ R v w := by
      intro v hv w hw _ hr
      obtain ⟨hvs,hvc⟩ := mem hv
      obtain ⟨hws,hwc⟩ := mem hw
      by_cases hzv : v ∈ Z
      · exact zQuiet v hzv w hr
      have hpv : v ∈ P := Finset.mem_sdiff.mpr ⟨hvs,hzv⟩
      have eqv : i = f v := by simpa [use,hzv] using hvc
      by_cases hzw : w ∈ Z
      · exact hZcol v hpv w hzw hr (by simpa [use,hzw,eqv] using hwc)
      have hpw : w ∈ P := Finset.mem_sdiff.mpr ⟨hws,hzw⟩
      have eqw : i = f w := by simpa [use,hzw] using hwc
      exact hPcol v hpv w hpw hr (eqv.symm.trans eqw)
    obtain ⟨he,hcoh⟩ := coherent_rows (g:=g) (fun _ hv => act _ (mem hv).1) hind
    exact he ▸ hK _ hcoh
  have usedSize : ∀ v ∈ S, (use v).card = if v ∈ Z then 2 else 1 := by
    intro v _
    by_cases h : v ∈ Z <;> simp [use,h,C]
  have pairCount : ∑ i : Fin 3, (Scol i).card = ∑ v ∈ S, (use v).card := by
    simp only [Scol, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [← Finset.sum_filter]
    simp
  have uses : ∑ v ∈ S, (use v).card = S.card + Z.card := by
    rw [Finset.sum_congr rfl usedSize, ← union]
    rw [Finset.sum_union dis]
    have eqP : ∀ v ∈ P, (if v ∈ Z then 2 else 1 : Nat) = 1 := by
      intro v hv
      simp [(Finset.mem_sdiff.mp hv).2]
    have eqZ : ∀ v ∈ Z, (if v ∈ Z then 2 else 1 : Nat) = 2 := by
      intro v hv
      simp [hv]
    rw [Finset.sum_congr rfl eqP, Finset.sum_congr rfl eqZ, Finset.card_union_of_disjoint dis]
    simp only [Finset.sum_const, smul_eq_mul]
    omega
  have bound := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun i _ => hcol i
  rw [pairCount,uses] at bound
  simpa using bound

end Lean214.Paired144

-- Source module: Paired144TierPacking
/-! At a fixed failure tier, each full high row replaces one ordinary
color-class bound by a one-source bound. Only its surplus conflicts must
first be removed from the low population. -/
namespace Lean214.Paired144

open Graph144
open scoped Classical BigOperators

section Tier
variable {G d : Nat} [NeZero G] {g : Signed G} {x : Rows G d → Bool → Nat}
variable {c : RowSpec}

def tierSaving (g : Signed G) (x : Rows G d → Bool → Nat) (c : RowSpec)
    (H : Finset (Rows G d)) (K J t : Nat) (v : Rows G d) : Nat :=
  if (arrows (arena g) v ∩ H).card ≤ t then K-J-(failCount (arena g) c x v-t) else 0

theorem tier_pack_bound (K J t : Nat) (hJK : J ≤ K)
    (hK : ∀ U, g.coherent U → U.card ≤ K)
    (hJ : ∀ m U, g.coherent U → g.sourced {m} U → U.card ≤ J)
    (S H : Finset (Rows G d)) (dis : Disjoint S H)
    (low : ∀ v∈S, active x c.guard v) (high : ∀ v∈H, full x c.guard v)
    (lowDeg : ∀ v∈S, failCount (arena g) c x v ≤ t) :
    S.card + ∑ v ∈ H, tierSaving g x c H K J t v ≤ (2*t+1)*K := by
  let R := Conflict (arena g) x c.guard
  let mark (v : Rows G d) := tierSaving g x c H K J t v
  let M := H.filter (fun v => 0 < mark v)
  have minH : M ⊆ H := Finset.filter_subset _ _
  have dm : Disjoint S M := dis.mono_right minH
  let delta (v : Rows G d) := (((S∪M).filter (R v)).card-t)
  have filterTotal (v : Rows G d) :
      ((S∪M).filter (R v)).card = (S.filter (R v)).card + (M.filter (R v)).card := by
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter dm)]
  have localMark (v : Rows G d) (hv : v∈M) :
      (arrows (arena g) v ∩ H).card ≤ t ∧
      mark v + (failCount (arena g) c x v-t) = K-J := by
    have hp := (Finset.mem_filter.mp hv).2
    by_cases h : (arrows (arena g) v ∩ H).card ≤ t
    · refine ⟨h,?_⟩
      dsimp [mark, tierSaving] at hp ⊢
      rw [if_pos h] at hp ⊢
      omega
    · exact (show False by simpa [mark,tierSaving,h] using hp).elim
  have trimExists (v : Rows G d) (hv : v∈M) :
      ∃ U ⊆ S.filter (R v), U.card = delta v := by
    apply Finset.exists_subset_card_eq
    have hb : (M.filter (R v)).card ≤ (arrows (arena g) v ∩ H).card := by
      apply Finset.card_le_card
      intro w hw
      obtain ⟨hw,ha⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_inter.mpr ⟨conflict_arrows ha,minH hw⟩
    have hvb := (localMark v hv).1
    dsimp [delta]
    rw [filterTotal]
    omega
  let trim (v : Rows G d) : Finset (Rows G d) :=
    if hv : v∈M then (trimExists v hv).choose else ∅
  have trimSub {v : Rows G d} (hv : v∈M) : trim v ⊆ S.filter (R v) := by
    simpa only [trim,dif_pos hv] using (trimExists v hv).choose_spec.1
  have trimCard {v : Rows G d} (hv : v∈M) : (trim v).card = delta v := by
    simpa only [trim,dif_pos hv] using (trimExists v hv).choose_spec.2
  let D := M.biUnion trim
  have DHS : D ⊆ S := by
    intro w hw
    obtain ⟨v,hv,hw⟩ := Finset.mem_biUnion.mp hw
    exact (Finset.mem_filter.mp (trimSub hv hw)).1
  let S' := S \ D
  let U := S' ∪ M
  have hDegree : ∀ v∈U, (U.filter (R v)).card ≤ t := by
    intro v hv
    rcases Finset.mem_union.mp hv with hS | hM
    · exact (conflict_out_le (arena g) x c U v).trans (lowDeg v (Finset.mem_sdiff.mp hS).1)
    · have hTrim : trim v ⊆ ((S∪M).filter (R v)) :=
        (trimSub hM).trans (Finset.filter_subset_filter _ Finset.subset_union_left)
      have hSub : U.filter (R v) ⊆ ((S∪M).filter (R v)) \ trim v := by
        intro w hw
        obtain ⟨hw,hr⟩ := Finset.mem_filter.mp hw
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨?_,hr⟩,?_⟩
        · exact Finset.mem_union.mpr ((Finset.mem_union.mp hw).imp (fun hw => (Finset.mem_sdiff.mp hw).1) id)
        · intro htrim
          rcases Finset.mem_union.mp hw with hL|hR
          · exact (Finset.mem_sdiff.mp hL).2 (Finset.mem_biUnion.mpr ⟨v,hM,htrim⟩)
          · exact Finset.disjoint_left.mp dm (DHS (Finset.mem_biUnion.mpr ⟨v,hM,htrim⟩)) hR
      apply (Finset.card_le_card hSub).trans
      rw [Finset.card_sdiff_of_subset hTrim,trimCard hM]
      dsimp [delta]
      omega
  obtain ⟨color,hcol⟩ := exists_coloring R U t (conflict_irrefl _ _ _) hDegree
  let I (b : Fin (2*t+1)) := S'.filter (fun w => color w = b)
  let used := M.image color
  have indColor (b : Fin (2*t+1)) {v w : Rows G d}
      (hv : v∈U) (hw : w∈U) (cv : color v=b) (cw : color w=b) : ¬R v w :=
    fun arc => hcol v hv w hw arc (cv.trans cw.symm)
  have markerUnique : Set.InjOn color (M : Set (Rows G d)) := by
    intro v hv w hw hEq
    by_contra! ne
    have hvU : v∈U := Finset.mem_union_right _ hv
    have hwU : w∈U := Finset.mem_union_right _ hw
    rcases arena_arrows_total (g:=g) ne with h|h
    · exact indColor (color w) hvU hwU hEq rfl (conflict_of_full h (high w (minH hw)))
    · exact indColor (color w) hwU hvU rfl hEq (conflict_of_full h (high v (minH hv)))
  have oneColor (b : Fin (2*t+1)) :
      (I b).card + (if b∈used then K-J else 0) ≤ K := by
    have acts : ∀ w∈I b, active x c.guard w := by
      intro w hw
      exact low w (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).1
    have ind : ∀ v∈I b, ∀ w∈I b, v ≠ w → ¬R v w := by
      intro v hv w hw _
      obtain ⟨hv,cv⟩ := Finset.mem_filter.mp hv
      obtain ⟨hw,cw⟩ := Finset.mem_filter.mp hw
      exact indColor b (Finset.mem_union_left _ hv) (Finset.mem_union_left _ hw) cv cw
    obtain ⟨ce,coh⟩ := coherent_rows (g:=g) acts ind
    by_cases hb : b∈used
    · obtain ⟨m,hm,cm⟩ := Finset.mem_image.mp hb
      have dmI : Disjoint ({m} : Finset (Rows G d)) (I b) := by
        apply Finset.disjoint_left.mpr
        intro v hv hw
        have hvs := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).1
        obtain rfl := Finset.mem_singleton.mp hv
        exact Finset.disjoint_left.mp dm hvs hm
      have src := sourced_rows (g:=g) (I:=I b) (M:={m}) acts
        (by simpa using high m (minH hm)) dmI (by
          intro v hv w hw
          obtain rfl := Finset.mem_singleton.mp hv
          have vm : v∈U := Finset.mem_union_right _ hm
          have wm : w∈U := Finset.mem_union_left _ (Finset.mem_filter.mp hw).1
          have cw := (Finset.mem_filter.mp hw).2
          exact ⟨indColor b vm wm cm cw,indColor b wm vm cw cm⟩)
      rw [Finset.image_singleton] at src
      have hcap := (ce ▸ hJ _ _ coh src : (I b).card ≤ J)
      rw [if_pos hb]
      omega
    · rw [if_neg hb,Nat.add_zero]
      exact ce ▸ hK _ coh
  have Mused : used.card = M.card := Finset.card_image_of_injOn markerUnique
  have colorCount : (∑ b : Fin (2*t+1), (I b).card) = S'.card := by
    exact Finset.sum_card_fiberwise_eq_card_filter S' Finset.univ color |>.trans (by simp)
  have markCount : (∑ b : Fin (2*t+1), if b∈used then K-J else 0) = M.card*(K-J) := by
    rw [← Finset.sum_filter]
    simp [Mused]
  have afterTrim : S'.card + M.card*(K-J) ≤ (2*t+1)*K := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2*t+1)))) (fun b _ => oneColor b)
    simpa [Finset.sum_add_distrib, colorCount, markCount] using hsum
  have room : D.card ≤ ∑ v∈M, (failCount (arena g) c x v-t) := by
    apply Finset.card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro v hv
    rw [trimCard hv]
    exact Nat.sub_le_sub_right (conflict_out_le (arena g) x c (S∪M) v) _
  have markSum :
      (∑ v∈H, mark v) + (∑ v∈M, (failCount (arena g) c x v-t)) = M.card*(K-J) := by
    rw [← Finset.sum_subset minH (fun v hv hn => show mark v = 0 by
      by_contra! h; exact hn (Finset.mem_filter.mpr ⟨hv,Nat.pos_of_ne_zero h⟩)), ← Finset.sum_add_distrib]
    exact Finset.sum_const_nat (fun v hv => (localMark v hv).2)
  have hS' : S'.card = S.card-D.card := Finset.card_sdiff_of_subset DHS
  have hD : D.card ≤ S.card := Finset.card_le_card DHS
  change S.card + (∑ v∈H, mark v) ≤ (2*t+1)*K
  omega

end Tier
end Lean214.Paired144

-- Source module: Paired144Ordinary
namespace Lean214.Paired144
open Transfer Numeric Graph144
open scoped Classical BigOperators

/- Computable membership flag used by arithmetic certificates. -/
def guardBit {N : Nat} (B : Finset (Fin N)) (v : Fin N) : Bool := decide (v ∈ B)

section Counts

variable {G d : Nat} [NeZero G] (g : Signed G) (x : Rows G d → Bool → Nat) (c : RowSpec)

local notation "A" => arena (d:=d) g
local notation "H" => highCandidates A x c
local notation "L" => lowCandidates A x c
local notation "B" => guardCandidates A x c
local notation "f" => failCount A c x

theorem low_high_disjoint : Disjoint L H := by
  apply Finset.disjoint_left.mpr
  intro v hl hh
  exact (Finset.mem_filter.mp hl).2.2 (Finset.mem_filter.mp hh).2

theorem low_prefix_disjoint (t : Nat) : Disjoint (lowPrefix g x c t) H :=
  (low_high_disjoint g x c).mono_left (Finset.filter_subset _ _)

theorem guard_subset_high (rc : Regular c) : B ⊆ H := by
  intro v hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,guard_high rc (Finset.mem_filter.mp hv).2⟩

theorem high_grade {v : Rows G d} (hv : v ∈ H) :
    f v ≤ c.quota + if v ∈ B then 1 else 0 := by
  by_cases hb : v ∈ B
  · have h := (Finset.mem_filter.mp hb).2
    have h1 := h.1
    have h2 := h.2.1
    simp only [if_pos hb]
    omega
  · have h := (Finset.mem_filter.mp hv).2.2.resolve_right (fun hg => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩))
    simpa [hb] using h.1

theorem converted_le_residual (all : Bool) (v : Rows G d) :
    (convertedSlots g x c all v).card ≤ f v - (paidSlots g x c all v).card := by
  rw [← residual_count]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem low_zero_pack (K : Nat) (rc : Regular c) (hK : ∀ S, g.coherent S → S.card ≤ K) :
    (lowPrefix g x c 0).card + ((H).filter fun v => f v = 0).card ≤ K := by
  let T := (H).filter fun v => f v = 0
  let S := lowPrefix g x c 0 ∪ T
  have hd : Disjoint (lowPrefix g x c 0) T := (low_prefix_disjoint g x c 0).mono_right (Finset.filter_subset _ _)
  have h := pack_bound (g:=g) (x:=x) (a:=c.guard) K 0 hK (S:=S)
    (by
      intro v hv
      rcases Finset.mem_union.mp hv with h|h
      · exact prefix_active g x c rc h
      · exact ⟨false,high_full g x c (Finset.mem_filter.mp h).1 false⟩)
    (by
      intro v hv
      have hb : f v ≤ 0 := (Finset.mem_union.mp hv).elim (fun h => (Finset.mem_filter.mp h).2)
        (fun h => (Finset.mem_filter.mp h).2.le)
      exact (conflict_out_le _ _ _ _ _).trans hb)
  simpa [S,T,Finset.card_union_of_disjoint hd] using h

theorem low_one_pack (K : Nat) (rc : Regular c) (hK : ∀ S, g.coherent S → S.card ≤ K) :
    (lowPrefix g x c 1).card + (lowPrefix g x c 0).card +
      ((H).filter fun v => f v ≤ 1).card + ((H).filter fun v => f v = 0).card ≤ 3*K := by
  let U := (H).filter fun v => f v ≤ 1
  let T := (H).filter fun v => f v = 0
  let S := lowPrefix g x c 1 ∪ U
  have hd1 : Disjoint (lowPrefix g x c 1) U := (low_prefix_disjoint g x c 1).mono_right (Finset.filter_subset _ _)
  have hd0 : Disjoint (lowPrefix g x c 0) T := (low_prefix_disjoint g x c 0).mono_right (Finset.filter_subset _ _)
  have h := weighted_pack (g:=g) (x:=x) (c:=c) K hK S
    (by
      intro v hv
      rcases Finset.mem_union.mp hv with h|h
      · exact prefix_active g x c rc h
      · exact ⟨false,high_full g x c (Finset.mem_filter.mp h).1 false⟩)
    (by
      intro v hv
      exact (Finset.mem_union.mp hv).elim (fun h => (Finset.mem_filter.mp h).2)
        (fun h => (Finset.mem_filter.mp h).2))
  have eq : (S.filter fun v => f v = 0) = lowPrefix g x c 0 ∪ T := by
    ext v
    simp only [S,U,T,lowPrefix, Finset.mem_filter, Finset.mem_union, Nat.le_zero]
    constructor
    · rintro ⟨(⟨h,_⟩|⟨h,_⟩),hf⟩
      · exact Or.inl ⟨h,hf⟩
      · exact Or.inr ⟨h,hf⟩
    · rintro (⟨h,hf⟩|⟨h,hf⟩)
      · exact ⟨Or.inl ⟨h,by omega⟩,hf⟩
      · exact ⟨Or.inr ⟨h,by omega⟩,hf⟩
  rw [eq,Finset.card_union_of_disjoint hd0] at h
  change (lowPrefix g x c 1 ∪ U).card + _ ≤ _ at h
  rw [Finset.card_union_of_disjoint hd1] at h
  dsimp [U,T] at h
  omega

theorem low_marked_pack (all : Bool) {M : Finset (Rows G d)} (hM : M ⊆ H)
    (rc : Regular c) (J : Nat) (hJ : ∀ S, g.coherent S → g.sourced (M.image rowGroup) S → S.card ≤ J) :
    (lowPrefix g x c 0).card ≤ J + ∑ v ∈ M, (convertedSlots g x c all v).card := by
  apply marked_zero_bound J hJ (fun v h => prefix_active g x c rc h)
    (fun v h => high_full g x c (hM h)) ((low_prefix_disjoint g x c 0).symm.mono_left hM)
  · intro v hv
    have hh := (Finset.mem_filter.mp hv).2
    omega
  · intro v _
    exact converted_conflict_le g x c all v

end Counts

section Raw
variable {G d : Nat} [NeZero G] (g : Signed G) {I : Type} [Fintype I] [DecidableEq I]
  (E : Fin 10 → Entry) (rank : (I → Bool) → Nat) (input : Rows G d → Bool → I → Bool)
  (up down : Nat → Nat → Nat) (C : Nat)
  (child : BoundsProfile 10 rank (fun i j => C*up i j) (fun i j => C*down i j))
  (height : ∀ z, rank z ≤ 10)

local notation "A" => arena (d:=d) g
local notation "R" => (fun i => Entry.toRowSpec (E i))
local notation "X" => (fun v b => rank (input v b))
local notation "Y" => (postAt rank input)
include child height

/- The high and low costs are shared by every accounting rule for residual tests. -/
theorem raw_gain_cost_of_residual (i j : Fin 10) (all : Bool) (hit : Rows G d → Nat)
    (charge : Bool → Nat → Nat → Nat)
    (ra : Regular (R i)) (rc : Regular (R j)) (ord : OrderedEntries (R i) (R j))
    (nested : LevelsNested A R) (start : gateRank A R X < i.val+1)
    (chk : ChargeBound up down (E i) (E j) charge)
    (hi : ∀ v ∈ highCandidates A X (R j),
      (hitSockets A X (paidSlots g X (R j) all) (R j) v).card ≤ hit v ∧ hit v < 3)
    (residualPrice : Rows G d → Nat)
    (residualBound : ∀ v ∈ guardCandidates A X (R j),
      (∑ w ∈ residual A X (paidSlots g X (R j) all) (R j) v,
        (downLeaf X Y (R i) (R j) w.1 w.2).card) ≤ C*residualPrice v) :
    let a := E i; let c := E j
    let H := highCandidates A X c.toRowSpec
    let B := guardCandidates A X c.toRowSpec
    let f := failCount A c.toRowSpec X
    (∀ v ∈ H, LocalFeasible up down a c (guardBit B v) (f v)) ∧
      (parentRises A R Y j).card ≤ C * (
        (∑ v ∈ lowCandidates A X c.toRowSpec, lowFee up c (f v)) +
        (∑ v ∈ H, charge (guardBit B v) (f v) (hit v)) +
        (∑ v ∈ B, residualPrice v)) := by
  classical
  let a := E i
  let c := E j
  let H := highCandidates A X c.toRowSpec
  let B := guardCandidates A X c.toRowSpec
  let f := failCount A c.toRowSpec X
  let P := paidSlots g X c.toRowSpec all
  have highCost {v : Rows G d} (hv : v ∈ H) :
      LocalFeasible up down a c (guardBit B v) (f v) ∧
        (∑ b : Bool, (ownLeaf A X Y c.toRowSpec v b).card) +
        (∑ b ∈ hitSockets A X P c.toRowSpec v, (downLeaf X Y a.toRowSpec c.toRowSpec v b).card) ≤
        C * charge (guardBit B v) (f v) (hit v) := by
    have old : ¬ rowWins A a.toRowSpec X v :=
      fun hw => start.not_ge (le_gateRank_of_wins A R X i ⟨v,hw⟩)
    have amt := high_row_price input up down C child height a c charge P v (hit v) ra ord chk old
      (Finset.mem_filter.mp hv).2 (hi v hv).1 (hi v hv).2
    have eq : decide (isGuard A c.toRowSpec X v) = guardBit B v := by
      simp [B,guardCandidates,guardBit]
    simpa only [eq] using amt
  refine ⟨fun v hv => (highCost hv).1,?_⟩
  have raw := gain_card A R X Y i j P (post_one rank input) ra rc ord nested start
    (fun _ _ hp => paid_high g X c.toRowSpec hp)
  apply raw.trans
  have hL : ∑ v ∈ lowCandidates A X c.toRowSpec, (lowLeaf A X Y c.toRowSpec v).card ≤
      ∑ v ∈ lowCandidates A X c.toRowSpec, C * lowFee up c (f v) :=
    Finset.sum_le_sum fun v hv => lowLeaf_price input up down C child height c v rc hv
  have hH := Finset.sum_le_sum (fun v hv => (highCost (v:=v) hv).2)
  have hB := Finset.sum_le_sum (s:=B) residualBound
  have ht := Nat.add_le_add (Nat.add_le_add hL hH) hB
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Nat.mul_add, ← Nat.mul_add] at ht
  exact ht

/- Price every set in the single-flip cover. High fees depend on the chosen
representatives, and residual fees distinguish visits to grade-zero low rows. -/
theorem raw_ordinary_cost (i j : Fin 10) (all : Bool) (hit : Rows G d → Nat)
    (charge : Bool → Nat → Nat → Nat)
    (ra : Regular (R i)) (rc : Regular (R j)) (ord : OrderedEntries (R i) (R j))
    (nested : LevelsNested A R) (start : gateRank A R X < i.val+1)
    (chk : ChargeBound up down (E i) (E j) charge)
    (hi : ∀ v ∈ highCandidates A X (R j),
      (hitSockets A X (paidSlots g X (R j) all) (R j) v).card ≤ hit v ∧ hit v < 3) :
    let a := E i; let c := E j
    let H := highCandidates A X c.toRowSpec
    let B := guardCandidates A X c.toRowSpec
    let f := failCount A c.toRowSpec X
    let p := fun v => (paidSlots g X c.toRowSpec all v).card
    let cv := fun v => (convertedSlots g X c.toRowSpec all v).card
    let generic := tailFee down c.guard a.guard
    let converted := tailFee down c.guard (c.lo 0)
    (∀ v ∈ H, LocalFeasible up down a c (guardBit B v) (f v)) ∧
      (parentRises A R Y j).card ≤ C * (
        (∑ v ∈ lowCandidates A X c.toRowSpec, lowFee up c (f v)) +
        (∑ v ∈ H, charge (guardBit B v) (f v) (hit v)) +
        (∑ v ∈ B, ((f v - p v - cv v) * generic + cv v * converted))) := by
  classical
  let a := E i
  let c := E j
  let H := highCandidates A X c.toRowSpec
  let B := guardCandidates A X c.toRowSpec
  let f := failCount A c.toRowSpec X
  let P := paidSlots g X c.toRowSpec all
  let T := convertedSlots g X c.toRowSpec all
  let V := residual A X P c.toRowSpec
  let generic := tailFee down c.guard a.guard
  let converted := tailFee down c.guard (c.lo 0)
  have hExt (v : Rows G d) :
      (∑ p ∈ V v, (downLeaf X Y a.toRowSpec c.toRowSpec p.1 p.2).card) ≤
        C * ((f v - (P v).card - (T v).card) * generic + (T v).card * converted) := by
    let F := V v \ T v
    let val (p : Rows G d × Bool) := (downLeaf X Y a.toRowSpec c.toRowSpec p.1 p.2).card
    have sub : T v ⊆ V v := Finset.filter_subset _ _
    have split : (∑ p ∈ F, val p) + ∑ p ∈ T v, val p = ∑ p ∈ V v, val p := Finset.sum_sdiff sub
    have B1 : (∑ p ∈ F, val p) ≤ F.card * (C*generic) := by
      simpa using (Finset.sum_le_sum (s:=F) fun p _ =>
        downLeaf_generic input up down C child height a c p.1 p.2 ord)
    have B2 : (∑ p ∈ T v, val p) ≤ (T v).card * (C*converted) := by
      simpa using (Finset.sum_le_sum (s:=T v) fun p hp =>
        downLeaf_tail input up down C child height a c p.1 p.2 ord (c.lo 0) (converted_floor g X c.toRowSpec all v hp))
    have hF : F.card = f v - (P v).card - (T v).card := by
      rw [Finset.card_sdiff_of_subset sub, residual_count]
    rw [hF] at B1
    change (∑ p ∈ V v, val p) ≤ _
    rw [← split]
    apply (Nat.add_le_add B1 B2).trans
    rw [show C * ((f v - (P v).card - (T v).card) * generic + (T v).card * converted) =
      (f v - (P v).card - (T v).card) * (C * generic) + (T v).card * (C * converted) by
        rw [Nat.mul_add, Nat.mul_left_comm C, Nat.mul_left_comm C]]
  exact raw_gain_cost_of_residual g E rank input up down C child height i j all hit charge
    ra rc ord nested start chk hi _ (fun v _ => hExt v)

end Raw

end Lean214.Paired144

-- Source module: Paired144ClusterCost
namespace Lean214.Paired144

open Graph144 Transfer Numeric
open scoped Classical BigOperators

section Counts
variable {G d : Nat} [NeZero G] (g : Signed G) (x : Rows G d → Bool → Nat) (c : RowSpec)

local notation "A" => arena (d:=d) g

/- Failed slots for a low head at or below a given grade. -/
noncomputable def convertedTier (all : Bool) (k : Nat) (v : Rows G d) :
    Finset (Rows G d × Bool) :=
  (residual A x (paidSlots g x c all) c v).filter fun p => p.1 ∈ lowPrefix g x c k

theorem convertedTier_zero (all : Bool) (v : Rows G d) :
    convertedTier g x c all 0 v = convertedSlots g x c all v := rfl

theorem convertedTier_mono_residual (all : Bool) (k : Nat) (v : Rows G d) :
    convertedTier g x c all k v ⊆ residual A x (paidSlots g x c all) c v :=
  Finset.filter_subset _ _

theorem convertedTier_mono (all : Bool) {k l : Nat} (kl : k ≤ l) (v : Rows G d) :
    convertedTier g x c all k v ⊆ convertedTier g x c all l v := by
  intro p hp
  obtain ⟨res,lp⟩ := Finset.mem_filter.mp hp
  obtain ⟨lo,bound⟩ := Finset.mem_filter.mp lp
  exact Finset.mem_filter.mpr ⟨res,Finset.mem_filter.mpr ⟨lo,bound.trans kl⟩⟩

theorem convertedTier_one_eq_zero (all : Bool) (qz : c.quota = 0) (v : Rows G d) :
    convertedTier g x c all 1 v = convertedTier g x c all 0 v := by
  apply Finset.Subset.antisymm _ (convertedTier_mono g x c all (Nat.zero_le _) v)
  intro p hp
  obtain ⟨res,l⟩ := Finset.mem_filter.mp hp
  obtain ⟨lo,_⟩ := Finset.mem_filter.mp l
  have q := (Finset.mem_filter.mp lo).2.1.1
  rw [qz] at q
  exact Finset.mem_filter.mpr ⟨res,Finset.mem_filter.mpr ⟨lo,q⟩⟩

theorem convertedTier_conflict_le (all : Bool) (k : Nat) (v : Rows G d) :
    ((lowPrefix g x c k).filter (Conflict A x c.guard v)).card ≤
      (convertedTier g x c all k v).card := by
  have sub : ((lowPrefix g x c k).filter (Conflict A x c.guard v)) ⊆
      (convertedTier g x c all k v).image Prod.fst := by
    intro w hw
    obtain ⟨hL,b,hb,act⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_image.mpr ⟨(w,b),Finset.mem_filter.mpr ⟨?_,hL⟩,rfl⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hb,act⟩,?_⟩
    intro paid
    have hl := (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2.2
    exact hl (Finset.mem_filter.mp (paid_high g x c paid)).2
  exact (Finset.card_le_card sub).trans Finset.card_image_le

theorem convertedTier_bound (all : Bool) (k : Nat) (v : Rows G d) :
    (convertedTier g x c all k v).card ≤ failCount A c x v - (paidSlots g x c all v).card := by
  rw [← residual_count]
  exact Finset.card_le_card (convertedTier_mono_residual g x c all k v)

theorem converted_positive_floor (all : Bool) (v : Rows G d) {p : Rows G d × Bool}
    (hp : p ∈ convertedTier g x c all 1 v \ convertedTier g x c all 0 v) :
    c.lower 1 ≤ x p.1 p.2 := by
  obtain ⟨tierOne,notZero⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨res,hL⟩ := Finset.mem_filter.mp tierOne
  obtain ⟨lo,grade⟩ := Finset.mem_filter.mp hL
  have positive : ¬ failCount A c x p.1 ≤ 0 := fun hz => notZero (Finset.mem_filter.mpr
    ⟨res,Finset.mem_filter.mpr ⟨lo,hz⟩⟩)
  have exactGrade : failCount A c x p.1 = 1 := by omega
  rw [← exactGrade]
  exact low_at_least_target g x c lo (Finset.mem_filter.mp (Finset.mem_sdiff.mp res).1).2

end Counts

section Raw
variable {G d : Nat} [NeZero G] (g : Signed G) {I : Type} [Fintype I] [DecidableEq I]
  (E : Fin 10 → Entry) (rank : (I → Bool) → Nat) (input : Rows G d → Bool → I → Bool)
  (up down : Nat → Nat → Nat) (C : Nat)
  (child : BoundsProfile 10 rank (fun i j => C*up i j) (fun i j => C*down i j))
  (height : ∀ z, rank z ≤ 10)

local notation "A" => arena (d:=d) g
local notation "R" => (fun i => Entry.toRowSpec (E i))
local notation "X" => (fun v b => rank (input v b))
local notation "Y" => (postAt rank input)
include child height

/- Grade-zero and grade-one residual heads use their own downward prices. -/
theorem raw_cluster_cost (i j : Fin 10) (hit : Rows G d → Nat)
    (charge : Bool → Nat → Nat → Nat)
    (ra : Regular (R i)) (rc : Regular (R j)) (ord : OrderedEntries (R i) (R j))
    (nested : LevelsNested A R) (start : gateRank A R X < i.val+1)
    (chk : ChargeBound up down (E i) (E j) charge)
    (hi : ∀ v ∈ highCandidates A X (R j),
      (hitSockets A X (paidSlots g X (R j) true) (R j) v).card ≤ hit v ∧ hit v < 3) :
    let a := E i; let c := E j
    let H := highCandidates A X c.toRowSpec
    let B := guardCandidates A X c.toRowSpec
    let f := failCount A c.toRowSpec X
    let p := fun v => (paidSlots g X c.toRowSpec true v).card
    let e := fun k v => (convertedTier g X c.toRowSpec true k v).card
    let ext := tailFee down c.guard a.guard
    let conv := fun k => tailFee down c.guard (c.lo k)
    (∀ v ∈ H, LocalFeasible up down a c (guardBit B v) (f v)) ∧
      (parentRises A R Y j).card ≤ C * (
        (∑ v ∈ lowCandidates A X c.toRowSpec, lowFee up c (f v)) +
        (∑ v ∈ H, charge (guardBit B v) (f v) (hit v)) +
        (∑ v ∈ B, ((f v - p v - e 1 v)*ext + (e 1 v-e 0 v)*conv 1 + e 0 v*conv 0))) := by
  classical
  let a := E i
  let c := E j
  let p := paidSlots g X c.toRowSpec true
  let T := convertedTier g X c.toRowSpec true
  let V := residual A X p c.toRowSpec
  let val (s : Rows G d × Bool) := (downLeaf X Y a.toRowSpec c.toRowSpec s.1 s.2).card
  let ext := tailFee down c.guard a.guard
  let fee := fun k => tailFee down c.guard (c.lo k)
  have bill (v : Rows G d) : (∑ s ∈ V v, val s) ≤ C * (
      (failCount A c.toRowSpec X v - (p v).card - (T 1 v).card)*ext +
        ((T 1 v).card - (T 0 v).card)*fee 1 + (T 0 v).card*fee 0) := by
    let F := V v \ T 1 v
    let M := T 1 v \ T 0 v
    have inc₁ : T 1 v ⊆ V v := convertedTier_mono_residual g X c.toRowSpec true 1 v
    have inc₀ : T 0 v ⊆ T 1 v := convertedTier_mono g X c.toRowSpec true (by decide) v
    have outer : (∑ s ∈ F, val s) + (∑ s ∈ T 1 v, val s) = ∑ s ∈ V v, val s :=
      Finset.sum_sdiff inc₁
    have inner : (∑ s ∈ M, val s) + (∑ s ∈ T 0 v, val s) = ∑ s ∈ T 1 v, val s :=
      Finset.sum_sdiff inc₀
    have e₁ : F.card = failCount A c.toRowSpec X v - (p v).card - (T 1 v).card := by
      rw [Finset.card_sdiff_of_subset inc₁, residual_count]
    have e₂ : M.card = (T 1 v).card - (T 0 v).card := Finset.card_sdiff_of_subset inc₀
    have outerBound : (∑ s ∈ F, val s) ≤ F.card * (C*ext) := by
      simpa using (Finset.sum_le_sum (s:=F) fun s _ =>
        downLeaf_generic input up down C child height a c s.1 s.2 ord)
    have innerBound : (∑ s ∈ M, val s) ≤ M.card * (C*fee 1) := by
      simpa using (Finset.sum_le_sum (s:=M) fun s hs =>
        downLeaf_tail input up down C child height a c s.1 s.2 ord (c.lo 1)
          (converted_positive_floor g X c.toRowSpec true v hs))
    have zeroBound : (∑ s ∈ T 0 v, val s) ≤ (T 0 v).card * (C*fee 0) := by
      simpa using (Finset.sum_le_sum (s:=T 0 v) fun s hs =>
        downLeaf_tail input up down C child height a c s.1 s.2 ord (c.lo 0)
          (converted_floor g X c.toRowSpec true v hs))
    rw [← outer, ← inner]
    rw [e₁] at outerBound
    rw [e₂] at innerBound
    apply (Nat.add_le_add outerBound (Nat.add_le_add innerBound zeroBound)).trans
    let a := failCount A c.toRowSpec X v - (p v).card - (T 1 v).card
    let b := (T 1 v).card - (T 0 v).card
    let z := (T 0 v).card
    change a*(C*ext) + (b*(C*fee 1) + z*(C*fee 0)) ≤
      C * (a*ext + b*fee 1 + z*fee 0)
    rw [Nat.mul_add C (a*ext + b*fee 1) (z*fee 0),
      Nat.mul_add C (a*ext) (b*fee 1)]
    apply le_of_eq
    ac_rfl
  exact raw_gain_cost_of_residual g E rank input up down C child height i j true hit charge
    ra rc ord nested start chk hi _ (fun v _ => bill v)

end Raw
end Lean214.Paired144

-- Source module: Paired144JointMarked
namespace Lean214.Paired144
open Graph144
open scoped Classical BigOperators

/- Markers reserve the same two colors. A positive-grade vertex can spend its
only outgoing failure on a marker, in which case it is a sink among low rows
and can take the spare color. A forward failure into a positive-grade row
costs one removed row, and a forward failure into a zero-grade row costs one
copy. -/
theorem marked_joint_pack {G d : Nat} [NeZero G] {g : Signed G}
    {x : Rows G d → Bool → Nat} {c : RowSpec} {S M : Finset (Rows G d)} (K J : Nat)
    (hK : ∀ U, g.coherent U → U.card ≤ K)
    (hJ : ∀ U, g.coherent U → g.sourced (M.image rowGroup) U → U.card ≤ J)
    (dis : Disjoint M S)
    (low : ∀ v ∈ S, active x c.guard v)
    (markers : ∀ v ∈ M, full x c.guard v)
    (grade : ∀ v ∈ S, failCount (arena g) c x v ≤ 1)
    (price : Rows G d → Nat)
    (priceBound : ∀ v ∈ M, (S.filter (Conflict (arena g) x c.guard v)).card ≤ price v) :
    S.card + (S.filter (fun v => failCount (arena g) c x v = 0)).card ≤
      K + 2*J + ∑ v ∈ M, price v := by
  classical
  let A := arena (d:=d) g
  let R := Conflict A x c.guard
  let Bad := M.biUnion (fun v => S.filter (R v))
  let Z := S.filter (fun v => failCount A c x v = 0)
  let Removed := Bad \ Z
  let S' := S \ Removed
  let P := S' \ Z
  let Q := P.filter (fun v => ∃ m ∈ M, R v m)
  let Free := P \ Q
  let Fixed := Z ∪ Q
  let Double := Z \ Bad
  let sinkColors (v : Rows G d) : Finset (Fin 3) := if v ∈ Double then {0,1} else {2}
  have hBad : Bad ⊆ S := fun v hv => by
    obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_filter.mp h).1
  have hZ : Z ⊆ S := Finset.filter_subset _ _
  have noRemoveZ : Disjoint Removed Z := Finset.disjoint_left.mpr fun _ hr hz => (Finset.mem_sdiff.mp hr).2 hz
  have removeSub : Removed ⊆ S := Finset.sdiff_subset.trans hBad
  have hZS' : Z ⊆ S' := fun v hv => Finset.mem_sdiff.mpr ⟨hZ hv, fun hr => Finset.disjoint_left.mp noRemoveZ hr hv⟩
  have hS' : S' ⊆ S := Finset.sdiff_subset
  have hP : P ⊆ S' := Finset.sdiff_subset
  have hQ : Q ⊆ P := Finset.filter_subset _ _
  have hFree : Free ⊆ P := Finset.sdiff_subset
  have disjoint : Disjoint Free Fixed := by
    rw [Finset.disjoint_left]
    intro v hv hh
    have h := Finset.mem_sdiff.mp hv
    rcases Finset.mem_union.mp hh with hz|hq
    · exact (Finset.mem_sdiff.mp h.1).2 hz
    · exact h.2 hq
  have allRows : Free ∪ Fixed = S' := by
    ext v
    simp only [Free,Fixed,P,Q,Finset.mem_union,Finset.mem_sdiff,Finset.mem_filter]
    constructor
    · rintro (h|h|h)
      · exact h.1.1
      · exact hZS' h
      · exact h.1.1
    · intro h
      by_cases hz : v ∈ Z
      · exact Or.inr (Or.inl hz)
      · by_cases hq : ∃ m ∈ M, R v m
        · exact Or.inr (Or.inr ⟨⟨h,hz⟩,hq⟩)
        · exact Or.inl ⟨⟨h,hz⟩,fun hx => hq hx.2⟩
  obtain ⟨color,hColFree,hColFixed⟩ := exists_three_coloring R Free Fixed (conflict_irrefl A x c.guard)
    disjoint (fun v hv => by
      rw [allRows]
      exact (conflict_out_le A x c S' v).trans (grade v (hS' (hP (hFree hv)))))
    sinkColors (fun v _ => by by_cases h : v ∈ Double <;> simp [sinkColors,h])
  have sink (v : Rows G d) (hv : v ∈ Fixed) (w : Rows G d) (hw : w ∈ S') : ¬R v w := by
    rcases Finset.mem_union.mp hv with hz|hq
    · exact conflict_zero (Finset.mem_filter.mp hz).2 w
    · obtain ⟨_,m,hm,har⟩ := Finset.mem_filter.mp hq
      intro hvw
      have hmw : m ≠ w := by rintro rfl; exact Finset.disjoint_left.mp dis hm (hS' hw)
      have bd := conflict_out_le A x c ({m,w} : Finset (Rows G d)) v
      rw [show ({m,w} : Finset (Rows G d)).filter (R v) = {m,w} by
        ext s
        simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
        exact ⟨And.left,fun h => ⟨h,h.elim (fun he => he.symm ▸ har) (fun he => he.symm ▸ hvw)⟩⟩] at bd
      have hp : ({m,w} : Finset (Rows G d)).card = 2 := Finset.card_pair hmw
      have hd := grade v (hS' (hP (hQ hq)))
      change failCount A c x v ≤ 1 at hd
      omega
  let use (v : Rows G d) : Finset (Fin 3) := if v ∈ Free then {color v} else sinkColors v
  let One (i : Fin 3) := S'.filter (fun v => i ∈ use v)
  have memClass {i : Fin 3} {v : Rows G d} (hv : v ∈ One i) : v ∈ S' ∧ i ∈ use v := Finset.mem_filter.mp hv
  have indColor (i : Fin 3) : ∀ v ∈ One i, ∀ w ∈ One i, v ≠ w → ¬ R v w := by
    intro v hv w hw _ har
    obtain ⟨hs,hu⟩ := memClass hv
    obtain ⟨ht,hv'⟩ := memClass hw
    have vcover : v ∈ Free ∨ v ∈ Fixed := Finset.mem_union.mp (allRows.symm ▸ hs)
    have wcover : w ∈ Free ∨ w ∈ Fixed := Finset.mem_union.mp (allRows.symm ▸ ht)
    rcases vcover with vf|vb
    · have vi : i = color v := by simpa [use,vf] using hu
      rcases wcover with wf|wb
      · have wi : i = color w := by simpa [use,wf] using hv'
        exact hColFree v vf w wf har (vi.symm.trans wi)
      · have nw : w ∉ Free := fun hf => Finset.disjoint_left.mp disjoint hf wb
        have hi : color v ∈ sinkColors w := by simpa [use,nw,vi] using hv'
        exact hColFixed v vf w wb har hi
    · exact sink v vb w ht har
  have cohere (i : Fin 3) := coherent_rows (g:=g)
    (fun _ hv => low _ (hS' (memClass hv).1)) (indColor i)
  have boundK (i : Fin 3) : (One i).card ≤ K := (cohere i).1 ▸ hK _ (cohere i).2
  have boundJ {i : Fin 3} (hi : i ≠ 2) : (One i).card ≤ J := by
    have sep : ∀ m ∈ M, ∀ v ∈ One i, ¬ R m v ∧ ¬ R v m := by
      intro m hm v hv
      obtain ⟨hs,hu⟩ := memClass hv
      by_cases vf : v ∈ Free
      · have hp := hFree vf
        have hnz := (Finset.mem_sdiff.mp hp).2
        have nhq := (Finset.mem_sdiff.mp vf).2
        refine ⟨fun hr => (Finset.mem_sdiff.mp hs).2 (Finset.mem_sdiff.mpr ⟨?_,hnz⟩), ?_⟩
        · exact Finset.mem_biUnion.mpr ⟨m,hm,Finset.mem_filter.mpr ⟨hS' hs,hr⟩⟩
        · exact fun hr => nhq (Finset.mem_filter.mpr ⟨hp,m,hm,hr⟩)
      · have doub : v ∈ Double := by
          by_contra hd
          have he : i = 2 := by simpa [use,vf,sinkColors,hd] using hu
          exact hi he
        obtain ⟨hvz,hnb⟩ := Finset.mem_sdiff.mp doub
        exact ⟨fun hr => hnb (Finset.mem_biUnion.mpr ⟨m,hm,Finset.mem_filter.mpr ⟨hS' hs,hr⟩⟩),
          conflict_zero (Finset.mem_filter.mp hvz).2 m⟩
    have src := sourced_rows (g:=g) (fun _ hv => low _ (hS' (memClass hv).1)) markers
      (dis.mono_right (fun _ hv => hS' (memClass hv).1)) sep
    exact (cohere i).1 ▸ hJ _ (cohere i).2 src
  have usedSize (v : Rows G d) (hv : v ∈ S') : (use v).card = 1 + (if v ∈ Double then 1 else 0) := by
    by_cases hd : v ∈ Double
    · have hvf : v ∉ Free := fun hf => (Finset.mem_sdiff.mp (hFree hf)).2 (Finset.mem_sdiff.mp hd).1
      simp [use,hvf,sinkColors,hd]
    · by_cases hvf : v ∈ Free <;> simp [use,hvf,sinkColors,hd]
  have doubleSub : Double ⊆ S' := Finset.sdiff_subset.trans hZS'
  have pairCount : ∑ i : Fin 3, (One i).card = S'.card + Double.card := by
    calc
      _ = ∑ v ∈ S', (use v).card := by
        simp only [One, Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        rw [← Finset.sum_filter]
        simp
      _ = _ := by
        rw [Finset.sum_congr rfl usedSize,Finset.sum_add_distrib,←Finset.sum_filter]
        have eq : (S'.filter (fun v => v ∈ Double)) = Double := by
          ext v
          exact Finset.mem_filter.trans ⟨And.right,fun hv => ⟨doubleSub hv,hv⟩⟩
        simp [eq]
  have whole : S'.card + Double.card ≤ K+2*J := by
    have eu : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
    rw [←pairCount,eu]
    simp only [Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1,2} : Finset (Fin 3))),
      Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),Finset.sum_singleton]
    have b0 := boundJ (i:=0) (by decide)
    have b1 := boundJ (i:=1) (by decide)
    have b2 := boundK 2
    omega
  have cover : Bad.card ≤ ∑ v ∈ M, price v := Finset.card_biUnion_le.trans (Finset.sum_le_sum priceBound)
  have retained : S'.card = S.card-Removed.card := Finset.card_sdiff_of_subset removeSub
  have dup : Double.card = Z.card-(Bad ∩ Z).card := by rw [Finset.card_sdiff, Finset.inter_comm]
  have splitBad : Removed.card + (Bad ∩ Z).card = Bad.card := Finset.card_sdiff_add_card_inter _ _
  have hRm := Finset.card_le_card removeSub
  have hZB : (Bad ∩ Z).card ≤ Z.card := Finset.card_le_card Finset.inter_subset_right
  change S.card + Z.card ≤ _
  omega

end Lean214.Paired144

-- Source module: Numeric144ClusterRefined
namespace Lean214.Numeric144.Refined
open Numeric

theorem mem_headOptions {p : PairedFees} {h : ClusterHead} (hh : h.Fits p) :
    h ∈ headOptions p h.code := by
  rcases h with ⟨code,d,e0,e1⟩
  have hq : d ≤ p.q + 1 := hh.2.1
  have h0 : e0 ≤ e1 := hh.2.2.1
  have h1 : e1 ≤ d := hh.2.2.2.1.trans (Nat.sub_le _ _)
  apply List.mem_flatMap.mpr
  refine ⟨d,List.mem_range.mpr (by omega), List.mem_flatMap.mpr ?_⟩
  refine ⟨e0,List.mem_range.mpr (by omega), List.mem_filterMap.mpr ?_⟩
  exact ⟨e1,List.mem_range.mpr (by omega),if_pos hh⟩

private theorem mem_combinations {α β : Type} (f : α → β) (options : β → List α)
    (xs : List α) (hh : ∀ x ∈ xs, x ∈ options (f x)) :
    xs ∈ combinations (xs.map (options ∘ f)) := by
  induction xs with
  | nil => simp [combinations]
  | cons x xs ih =>
    simp only [List.map_cons,combinations,List.mem_flatMap]
    exact ⟨x,hh x (by simp),List.mem_map.mpr ⟨xs,ih (fun v hv => hh v (by simp [hv])),rfl⟩⟩

theorem mem_clusterOptions (p : PairedFees) (groups : List (List ClusterHead))
    (fit : ∀ g ∈ groups, ∀ h ∈ g, h.Fits p) :
    groups ∈ clusterOptions p (groups.map (List.map ClusterHead.code)) := by
  unfold clusterOptions
  rw [List.map_map]
  exact mem_combinations _ _ _ (fun group hg => by
    simpa only [List.map_map] using
      mem_combinations ClusterHead.code (headOptions p) group (fun h hh => mem_headOptions (fit group hg h hh)))

private theorem le_foldl_min {α : Type} (xs : List α) (f : α → Nat) (b z : Nat)
    (hb : z ≤ b) (hf : ∀ x ∈ xs, z ≤ f x) :
    z ≤ xs.foldl (fun b x => min b (f x)) b := by
  induction xs generalizing b with
  | nil => exact hb
  | cons x xs ih =>
    exact ih _ (le_min hb (hf x (by simp))) (fun y hy => hf y (by simp [hy]))

theorem clusterOK_bound (p : PairedFees) (convOne bound : Nat) (hc : clusterOK p convOne bound = true)
    (groups : List (List ClusterHead)) (z t : Nat)
    (shape : groups.map (List.map ClusterHead.code) ∈ ([] : List (List Nat)) :: clusterShapes p.q)
    (fit : ∀ g ∈ groups, ∀ h ∈ g, h.Fits p)
    (zero : z + zeroHeads groups ≤ p.K)
    (one : p.q = 1 → t + z + zeroHeads groups + oneHeads groups ≤ 3*p.K)
    (marked : ∀ m ∈ markCosts groups, z ≤ p.cap m.1 + m.2)
    (markedOne : p.q = 1 → ∀ m ∈ markOneCosts groups, t+z ≤ p.K + 2*p.cap m.1 + m.2)
    (hq : p.q ≤ 1) :
    (groups.flatten.map (highCost p convOne)).sum +
      (if p.q = 0 then z*p.low 0 else z*p.weight 0+t*p.weight 1) ≤ bound := by
  have h := List.all_eq_true.mp hc _ shape
  have checked := of_decide_eq_true (List.all_eq_true.mp h groups (mem_clusterOptions p groups fit))
  have hz : z ≤ zeroCap p groups := le_foldl_min _ _ _ _ (by omega) marked
  have low := le_maxN (lowCost p groups) (show z < zeroCap p groups+1 by omega)
  have hLow : (if p.q = 0 then z*p.low 0 else z*p.weight 0+t*p.weight 1) ≤ lowCost p groups z := by
    by_cases he : p.q = 0
    · simp [lowCost,he]
    · have ho : p.q = 1 := by omega
      have hBudget : t+z ≤ jointCap p groups :=
        le_foldl_min _ _ _ _ (by have := one ho; omega) (markedOne ho)
      simp only [lowCost, he, if_false]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  exact (Nat.add_le_add_left (hLow.trans low) _).trans checked

end Lean214.Numeric144.Refined

-- Source module: Paired144TierAggregate
/-! Summation by parts turns cumulative population bounds into fee bounds. -/
namespace Lean214.Paired144
open scoped BigOperators

section Aggregation
variable {V : Type*}

def tierWeight (lo : Nat → Nat) (r : Nat) : Nat := lo r-lo (r+1)

def tierPopulation (S : Finset V) (grade : V → Nat) (r : Nat) : Nat :=
  (S.filter (fun v => grade v ≤ r)).card

private theorem telescope_weights (lo : Nat → Nat) (q d : Nat) (hd : d ≤ q)
    (hmono : ∀ i ≤ q, lo (i+1) ≤ lo i) (hzero : lo (q+1) = 0) :
    (∑ r ∈ Finset.range (q+1), if d ≤ r then tierWeight lo r else 0) = lo d := by
  rw [←Finset.sum_filter]
  have hf : ((Finset.range (q+1)).filter (fun r => d ≤ r)) = Finset.Ico d (q+1) := by
    ext r
    simp [and_comm]
  rw [hf]
  have he : (∑ i ∈ Finset.Ico d (q+1), (tierWeight lo i : Int)) =
      ∑ i ∈ Finset.Ico d (q+1), ((-((lo (i+1) : Nat) : Int)) - (-(lo i : Int))) := by
    apply Finset.sum_congr rfl
    intro i hi
    unfold tierWeight
    rw [Int.ofNat_sub (hmono i (by have := (Finset.mem_Ico.mp hi).2; omega))]
    omega
  have htel := Finset.sum_Ico_sub (fun i => -(lo i : Int)) (show d ≤ q+1 by omega)
  rw [htel, hzero] at he
  have he' : (∑ i ∈ Finset.Ico d (q+1), (tierWeight lo i : Int)) = (lo d : Int) := by
    simpa using he
  exact_mod_cast he' 

theorem tier_cost (S : Finset V) (grade : V → Nat) (q : Nat) (lo : Nat → Nat)
    (hgrade : ∀ v∈S, grade v ≤ q)
    (hmono : ∀ i ≤ q, lo (i+1) ≤ lo i) (hzero : lo (q+1) = 0) :
    (∑ v ∈ S, lo (grade v)) =
      ∑ r ∈ Finset.range (q+1), tierPopulation S grade r * tierWeight lo r := by
  calc
    _ = ∑ v ∈ S, ∑ r ∈ Finset.range (q+1), if grade v ≤ r then tierWeight lo r else 0 :=
      Finset.sum_congr rfl fun v hv => (telescope_weights lo q (grade v) (hgrade v hv) hmono hzero).symm
    _ = ∑ r ∈ Finset.range (q+1), ∑ v ∈ S, if grade v ≤ r then tierWeight lo r else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      rw [←Finset.sum_filter]
      simp [tierPopulation]

private theorem split_first (q : Nat) (f : Nat → Nat) :
    (∑ r ∈ Finset.range (q+1), f r) = f 0 + ∑ r ∈ Finset.Ico 1 (q+1), f r := by
  have h : Finset.range (q+1) = insert 0 (Finset.Ico 1 (q+1)) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [h, Finset.sum_insert (by simp)]

private theorem split_second (q : Nat) (hq : 1 ≤ q) (f : Nat → Nat) :
    (∑ r ∈ Finset.range (q+1), f r) =
      f 0 + f 1 + ∑ r ∈ Finset.Ico 2 (q+1), f r := by
  have h : Finset.Ico 1 (q+1) = insert 1 (Finset.Ico 2 (q+1)) := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [split_first, h, Finset.sum_insert (by simp), Nat.add_assoc]

private theorem guarded_fee_split (r e ext conv : Nat) (he : e ≤ r) (hc : conv ≤ ext) :
    (r-e)*ext + e*conv + e*(ext-conv) = r*ext := by
  rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le hc, ← Nat.add_mul,
    Nat.sub_add_cancel he]

private theorem marked_positive (S H G : Finset V) (grade : V → Nat) (q K J ext conv : Nat)
    (lo : Nat → Nat) (res rep high : V → Nat) (save : Nat → V → Nat)
    (hgrade : ∀ v∈S, grade v ≤ q)
    (hmono : ∀ i ≤ q, lo (i+1) ≤ lo i) (hz : lo (q+1) = 0)
    (hcap : ∀ t, 1 ≤ t → t ≤ q →
      tierPopulation S grade t + ∑ v∈H, save t v ≤ (2*t+1)*K)
    (he : ∀ v∈G, rep v ≤ res v)
    (hjoint : ∀ v∈G, tierPopulation S grade 0 ≤ J+rep v)
    (hc : conv ≤ ext) :
    (((∑ v∈S, lo (grade v)) + ∑ v∈H, high v) +
      ∑ v∈G, ((res v-rep v)*ext+rep v*conv) : Nat) +
      ((∑ r ∈ Finset.Ico 1 (q+1), (∑ v∈H, save r v)*tierWeight lo r) +
        G.card*(tierPopulation S grade 0-J)*(ext-conv)) ≤
      (((∑ v∈H, high v) + ∑ v∈G, res v*ext) +
        tierPopulation S grade 0 * tierWeight lo 0) +
        ∑ r ∈ Finset.Ico 1 (q+1), ((2*r+1)*K)*tierWeight lo r := by
  have hl : (∑ v∈S, lo (grade v)) +
      (∑ r ∈ Finset.Ico 1 (q+1), (∑ v∈H, save r v)*tierWeight lo r) ≤
      tierPopulation S grade 0 * tierWeight lo 0 +
        ∑ r ∈ Finset.Ico 1 (q+1), ((2*r+1)*K)*tierWeight lo r := by
    rw [tier_cost S grade q lo hgrade hmono hz, split_first]
    rw [Nat.add_assoc, ←Finset.sum_add_distrib]
    apply Nat.add_le_add_left
    apply Finset.sum_le_sum
    intro r hr
    obtain ⟨hr1, hrq⟩ := Finset.mem_Ico.mp hr
    rw [←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (hcap r hr1 (by omega))
  have hg : (∑ v∈G, ((res v-rep v)*ext+rep v*conv)) +
      G.card*(tierPopulation S grade 0-J)*(ext-conv) ≤ ∑ v∈G, res v*ext := by
    have hLower : G.card*(tierPopulation S grade 0-J)*(ext-conv) ≤
        ∑ v∈G, rep v*(ext-conv) := by
      have hconst : (∑ _ ∈ G, (tierPopulation S grade 0-J)*(ext-conv)) =
          G.card*(tierPopulation S grade 0-J)*(ext-conv) := by
        simp [Nat.mul_assoc]
      rw [←hconst]
      apply Finset.sum_le_sum
      intro v hv
      apply Nat.mul_le_mul_right
      have := hjoint v hv
      omega
    apply (Nat.add_le_add_left hLower _).trans
    rw [←Finset.sum_add_distrib]
    exact le_of_eq (Finset.sum_congr rfl (fun v hv => guarded_fee_split _ _ _ _ (he v hv) hc))
  omega

/- The marked estimate when at least one high row is present. The expression is
signed because each marked row saves low population from the capacity budget. -/
theorem marked_tier_bill (S H G : Finset V) (grade : V → Nat) (q K J ext conv : Nat)
    (lo : Nat → Nat) (res rep high : V → Nat) (save : Nat → V → Nat)
    (hgrade : ∀ v∈S, grade v ≤ q)
    (hmono : ∀ i ≤ q, lo (i+1) ≤ lo i) (hz : lo (q+1) = 0)
    (hcap : ∀ t, 1 ≤ t → t ≤ q →
      tierPopulation S grade t + ∑ v∈H, save t v ≤ (2*t+1)*K)
    (he : ∀ v∈G, rep v ≤ res v)
    (hjoint : ∀ v∈G, tierPopulation S grade 0 ≤ J+rep v)
    (hc : conv ≤ ext) :
    (((∑ v∈S, lo (grade v)) + ∑ v∈H, high v) +
      ∑ v∈G, ((res v-rep v)*ext+rep v*conv) : Nat) ≤
      (↑(∑ v∈H, high v) : Int) + ↑(∑ v∈G, res v*ext) +
      (tierPopulation S grade 0 * tierWeight lo 0 : Nat) +
      (∑ r ∈ Finset.Ico 1 (q+1), (((2*r+1)*K : Nat) : Int) * (tierWeight lo r : Int)) -
      (∑ v∈H, ∑ r ∈ Finset.Ico 1 (q+1), (save r v : Int) * (tierWeight lo r : Int)) -
      (G.card*(tierPopulation S grade 0-J)*(ext-conv) : Nat) := by
  have hp := marked_positive S H G grade q K J ext conv lo res rep high save
    hgrade hmono hz hcap he hjoint hc
  have hp' :
      (↑((((∑ v∈S, lo (grade v)) + ∑ v∈H, high v) +
        ∑ v∈G, ((res v-rep v)*ext+rep v*conv)) +
        ((∑ r ∈ Finset.Ico 1 (q+1), (∑ v∈H, save r v)*tierWeight lo r) +
          G.card*(tierPopulation S grade 0-J)*(ext-conv))) : Int) ≤
      ↑((((∑ v∈H, high v) + ∑ v∈G, res v*ext) +
        tierPopulation S grade 0 * tierWeight lo 0) +
        ∑ r ∈ Finset.Ico 1 (q+1), ((2*r+1)*K)*tierWeight lo r) := Int.ofNat_le.mpr hp
  push_cast at hp' ⊢
  have hsum :
      (∑ r ∈ Finset.Ico 1 (q+1), (∑ v∈H, (save r v : Int))*(tierWeight lo r : Int)) =
      (∑ v∈H, ∑ r ∈ Finset.Ico 1 (q+1), (save r v : Int) * (tierWeight lo r : Int)) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hsum] at hp'
  omega

/- The two lowest cumulative tiers share the three-color budget when there
are no marked rows. -/
theorem empty_tier_bill (S : Finset V) (grade : V → Nat) (q K : Nat) (lo : Nat → Nat)
    (hq : 1 ≤ q)
    (hgrade : ∀ v∈S, grade v ≤ q)
    (hmono : ∀ i ≤ q, lo (i+1) ≤ lo i) (hz : lo (q+1) = 0)
    (hcap : ∀ r ≤ q, tierPopulation S grade r ≤ (2*r+1)*K)
    (hjoint : tierPopulation S grade 0 + tierPopulation S grade 1 ≤ 3*K) :
    (∑ v∈S, lo (grade v)) ≤
      (∑ r ∈ Finset.range (q+1), ((2*r+1)*K)*tierWeight lo r) -
        K*min (tierWeight lo 0) (tierWeight lo 1) := by
  let A := tierPopulation S grade 0
  let B := tierPopulation S grade 1
  let w := tierWeight lo 0
  let u := tierWeight lo 1
  have hA : A ≤ K := by simpa [A] using hcap 0 (Nat.zero_le _)
  have hB : B ≤ 3*K := by simpa [B] using hcap 1 hq
  have hAB : K ≤ (K-A)+(3*K-B) := by
    change A+B ≤ 3*K at hjoint
    omega
  have hweights : A*w+B*u + K*min w u ≤ K*w+(3*K)*u := by
    calc
      _ ≤ A*w+B*u + (((K-A)+(3*K-B))*min w u) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hAB) _
      _ = A*w+B*u + ((K-A)*min w u+(3*K-B)*min w u) := by rw [Nat.add_mul]
      _ ≤ A*w+B*u + ((K-A)*w+(3*K-B)*u) :=
        Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left _ (min_le_left w u))
          (Nat.mul_le_mul_left _ (min_le_right w u))) _
      _ = (A+(K-A))*w + (B+(3*K-B))*u := by simp [Nat.add_mul]; ac_rfl
      _ = _ := by rw [Nat.add_sub_of_le hA, Nat.add_sub_of_le hB]
  rw [tier_cost S grade q lo hgrade hmono hz]
  rw [split_second q hq,split_second q hq]
  simp only [Nat.mul_zero, Nat.zero_add, Nat.one_mul, Nat.mul_one]
  change A*w+B*u + _ ≤ K*w+(3*K)*u + _ - K*min w u
  have ht : (∑ r ∈ Finset.Ico 2 (q+1), tierPopulation S grade r * tierWeight lo r) ≤
      ∑ r ∈ Finset.Ico 2 (q+1), ((2*r+1)*K)*tierWeight lo r := by
    apply Finset.sum_le_sum
    intro r hr
    exact Nat.mul_le_mul_right _ (hcap r (by have := (Finset.mem_Ico.mp hr).2; omega))
  omega

end Aggregation
end Lean214.Paired144

-- Source module: Numeric144PairedData
namespace Lean214.Numeric144

end Lean214.Numeric144

-- Source module: Paired144ClusterGainRefined
namespace Lean214.Paired144
open Numeric Numeric144 Graph144 Transfer
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

section Lift

variable {G d : Nat} [NeZero G] (g : Signed G) {I : Type} [Fintype I] [DecidableEq I]
  (t : Nat) (i j : Fin 10) (rank : (I → Bool) → Nat) (input : Rows G d → Bool → I → Bool)

local notation "A" => arena (d:=d) g
local notation "E" => entries t
local notation "R" => (fun i => Entry.toRowSpec (entries t i))
local notation "X" => (fun v b => rank (input v b))
local notation "Y" => (postAt rank input)
local notation "U" => up t
local notation "D" => down t

noncomputable def refinedClusterHead (code : Rows G d → Nat) (v : Rows G d) : Refined.ClusterHead :=
  let d := failCount A (R j) X v
  ⟨code v, d,
    if headGuard (code v) then (convertedTier g X (R j) true 0 v).card else d - headDegree (code v),
    if headGuard (code v) then (convertedTier g X (R j) true 1 v).card else d - headDegree (code v)⟩

/- The cluster certificate is used via a physical row presentation of its
bounded table of high-row configurations. -/
theorem refined_cluster_gain_count (C : Nat) (child : BoundsProfile 10 rank (fun i j => C*U i j) (fun i j => C*D i j))
    (height : ∀ z, rank z ≤ 10) (ordered : OrderedEntries (R i) (R j))
    (weak : Regular (R i)) (strong : Regular (R j)) (nested : LevelsNested A R)
    (start : gateRank A R X < i.val+1) (hq : (E j).quota ≤ 1)
    (hK : ∀ S, g.coherent S → S.card ≤ pack t)
    {fee : Bool → Nat → Nat → Option Nat} (chk_fee : highChargeOK t i j fee = true)
    (lowMono : lowFee U (E j) 1 ≤ lowFee U (E j) 0)
    (hSrc : ∀ (M : Finset (ZMod G)) S, M.card ≤ 3 → g.coherent S → g.sourced M S →
      S.card ≤ (pairedFees t i j fee).cap M.card)
    {amount : Nat} (chk : Refined.clusterOK (pairedFees t i j fee) (Refined.convertedOneFee t j) amount = true)
    (blocks : List (List (Rows G d))) (code : Rows G d → Nat)
    (apart : blocks.Pairwise (fun a b => ∀ v ∈ a, ∀ w ∈ b, rowGroup v ≠ rowGroup w))
    (listed : blocks.flatten.Perm (highCandidates A X (R j)).toList)
    (shape : blocks.map (List.map code) ∈ ([] : List (List Nat)) :: clusterShapes (E j).quota)
    (code_correct : ∀ v ∈ highCandidates A X (R j),
      headGuard (code v) = guardBit (guardCandidates A X (R j)) v ∧
      headDegree (code v) = (paidSlots g X (R j) true v).card ∧
      (hitSockets A X (paidSlots g X (R j) true) (R j) v).card ≤ headHits (code v)) :
    (parentRises A R Y j).card ≤ C*amount := by
  classical
  let q := (E j).quota
  let H := highCandidates A X (R j)
  let B := guardCandidates A X (R j)
  let L := lowCandidates A X (R j)
  let P := fun r => lowPrefix g X (R j) r
  let f := failCount A (R j) X
  let T := fun v => (convertedTier g X (R j) true 0 v).card
  let T1 := fun v => (convertedTier g X (R j) true 1 v).card
  let conv1 := Refined.convertedOneFee t j
  let o := fun v => (paidSlots g X (R j) true v).card
  let fees := pairedFees t i j fee
  let mk := refinedClusterHead g t j rank input code
  let groups := blocks.map (List.map mk)
  let charge := fun b d h => (fee b d h).getD 0
  let hit := fun v => headHits (code v)
  have hB : B ⊆ H := guard_subset_high g X (R j) strong
  have raw := raw_cluster_cost g E rank input U D C child height i j hit charge weak strong ordered
    nested start (highChargeOK_plain chk_fee) (fun v hv => ⟨(code_correct v hv).2.2, Nat.mod_lt _ (by decide)⟩)
  have lower01 (v : Rows G d) : T v ≤ T1 v :=
    Finset.card_le_card (convertedTier_mono g X (R j) true (by decide : (0 : Nat) ≤ 1) v)
  have res1 (v : Rows G d) : T1 v ≤ f v-o v := convertedTier_bound g X (R j) true 1 v
  have he (v : Rows G d) (hv : v ∈ H) : T v ≤ (mk v).converted := by
    unfold mk refinedClusterHead
    simp only
    split
    · exact le_rfl
    · rw [(code_correct v hv).2.1]
      exact (lower01 v).trans (res1 v)
  have he1 (v : Rows G d) (hv : v ∈ H) : T1 v ≤ (mk v).convertedOne := by
    unfold mk refinedClusterHead
    simp only
    split
    · exact le_rfl
    · rw [(code_correct v hv).2.1]
      exact res1 v
  have flat : groups.flatten = blocks.flatten.map mk := by simp [groups, ← List.map_flatten]
  have perm : groups.flatten.Perm (H.toList.map mk) := by rw [flat]; exact listed.map mk
  have fit : ∀ g0 ∈ groups, ∀ h ∈ g0, h.Fits fees := by
    intro grp hgrp h hh
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hgrp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hh
    have hH : v ∈ H := by
      apply Finset.mem_toList.mp
      exact listed.subset (List.mem_flatten.mpr ⟨b,hb,hv⟩)
    obtain ⟨gb,deg,_⟩ := code_correct v hH
    have count := high_grade g X (R j) hH
    change f v ≤ q + (if v ∈ B then 1 else 0) at count
    have dBound : f v ≤ q+1 := by split at count <;> omega
    have supported := raw.1 v hH
    have some := highChargeOK_present chk_fee (b:=headGuard (code v)) dBound
      (show hit v < 3 from Nat.mod_lt _ (by decide)) (by simpa only [gb] using supported)
    refine ⟨(by simpa [mk,refinedClusterHead,deg] using paid_card_le_fail g X (R j) true v),
      dBound,?_,?_,?_,?_,some⟩
    · change (if headGuard (code v) then T v else f v - headDegree (code v)) ≤
        (if headGuard (code v) then T1 v else f v - headDegree (code v))
      split
      · exact lower01 v
      · exact le_rfl
    · unfold Refined.ClusterHead.residual mk refinedClusterHead
      simp only
      rw [deg]
      split
      · exact res1 v
      · exact le_rfl
    · intro hfalse
      change headGuard (code v) = false at hfalse
      simp [mk,refinedClusterHead,Refined.ClusterHead.residual,hfalse]
    · intro hzero
      change q = 0 at hzero
      have eq : T1 v = T v := congrArg Finset.card (convertedTier_one_eq_zero g X (R j) true hzero v)
      change (if headGuard (code v) then T1 v else f v - headDegree (code v)) =
        (if headGuard (code v) then T v else f v - headDegree (code v))
      rw [eq]
  have smap : groups.map (List.map Refined.ClusterHead.code) = blocks.map (List.map code) := by
    simp [groups,List.map_map,Function.comp_def,mk,refinedClusterHead]
  have pop (can : Nat → Bool) :
      (groups.flatten.filter (fun h => can h.failures)).length = (H.filter fun v => can (f v)).card := by
    have p1 := (perm.filter (fun h => can h.failures)).length_eq
    rw [p1, List.filter_map, List.length_map]
    have hp : (H.toList.filter (fun v => can (f v))).Perm (H.filter fun v => can (f v)).toList := by
      apply (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _) (Finset.nodup_toList _)).mpr
      intro v
      simp
    simpa [mk,refinedClusterHead,f,Function.comp_def] using hp.length_eq
  have zEq : Refined.zeroHeads groups = (H.filter fun v => f v = 0).card := by
    simpa [Refined.zeroHeads] using pop (fun x => decide (x = 0))
  have oEq : Refined.oneHeads groups = (H.filter fun v => f v ≤ 1).card := by
    simpa [Refined.oneHeads] using pop (fun x => decide (x ≤ 1))
  have mark : ∀ m ∈ Refined.markCosts groups, (P 0).card ≤ fees.cap m.1 + m.2 := by
    intro m hm
    have hm' : m ∈ Numeric144.markCosts
        (blocks.map (List.map (Refined.project Refined.ClusterHead.converted ∘ mk))) := by
      simpa only [Refined.markCosts,groups,List.map_map,Function.comp_def] using hm
    obtain ⟨M,hMH,inj,hc,small,hcost⟩ := cluster_marks_lift rowGroup
      (Refined.project Refined.ClusterHead.converted ∘ mk) blocks apart hm' 
    have hsub : M ⊆ H := fun v hv => Finset.mem_toList.mp (listed.subset (hMH v hv))
    have sz : (M.image rowGroup).card = m.1 := (Finset.card_image_of_injOn inj).trans hc
    have bound := low_marked_pack g X (R j) true hsub strong (fees.cap m.1) (fun S coh src => by
      have h := hSrc (M.image rowGroup) S (by omega) coh src
      rwa [sz] at h)
    apply bound.trans
    rw [← hcost]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun v hv => he v (hsub hv)) _
  have mark1 : ∀ m ∈ Refined.markOneCosts groups, (P 1).card+(P 0).card ≤ fees.K + 2*fees.cap m.1 + m.2 := by
    intro m hm
    have hm' : m ∈ Numeric144.markCosts
        (blocks.map (List.map (Refined.project Refined.ClusterHead.convertedOne ∘ mk))) := by
      simpa only [Refined.markOneCosts,groups,List.map_map,Function.comp_def] using hm
    obtain ⟨M,hMH,inj,hc,small,hcost⟩ := cluster_marks_lift rowGroup
      (Refined.project Refined.ClusterHead.convertedOne ∘ mk) blocks apart hm'
    have hsub : M ⊆ H := fun v hv => Finset.mem_toList.mp (listed.subset (hMH v hv))
    have sz : (M.image rowGroup).card = m.1 := (Finset.card_image_of_injOn inj).trans hc
    have bound := marked_joint_pack (g:=g) (x:=X) (c:=R j) (S:=P 1) (M:=M)
      fees.K (fees.cap m.1) hK (fun S coh src => by
        have h := hSrc (M.image rowGroup) S (by omega) coh src
        rwa [sz] at h) ((low_prefix_disjoint g X (R j) 1).symm.mono_left hsub)
      (fun v hv => prefix_active g X (R j) strong hv) (fun v hv => high_full g X (R j) (hsub hv))
      (fun v hv => (Finset.mem_filter.mp hv).2) T1
      (fun v _ => convertedTier_conflict_le g X (R j) true 1 v)
    have eq : ((P 1).filter fun v => f v = 0) = P 0 := by
      ext v
      simp only [P,lowPrefix,Finset.mem_filter, Nat.le_zero]
      constructor
      · exact fun h => ⟨h.1.1,h.2⟩
      · exact fun h => ⟨⟨h.1,by have := h.2; omega⟩,h.2⟩
    change (P 1).card + ((P 1).filter fun v => f v = 0).card ≤ _ at bound
    rw [eq] at bound
    apply bound.trans
    rw [←hcost]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun v hv => he1 v (hsub hv)) _
  have rg : ∀ v ∈ L, f v ≤ q := fun v hv => (Finset.mem_filter.mp hv).2.1.1
  have mono : ∀ n ≤ q, fees.low (n+1) ≤ fees.low n := by
    intro n hn
    by_cases he : n = 0
    · subst n
      exact lowMono
    · have hn1 : n = q := by omega
      have hz : q < n+1 := by omega
      change lowFee U (E j) (n+1) ≤ _
      simp [lowFee,show ¬ n+1 ≤ (E j).quota from by change ¬ n+1 ≤ q; omega]
  have hz : fees.low (q+1) = 0 := by
    change lowFee U (E j) ((E j).quota+1) = 0
    simp [lowFee]
  have lowbill : (∑ v ∈ L, fees.low (f v)) =
      if q = 0 then (P 0).card * fees.low 0 else
        (P 0).card * fees.weight 0 + (P 1).card * fees.weight 1 := by
    have h := tier_cost L f q fees.low rg mono hz
    have eq (n : Nat) : tierPopulation L f n = (P n).card := rfl
    rw [h]
    by_cases q0 : q = 0
    · have h1 : fees.low 1 = 0 := by rwa [q0] at hz
      simp [q0, tierWeight,eq,h1]
    · have q1 : q = 1 := by omega
      have ee : Finset.range 2 = {0,1} := by decide
      rw [q1,if_neg (by decide : (1:Nat) ≠ 0)]
      change (∑ r ∈ Finset.range 2, tierPopulation L f r * tierWeight fees.low r) = _
      simp [ee,eq,PairedFees.weight,tierWeight]
  let resFee (v : Rows G d) := ((f v - o v - T1 v) * fees.external +
    (T1 v - T v) * conv1 + T v * fees.converted)
  have hiBill : (groups.flatten.map (Refined.highCost fees conv1)).sum =
      (∑ v ∈ H, charge (guardBit B v) (f v) (hit v)) +
      (∑ v ∈ B, resFee v) := by
    rw [((perm.map (Refined.highCost fees conv1)).sum_eq),List.map_map]
    change (List.map (Refined.highCost fees conv1 ∘ mk) H.toList).sum = _
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList, ← Finset.sum_eq_multiset_sum]
    have aux : (∑ v ∈ H, Refined.highCost fees conv1 (mk v)) = ∑ v ∈ H, (charge (guardBit B v) (f v) (hit v) +
        (if v ∈ B then resFee v else 0)) := by
      apply Finset.sum_congr rfl
      intro v hv
      obtain ⟨gb,de,_⟩ := code_correct v hv
      change headGuard (code v) = guardBit B v at gb
      by_cases hg : v ∈ B
      · have ht : headGuard (code v) = true := gb.trans (by simp [guardBit,hg])
        have eq : Refined.highCost fees conv1 (mk v) = charge (headGuard (code v)) (f v) (hit v) + resFee v := by
          simp only [Refined.highCost,mk,refinedClusterHead,Refined.ClusterHead.residual,ht,if_true,de,fees,pairedFees,charge,hit,f,o,T,T1,resFee]
        rw [eq, gb, if_pos hg]
      · have ht : headGuard (code v) = false := gb.trans (by simp [guardBit,hg])
        have eq : Refined.highCost fees conv1 (mk v) = charge (headGuard (code v)) (f v) (hit v) := by
          simp only [Refined.highCost,mk,refinedClusterHead,Refined.ClusterHead.residual,ht,Bool.false_eq_true,if_false,fees,pairedFees,charge,hit,Nat.add_zero,f]
        rw [eq, gb, if_neg hg]
        simp only [Nat.add_zero]
    change (∑ v ∈ H, Refined.highCost fees conv1 (mk v)) = _
    rw [aux,Finset.sum_add_distrib, ←Finset.sum_filter]
    have ff : (H.filter fun v => v ∈ B) = B := by
      ext v
      exact Finset.mem_filter.trans ⟨And.right,fun hb => ⟨hB hb,hb⟩⟩
    rw [ff]
  have cost := Refined.clusterOK_bound fees conv1 amount chk groups (P 0).card (P 1).card
    (by rw [smap]; exact shape) fit (by rw [zEq]; exact low_zero_pack g X (R j) _ strong hK)
    (fun _ => by
      rw [zEq,oEq]
      have h := low_one_pack g X (R j) _ strong hK
      change (P 1).card + (P 0).card + (H.filter fun v => f v ≤ 1).card +
        (H.filter fun v => f v = 0).card ≤ 3*fees.K at h
      omega) mark (fun _ => mark1) hq
  rw [show fees.q = q from rfl, hiBill, ←lowbill] at cost
  apply raw.2.trans
  apply Nat.mul_le_mul_left
  change (∑ v ∈ L, fees.low (f v)) + (∑ v ∈ H, charge (guardBit B v) (f v) (hit v)) +
    (∑ v ∈ B, resFee v) ≤ amount
  omega

end Lift

end Lean214.Paired144

-- Source module: Paired144ClusterShape
namespace Lean214.Paired144

open scoped BigOperators

namespace ClusterShape

abbrev Pair (n : Nat) := {p : Fin n × Fin n // p.1 < p.2}

def arc {n : Nat} (a : Pair n → Bool) (u v : Fin n) : Bool :=
  if h : u < v then a ⟨(u,v),h⟩ else
  if h : v < u then !(a ⟨(v,u),h⟩) else false

def validGroups {n : Nat} (g : Fin n → Fin n) : Prop :=
  ∀ i : Fin n, g i ≤ i ∧ g (g i) = g i

instance {n : Nat} (g : Fin n → Fin n) : Decidable (validGroups g) :=
  inferInstanceAs (Decidable (∀ i : Fin n, g i ≤ i ∧ g (g i) = g i))

def validArcs {n : Nat} (g : Fin n → Fin n) (a : Pair n → Bool) : Prop :=
  ∀ i j : Fin n, g i ≠ g j → arc a i j = arc a (g i) (g j)

instance {n : Nat} (g : Fin n → Fin n) (a : Pair n → Bool) : Decidable (validArcs g a) :=
  inferInstanceAs (Decidable (∀ i j : Fin n, g i ≠ g j → arc a i j = arc a (g i) (g j)))

def degree {n : Nat} (g : Fin n → Fin n) (a : Pair n → Bool) (i : Fin n) : Nat :=
  ∑ j : Fin n, if arc a i j then (if g i = g j then 2 else 1) else 0

def incoming {n : Nat} (a : Pair n → Bool) (guard : Fin n → Bool) (i : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter fun j => guard j = true ∧ arc a j i = true

def hits {n : Nat} (g : Fin n → Fin n) (a : Pair n → Bool)
    (guard : Fin n → Bool) (i : Fin n) : Nat :=
  if g i ∈ (incoming a guard i).image g then 2
  else min 2 ((incoming a guard i).image g).card

def validDegrees {n : Nat} (q : Nat) (g : Fin n → Fin n) (a : Pair n → Bool)
    (guard : Fin n → Bool) : Prop :=
  ∀ i : Fin n, degree g a i ≤ q + if guard i then 1 else 0

instance {n : Nat} (q : Nat) (g : Fin n → Fin n) (a : Pair n → Bool)
    (guard : Fin n → Bool) : Decidable (validDegrees q g a guard) :=
  inferInstanceAs (Decidable (∀ i : Fin n, degree g a i ≤ q + if guard i then 1 else 0))

def token {n : Nat} (g : Fin n → Fin n) (a : Pair n → Bool)
    (guard : Fin n → Bool) (i : Fin n) : Nat :=
  3 * degree g a i + hits g a guard i + if guard i then 0 else 15

def orderedInsert {α : Type} (le : α → α → Bool) (v : α) : List α → List α
  | [] => [v]
  | w :: more => if le v w then v :: w :: more else w :: orderedInsert le v more

def sort {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | v :: rest => orderedInsert le v (sort le rest)

theorem orderedInsert_perm {α : Type} (le : α → α → Bool) (v : α) (l : List α) :
    (orderedInsert le v l).Perm (v :: l) := by
  induction l with
  | nil => simp [orderedInsert]
  | cons w rest ih =>
    unfold orderedInsert
    split
    · rfl
    · exact (List.Perm.cons _ ih).trans (List.Perm.swap _ _ _)

theorem sort_perm {α : Type} (le : α → α → Bool) (l : List α) :
    (sort le l).Perm l := by
  induction l with
  | nil => simp [sort]
  | cons v rest ih => exact (orderedInsert_perm le v _).trans (List.Perm.cons _ ih)

theorem map_orderedInsert {α β : Type} (f : α → β) (cmp : β → β → Bool)
    (v : α) (l : List α) :
    (orderedInsert (fun x y => cmp (f x) (f y)) v l).map f =
      orderedInsert cmp (f v) (l.map f) := by
  induction l with
  | nil => rfl
  | cons w rest ih =>
    by_cases h : cmp (f v) (f w) = true <;> simp [orderedInsert, h, ih]

theorem map_sort {α β : Type} (f : α → β) (cmp : β → β → Bool) (l : List α) :
    (sort (fun x y => cmp (f x) (f y)) l).map f = sort cmp (l.map f) := by
  induction l with
  | nil => rfl
  | cons v rest ih => simp only [sort, List.map_cons, map_orderedInsert, ih]

def block {n : Nat} (g : Fin n → Fin n) (a : Pair n → Bool)
    (guard : Fin n → Bool) (c : Fin n) : List Nat :=
  sort (fun x y => x ≤ y) (((List.finRange n).filter fun i => g i == c).map (token g a guard))

def shape {n : Nat} (g : Fin n → Fin n) (a : Pair n → Bool)
    (guard : Fin n → Bool) : List (List Nat) :=
  sort (fun xs ys => !(ys.lex xs))
    (((List.finRange n).map (block g a guard)).filter (!·.isEmpty))

section Encode

variable {V : Type} [DecidableEq V] {n : Nat}

noncomputable def label (f : Fin n → V) (i : Fin n) : Fin n :=
  (Finset.univ.filter fun j => f j = f i).min' ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

theorem label_property (f : Fin n → V) (i : Fin n) :
    f (label f i) = f i := by
  have h : label f i ∈ Finset.univ.filter (fun j => f j = f i) := Finset.min'_mem _ _
  exact (Finset.mem_filter.mp h).2

theorem label_eq_iff (f : Fin n → V) (i j : Fin n) :
    label f i = label f j ↔ f i = f j := by
  constructor
  · intro h
    rw [← label_property f i, ← label_property f j, h]
  · intro h
    unfold label
    simp only [h]

theorem label_valid (f : Fin n → V) : validGroups (label f) := by
  intro i
  have hi : i ∈ Finset.univ.filter (fun j => f j = f i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  exact ⟨Finset.min'_le _ i hi, (label_eq_iff f _ _).mpr (label_property f i)⟩

theorem label_eq_id (f : Fin n → V) (hf : Function.Injective f) : label f = id :=
  funext fun i => hf (label_property f i)

def orientation (out : V → Finset V) (f : Fin n → V) (p : Pair n) : Bool :=
  decide (f p.val.2 ∈ out (f p.val.1))

theorem arc_orientation (out : V → Finset V) (f : Fin n → V)
    (T : Unary144.Tournament out) (hf : Function.Injective f) (i j : Fin n) :
    arc (orientation out f) i j = true ↔ f j ∈ out (f i) := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [arc,h,orientation]
  · simp [arc,T.1]
  · simp only [arc, dif_neg h.not_gt, dif_pos h, orientation, Bool.not_eq_true',
      decide_eq_false_iff_not]
    exact (T.2 (f i) (f j) (fun eq => h.ne (hf eq).symm)).symm

end Encode

end ClusterShape

end Lean214.Paired144

-- Source module: Paired144ClusterGeom
namespace Lean214.Paired144

open Graph144
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace ClusterShape

section Physical

variable {G d : Nat} [NeZero G] (g : Signed G)

def highSlots (H : Finset (Rows G d)) (v : Rows G d) : Finset (Rows G d × Bool) :=
  ((arena g).slots v).filter fun p => p.1 ∈ H

theorem arena_tournament : Unary144.Tournament (arrows (arena (d := d) g)) := by
  constructor
  · intro v hv
    obtain ⟨b,hb⟩ := mem_arrows.mp hv
    exact (arena g).loopless v b hb
  · intro u v h
    exact ⟨arena_arrows_asymm, fun hn => (arena_arrows_total h).resolve_right hn⟩

noncomputable def rows (H : Finset (Rows G d)) (i : Fin H.card) : Rows G d :=
  (H.equivFin.symm i).val

theorem rows_mem (H : Finset (Rows G d)) (i : Fin H.card) : rows H i ∈ H :=
  (H.equivFin.symm i).property

theorem rows_injective (H : Finset (Rows G d)) : Function.Injective (rows H) :=
  fun _ _ h => H.equivFin.symm.injective (Subtype.ext h)

theorem rows_surj (H : Finset (Rows G d)) {v : Rows G d} (hv : v ∈ H) :
    ∃ i, rows H i = v := ⟨H.equivFin ⟨v,hv⟩, congrArg Subtype.val (H.equivFin.symm_apply_apply _)⟩

noncomputable def labels (H : Finset (Rows G d)) : Fin H.card → Fin H.card :=
  label (rowGroup ∘ rows H)

noncomputable def arcs (H : Finset (Rows G d)) : Pair H.card → Bool :=
  orientation (arrows (arena g)) (rows H)

noncomputable def flags (H S : Finset (Rows G d)) (i : Fin H.card) : Bool :=
  decide (rows H i ∈ S)

noncomputable def physical (H S : Finset (Rows G d)) : List (List Nat) :=
  shape (labels H) (arcs g H) (flags H S)

theorem physical_arcs (H : Finset (Rows G d)) (i j : Fin H.card) :
    arc (arcs g H) i j = true ↔ rows H j ∈ arrows (arena g) (rows H i) :=
  arc_orientation _ _ (arena_tournament g) (rows_injective H) _ _

theorem labels_eq_iff (H : Finset (Rows G d)) (i j : Fin H.card) :
    labels H i = labels H j ↔ rowGroup (rows H i) = rowGroup (rows H j) :=
  label_eq_iff _ _ _

theorem labels_property (H : Finset (Rows G d)) (i : Fin H.card) :
    rowGroup (rows H (labels H i)) = rowGroup (rows H i) :=
  label_property (rowGroup ∘ rows H) i

theorem physical_validArcs (H : Finset (Rows G d)) : validArcs (labels H) (arcs g H) := by
  intro i j h
  apply Bool.eq_iff_iff.mpr
  rw [physical_arcs, physical_arcs, mem_arena_arrows, mem_arena_arrows,
    labels_property, labels_property]
  have hn := (labels_eq_iff H i j).not.mp h
  simp [Ne.symm hn]

/- Each same-group arc contributes both sockets, and an external arc contributes one. -/
theorem stripe_card (v w : Rows G d) :
    (((arena g).slots v).filter fun p => p.1 = w).card =
      if w ∈ arrows (arena g) v then if rowGroup v = rowGroup w then 2 else 1 else 0 := by
  classical
  let labelVW := g.label (rowGroup w - rowGroup v)
  by_cases same : rowGroup v = rowGroup w
  · have no : labelVW = none := by simp [labelVW, same, g.label_zero]
    by_cases dir : halfArc d (fiber v) (fiber w)
    · have hset : (((arena g).slots v).filter fun p => p.1 = w) = {(w,false),(w,true)} := by
        ext p
        obtain ⟨p,b⟩ := p
        by_cases hp : p = w
        · subst p
          cases b <;> simp [mem_slots, same, dir, g.label_zero]
        · simp [hp]
      have ha : w ∈ arrows (arena g) v := mem_arena_arrows.mpr (Or.inr ⟨same.symm,dir⟩)
      simp [hset,ha,same]
    · have hset : (((arena g).slots v).filter fun p => p.1 = w) = ∅ := by
        ext p
        obtain ⟨p,b⟩ := p
        by_cases hp : p = w
        · subst p
          simp [mem_slots, same, dir, g.label_zero]
        · simp [hp]
      have ha : w ∉ arrows (arena g) v := by
        simp [mem_arena_arrows, same, g.label_zero, dir]
      simp [hset,ha]
  · cases he : labelVW with
    | none =>
      simp only [labelVW] at he
      have hset : (((arena g).slots v).filter fun p => p.1 = w) = ∅ := by
        ext p
        obtain ⟨p,b⟩ := p
        by_cases hp : p = w
        · subst p
          simp [mem_slots, he, Ne.symm same]
        · simp [hp]
      have ha : w ∉ arrows (arena g) v := by
        simp [mem_arena_arrows, he, Ne.symm same]
      simp [hset,ha]
    | some b =>
      simp only [labelVW] at he
      have hset : (((arena g).slots v).filter fun p => p.1 = w) = {(w,b)} := by
        ext p
        obtain ⟨p,b'⟩ := p
        by_cases hp : p = w
        · subst p
          simp [mem_slots, he, Ne.symm same, eq_comm]
        · simp [hp]
      have ha : w ∈ arrows (arena g) v :=
        mem_arena_arrows.mpr (Or.inl (g.mem_arrows.mpr (by simpa using congrArg Option.isSome he)))
      simp [hset,ha,same]

theorem highSlots_card (H : Finset (Rows G d)) (i : Fin H.card) :
    (highSlots g H (rows H i)).card = degree (labels H) (arcs g H) i := by
  classical
  let v := rows H i
  have hf : Set.MapsTo (fun p : Rows G d × Bool => p.1) (highSlots g H v : Set _) (H : Set _) := by
    intro p hp
    exact (Finset.mem_filter.mp (show p ∈ highSlots g H v from hp)).2
  rw [Finset.card_eq_sum_card_fiberwise hf]
  rw [Finset.sum_subtype (F := FinsetCoe.fintype H) H (fun _ => Iff.rfl)]
  refine Finset.sum_equiv H.equivFin (by simp) (fun w _ => ?_)
  have hw : rows H (H.equivFin w) = w.val := congrArg Subtype.val (H.equivFin.symm_apply_apply w)
  change (((highSlots g H v).filter fun p => p.1 = w.val).card) =
    if arc (arcs g H) i (H.equivFin w) then
      (if labels H i = labels H (H.equivFin w) then 2 else 1) else 0
  have hset : (highSlots g H v).filter (fun p => p.1 = w.val) =
      ((arena g).slots v).filter (fun p => p.1 = w.val) := by
    ext p
    simp only [highSlots, Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,h.2.symm ▸ w.property⟩,h.2⟩
  rw [hset,stripe_card]
  simp only [physical_arcs, labels_eq_iff, hw, v]

theorem inside_le_highSlots (H : Finset (Rows G d)) (v : Rows G d) :
    Unary144.inside (arrows (arena g)) H v ≤ (highSlots g H v).card := by
  have he : ((arrows (arena g) v).filter (· ∈ H)) = (highSlots g H v).image Prod.fst := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_image, highSlots, mem_arrows]
    constructor
    · rintro ⟨⟨b,hb⟩,hh⟩
      exact ⟨(w,b),⟨hb,hh⟩,rfl⟩
    · rintro ⟨⟨u,b⟩,⟨hb,hh⟩,rfl⟩
      exact ⟨⟨b,hb⟩,hh⟩
  rw [Unary144.inside, he]
  exact Finset.card_image_le

theorem inside_eq_card_image (H : Finset (Rows G d)) (v : Rows G d) :
    Unary144.inside (arrows (arena g)) H v = ((highSlots g H v).image Prod.fst).card := by
  apply congrArg Finset.card
  ext w
  simp only [Finset.mem_filter, Finset.mem_image, highSlots, mem_arrows]
  constructor
  · rintro ⟨⟨b,hb⟩,hh⟩
    exact ⟨(w,b),⟨hb,hh⟩,rfl⟩
  · rintro ⟨⟨u,b⟩,⟨hb,hh⟩,rfl⟩
    exact ⟨⟨b,hb⟩,hh⟩

/- Weighted high-head outdegrees are bounded by their actual failure grade. -/
theorem highSlots_card_le_failCount (H : Finset (Rows G d)) (v : Rows G d)
    (c : RowSpec) (x : Rows G d → Bool → Nat) (high : ∀ w ∈ H, ∀ b, c.guard ≤ x w b) :
    (highSlots g H v).card ≤ failCount (arena g) c x v := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hslot,hH⟩ := (Finset.mem_filter.mp hp)
  exact Finset.mem_filter.mpr ⟨hslot,high _ hH _⟩

theorem high_card_bound (H S : Finset (Rows G d)) (q : Nat)
    (grade : ∀ v ∈ H, (highSlots g H v).card ≤ q + if v ∈ S then 1 else 0) :
    H.card ≤ 2*q+3 := by
  have h := Unary144.tournament_order_le (arrows (arena g)) (arena_tournament g) H (q+1)
    (fun v hv => (inside_le_highSlots g H v).trans ((grade v hv).trans (by split <;> omega)))
  omega

theorem physical_validDegrees (H S : Finset (Rows G d)) (q : Nat)
    (grade : ∀ v ∈ H, (highSlots g H v).card ≤ q + if v ∈ S then 1 else 0) :
    validDegrees q (labels H) (arcs g H) (flags H S) := by
  intro i
  rw [←highSlots_card]
  simpa [flags] using grade (rows H i) (rows_mem H i)

theorem maximal_shape (H S : Finset (Rows G d)) (q : Nat)
    (hq : q ≤ 1) (hc : H.card = 5)
    (grade : ∀ v ∈ H, (highSlots g H v).card ≤ q + if v ∈ S then 1 else 0) :
    labels H = id ∧ flags H S = fun _ => true := by
  classical
  let out := arrows (arena (d := d) g)
  have slot2 : ∀ v ∈ H, (highSlots g H v).card ≤ 2 := fun v hv =>
    (grade v hv).trans (by split <;> omega)
  have deg2 : ∀ v ∈ H, Unary144.inside out H v ≤ 2 := fun v hv =>
    (inside_le_highSlots g H v).trans (slot2 v hv)
  have twice : 2 * (∑ v ∈ H, Unary144.inside out H v) + H.card = H.card * H.card :=
    Unary144.twice_sum_inside out (arena_tournament g) H
  have fullDegree : ∀ v ∈ H, Unary144.inside out H v = 2 := by
    apply (Finset.sum_eq_sum_iff_of_le deg2).mp
    have he : (∑ _v ∈ H, (2 : Nat)) = 10 := by simp [hc]
    rw [he]
    have ht : 2 * (∑ v ∈ H, Unary144.inside out H v) + 5 = 25 := by simpa only [hc] using twice
    omega
  have fullSlot (v : Rows G d) (hv : v ∈ H) : (highSlots g H v).card = 2 :=
    Nat.le_antisymm (slot2 v hv) (by
      have h : Unary144.inside out H v ≤ (highSlots g H v).card := inside_le_highSlots g H v
      rw [fullDegree v hv] at h
      exact h)
  have injGroup : Set.InjOn rowGroup (H : Set (Rows G d)) := by
    intro v hv w hw same
    have argument {v w : Rows G d} (hv : v ∈ H) (hw : w ∈ H)
        (same : rowGroup v = rowGroup w) (harc : w ∈ out v) : False := by
      have image := inside_eq_card_image g H v
      have einj : Set.InjOn Prod.fst (highSlots g H v : Set (Rows G d × Bool)) := by
        apply Finset.injOn_of_card_image_eq
        rw [←image,fullDegree v hv,fullSlot v hv]
      have hh : rowGroup w = rowGroup v ∧ halfArc d (fiber v) (fiber w) := by
        rcases mem_arena_arrows.mp harc with h | h
        · rw [same] at h
          exact (g.arrows_irrefl _ h).elim
        · exact h
      have hs (b : Bool) : (w,b) ∈ highSlots g H v :=
        Finset.mem_filter.mpr ⟨mem_slots.mpr (Or.inr hh),hw⟩
      have eq : (w,false) = (w,true) := einj (hs false) (hs true) (by rfl)
      exact Bool.false_ne_true (congrArg Prod.snd eq)
    by_contra ne
    rcases arena_arrows_total (g := g) ne with h | h
    · exact argument hv hw same h
    · exact argument hw hv same.symm h
  refine ⟨label_eq_id _ (fun i j h => rows_injective H
    (injGroup (rows_mem H i) (rows_mem H j) h)),?_⟩
  funext i
  have hg := grade (rows H i) (rows_mem H i)
  rw [fullSlot (rows H i) (rows_mem H i)] at hg
  unfold flags
  by_cases hmem : rows H i ∈ S
  · simp [hmem]
  · simp [hmem] at hg
    omega

noncomputable def socketsHit (H S : Finset (Rows G d)) (v : Rows G d) : Finset Bool := by
  classical
  exact Finset.univ.filter fun b => ∃ w ∈ S, (v,b) ∈ highSlots g H w

theorem hit_bound (H S : Finset (Rows G d)) (subset : S ⊆ H) (i : Fin H.card) :
    (socketsHit g H S (rows H i)).card ≤ hits (labels H) (arcs g H) (flags H S) i := by
  classical
  let M := socketsHit g H S (rows H i)
  let P := (incoming (arcs g H) (flags H S) i).image (labels H)
  have two : M.card ≤ 2 := (Finset.card_le_univ _).trans (by simp)
  change M.card ≤ if labels H i ∈ P then 2 else min 2 P.card
  by_cases same : labels H i ∈ P
  · rwa [if_pos same]
  ·
    rw [if_neg same]
    refine le_min two ?_
    have exists_source (b : {b : Bool // b ∈ M}) :
        ∃ j, rows H j ∈ S ∧ (rows H i,b.val) ∈ highSlots g H (rows H j) := by
      have hb : b.val ∈ socketsHit g H S (rows H i) := b.property
      obtain ⟨w, hw, hp⟩ := (Finset.mem_filter.mp hb).2
      obtain ⟨j,rfl⟩ := rows_surj H (subset hw)
      exact ⟨j,hw,hp⟩
    choose source src using exists_source
    let f : {b : Bool // b ∈ M} → Fin H.card := fun b => labels H (source b)
    have image (b : {b : Bool // b ∈ M}) : f b ∈ P := by
      apply Finset.mem_image.mpr
      refine ⟨source b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
      exact ⟨by simp [flags,(src b).1], (physical_arcs g H _ _).2
        (mem_arrows.mpr ⟨b.val,(Finset.mem_filter.mp (src b).2).1⟩)⟩
    have edge (b : {b : Bool // b ∈ M}) :
        g.label (rowGroup (rows H i) - rowGroup (rows H (source b))) = some b.val := by
      have ng : rowGroup (rows H i) ≠ rowGroup (rows H (source b)) := by
        intro hg
        apply same
        have eq : labels H i = f b := (labels_eq_iff H _ _).mpr hg
        rw [eq]
        exact image b
      exact (mem_slots.mp (Finset.mem_filter.mp (src b).2).1).resolve_right (fun h => ng h.1)
    have inj : Function.Injective f := by
      intro b c h
      have grouped := (labels_eq_iff H _ _).mp h
      have e := edge b
      rw [grouped, edge c] at e
      exact Subtype.ext (Option.some.inj e.symm)
    calc
      M.card = (M.attach.image f).card := by simp [Finset.card_image_of_injective _ inj]
      _ ≤ P.card := Finset.card_le_card (fun p hp => by
        obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hp
        exact image b)

theorem hitSockets_eq (H : Finset (Rows G d)) (c : RowSpec) (x : Rows G d → Bool → Nat)
    (i : Fin H.card) :
    hitSockets (arena g) x (highSlots g H) c (rows H i) =
      socketsHit g H (guardCandidates (arena g) x c) (rows H i) := rfl

end Physical
end ClusterShape
end Lean214.Paired144

-- Source module: Paired144ClusterRows
namespace Lean214.Paired144.ClusterShape

section ShapeRows

variable {n : Nat} (g : Fin n → Fin n) (a : Pair n → Bool) (flags : Fin n → Bool)

def blockRows (c : Fin n) : List (Fin n) :=
  sort (fun i j => token g a flags i ≤ token g a flags j)
    ((List.finRange n).filter fun i => g i == c)

theorem blockRows_codes (c : Fin n) :
    (blockRows g a flags c).map (token g a flags) = block g a flags c := by
  unfold blockRows block
  exact map_sort (token g a flags) (fun x y : Nat => decide (x ≤ y)) _

theorem mem_blockRows {c i : Fin n} : i ∈ blockRows g a flags c ↔ g i = c := by
  rw [blockRows, (sort_perm _ _).mem_iff, List.mem_filter]
  simp [List.mem_finRange]

theorem blockRows_nodup (c : Fin n) : (blockRows g a flags c).Nodup := by
  apply (sort_perm _ _).nodup_iff.mpr
  exact (List.nodup_finRange n).filter _

def shapeRows : List (List (Fin n)) :=
  sort (fun xs ys => !((ys.map (token g a flags)).lex (xs.map (token g a flags))))
    (((List.finRange n).map (blockRows g a flags)).filter (!·.isEmpty))

theorem shapeRows_codes :
    (shapeRows g a flags).map (List.map (token g a flags)) = shape g a flags := by
  let withCodes := List.map (token g a flags)
  let cmp (xs ys : List Nat) := !(ys.lex xs)
  let unsorted := ((List.finRange n).map (blockRows g a flags)).filter (!·.isEmpty)
  have hsort := map_sort withCodes cmp unsorted
  change (sort (fun xs ys => cmp (withCodes xs) (withCodes ys)) unsorted).map withCodes =
    shape g a flags
  have same : unsorted.map withCodes =
      (((List.finRange n).map (block g a flags)).filter (!·.isEmpty)) := by
    simp only [unsorted, withCodes, List.filter_map, List.map_map, Function.comp_def,
      blockRows_codes]
    have hp : (fun c => !(blockRows g a flags c).isEmpty) =
        (fun c => !(block g a flags c).isEmpty) := by
      funext c
      rw [← blockRows_codes, List.isEmpty_map]
    rw [hp]
  rw [hsort,same]
  rfl

theorem shapeRows_same_group {L : List (Fin n)} (hL : L ∈ shapeRows g a flags)
    {i j : Fin n} (hi : i ∈ L) (hj : j ∈ L) : g i = g j := by
  have hL' := (sort_perm _ _).mem_iff.mp hL
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hL').1
  exact ((mem_blockRows g a flags).1 hi).trans ((mem_blockRows g a flags).1 hj).symm

theorem shapeRows_perm : (shapeRows g a flags).flatten.Perm (List.finRange n) := by
  let L := (List.finRange n).map (blockRows g a flags)
  let L' := L.filter (!·.isEmpty)
  have pair : List.Pairwise List.Disjoint L := by
    apply List.pairwise_map.mpr
    apply (List.nodup_finRange n).imp
    intro i j hij v hi hj
    exact hij (((mem_blockRows g a flags).1 hi).symm.trans ((mem_blockRows g a flags).1 hj))
  have pair' : List.Pairwise List.Disjoint L' :=
    List.pairwise_filter.mpr (pair.imp fun h _ _ => h)
  have nd : L'.flatten.Nodup := List.nodup_flatten.mpr ⟨by
    intro B hB
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hB).1
    exact blockRows_nodup g a flags c, pair'⟩
  apply ((sort_perm _ L').flatten).trans
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange n)).mpr
  intro i
  refine ⟨fun _ => List.mem_finRange i, fun _ => List.mem_flatten.mpr ?_⟩
  let B := blockRows g a flags (g i)
  have hi : i ∈ B := (mem_blockRows g a flags).2 rfl
  have nonempty : B.isEmpty = false := by
    cases hb : B with
    | nil => simp [hb] at hi
    | cons i rest => rfl
  exact ⟨B, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨g i,List.mem_finRange _,rfl⟩,
    by simp [nonempty]⟩, hi⟩

theorem shapeRows_apart : (shapeRows g a flags).Pairwise
    (fun L R => ∀ i ∈ L, ∀ j ∈ R, g i ≠ g j) := by
  have hs : (List.finRange n).Pairwise (fun i j : Fin n => i ≠ j) := List.nodup_finRange n
  have original : ((List.finRange n).map (blockRows g a flags)).Pairwise
      (fun L R => ∀ i ∈ L, ∀ j ∈ R, g i ≠ g j) := by
    apply List.pairwise_map.mpr
    apply hs.imp
    intro l r hne i hi j hj h
    exact hne (((mem_blockRows g a flags).1 hi).symm.trans (h.trans ((mem_blockRows g a flags).1 hj)))
  have filtered : (((List.finRange n).map (blockRows g a flags)).filter (!·.isEmpty)).Pairwise
      (fun L R => ∀ i ∈ L, ∀ j ∈ R, g i ≠ g j) :=
    List.pairwise_filter.mpr (original.imp fun h _ _ => h)
  exact (sort_perm _ _).pairwise_iff (fun h i hi j hj => Ne.symm (h j hj i hi)) |>.mpr filtered

end ShapeRows

end Lean214.Paired144.ClusterShape

-- Source module: Paired144ClusterVerify
namespace Lean214.Paired144.ClusterShape

/- Enumerate assignments on explicit finite variable lists. -/
private def assignments {V α : Type} [DecidableEq V] (base : V → α) (vals : List α)
    (xs : List V) : List (V → α) :=
  match xs with
  | [] => [base]
  | v :: rest => vals.flatMap fun x => (assignments base vals rest).map
      fun f z => if z = v then x else f z

private theorem assignments_complete {V α : Type} [DecidableEq V] (base : V → α)
    (vals : List α) (full : ∀ a : α, a ∈ vals) (xs : List V) (f : V → α) :
    ∃ F ∈ assignments base vals xs, ∀ x ∈ xs, F x = f x := by
  induction xs with
  | nil => exact ⟨base, by simp [assignments], by simp⟩
  | cons v rest ih =>
    obtain ⟨F,hF,hagree⟩ := ih
    refine ⟨(fun z => if z = v then f v else F z), List.mem_flatMap.mpr
      ⟨f v,full _,List.mem_map.mpr ⟨F,hF,rfl⟩⟩, ?_⟩
    intro w hw
    by_cases hwv : w = v
    · simp [hwv]
    · have hr := (List.mem_cons.mp hw).resolve_left hwv
      simp [hwv, hagree w hr]

private def pairList (n : Nat) : List (Pair n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).filterMap fun j => if h : i < j then some ⟨(i,j),h⟩ else none

private theorem mem_pairList {n : Nat} (p : Pair n) : p ∈ pairList n := by
  rcases p with ⟨⟨i,j⟩,h⟩
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,
    List.mem_filterMap.mpr ⟨j,List.mem_finRange j,by simp [h]⟩⟩

private def groupData (n : Nat) : List (Fin n → Fin n) :=
  assignments id (List.finRange n) (List.finRange n)

private def arcData (n : Nat) : List (Pair n → Bool) :=
  assignments (fun _ => false) [false,true] (pairList n)

private def guardData (n : Nat) : List (Fin n → Bool) :=
  assignments (fun _ => false) [false,true] (List.finRange n)

private theorem mem_groupData {n : Nat} (g : Fin n → Fin n) : g ∈ groupData n := by
  obtain ⟨f,h,e⟩ := assignments_complete id _ List.mem_finRange _ g
  have he : f = g := funext fun i => e i (List.mem_finRange i)
  exact he ▸ h

private theorem mem_arcData {n : Nat} (a : Pair n → Bool) : a ∈ arcData n := by
  obtain ⟨f,h,e⟩ := assignments_complete (fun _ => false) [false,true]
    (by intro b; cases b <;> simp) (pairList n) a
  have he : f = a := funext fun i => e i (mem_pairList i)
  exact he ▸ h

private theorem mem_guardData {n : Nat} (b : Fin n → Bool) : b ∈ guardData n := by
  obtain ⟨f,h,e⟩ := assignments_complete (fun _ => false) [false,true]
    (by intro b; cases b <;> simp) (List.finRange n) b
  have he : f = b := funext fun i => e i (List.mem_finRange i)
  exact he ▸ h

def checkSmall (q n : Nat) : Bool :=
  (groupData n).all fun g =>
    if validGroups g then
      (arcData n).all fun a =>
        if validArcs g a then (guardData n).all fun b =>
          if validDegrees q g a b then (Numeric144.clusterShapes q).contains (shape g a b) else true
        else true
    else true

theorem checkSmall_sound {q n : Nat} (h : checkSmall q n = true)
    {g : Fin n → Fin n} {a : Pair n → Bool} {b : Fin n → Bool}
    (hg : validGroups g) (ha : validArcs g a) (hb : validDegrees q g a b) :
    shape g a b ∈ Numeric144.clusterShapes q := by
  have h := (List.all_eq_true.mp h) g (mem_groupData g)
  simp only [if_pos hg] at h
  have h := (List.all_eq_true.mp h) a (mem_arcData a)
  simp only [if_pos ha] at h
  have h := (List.all_eq_true.mp h) b (mem_guardData b)
  simpa [hb] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem check_small :
    checkSmall 0 1 = true ∧ checkSmall 0 2 = true ∧ checkSmall 0 3 = true ∧
    checkSmall 1 1 = true ∧ checkSmall 1 2 = true ∧ checkSmall 1 3 = true ∧ checkSmall 1 4 = true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

private def checkLarge : Bool :=
  (arcData 5).all fun a =>
    if validDegrees 1 id a (fun _ => true) then
      (Numeric144.clusterShapes 1).contains (shape id a (fun _ => true)) else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_large : checkLarge = true := by decide +kernel

theorem checkLarge_sound {a : Pair 5 → Bool} (h : validDegrees 1 id a (fun _ => true)) :
    shape id a (fun _ => true) ∈ Numeric144.clusterShapes 1 := by
  have hcheck := (List.all_eq_true.mp check_large) a (mem_arcData a)
  simpa [h] using hcheck

/- Computed list of clustered high-head shapes for quota zero or one. -/
theorem checked {n q : Nat} {g : Fin n → Fin n} {a : Pair n → Bool} {b : Fin n → Bool}
    (hn : 0 < n) (hq : q ≤ 1) (hbnd : n ≤ 2*q+3)
    (hg : validGroups g) (ha : validArcs g a) (hb : validDegrees q g a b)
    (largest : n = 5 → g = id ∧ b = fun _ => true) :
    shape g a b ∈ Numeric144.clusterShapes q := by
  obtain h | h : q=0 ∨ q=1 := by omega
  · subst q
    obtain h | h | h : n=1 ∨ n=2 ∨ n=3 := by omega
    · subst n; exact checkSmall_sound check_small.1 hg ha hb
    · subst n; exact checkSmall_sound check_small.2.1 hg ha hb
    · subst n; exact checkSmall_sound check_small.2.2.1 hg ha hb
  · subst q
    obtain h | h | h | h | h : n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
    · subst n; exact checkSmall_sound check_small.2.2.2.1 hg ha hb
    · subst n; exact checkSmall_sound check_small.2.2.2.2.1 hg ha hb
    · subst n; exact checkSmall_sound check_small.2.2.2.2.2.1 hg ha hb
    · subst n; exact checkSmall_sound check_small.2.2.2.2.2.2 hg ha hb
    · subst n
      obtain ⟨rfl,rfl⟩ := largest rfl
      exact checkLarge_sound hb

end Lean214.Paired144.ClusterShape

-- Source module: Paired144ClusterPresentation
namespace Lean214.Paired144.ClusterShape

open Graph144

variable {G d : Nat} [NeZero G] (g : Signed G)

/- A presentation of the physical high rows grouped by their fiber and sorted
by group and token, retaining the original row at every position. -/
noncomputable def physicalRows (H S : Finset (Rows G d)) : List (List (Rows G d)) :=
  (shapeRows (labels H) (arcs g H) (flags H S)).map (List.map (rows H))

noncomputable def physicalHits (H S : Finset (Rows G d)) (v : Rows G d) : Nat :=
  if hv : v ∈ H then hits (labels H) (arcs g H) (flags H S) (H.equivFin ⟨v,hv⟩) else 0

noncomputable def physicalCode (H S : Finset (Rows G d)) (v : Rows G d) : Nat :=
  3*(highSlots g H v).card + physicalHits g H S v + if v ∈ S then 0 else 15

theorem physicalHits_of_rows (H S : Finset (Rows G d)) (i : Fin H.card) :
    physicalHits g H S (rows H i) = hits (labels H) (arcs g H) (flags H S) i := by
  have h : H.equivFin ⟨rows H i,rows_mem H i⟩ = i := H.equivFin.apply_symm_apply i
  rw [physicalHits, dif_pos (rows_mem H i), h]

theorem physicalHits_lt (H S : Finset (Rows G d)) (v : Rows G d) :
    physicalHits g H S v < 3 := by
  unfold physicalHits
  split
  · unfold hits
    split
    · decide
    · exact (Nat.min_le_left _ _).trans_lt (by decide)
  · decide

theorem physicalCode_eq (H S : Finset (Rows G d)) (i : Fin H.card) :
    physicalCode g H S (rows H i) = token (labels H) (arcs g H) (flags H S) i := by
  unfold physicalCode token
  rw [highSlots_card,physicalHits_of_rows]
  simp [flags]

theorem physicalRows_codes (H S : Finset (Rows G d)) :
    (physicalRows g H S).map (List.map (physicalCode g H S)) = physical g H S := by
  have eq : physicalCode g H S ∘ rows H = token (labels H) (arcs g H) (flags H S) :=
    funext (physicalCode_eq g H S)
  unfold physicalRows physical
  rw [List.map_map]
  have hmap : (List.map (physicalCode g H S) ∘ List.map (rows H)) =
      List.map (token (labels H) (arcs g H) (flags H S)) := by
    funext L
    simp only [Function.comp_apply, List.map_map, eq]
  rw [hmap]
  exact shapeRows_codes _ _ _

theorem physicalRows_listed (H S : Finset (Rows G d)) :
    (physicalRows g H S).flatten.Perm H.toList := by
  classical
  rw [physicalRows, ← List.map_flatten]
  apply ((shapeRows_perm _ _ _).map (rows H)).trans
  apply (List.perm_ext_iff_of_nodup
    ((List.nodup_finRange _).map (rows_injective H)) (Finset.nodup_toList _)).mpr
  intro v
  rw [Finset.mem_toList]
  exact ⟨fun hv => by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv; exact rows_mem H _,
    fun hv => by obtain ⟨i,rfl⟩ := rows_surj H hv; exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩⟩

theorem physicalRows_apart (H S : Finset (Rows G d)) :
    (physicalRows g H S).Pairwise
      (fun L R => ∀ v ∈ L, ∀ w ∈ R, rowGroup v ≠ rowGroup w) := by
  unfold physicalRows
  apply List.pairwise_map.mpr
  apply (shapeRows_apart (labels H) _ _).imp
  intro L R rel v hv w hw
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
  exact fun h => rel _ hi _ hj ((labels_eq_iff H _ _).2 h)

theorem physical_hit_bound (H S : Finset (Rows G d)) (subset : S ⊆ H)
    {v : Rows G d} (hv : v ∈ H) :
    (socketsHit g H S v).card ≤ physicalHits g H S v := by
  obtain ⟨i,rfl⟩ := rows_surj H hv
  simpa only [physicalHits_of_rows] using hit_bound g H S subset i

theorem shape_eq_empty {n : Nat} (hn : n = 0) (g : Fin n → Fin n)
    (a : Pair n → Bool) (b : Fin n → Bool) : shape g a b = [] := by
  subst n
  rfl

theorem physical_mem (H S : Finset (Rows G d)) {q : Nat} (hq : q ≤ 1)
    (grade : ∀ v ∈ H, (highSlots g H v).card ≤ q + if v ∈ S then 1 else 0) :
    physical g H S ∈ ([] : List (List Nat)) :: Numeric144.clusterShapes q := by
  by_cases empty : H.card = 0
  · have he := shape_eq_empty empty (labels H) (arcs g H) (flags H S)
    exact List.mem_cons.mpr (Or.inl he)
  · apply List.mem_cons.mpr
    right
    exact checked (Nat.pos_of_ne_zero empty) hq (high_card_bound g H S q grade)
      (label_valid _) (physical_validArcs g H) (physical_validDegrees g H S q grade)
      (fun eq => maximal_shape g H S q hq eq grade)

theorem physicalRows_mem (H S : Finset (Rows G d)) {q : Nat} (hq : q ≤ 1)
    (grade : ∀ v ∈ H, (highSlots g H v).card ≤ q + if v ∈ S then 1 else 0) :
    (physicalRows g H S).map (List.map (physicalCode g H S)) ∈
      ([] : List (List Nat)) :: Numeric144.clusterShapes q := by
  rw [physicalRows_codes]
  exact physical_mem g H S hq grade

end Lean214.Paired144.ClusterShape

-- Source module: Paired144ClusterTransferRefined
namespace Lean214.Paired144
open Graph144 Numeric Numeric144 Transfer ClusterShape
open scoped Classical BigOperators

private theorem decode_refined_token {o h : Nat} {g : Bool} (ho : o ≤ 2) (hh : h ≤ 2) :
    let code := 3*o+h+(if g then 0 else 15)
    headGuard code = g ∧ headDegree code = o ∧ headHits code = h := by
  cases g <;> simp only [Bool.false_eq_true, if_false, if_true, Nat.add_zero, headGuard, headDegree, headHits]
  all_goals constructor
  · simp only [decide_eq_false_iff_not]; omega
  · constructor <;> omega
  · simp only [decide_eq_true_eq]; omega
  · constructor <;> omega

/- Complete small-quota sensitivity transfer from the physical clustered tournament. -/
theorem refined_cluster_gain {G d : Nat} [NeZero G] (g : Signed G) {I : Type} [Fintype I] [DecidableEq I]
    (t : Nat) (i j : Fin 10) (rank : (I → Bool) → Nat) (input : Rows G d → Bool → I → Bool)
    (C : Nat) (child : BoundsProfile 10 rank (fun i j => C*up t i j) (fun i j => C*down t i j))
    (height : ∀ z, rank z ≤ 10)
    (ordered : OrderedEntries (entries t i).toRowSpec (entries t j).toRowSpec)
    (weak : Regular (entries t i).toRowSpec) (strong : Regular (entries t j).toRowSpec)
    (nested : LevelsNested (arena (d:=d) g) (recipe t))
    (start : gateRank (arena (d:=d) g) (recipe t) (fun v b => rank (input v b)) < i.val+1)
    (hq : (entries t j).quota ≤ 1) (hK : ∀ S, g.coherent S → S.card ≤ pack t)
    {fee : Bool → Nat → Nat → Option Nat} (chk_fee : highChargeOK t i j fee = true)
    (lowMono : lowFee (up t) (entries t j) 1 ≤ lowFee (up t) (entries t j) 0)
    (hSrc : ∀ (M : Finset (ZMod G)) S, M.card ≤ 3 → g.coherent S → g.sourced M S →
      S.card ≤ (pairedFees t i j fee).cap M.card)
    {amount : Nat} (chk : Refined.clusterOK (pairedFees t i j fee) (Refined.convertedOneFee t j) amount = true) :
    (parentRises (arena (d:=d) g) (recipe t) (postAt rank input) j).card ≤ C*amount := by
  classical
  let A := arena (d:=d) g
  let x := fun v b => rank (input v b)
  let c := (entries t j).toRowSpec
  let H := highCandidates A x c
  let B := guardCandidates A x c
  let q := (entries t j).quota
  let code := physicalCode g H B
  let blocks := physicalRows g H B
  have hB : B ⊆ H := guard_subset_high g x c strong
  have heq : paidSlots g x c true = highSlots g H := by
    funext v
    ext p
    simp [paidSlots,highSlots,H,A]
  have grad : ∀ v ∈ H, (highSlots g H v).card ≤ q + (if v ∈ B then 1 else 0) := by
    intro v hv
    rw [← heq]
    exact (paid_card_le_fail g x c true v).trans (high_grade g x c hv)
  have decode (v : Rows G d) (hv : v ∈ H) :
      headGuard (code v) = guardBit B v ∧
      headDegree (code v) = (highSlots g H v).card ∧
      headHits (code v) = physicalHits g H B v := by
    have ho : (highSlots g H v).card ≤ 2 := by
      have hz := grad v hv
      change q ≤ 1 at hq
      split at hz <;> omega
    have hh : physicalHits g H B v ≤ 2 := by
      have ht := physicalHits_lt g H B v
      omega
    have ht := decode_refined_token (g:=guardBit B v) ho hh
    by_cases hvB : v ∈ B
    · simpa [code,physicalCode,guardBit,hvB] using ht
    · simpa [code,physicalCode,guardBit,hvB] using ht
  have code_correct : ∀ v ∈ H,
      headGuard (code v) = guardBit B v ∧
      headDegree (code v) = (paidSlots g x c true v).card ∧
      (hitSockets A x (paidSlots g x c true) c v).card ≤ headHits (code v) := by
    intro v hv
    rw [heq]
    obtain ⟨hg,ho,hh⟩ := decode v hv
    refine ⟨hg,ho,?_⟩
    rw [hh]
    obtain ⟨i,rfl⟩ := rows_surj H hv
    rw [hitSockets_eq]
    exact physical_hit_bound g H B hB (rows_mem H i)
  exact refined_cluster_gain_count g t i j rank input C child height ordered weak strong nested start
    hq hK chk_fee lowMono hSrc chk blocks code (physicalRows_apart g H B)
    (physicalRows_listed g H B) (physicalRows_mem g H B hq grad) code_correct

end Lean214.Paired144

-- Source module: Paired144GainLift
namespace Lean214.Paired144
open Transfer
open scoped Classical

theorem rising_eq_parentRises {N k : Nat} {I : Type} [Fintype I] [DecidableEq I] (A : Arena N)
    (R : Fin k → RowSpec) (rank : (I → Bool) → Nat) (x : ((Fin N × Bool) × I) → Bool) (j : Fin k) :
    rising (composed A R rank) x j.val =
      parentRises A R (postAt rank (fun v b w => x ((v,b),w))) j := by
  classical
  ext z
  simp only [rising, parentRises, Finset.mem_filter, Finset.mem_univ, true_and]
  have he : @flip _ (Classical.decEq _) x {z} = flip x {z} :=
    congrArg (fun dec => @flip _ dec x {z}) (Subsingleton.elim _ _)
  rw [he, composed_flip]

/- A crossing witness inside an interval bounds the entire rising coordinate count. -/
theorem rising_of_witness {N k : Nat} {I : Type} [Fintype I] [DecidableEq I] (A : Arena N)
    (R : Fin k → RowSpec) (rank : (I → Bool) → Nat) (x : ((Fin N × Bool) × I) → Bool)
    {i a c j : Fin k} (hia : i ≤ a) (hcj : c ≤ j)
    (start : composed A R rank x < i.val+1) (amount : Nat)
    (check : gateRank A R (fun v b => rank (fun w => x ((v,b),w))) < a.val+1 →
        (parentRises A R (postAt rank (fun v b w => x ((v,b),w))) c).card ≤ amount) :
    (rising (composed A R rank) x j.val).card ≤ amount := by
  have hs : gateRank A R (fun v b => rank (fun w => x ((v,b),w))) < a.val+1 :=
    start.trans_le (Nat.succ_le_succ hia)
  apply (Finset.card_le_card (rising_antitone (composed A R rank) x hcj)).trans
  rw [rising_eq_parentRises]
  exact check hs

end Lean214.Paired144

-- Source module: Numeric144Marked
namespace Lean214.Numeric144
open Numeric

private theorem max_some_le {xs : List Int} {x : Int} (hx : x ∈ xs) :
    ∃ y ∈ xs.max?, x ≤ y := by
  cases H : xs.max? with
  | none =>
    have h := List.max?_eq_none_iff.mp H
    simp [h] at hx
  | some y => exact ⟨y, by simp, (List.max?_eq_some_iff.mp H).2 x hx⟩

theorem markedFit_degreePrice {p : PairedFees} {m u n0 : Nat} {b : Bool} {v : HeadToken}
    (hv : markedFit p m u n0 b v) :
    ∃ z : Int, (v.degree,z) ∈ degreePrices p m u n0 b ∧ markedTokenScore p m u b v ≤ z := by
  let o := v.degree
  let k := v.failures-v.degree
  have ho : o ∈ List.range (min (m+u-1) (p.q+(if b then 1 else 0))+1) := by
    exact List.mem_range.mpr (Nat.succ_le_succ (le_min hv.1 hv.2.1))
  have hd := hv.2.2.1
  have hq := hv.2.2.2.1
  have hk : k ∈ List.range (p.q+2-o) := List.mem_range.mpr (by dsimp [k,o]; omega)
  have eq : (⟨o,o+k⟩ : HeadToken) = v := by
    cases v with
    | mk o' d' =>
      change o' ≤ d' at hd
      change HeadToken.mk o' (o'+(d'-o')) = _
      rw [Nat.add_sub_of_le hd]
  let sc := (List.range (p.q+2-o)).filterMap fun j =>
    let w : HeadToken := ⟨o,o+j⟩
    if markedFit p m u n0 b w then some (markedTokenScore p m u b w) else none
  have mem : markedTokenScore p m u b v ∈ sc :=
    List.mem_filterMap.mpr ⟨k,hk,by
      change (if markedFit p m u n0 b ⟨o,o+k⟩ then
        some (markedTokenScore p m u b ⟨o,o+k⟩) else none) = _
      rw [eq, if_pos hv]⟩
  obtain ⟨z,hz,hv⟩ := max_some_le mem
  have he : sc.max? = some z := hz
  refine ⟨z, List.mem_filterMap.mpr ⟨o,ho,?_⟩, hv⟩
  change sc.max?.map (o, ·) = some (v.degree,z)
  rw [he]
  rfl

/- Max-plus convolution at one fixed total degree. -/
/- Share each list suffix's maximum separately for every attainable degree. -/
private theorem getD_ofFn {α : Type} {n i : Nat} (f : Fin n → α) (z : α) (hi : i < n) :
    (Array.ofFn f).getD i z = f ⟨i,hi⟩ := by
  simp [Array.getD,hi]

theorem degreeConvolution_le (cap : Nat) (opts : Bool → List (Nat × Int))
    (s : List (Bool × WeightedHead))
    (hs : ∀ b v, (b,v) ∈ s → ∃ z : Int, (v.degree,z) ∈ opts b ∧ v.surplus ≤ z)
    (hcap : (s.map fun k => k.2.degree).sum < cap) :
    ∃ y ∈ (degreeConvolution cap opts (s.map Prod.fst)).getD
        ((s.map fun k => k.2.degree).sum) none,
      (s.map fun k => k.2.surplus).sum ≤ y := by
  induction s with
  | nil =>
    refine ⟨0,?_,le_rfl⟩
    simp only [List.map_nil,List.sum_nil,degreeConvolution,Option.mem_def]
    rw [getD_ofFn _ _ (by simpa using hcap)]
    simp
  | cons p ps ih =>
    let k := (ps.map fun k => k.2.degree).sum
    have hpk : p.2.degree+k < cap := hcap
    have hks : k < cap := by omega
    have hLe : p.2.degree ≤ p.2.degree+k := by omega
    obtain ⟨v,hv,hvv⟩ := hs p.1 p.2 (by cases p; simp)
    obtain ⟨z,hz,hzz⟩ := ih (fun b v hv => hs b v (by simp [hv])) hks
    have hze : (degreeConvolution cap opts (ps.map Prod.fst)).getD k none = some z := hz
    have cand :
        v+z ∈ ((opts p.1).filterMap fun (o,w) =>
          if o ≤ p.2.degree+k then
            ((degreeConvolution cap opts (ps.map Prod.fst)).getD (p.2.degree+k-o) none).map (w+·)
          else none) := by
      refine List.mem_filterMap.mpr ⟨(p.2.degree,v),hv,?_⟩
      simp only [if_pos hLe, show p.2.degree+k-p.2.degree=k by omega, hze, Option.map_some]
    obtain ⟨y,hy,hy'⟩ := max_some_le cand
    refine ⟨y,?_,?_⟩
    · simp only [List.map_cons,List.sum_cons,degreeConvolution,Option.mem_def]
      rw [getD_ofFn _ _ hpk]
      exact hy
    · simp only [List.map_cons,List.sum_cons]
      omega

/- A cheap bound that ignores the required total degree. -/
theorem independentMaximum_le (opts : List (Nat × Int)) (ws : List WeightedHead)
    (h : ∀ v ∈ ws, ∃ z : Int, (v.degree,z) ∈ opts ∧ v.surplus ≤ z) :
    ∃ z ∈ independentMaximum opts ws.length, totalSurplus ws ≤ z := by
  cases ws with
  | nil => exact ⟨0,rfl,by simp [totalSurplus]⟩
  | cons w ws =>
    obtain ⟨z,hz,_⟩ := h w (by simp)
    have hm : z ∈ opts.map Prod.snd := List.mem_map.mpr ⟨(w.degree,z),hz,rfl⟩
    obtain ⟨hi,hhi,_⟩ := max_some_le hm
    have E : (opts.map Prod.snd).max? = some hi := hhi
    refine ⟨((w::ws).length : Int)*hi,?_,?_⟩
    · simp [Option.mem_def,independentMaximum,E]
    · have H (v : WeightedHead) (hv : v ∈ w::ws) :
          (1 : Int)*v.surplus ≤ hi + 0*(v.degree : Int) := by
        obtain ⟨y,hy,hv⟩ := h v hv
        have hb := (List.max?_eq_some_iff.mp E).2 y
          (List.mem_map.mpr ⟨(v.degree,y),hy,rfl⟩)
        simpa using hv.trans hb
      simpa using sum_affine (w::ws) 1 0 hi H

theorem markedOK_empty {p : PairedFees} {bound : Nat} (h : markedOK p bound = true) :
    markedEmpty p ≤ bound := by
  unfold markedOK at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1

theorem markedOK_bound {p : PairedFees} {bound : Nat} (H : markedOK p bound = true)
    (gs ps : List HeadToken) (n0 : Nat)
    (hm : gs.length < 2*p.q+4) (hu : ps.length < 2*p.q+2)
    (hshape : feasibleShape p.q gs.length ps.length = true) (hpos : gs.length+ps.length ≠ 0)
    (hn0 : n0 ≤ p.K)
    (hdeg : (gs.map HeadToken.degree).sum + (ps.map HeadToken.degree).sum =
      tri (gs.length+ps.length))
    (hg : ∀ v ∈ gs, markedFit p gs.length ps.length n0 true v)
    (hp : ∀ v ∈ ps, markedFit p gs.length ps.length n0 false v) :
    markedBase p gs.length n0 +
      (gs.map (markedTokenScore p gs.length ps.length true)).sum +
      (ps.map (markedTokenScore p gs.length ps.length false)).sum ≤ (bound : Int) := by
  let G := gs.map fun v => (true, (⟨v.degree, markedTokenScore p gs.length ps.length true v⟩ : WeightedHead))
  let P := ps.map fun v => (false, (⟨v.degree, markedTokenScore p gs.length ps.length false v⟩ : WeightedHead))
  let cap := tri (gs.length+ps.length)+1
  let opts (b : Bool) := degreePrices p gs.length ps.length n0 b
  have ho (b : Bool) (v : WeightedHead) (hmem : (b,v) ∈ G ++ P) :
      ∃ z : Int, (v.degree,z) ∈ opts b ∧ v.surplus ≤ z := by
    rcases List.mem_append.mp hmem with hmem | hmem
    · obtain ⟨w,hw,he⟩ := List.mem_map.mp hmem
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact markedFit_degreePrice (hg w hw)
    · obtain ⟨w,hw,he⟩ := List.mem_map.mp hmem
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact markedFit_degreePrice (hp w hw)
  by_cases quick : markedQuickOK p bound gs.length ps.length n0 = true
  · let gW := gs.map fun v => (⟨v.degree, markedTokenScore p gs.length ps.length true v⟩ : WeightedHead)
    let pW := ps.map fun v => (⟨v.degree, markedTokenScore p gs.length ps.length false v⟩ : WeightedHead)
    have ng (v : WeightedHead) (hv : v ∈ gW) : ∃ z : Int,
        (v.degree,z) ∈ opts true ∧ v.surplus ≤ z := by
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      exact markedFit_degreePrice (hg w hw)
    have np (v : WeightedHead) (hv : v ∈ pW) : ∃ z : Int,
        (v.degree,z) ∈ opts false ∧ v.surplus ≤ z := by
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      exact markedFit_degreePrice (hp w hw)
    obtain ⟨g,hg',hl⟩ := independentMaximum_le (opts true) gW ng
    obtain ⟨u,hu',hr⟩ := independentMaximum_le (opts false) pW np
    have eg : independentMaximum (opts true) gs.length = some g := by
      simpa [gW,Option.mem_def] using hg'
    have ep : independentMaximum (opts false) ps.length = some u := by
      simpa [pW,Option.mem_def] using hu'
    have lim : markedBase p gs.length n0 + g + u ≤ (bound : Int) := by
      unfold markedQuickOK at quick
      change (match independentMaximum (opts true) gs.length,
        independentMaximum (opts false) ps.length with
        | some g, some u => decide (markedBase p gs.length n0 + g + u ≤ (bound : Int))
        | _, _ => true) = true at quick
      rw [eg,ep] at quick
      exact of_decide_eq_true quick
    simpa [gW,pW,totalSurplus,List.map_map,Function.comp_def] using
      (show markedBase p gs.length n0 + totalSurplus gW + totalSurplus pW ≤ (bound : Int) by omega)
  have hd : ((G++P).map fun k => k.2.degree).sum = tri (gs.length+ps.length) := by
    simpa [G,P,List.map_append,List.sum_append,Function.comp_def] using hdeg
  have hc : ((G++P).map fun k => k.2.degree).sum < cap := by
    rw [hd]; exact Nat.lt_succ_self _
  obtain ⟨z,hz,hs⟩ := degreeConvolution_le cap opts (G++P) ho hc
  have hmap : (G++P).map Prod.fst = List.replicate gs.length true ++ List.replicate ps.length false := by
    simp [G,P,List.map_append,Function.comp_def]
  have hopt : (fun b => if b then opts true else opts false) = opts := by
    funext b; cases b <;> rfl
  have hz' : markedMaximum p gs.length ps.length n0 = some z := by
    unfold markedMaximum
    change (degreeConvolution cap (fun b => if b then opts true else opts false)
      (List.replicate gs.length true ++ List.replicate ps.length false)).getD (cap-1) none = some z
    rw [hopt,← hmap, show cap-1 = tri (gs.length+ps.length) by simp [cap], ← hd]
    exact hz
  have checks : markedBase p gs.length n0 + z ≤ (bound : Int) := by
    unfold markedOK at H
    simp only [Bool.and_eq_true] at H
    have C := of_allN (of_allN (of_allN H.2 hm) hu) (by omega : n0 < p.K+1)
    have hn : ¬ (gs = [] ∧ ps = []) := by
      rintro ⟨rfl,rfl⟩; exact hpos rfl
    have qq : markedQuickOK p bound gs.length ps.length n0 = false := Bool.eq_false_iff.mpr quick
    simpa [hn,hshape,hz',qq] using C
  have hs' : (gs.map (markedTokenScore p gs.length ps.length true)).sum +
      (ps.map (markedTokenScore p gs.length ps.length false)).sum ≤ z := by
    simpa [G,P,List.map_append,List.sum_append,Function.comp_def] using hs
  omega

end Lean214.Numeric144

-- Source module: Numeric144PairedGain
namespace Lean214.Numeric144
open Numeric

theorem nonuniformGain_fields {t : Nat} {a c : Fin 10} (h : nonuniformGainOK t a c = true) :
    let p := witnessFees t a c
    let amount := pairedGainBound t a c
    highChargeOK t a c (pairedCharge t a c) = true ∧ p.converted ≤ p.external ∧
      (∀ d ≤ p.q, p.low (d+1) ≤ p.low d) ∧
      (if p.q ≤ 1 then Refined.clusterOK p (Refined.convertedOneFee t c) amount else markedOK p amount) = true := by
  unfold nonuniformGainOK at h
  dsimp only at h ⊢
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,fun _ hd => of_decide_eq_true (of_allN h.1.2 (by omega)),h.2⟩

end Lean214.Numeric144

-- Source module: Numeric144MarkedFast
namespace Lean214.Numeric144
open Numeric

theorem markedOK_of_cases {p : PairedFees} {bound : Nat}
    (empty : markedEmpty p ≤ bound)
    (h : ∀ m < 2*p.q+4, ∀ u < 2*p.q+2, ∀ n ≤ p.K, markedCase p bound m u n = true) :
    markedOK p bound = true := by
  unfold markedOK
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨empty,?_⟩
  unfold allN
  apply List.all_eq_true.mpr
  intro m hm
  apply List.all_eq_true.mpr
  intro u hu
  apply List.all_eq_true.mpr
  intro n hn
  exact h m (List.mem_range.mp hm) u (List.mem_range.mp hu) n
    (Nat.le_of_lt_succ (List.mem_range.mp hn))

theorem degreePrices_small_low {p : PairedFees} (m u : Nat) (b : Bool) {n : Nat} (hn : n ≤ p.J) :
    degreePrices p m u n b = degreePrices p m u p.J b := by
  unfold degreePrices
  congr 1
  funext o
  dsimp only
  apply congrArg (fun s : List Int => s.max?.map (o, ·))
  congr 1
  funext k
  let v : HeadToken := ⟨o,o+k⟩
  have E : markedFit p m u n b v ↔ markedFit p m u p.J b v := by
    unfold markedFit
    simp [show n ≤ p.J+(v.failures-v.degree) by omega]
  by_cases H : markedFit p m u n b v
  · rw [if_pos (show markedFit p m u n b ⟨o,o+k⟩ from H),
        if_pos (show markedFit p m u p.J b ⟨o,o+k⟩ from E.mp H)]
  · rw [if_neg (show ¬ markedFit p m u n b ⟨o,o+k⟩ from H),
        if_neg (show ¬ markedFit p m u p.J b ⟨o,o+k⟩ from fun h => H (E.mpr h))]

theorem markedBase_small_low {p : PairedFees} (m : Nat) {n : Nat} (hn : n ≤ p.J) :
    markedBase p m n ≤ markedBase p m p.J := by
  unfold markedBase
  simp only [Nat.sub_eq_zero_of_le hn,Nat.sub_self,Nat.mul_zero,Nat.zero_mul,Int.natCast_zero,sub_zero]
  exact Int.ofNat_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _)

theorem markedCase_small_low {p : PairedFees} {bound m u n : Nat} (hn : n ≤ p.J)
    (h : markedCase p bound m u p.J = true) : markedCase p bound m u n = true := by
  have dg := degreePrices_small_low m u true hn
  have dp := degreePrices_small_low m u false hn
  have hb := markedBase_small_low m hn
  unfold markedCase at h ⊢
  have E : markedMaximum p m u n = markedMaximum p m u p.J := by simp [markedMaximum,dg,dp]
  have Q : markedQuickOK p bound m u p.J = true → markedQuickOK p bound m u n = true := by
    unfold markedQuickOK
    rw [dg,dp]
    cases independentMaximum (degreePrices p m u p.J true) m <;>
      cases independentMaximum (degreePrices p m u p.J false) u <;>
      simp only [decide_eq_true_eq]
    all_goals try omega
    all_goals simp
  by_cases S : (m+u=0 || !feasibleShape p.q m u)=true
  · have R : (decide (m+u=0) || !feasibleShape p.q m u || markedQuickOK p bound m u n)=true := by
      simpa only [Bool.or_eq_true] using (Or.inl S : _ ∨ _)
    rw [if_pos R]
  · by_cases qb : markedQuickOK p bound m u p.J = true
    · have R : (decide (m+u=0) || !feasibleShape p.q m u || markedQuickOK p bound m u n)=true := by
        simpa only [Bool.or_eq_true] using (Or.inr (Q qb) : _ ∨ _)
      rw [if_pos R]
    · have R : (decide (m+u=0) || !feasibleShape p.q m u || markedQuickOK p bound m u p.J) ≠ true := by
        intro h
        simp only [Bool.or_eq_true] at h
        rcases h with U | V
        · exact S (by simpa only [Bool.or_eq_true] using U)
        · exact qb V
      rw [if_neg R] at h
      rw [E]
      split
      · rfl
      · cases v : markedMaximum p m u p.J with
        | none => rfl
        | some i =>
          rw [v] at h
          apply decide_eq_true
          have z := of_decide_eq_true h
          omega

end Lean214.Numeric144

-- Source module: Numeric144MarkedAffine
namespace Lean214.Numeric144
open Numeric

private theorem getD_ofFn' {α : Type} {n i : Nat} (f : Fin n → α) (z : α) (hi : i < n) :
    (Array.ofFn f).getD i z = f ⟨i,hi⟩ := by simp [Array.getD,hi]

private theorem degreeConvolution_affine (cap : Nat) (opts : Bool → List (Nat × Int))
    (bs : List Bool) (D slope : Int) (cs : Bool → Int)
    (fit : ∀ b o v, (o,v) ∈ opts b → D*v ≤ cs b+slope*(o : Int))
    {k : Nat} {z : Int} (hk : k < cap)
    (hz : (degreeConvolution cap opts bs).getD k none = some z) :
    D*z ≤ (bs.map cs).sum + slope*(k : Int) := by
  induction bs generalizing k z with
  | nil =>
    unfold degreeConvolution at hz
    rw [getD_ofFn' _ _ hk] at hz
    by_cases e : k = 0
    · simp [e] at hz
      subst z
      simp [e]
    · simp [e] at hz
  | cons b bs ih =>
    let old := degreeConvolution cap opts bs
    have S : degreeStep (opts b) old k = some z := by
      unfold degreeConvolution at hz
      rw [getD_ofFn' _ _ hk] at hz
      exact hz
    unfold degreeStep at S
    obtain ⟨⟨o,v⟩,hm,he⟩ := List.mem_filterMap.mp (List.max?_eq_some_iff.mp S).1
    dsimp only at he
    split_ifs at he with ho
    have hk' : k-o < cap := by omega
    cases hprev : old.getD (k-o) none with
    | none => simp [hprev] at he
    | some w =>
      simp only [hprev, Option.map_some, Option.some.injEq] at he
      subst z
      have hv := fit b o v hm
      have hw := ih hk' hprev
      simp only [List.map_cons,List.sum_cons,Int.mul_add]
      have hcast : ((k-o : Nat) : Int) + (o : Int) = k := by omega
      have hre := congrArg (slope * ·) hcast
      simp only [Int.mul_add] at hre
      omega

/- The least intercept justified by the checked degree options. -/
private theorem intercept_bound (opts : List (Nat × Int)) (D slope : Int) {o : Nat} {v : Int}
    (h : (o,v) ∈ opts) : D*v ≤ markedIntercept opts D slope+slope*(o : Int) := by
  let f := fun (p : Nat × Int) => D*p.2-slope*(p.1 : Int)
  have mem : f (o,v) ∈ opts.map f := List.mem_map_of_mem h
  cases E : (opts.map f).max? with
  | none =>
    have he := List.max?_eq_none_iff.mp E
    rw [he] at mem
    simp at mem
  | some hi =>
    have hb := (List.max?_eq_some_iff.mp E).2 _ mem
    change D*v-slope*(o : Int) ≤ hi at hb
    unfold markedIntercept
    change D*v ≤ ((opts.map f).max?).getD 0 + slope*(o : Int)
    rw [E]
    simp
    omega

theorem markedMaximum_le_of_affine {p : PairedFees} {m u n D bound : Nat} {slope : Int}
    (hD : 0 < D) (hv : markedAffineValue p m u n D slope < (D : Int)*((bound : Int)+1))
    {z : Int} (hz : markedMaximum p m u n = some z) :
    markedBase p m n + z ≤ (bound : Int) := by
  let opts := fun (b : Bool) => if b then degreePrices p m u n true else degreePrices p m u n false
  let cs := fun (b : Bool) => markedIntercept (opts b) D slope
  have hopt (b : Bool) (o : Nat) (v : Int) (hh : (o,v) ∈ opts b) :
      (D : Int)*v ≤ cs b+slope*(o : Int) := intercept_bound _ _ _ hh
  have hs := degreeConvolution_affine (tri (m+u)+1) opts
    (List.replicate m true ++ List.replicate u false) D slope cs hopt
    (k := tri (m+u)) (by omega) (by simpa [markedMaximum,opts] using hz)
  have E : ((List.replicate m true ++ List.replicate u false).map cs).sum =
      (m : Int)*cs true+(u : Int)*cs false := by simp [Int.nsmul_eq_mul]
  rw [E] at hs
  have hh : (D : Int)*markedBase p m n + (m : Int)*cs true+(u : Int)*cs false +
      slope*(tri (m+u) : Int) < (D : Int)*((bound : Int)+1) := hv
  have hstrict : (D : Int)*(markedBase p m n + z) < (D : Int)*((bound : Int)+1) := by
    rw [Int.mul_add]; omega
  by_contra H
  have hr := Int.mul_le_mul_of_nonneg_left (show (bound : Int)+1 ≤ markedBase p m n+z by omega)
    (show (0 : Int) ≤ D by omega)
  omega

end Lean214.Numeric144

-- Source module: Numeric144MarkedCertificate
namespace Lean214.Numeric144
open Numeric

theorem markedCase_of_plan {p : PairedFees} {bound m u n : Nat} {plan : AffinePlan}
    (h : markedPlanCase p bound plan m u n = true) :
    markedCase p bound m u n = true := by
  by_cases mark : (decide (m+u=0) || !feasibleShape p.q m u || markedQuickOK p bound m u n) = true
  · rw [markedCase, if_pos mark]
  unfold markedPlanCase at h
  rw [if_neg mark] at h
  let aff := (plan m u n).getD (1,defaultSlope p bound m u n)
  change (if aff.1 = 0 then markedCase p bound m u n else
    decide (markedAffineValue p m u n aff.1 aff.2 < (aff.1 : Int)*((bound : Int)+1))) = true at h
  by_cases d : aff.1 = 0
  · simpa only [if_pos d] using h
  · have hi : markedAffineValue p m u n aff.1 aff.2 < (aff.1 : Int)*((bound : Int)+1) := by
      simpa only [if_neg d,decide_eq_true_eq] using h
    rw [markedCase,if_neg mark]
    cases v : markedMaximum p m u n
    · rfl
    · have step := markedMaximum_le_of_affine (by omega : 0 < aff.1) hi v
      exact decide_eq_true step

theorem markedOK_of_certificate {p : PairedFees} {bound : Nat} {plan : AffinePlan}
    (h : markedCertOK p bound plan = true) : markedOK p bound = true := by
  unfold markedCertOK at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  refine markedOK_of_cases h.1.1 ?_
  intro m hm u hu n hn
  have row := of_allN h.2 hm
  have step := of_allN row hu
  by_cases ge : p.J ≤ n
  · have z := of_allN step (i := n-p.J) (by omega)
    have y : p.J+(n-p.J)=n := by omega
    exact markedCase_of_plan (by simpa only [y] using z)
  · have z := of_allN step (i := 0) (by have := h.1.2; omega)
    have y : p.J+0=p.J := Nat.add_zero _
    exact markedCase_small_low (by omega) (markedCase_of_plan (by simpa only [y] using z))

end Lean214.Numeric144

-- Source module: Numeric144MarkedPlanData
namespace Lean214.Numeric144

end Lean214.Numeric144

-- Source module: Numeric144PairedKernel
namespace Lean214.Numeric144
open Numeric

theorem pairedGainOK_of_kernelOK {t code : Nat} (h : pairedKernelOK t code = true) :
    pairedGainOK t (gainA code) (gainC code) = true := by
  unfold pairedKernelOK at h
  dsimp only at h
  by_cases hq : 4 ≤ (entries t (gainC code)).quota
  · rw [if_pos hq] at h
    unfold pairedGainOK
    rw [if_pos hq]
    exact h
  · rw [if_neg hq] at h
    unfold pairedGainOK
    rw [if_neg hq]
    unfold nonuniformGainOK
    dsimp only
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1,?_⟩
    by_cases hh : (witnessFees t (gainA code) (gainC code)).q ≤ 1
    · simpa only [if_pos hh] using h.2
    · rw [if_neg hh]
      apply markedOK_of_certificate
      simpa only [if_neg hh] using h.2

theorem pairedGainOK_of_cases {t code : Nat}
    (hb : pairedKernelBaseOK t code = true)
    (hr : ∀ m < 2*(witnessFees t (gainA code) (gainC code)).q + 4,
      pairedMarkedCaseOK t code m = true) :
    pairedGainOK t (gainA code) (gainC code) = true := by
  apply pairedGainOK_of_kernelOK (t := t) (code := code)
  unfold pairedKernelBaseOK at hb
  unfold pairedKernelOK
  dsimp only at hb ⊢
  by_cases hq : 4 ≤ (entries t (gainC code)).quota
  · simpa only [if_pos hq] using hb
  · rw [if_neg hq] at hb ⊢
    simp only [Bool.and_eq_true] at hb ⊢
    refine ⟨hb.1,?_⟩
    by_cases hs : (witnessFees t (gainA code) (gainC code)).q ≤ 1
    · simpa only [if_pos hs] using hb.2
    · rw [if_neg hs] at hb ⊢
      unfold markedCertOK
      rw [Bool.and_eq_true]
      exact ⟨hb.2, List.all_eq_true.mpr fun m hm => hr m (List.mem_range.mp hm)⟩

theorem pairedGainOK_easy {t code : Nat} (hb : pairedKernelBaseOK t code = true)
    (h : (witnessFees t (gainA code) (gainC code)).q ≤ 1 ∨
      4 ≤ (entries t (gainC code)).quota) :
    pairedGainOK t (gainA code) (gainC code) = true := by
  apply pairedGainOK_of_kernelOK (t := t) (code := code)
  unfold pairedKernelBaseOK at hb
  unfold pairedKernelOK
  dsimp only at hb ⊢
  rcases h with h | h
  · simpa only [if_pos h] using hb
  · simpa only [if_pos h] using hb

end Lean214.Numeric144

-- Source module: Numeric144PairedCheck1
namespace Lean214.Numeric144

theorem pairedChecked1 (code : Nat) (h : code ∈ pairedCodes1) :
    pairedGainOK 1 (gainA code) (gainC code) = true :=
  (SensitivityCampaign.pairedNumeric2144_first.1).1 code h

end Lean214.Numeric144

-- Source module: Numeric144PairedCheck2
namespace Lean214.Numeric144

theorem pairedChecked2 (code : Nat) (h : code ∈ pairedCodes2) :
    pairedGainOK 2 (gainA code) (gainC code) = true :=
  (SensitivityCampaign.pairedNumeric2144_first.2.1).1 code h

end Lean214.Numeric144

-- Source module: Numeric144PairedCheck3
namespace Lean214.Numeric144

theorem pairedChecked3 (code : Nat) (h : code ∈ pairedCodes3) :
    pairedGainOK 3 (gainA code) (gainC code) = true :=
  (SensitivityCampaign.pairedNumeric2144_first.2.2.1).1 code h

end Lean214.Numeric144

-- Source module: Numeric144PairedCheck4
namespace Lean214.Numeric144

theorem pairedChecked4 (code : Nat) (h : code ∈ pairedCodes4) :
    pairedGainOK 4 (gainA code) (gainC code) = true :=
  (SensitivityCampaign.pairedNumeric2144_first.2.2.2).1 code h

end Lean214.Numeric144

-- Source module: Numeric144PairedCheck6
namespace Lean214.Numeric144

theorem pairedChecked6 (code : Nat) (h : code ∈ pairedCodes6) :
    pairedGainOK 6 (gainA code) (gainC code) = true :=
  (SensitivityCampaign.pairedNumeric2144_second.1).1 code h

end Lean214.Numeric144

-- Source module: Numeric144PairedCheck7
namespace Lean214.Numeric144

theorem pairedChecked7 (code : Nat) (h : code ∈ pairedCodes7) :
    pairedGainOK 7 (gainA code) (gainC code) = true :=
  (SensitivityCampaign.pairedNumeric2144_second.2.1).1 code h

end Lean214.Numeric144

-- Source module: Numeric144PairedCheck8
namespace Lean214.Numeric144

theorem pairedChecked8 (code : Nat) (h : code ∈ pairedCodes8) :
    pairedGainOK 8 (gainA code) (gainC code) = true :=
  (SensitivityCampaign.pairedNumeric2144_second.2.2.1).1 code h

end Lean214.Numeric144

-- Source module: Numeric144PairedCheck9
namespace Lean214.Numeric144

theorem pairedChecked9 (code : Nat) (h : code ∈ pairedCodes9) :
    pairedGainOK 9 (gainA code) (gainC code) = true :=
  (SensitivityCampaign.pairedNumeric2144_second.2.2.2).1 code h

end Lean214.Numeric144

-- Source module: Numeric144PairedVerify
namespace Lean214.Numeric144

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def pairedCodes : Nat → List Nat
  | 1 => pairedCodes1
  | 2 => pairedCodes2
  | 3 => pairedCodes3
  | 4 => pairedCodes4
  | 6 => pairedCodes6
  | 7 => pairedCodes7
  | 8 => pairedCodes8
  | 9 => pairedCodes9
  | _ => []

private def witnessOK (t : Nat) (i j : Fin 10) : Prop :=
  let g := gainWitness t i j
  let a := gainA g
  let c := gainC g
  i ≤ a ∧ a ≤ c ∧ c ≤ j ∧ g ∈ pairedCodes t ∧ pairedGainBound t a c ≤ up (t+1) i j

private instance (t : Nat) (i j : Fin 10) : Decidable (witnessOK t i j) := by
  unfold witnessOK
  infer_instance

private theorem wit1 : ∀ i j : Fin 10, i ≤ j → witnessOK 1 i j := by decide +kernel
private theorem wit2 : ∀ i j : Fin 10, i ≤ j → witnessOK 2 i j := by decide +kernel
private theorem wit3 : ∀ i j : Fin 10, i ≤ j → witnessOK 3 i j := by decide +kernel
private theorem wit4 : ∀ i j : Fin 10, i ≤ j → witnessOK 4 i j := by decide +kernel
private theorem wit6 : ∀ i j : Fin 10, i ≤ j → witnessOK 6 i j := by decide +kernel
private theorem wit7 : ∀ i j : Fin 10, i ≤ j → witnessOK 7 i j := by decide +kernel
private theorem wit8 : ∀ i j : Fin 10, i ≤ j → witnessOK 8 i j := by decide +kernel
private theorem wit9 : ∀ i j : Fin 10, i ≤ j → witnessOK 9 i j := by decide +kernel
theorem paired_gain_witness {t : Nat} (ht : t < 10) (hp : t%5 ≠ 0)
    {i j : Fin 10} (hij : i ≤ j) :
    ∃ a c : Fin 10, i ≤ a ∧ a ≤ c ∧ c ≤ j ∧ pairedGainOK t a c = true ∧
      pairedGainBound t a c ≤ up (t+1) i j := by
  let g := gainWitness t i j
  let a := gainA g
  let c := gainC g
  have hs : t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 := by omega
  have W : witnessOK t i j := by
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wit1 i j hij
    · exact wit2 i j hij
    · exact wit3 i j hij
    · exact wit4 i j hij
    · exact wit6 i j hij
    · exact wit7 i j hij
    · exact wit8 i j hij
    · exact wit9 i j hij
  change i ≤ a ∧ a ≤ c ∧ c ≤ j ∧ g ∈ pairedCodes t ∧ _ at W
  obtain ⟨hia,hac,hcj,hm,hbd⟩ := W
  refine ⟨a,c,hia,hac,hcj,?_,hbd⟩
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pairedChecked1 g hm
  · exact pairedChecked2 g hm
  · exact pairedChecked3 g hm
  · exact pairedChecked4 g hm
  · exact pairedChecked6 g hm
  · exact pairedChecked7 g hm
  · exact pairedChecked8 g hm
  · exact pairedChecked9 g hm

end Lean214.Numeric144

-- Source module: Concrete144PairedRise
namespace Lean214.Concrete144

open Graph144 Numeric144 Paired144
open scoped Classical

set_option maxHeartbeats 2000000

theorem sourceCap_le_pack (t : Nat) : source1 t ≤ pack t := by
  let p : Fin 5 := ⟨t % 5, Nat.mod_lt _ (by decide)⟩
  have h : ∀ i : Fin 5, source1 i ≤ pack i := by decide +kernel
  simpa [source1, pack, p] using h p

/- A marked upward crossing, after fixing the two nested recipe levels. -/
def MarkedRise144 {G d : Nat} [NeZero G] (g : Signed G) (t : Nat) : Prop :=
  ∀ {I : Type} [Fintype I] (rank : (I → Bool) → Nat) (C : Nat)
    (_height : ∀ w, rank w ≤ 10)
    (_child : BoundsProfile 10 rank (fun i j => C*up t i j) (fun i j => C*down t i j))
    (x : ((Rows G d × Bool) × I) → Bool) (a c : Fin 10), a ≤ c →
    1 < (entries t c).quota → nonuniformGainOK t a c = true →
    let A := arena (d:=d) g
    composed A (recipe t) rank x < a.val+1 →
    (rising (composed A (recipe t) rank) x c.val).card ≤ C*pairedGainBound t a c

/- Lift the verified raw bounds to arbitrary rank intervals. -/
theorem pairedRise {G d : Nat} [NeZero G] (g : Signed G) (t : Nat) (ht : t < 10) (hp : t%5 ≠ 0)
    (caps : PairedCaps144 g t) (marked : MarkedRise144 (d:=d) g t) : PairedRise144 (d := d) g t := by
  classical
  intro I _ rank C height child x i j ij start
  obtain ⟨a,c,ia,ac,cj,checked,amount⟩ := paired_gain_witness ht hp ij
  let A := arena (d:=d) g
  let R := recipe t
  let input := fun v b w => x ((v,b),w)
  have old : composed A R rank x < a.val+1 :=
    start.trans_le (Nat.succ_le_succ ia)
  have bill : (rising (composed A R rank) x c.val).card ≤ C*pairedGainBound t a c := by
    unfold pairedGainOK at checked
    by_cases uniform : 4 ≤ (entries t c).quota
    · rw [if_pos uniform] at checked
      exact pairedUniformRise g t hp caps.ordinary rank height C child x ac uniform checked old
    · rw [if_neg uniform] at checked
      by_cases cluster : (entries t c).quota ≤ 1
      · rw [rising_eq_parentRises]
        obtain ⟨charge,_,mono,hcheck⟩ := nonuniformGain_fields checked
        rw [if_pos (show (witnessFees t a c).q ≤ 1 from cluster)] at hcheck
        exact refined_cluster_gain g t a c rank input C child height
          (recipe_entries t hp a c ac) (recipe_regular t hp a) (recipe_regular t hp c)
          (recipe_nested A t hp) old cluster caps.ordinary charge (mono 0 (Nat.zero_le _))
          (caps.bySourceCount a c (pairedCharge t a c)) hcheck
      · exact marked rank C height child x a c ac (by omega) checked old
  exact (Finset.card_le_card (rising_antitone (composed A R rank) x cj)).trans
    (bill.trans (Nat.mul_le_mul_left _ amount))

end Lean214.Concrete144

-- Source module: Paired144MarkedEnvelope
/-! The marked upper envelope for high-row charges and low-tier capacities. -/
namespace Lean214.Paired144

open scoped BigOperators
open Numeric144 (PairedFees)

def markedLowBase (p : PairedFees) : Nat :=
  ∑ t ∈ Finset.range (p.q+1), ((2*t+1)*p.K)*p.weight t

def markedRow (p : PairedFees) (m u : Nat) (b : Bool) (tk : Numeric.HeadToken) : Int :=
  ((p.charge b tk.failures (Numeric.hitCap m u tk.degree b)).getD 0 : Nat) +
    (if b then (tk.failures-tk.degree)*p.external else 0 : Nat) -
    (∑ r ∈ Finset.Ico 1 (p.q+1), ((if tk.degree ≤ r then
      p.K-p.J-(tk.failures-r) else 0)*p.weight r) : Nat)

def markedBase (p : PairedFees) (m n0 : Nat) : Int :=
  (n0 * p.weight 0 : Nat) +
    (∑ t ∈ Finset.Ico 1 (p.q+1), ((2*t+1)*p.K)*p.weight t : Nat) -
    (m*(n0-p.J)*(p.external-p.converted) : Nat)

def markedFits (p : PairedFees) (m u n0 : Nat) (b : Bool) (tk : Numeric.HeadToken) : Prop :=
  tk.degree ≤ m+u-1 ∧ tk.degree ≤ p.q+(if b then 1 else 0) ∧
  tk.degree ≤ tk.failures ∧ tk.failures ≤ p.q+1 ∧
  n0 ≤ p.J + (tk.failures-tk.degree) ∧
  (p.charge b tk.failures (Numeric.hitCap m u tk.degree b)).isSome

structure MarkedEnvelope (p : PairedFees) (amount : Nat) : Prop where
  empty : markedLowBase p - p.K * min (p.weight 0) (p.weight 1) ≤ amount
  marked : ∀ (gs ps : List Numeric.HeadToken) (n0 : Nat),
    gs.length < 2*p.q+4 → ps.length < 2*p.q+2 →
    Numeric.feasibleShape p.q gs.length ps.length = true →
    n0 ≤ p.K → 0 < gs.length + ps.length →
    (gs.map Numeric.HeadToken.degree).sum + (ps.map Numeric.HeadToken.degree).sum =
      Numeric.tri (gs.length+ps.length) →
    (∀ v∈gs, markedFits p gs.length ps.length n0 true v) →
    (∀ v∈ps, markedFits p gs.length ps.length n0 false v) →
    markedBase p gs.length n0 +
      (gs.map (markedRow p gs.length ps.length true)).sum +
      (ps.map (markedRow p gs.length ps.length false)).sum ≤ (amount : Int)

end Lean214.Paired144

-- Source module: Paired144MarkedVerify
/-! The computed marked envelope checks the same finite sums used in the row proof. -/
namespace Lean214.Paired144

open scoped BigOperators
open Numeric144 (PairedFees)

private theorem sum_range_list (q : Nat) (f : Nat → Nat) :
    (∑ t ∈ Finset.range q, f t) = ((List.range q).map f).sum := by
  rw [← List.toFinset_range, List.sum_toFinset f List.nodup_range]

private theorem sum_Ico_list (q : Nat) (f : Nat → Nat) :
    (∑ t ∈ Finset.Ico 1 (q+1), f t) = ((List.range q).map (fun r => f (r+1))).sum := by
  rw [Finset.sum_Ico_eq_sum_range, show q+1-1=q by omega, sum_range_list]
  simp only [Nat.add_comm 1]

private theorem markedRow_eq (p : PairedFees) (m u : Nat) (b : Bool) (tok : Numeric.HeadToken) :
    markedRow p m u b tok = Numeric144.markedTokenScore p m u b tok := by
  unfold markedRow Numeric144.markedTokenScore Numeric144.markedDiscount
  rw [sum_Ico_list]


private theorem markedBase_eq (p : PairedFees) (m n0 : Nat) :
    markedBase p m n0 = Numeric144.markedBase p m n0 := by
  unfold markedBase Numeric144.markedBase
  rw [sum_Ico_list]
  push_cast
  rfl

theorem marked_envelope_of_check {p : PairedFees} {bound : Nat} (chk : Numeric144.markedOK p bound = true) :
    MarkedEnvelope p bound where
  empty := by
    have h := Numeric144.markedOK_empty chk
    simpa [markedLowBase, sum_range_list, Numeric144.markedEmpty] using h
  marked gs ps n0 hm hp hShape hn0 hPos hDeg hg hPure := by
    have eq (b : Bool) : markedRow p gs.length ps.length b =
        Numeric144.markedTokenScore p gs.length ps.length b :=
      funext (markedRow_eq p gs.length ps.length b)
    rw [markedBase_eq, eq true, eq false]
    exact Numeric144.markedOK_bound chk gs ps n0 hm hp hShape (by omega) hn0 hDeg hg hPure

end Lean214.Paired144

-- Source module: Paired144HighGeom
namespace Lean214.Paired144
open Graph144
open scoped Classical BigOperators

/- The underlying tournament forgets which sockets a physical arc tests. -/
def skeleton {N : Nat} (A : Arena N) : Lean214.Arena N where
  arrows := arrows A
  selector := fun _ _ => none
  loopless v := by
    intro h
    obtain ⟨b,hb⟩ := mem_arrows.mp h
    exact A.loopless v b hb

theorem arena_tournament {G d : Nat} [NeZero G] (g : Signed G) :
    Transfer.Tournament (skeleton (arena (d:=d) g)) :=
  ⟨fun _ _ => arena_arrows_asymm,fun _ _ => arena_arrows_total⟩

section
variable {G d : Nat} [NeZero G] (g : Signed G)
  (x : Rows G d → Bool → Nat) (c : RowSpec)

local notation "A" => arena (d:=d) g
local notation "H" => highCandidates A x c
local notation "B" => guardCandidates A x c

noncomputable def ordinaryDegree (v : Rows G d) : Nat :=
  (arrows A v ∩ H).card

noncomputable def ordinaryHits (v : Rows G d) : Nat :=
  min 2 (min ((B).card - (if v ∈ B then 1 else 0)) ((H).card-1-ordinaryDegree g x c v))

theorem ordinary_degree_card (v : Rows G d) : ordinaryDegree g x c v = (paidSlots g x c false v).card :=
  (paid_card_rep g x c v).symm

theorem ordinary_degrees_sum :
    ∑ v ∈ H, ordinaryDegree g x c v = Numeric.tri (H).card :=
  Transfer.high_degrees_sum (arena_tournament (d:=d) g) H

theorem ordinary_hit_cap (hB : B ⊆ H) {v : Rows G d} (hv : v ∈ H) :
    (hitSockets A x (paidSlots g x c false) c v).card ≤ ordinaryHits g x c v ∧
      ordinaryHits g x c v < 3 := by
  obtain ⟨b1,b2⟩ := Transfer.incoming_card_limit (arena_tournament (d:=d) g) hB hv
  have h := paid_hit_card g x c v
  refine ⟨le_min ((le_min_iff.mp h).1) (le_min ((le_min_iff.mp h).2.trans b1)
    ((le_min_iff.mp h).2.trans b2)), ?_⟩
  exact (Nat.min_le_left _ _).trans_lt (by decide)

theorem ordinary_degree_size {v : Rows G d} (hv : v ∈ H) :
    ordinaryDegree g x c v ≤ (H).card-1 := by
  have hs : arrows A v ∩ H ⊆ (H).erase v := by
    intro w hw
    obtain ⟨ha,hh⟩ := Finset.mem_inter.mp hw
    have hn : w ≠ v := fun he => (skeleton A).loopless v (he ▸ ha)
    exact Finset.mem_erase.mpr ⟨hn,hh⟩
  have h := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem hv] at h
  exact h

theorem ordinary_parts (hB : B ⊆ H) :
    (B).card + (H \ B).card = (H).card := by
  rw [Finset.card_sdiff_of_subset hB]
  have h := Finset.card_le_card hB
  omega

theorem ordinary_hits_eq (hB : B ⊆ H) (v : Rows G d) :
    ordinaryHits g x c v =
      Numeric.hitCap (B).card (H \ B).card (ordinaryDegree g x c v) (decide (v ∈ B)) := by
  simp only [ordinaryHits, Numeric.hitCap, ordinary_parts g x c hB, decide_eq_true_eq]

theorem ordinary_degree_le_fail (v : Rows G d) :
    ordinaryDegree g x c v ≤ failCount A c x v := by
  rw [ordinary_degree_card]
  exact paid_card_le_fail _ _ _ _ _

theorem ordinary_grade_quota {v : Rows G d} (hv : v ∈ H) :
    failCount A c x v ≤ c.quota + if v ∈ B then 1 else 0 := by
  by_cases hb : v ∈ B
  · have h := (Finset.mem_filter.mp hb).2
    have h1 := h.1
    have h2 := h.2.1
    simp only [if_pos hb]
    omega
  · have h := (Finset.mem_filter.mp hv).2.2.resolve_right
      (fun hg => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩))
    simpa [hb] using h.1

theorem ordinary_shape (hB : B ⊆ H) :
    (B).card < 2*c.quota+4 ∧ (H \ B).card < 2*c.quota+2 ∧
      Numeric.feasibleShape c.quota (B).card (H \ B).card = true := by
  let P := H \ B
  have eq := ordinary_parts g x c hB
  have hP : P ⊆ H := Finset.sdiff_subset
  have fg : ∀ v ∈ B, ordinaryDegree g x c v ≤ c.quota+1 := by
    intro v hv
    have h := ordinary_grade_quota g x c (hB hv)
    exact (ordinary_degree_le_fail g x c v).trans (by simpa [hv] using h)
  have fp : ∀ v ∈ P, ordinaryDegree g x c v ≤ c.quota := by
    intro v hv
    have h := ordinary_grade_quota g x c (hP hv)
    exact (ordinary_degree_le_fail g x c v).trans (by simpa [(Finset.mem_sdiff.mp hv).2] using h)
  have psize : P.card ≤ 2*c.quota+1 :=
    Transfer.all_lengths (arena_tournament (d:=d) g) P _ (by
      intro v hv
      exact (Finset.card_le_card (Finset.inter_subset_inter_left hP)).trans (fp v hv))
  have hsize : (H).card ≤ 2*(c.quota+1)+1 :=
    Transfer.all_lengths (arena_tournament (d:=d) g) H _ (by
      intro v hv
      by_cases h : v ∈ B
      · exact fg v h
      · exact (fp v (Finset.mem_sdiff.mpr ⟨hv,h⟩)).trans (Nat.le_succ _))
  have htr : Numeric.tri (H).card ≤ (B).card*(c.quota+1)+P.card*c.quota := by
    calc
      _ = ∑ v ∈ H, ordinaryDegree g x c v := (ordinary_degrees_sum g x c).symm
      _ = (∑ v ∈ P, ordinaryDegree g x c v) + ∑ v ∈ B, ordinaryDegree g x c v :=
        (Finset.sum_sdiff hB).symm
      _ ≤ (∑ _ ∈ P, c.quota) + ∑ _ ∈ B, (c.quota+1) :=
        Nat.add_le_add (Finset.sum_le_sum fp) (Finset.sum_le_sum fg)
      _ = _ := by simp [Nat.add_comm]
  change (B).card < 2*c.quota+4 ∧ P.card < 2*c.quota+2 ∧ Numeric.feasibleShape c.quota (B).card P.card = true
  refine ⟨by have := Finset.card_le_card hB; omega, by omega,?_⟩
  have he : (B).card + P.card = (H).card := eq
  unfold Numeric.feasibleShape
  rw [he]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega,htr⟩

end
end Lean214.Paired144

-- Source module: Paired144MarkedGain
/-! The marked positive-tier transfer connects row geometry to a
finite envelope on the multiset of high-row degrees and charges. -/
namespace Lean214.Paired144

open Graph144 Transfer
open scoped Classical BigOperators

open Numeric144 (PairedFees)

private theorem maxN_upper {n : Nat} (f : Nat → Nat) {m : Nat} (h : ∀ i < n, f i ≤ m) :
    Numeric.maxN n f ≤ m := by
  have aux (xs : List Nat) (g : ∀ i∈xs, f i ≤ m) (z : Nat) (hz : z ≤ m) :
      xs.foldl (fun a i => max a (f i)) z ≤ m := by
    induction xs generalizing z with
    | nil => exact hz
    | cons x xs ih =>
      exact ih (fun i hi => g i (by simp [hi])) _ (max_le hz (g x (by simp)))
  exact aux _ (fun i hi => h i (List.mem_range.mp hi)) _ (Nat.zero_le _)

private theorem tailFee_antitone (down : Nat → Nat → Nat) (g : Nat) {i j : Nat} (h : i ≤ j) :
    tailFee down g j ≤ tailFee down g i := by
  unfold tailFee
  apply maxN_upper
  intro k hk
  have he : i+(j+k-i) = j+k := by omega
  rw [← he]
  exact Numeric.le_maxN (n := 10-i) (i := j+k-i) (fun s => down g (i+s)) (by omega)

private theorem combine_marked
    {actual high ext w0 pos save discount highG highP saveG saveP bound : Int}
    (paid : actual ≤ high + ext + w0 + pos - save - discount)
    (num : w0 + pos - discount + (highG + ext - saveG) + (highP - saveP) ≤ bound)
    (hs : highG + highP = high) (ss : saveG + saveP = save) : actual ≤ bound := by
  omega

set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

section Crossing
variable {G d : Nat} [NeZero G] (g : Signed G) {I : Type} [Fintype I] [DecidableEq I]
  (t : Nat) (rank : (I → Bool) → Nat) (input : Rows G d → Bool → I → Bool) (C : Nat)
  (child : BoundsProfile 10 rank (fun i j => C*Numeric144.up t i j)
    (fun i j => C*Numeric144.down t i j)) (height : ∀ z, rank z ≤ 10)
  (i j : Fin 10) (ht : t%5 ≠ 0) (hij : i ≤ j)

local notation "A" => arena (d:=d) g
local notation "X" => (fun v b => rank (input v b))
local notation "eC" => Numeric144.entries t j
local notation "cfg" => Numeric.Entry.toRowSpec eC
local notation "L" => lowCandidates A X cfg
local notation "H" => highCandidates A X cfg
local notation "B" => guardCandidates A X cfg

include child height ht hij

theorem marked_gain (fee : Bool → Nat → Nat → Option Nat) (amount : Nat)
    (start : gateRank A (recipe t) X < i.val+1)
    (hc : Numeric144.highChargeOK t i j fee = true)
    (qpos : 1 ≤ (eC).quota)
    (hmono : ∀ r ≤ (eC).quota, lowFee (Numeric144.up t) eC (r+1) ≤ lowFee (Numeric144.up t) eC r)
    (hJK : Numeric144.source1 t ≤ Numeric144.pack t)
    (hK : ∀ U, g.coherent U → U.card ≤ Numeric144.pack t)
    (hJ : ∀ m U, g.coherent U → g.sourced {m} U → U.card ≤ Numeric144.source1 t)
    (env : MarkedEnvelope (Numeric144.pairedFees t i j fee) amount) :
    (parentRises A (recipe t) (postAt rank input) j).card ≤ C*amount := by
  classical
  let P := H \ B
  let p := Numeric144.pairedFees t i j fee
  have env' : MarkedEnvelope p amount := env
  have pQuota : p.q = (cfg).quota := rfl
  have pJ : p.J = Numeric144.source1 t := rfl
  let F := failCount A cfg X
  let deg := ordinaryDegree g X cfg
  let hits := ordinaryHits g X cfg
  let res (v : Rows G d) := F v-deg v
  let rep (v : Rows G d) := (convertedSlots g X cfg false v).card
  let high (v : Rows G d) := (fee (decide (v ∈ B)) (F v) (hits v)).getD 0
  let save r (v : Rows G d) := tierSaving g X cfg H p.K p.J r v
  let n0 := (lowPrefix g X cfg 0).card
  have ra := recipe_regular t ht i
  have rc := recipe_regular t ht j
  have ord := recipe_entries t ht i j hij
  have sub : B ⊆ H := guard_subset_high g X cfg rc
  have eqParts : (B).card + P.card = (H).card := ordinary_parts g X cfg sub
  have hs := raw_ordinary_cost g (Numeric144.entries t) rank input (Numeric144.up t)
    (Numeric144.down t) C child height i j false hits (fun b d h => (fee b d h).getD 0)
    ra rc ord (recipe_nested A t ht) start (Numeric144.highChargeOK_plain hc)
    (fun v hv => ordinary_hit_cap g X cfg sub hv)
  have raw :
      (parentRises A (recipe t) (postAt rank input) j).card ≤ C*(
        (∑ v∈L, p.low (F v)) + (∑ v∈H, high v) +
        ∑ v∈B, ((res v-rep v)*p.external+rep v*p.converted)) := by
    have h := hs.2
    simp only [←ordinary_degree_card] at h
    exact h
  have hlgrade : ∀ v∈L, F v ≤ p.q := by
    intro v hv
    exact (Finset.mem_filter.mp hv).2.1.1
  have ft (r : Nat) : tierPopulation L F r = (lowPrefix g X cfg r).card := rfl
  have hz : p.low (p.q+1) = 0 := by
    unfold p Numeric144.pairedFees lowFee
    simp
  have cap (r : Nat) : tierPopulation L F r ≤ (2*r+1)*p.K := by
    rw [ft]
    have h := pack_bound (g:=g) (x:=X) (a:=(cfg).guard) p.K r hK
      (S := lowPrefix g X cfg r) (fun v hv => prefix_active g X cfg rc hv)
      (fun v hv => (conflict_out_le A X cfg (lowPrefix g X cfg r) v).trans (Finset.mem_filter.mp hv).2)
    simpa [Nat.mul_comm] using h
  have zeroBound : n0 ≤ p.K := by simpa only [ft, Nat.mul_zero, Nat.zero_add, Nat.one_mul] using cap 0
  by_cases he : (H) = ∅
  · have hb : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun v hv => by simpa [he] using sub hv)
    have joint : tierPopulation L F 0 + tierPopulation L F 1 ≤ 3*p.K := by
      have hh := low_one_pack g X cfg p.K rc hK
      rw [he] at hh
      simpa [ft, Nat.add_comm] using hh
    have bill := empty_tier_bill L F p.q p.K p.low qpos hlgrade hmono hz (fun r _ => cap r) joint
    have hBill := bill.trans env.empty
    simp only [he,hb,Finset.sum_empty,Nat.add_zero] at raw
    exact raw.trans (Nat.mul_le_mul_left C hBill)
  · have own : (H).Nonempty := Finset.nonempty_iff_ne_empty.mpr he
    have resCap (v : Rows G d) : rep v ≤ res v := by
      simpa only [rep,res,F,deg,ordinary_degree_card] using converted_le_residual g X cfg false v
    have convertBound (v : Rows G d) (hv : v∈H) : n0 ≤ p.J+rep v := by
      have hm : ({v} : Finset (Rows G d)) ⊆ H := Finset.singleton_subset_iff.mpr hv
      have hh := low_marked_pack g X cfg false hm rc p.J (by simpa only [pJ,Finset.image_singleton] using hJ (rowGroup v))
      simpa only [n0,rep,Finset.sum_singleton] using hh
    have capMarked (r : Nat) : tierPopulation L F r + ∑ v∈H, save r v ≤ (2*r+1)*p.K := by
      rw [ft]
      exact tier_pack_bound p.K p.J r hJK hK hJ (lowPrefix g X cfg r) H
        (low_prefix_disjoint g X cfg r) (fun v hv => prefix_active g X cfg rc hv)
        (fun v hv => high_full g X cfg hv) (fun v hv => (Finset.mem_filter.mp hv).2)
    have hfee : p.converted ≤ p.external := by
      have cut := (ra.above_guard 0 (Nat.zero_le _)).trans (ord.lower 0 (Nat.zero_le _))
      exact tailFee_antitone _ _ (Nat.le_of_succ_le_succ cut)
    have paid := marked_tier_bill L H B F p.q p.K p.J p.external p.converted p.low res rep high save
      hlgrade hmono hz (fun r _ _ => capMarked r) (fun v _ => resCap v)
      (fun v hv => convertBound v (sub hv)) hfee
    have hfit (v : Rows G d) (hv : v ∈ H) :
        markedFits p (B).card P.card n0 (decide (v∈B)) ⟨deg v,F v⟩ := by
      have h4 := ordinary_grade_quota g X cfg hv
      have h3 := ordinary_degree_le_fail g X cfg v
      have h4' : F v ≤ p.q+1 := by
        change F v ≤ (eC).quota+1
        exact h4.trans (Nat.add_le_add_left (by split <;> omega) _)
      have h2 : deg v ≤ p.q + (if decide (v∈B) then 1 else 0) :=
        h3.trans (by simpa only [pQuota,decide_eq_true_eq] using h4)
      have h5 : n0 ≤ p.J+(F v-deg v) :=
        (convertBound v hv).trans (Nat.add_le_add_left (resCap v) _)
      have hh := (ordinary_hit_cap g X cfg sub hv).2
      have eh := ordinary_hits_eq g X cfg sub v
      have h6 := Numeric144.highChargeOK_present hc h4' hh (hs.1 v hv)
      change (fee (decide (v∈B)) (F v) (ordinaryHits g X cfg v)).isSome = true at h6
      rw [eh] at h6
      exact ⟨by rw [eqParts]; exact ordinary_degree_size g X cfg hv,h2,h3,h4',h5,h6⟩
    let tk (v : Rows G d) : Numeric.HeadToken := ⟨deg v,F v⟩
    let gs := (B).toList.map tk
    let ps := P.toList.map tk
    have gLen : gs.length = (B).card := by simp [gs]
    have pLen : ps.length = P.card := by simp [ps]
    obtain ⟨mg,mp,shape⟩ := ordinary_shape g X cfg sub
    have ds : (gs.map Numeric.HeadToken.degree).sum + (ps.map Numeric.HeadToken.degree).sum =
        Numeric.tri (gs.length+ps.length) := by
      rw [gLen,pLen,eqParts]
      simp only [gs,ps,List.map_map,Finset.sum_map_toList,Function.comp_def,tk]
      rw [Nat.add_comm, Finset.sum_sdiff sub]
      exact ordinary_degrees_sum g X cfg
    have gb : ∀ v∈gs, markedFits p gs.length ps.length n0 true v := by
      intro w hw
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
      have hv := Finset.mem_toList.mp hv
      rw [gLen,pLen]
      simpa only [tk, decide_eq_true hv] using hfit v (sub hv)
    have pb : ∀ v∈ps, markedFits p gs.length ps.length n0 false v := by
      intro w hw
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
      obtain ⟨hv,hv'⟩ := Finset.mem_sdiff.mp (Finset.mem_toList.mp hv)
      rw [gLen,pLen]
      simpa only [tk, decide_eq_false hv'] using hfit v hv
    have num := env'.marked gs ps n0
      (by simpa only [gLen,pQuota] using mg) (by simpa only [pLen,pQuota] using mp)
      (by simpa only [gLen,pLen,pQuota] using shape)
      zeroBound (by rw [gLen,pLen,eqParts]; exact Finset.card_pos.mpr own) ds gb pb
    rw [gLen,pLen] at num
    simp only [gs,ps,List.map_map,Finset.sum_map_toList,Function.comp_def] at num
    have merge (v : Rows G d) :
        markedRow p (B).card P.card (decide (v∈B)) (tk v) =
          (high v : Int) + (if v∈B then res v*p.external else 0 : Nat) -
          ∑ r ∈ Finset.Ico 1 (p.q+1), (save r v : Int)*(p.weight r : Int) := by
      unfold markedRow
      simp only [tk, high, res, deg, hits, ordinary_hits_eq g X cfg sub, decide_eq_true_eq]
      congr 1
      simp only [Nat.cast_sum, Nat.cast_mul]
      apply Finset.sum_congr rfl
      intro r hr
      rfl
    have gMerge (v : Rows G d) (hv : v∈B) :
        markedRow p (B).card P.card true (tk v) =
          (high v : Int) + (res v*p.external : Nat) -
          ∑ r ∈ Finset.Ico 1 (p.q+1), (save r v : Int)*(p.weight r : Int) := by
      simpa only [decide_eq_true hv,if_pos hv] using merge v
    have pMerge (v : Rows G d) (hv : v∈P) :
        markedRow p (B).card P.card false (tk v) =
          (high v : Int) -
          ∑ r ∈ Finset.Ico 1 (p.q+1), (save r v : Int)*(p.weight r : Int) := by
      have hnb := (Finset.mem_sdiff.mp hv).2
      simpa only [decide_eq_false hnb,if_neg hnb,Int.natCast_zero,add_zero] using merge v
    rw [Finset.sum_congr rfl gMerge, Finset.sum_congr rfl pMerge] at num
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib] at num
    have mergeSum (f : Rows G d → Int) : (∑ v∈B, f v) + (∑ v∈P, f v) = ∑ v∈H, f v := by
      rw [add_comm, Finset.sum_sdiff sub]
    have hHigh := mergeSum (fun v => (high v : Int))
    have hSave := mergeSum (fun v => ∑ r ∈ Finset.Ico 1 (p.q+1), (save r v : Int)*(p.weight r : Int))
    unfold markedBase at num
    have pWeight : p.weight = tierWeight p.low := rfl
    have hN0 : tierPopulation L F 0 = n0 := rfl
    rw [hN0, ← pWeight] at paid
    push_cast at num paid
    have hFinal :
      (↑((∑ v∈L, p.low (F v)) + (∑ v∈H, high v) +
        ∑ v∈B, ((res v-rep v)*p.external+rep v*p.converted)) : Int) ≤ (amount : Int) := by
      push_cast
      exact combine_marked paid num hHigh hSave
    exact raw.trans (Nat.mul_le_mul_left C (Int.ofNat_le.mp hFinal))

end Crossing

end Lean214.Paired144

-- Source module: Paired144ConcreteMarked
namespace Lean214.Paired144

open Graph144 Transfer

/- The finite marked checker gives the paired rising-transfer estimate for
all stages with positive-tier source savings. -/
theorem concrete_marked_gain {G d : Nat} [NeZero G] (g : Signed G)
    {I : Type} [Fintype I] [DecidableEq I] (t : Nat) (rank : (I → Bool) → Nat)
    (input : Rows G d → Bool → I → Bool) (C : Nat)
    (child : BoundsProfile 10 rank (fun i j => C*Numeric144.up t i j)
      (fun i j => C*Numeric144.down t i j))
    (height : ∀ x, rank x ≤ 10) (i j : Fin 10) (ht : t % 5 ≠ 0) (hij : i ≤ j)
    (start : gateRank (arena (d:=d) g) (recipe t) (fun v b => rank (input v b)) < i.val+1)
    (hq : 1 < (Numeric144.entries t j).quota)
    (checked : Numeric144.nonuniformGainOK t i j = true)
    (hJK : Numeric144.source1 t ≤ Numeric144.pack t)
    (hK : ∀ U, g.coherent U → U.card ≤ Numeric144.pack t)
    (hJ : ∀ m U, g.coherent U → g.sourced {m} U → U.card ≤ Numeric144.source1 t) :
    (parentRises (arena (d:=d) g) (recipe t) (postAt rank input) j).card ≤
      C * Numeric144.pairedGainBound t i j := by
  obtain ⟨hc,_,hm,hcMark⟩ := Numeric144.nonuniformGain_fields checked
  have hq' : ¬ (Numeric144.witnessFees t i j).q ≤ 1 := Nat.not_le.mpr hq
  rw [if_neg hq'] at hcMark
  exact marked_gain g t rank input C child height i j ht hij _ _ start hc
    (Nat.le_of_lt hq) hm hJK hK hJ (marked_envelope_of_check hcMark)

end Lean214.Paired144

-- Source module: Solution144
namespace Lean214.Concrete144

open Graph144 Numeric144 Paired144
open scoped Classical

set_option maxHeartbeats 1000000

theorem markedRise {G d : Nat} [NeZero G] (g : Signed G) (t : Nat) (hp : t%5 ≠ 0)
    (caps : PairedCaps144 g t) : MarkedRise144 (d:=d) g t := by
  classical
  intro I _ rank C height child x a c ac quota checked A start
  rw [rising_eq_parentRises]
  exact concrete_marked_gain g t rank (fun v b w => x ((v,b),w)) C child height
    a c hp ac start quota checked (sourceCap_le_pack t) caps.ordinary caps.singleton

theorem concretePairedRise {G d : Nat} [NeZero G] (g : Signed G) (t : Nat) (ht : t<10)
    (hp : t%5 ≠ 0) (caps : PairedCaps144 g t) : PairedRise144 (d:=d) g t :=
  pairedRise g t ht hp caps (markedRise g t hp caps)

end Lean214.Concrete144


namespace Lean214.Concrete144

open Graph144 Numeric144 Paired144
open scoped Classical

private theorem concreteTransfers3201 (t : Fin 10) :
    StageBounds (stages signedStages144 ⟨t.val % 5, by omega⟩) t.val := by
  fin_cases t
  · exact unaryStageTransfer unaryConcreteWarm 0 (Or.inl rfl)
  · exact pairedStageWithRise (d := 8) signed181 (t := 1) (by decide) (by decide)
      (fun v => (Paired144.arena_slots_card signed181 v).trans_le (by decide))
      (concretePairedRise signed181 1 (by decide) (by decide) (pairedCaps181First 1 rfl))
  · exact pairedStageWithRise (d := 20) signed145 (t := 2) (by decide) (by decide)
      (fun v => (Paired144.arena_slots_card signed145 v).trans_le (by decide))
      (concretePairedRise signed145 2 (by decide) (by decide) (pairedCaps145 2 rfl))
  · exact pairedStageWithRise (d := 15) signed181 (t := 3) (by decide) (by decide)
      (fun v => (Paired144.arena_slots_card signed181 v).trans_le (by decide))
      (concretePairedRise signed181 3 (by decide) (by decide) (pairedCaps181Last 3 rfl))
  · exact pairedStageWithRise (d := 15) signed181 (t := 4) (by decide) (by decide)
      (fun v => (Paired144.arena_slots_card signed181 v).trans_le (by decide))
      (concretePairedRise signed181 4 (by decide) (by decide) (pairedCaps181Final 4 rfl))
  · exact unaryStageTransfer unaryConcreteWarm 5 (Or.inr rfl)
  · exact pairedStageWithRise (d := 8) signed181 (t := 6) (by decide) (by decide)
      (fun v => (Paired144.arena_slots_card signed181 v).trans_le (by decide))
      (concretePairedRise signed181 6 (by decide) (by decide) (pairedCaps181First 6 rfl))
  · exact pairedStageWithRise (d := 20) signed145 (t := 7) (by decide) (by decide)
      (fun v => (Paired144.arena_slots_card signed145 v).trans_le (by decide))
      (concretePairedRise signed145 7 (by decide) (by decide) (pairedCaps145 7 rfl))
  · exact pairedStageWithRise (d := 15) signed181 (t := 8) (by decide) (by decide)
      (fun v => (Paired144.arena_slots_card signed181 v).trans_le (by decide))
      (concretePairedRise signed181 8 (by decide) (by decide) (pairedCaps181Last 8 rfl))
  · exact pairedStageWithRise (d := 15) signed181 (t := 9) (by decide) (by decide)
      (fun v => (Paired144.arena_slots_card signed181 v).trans_le (by decide))
      (concretePairedRise signed181 9 (by decide) (by decide) (pairedCaps181Final 9 rfl))

noncomputable def concreteCert3201 : Certificate144 := certificate signedStages144 concreteTransfers3201

end Lean214.Concrete144

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 4096 in
private theorem refinedGap3201 : Lean214.sensitivityFactor144 ^ 3201 < Lean214.blockFactor144 ^ 1493 := by
  decide +kernel

private theorem gap3201 (s bs : ℕ → ℕ) (C : ℕ)
    (hlower : ∀ m, 2 ^ m ≤ s m)
    (hupper : ∀ m, s m ≤ C * Lean214.sensitivityFactor144 ^ m)
    (hblock : ∀ m, Lean214.blockFactor144 ^ m ≤ bs m)
    (S : ℕ) :
    ∃ m, S ≤ s m ∧ (s m : ℝ) ^ (((3201 : ℝ) / 1493)) ≤ (bs m : ℝ) := by
  classical
  let r : ℝ := (Lean214.sensitivityFactor144 : ℝ) ^ (3201 : ℕ)
  let b : ℝ := (Lean214.blockFactor144 : ℝ) ^ (1493 : ℕ)
  have rpos : 0 < r := by dsimp [r, Lean214.sensitivityFactor144, _root_.Lean214.Numeric144.resetFactor]; positivity
  have hrb : r < b := by
    simpa only [r, b, Nat.cast_pow] using (Nat.cast_lt (α := ℝ)).mpr refinedGap3201
  have hratio : 1 < b / r := (one_lt_div rpos).mpr hrb
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ((C : ℝ) ^ (3201 : ℕ)) hratio
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (S : ℝ) (show 1 < (2 : ℝ) by norm_num)
  let m := max M N
  have hmM : m ≥ M := le_max_left M N
  have hmN : m ≥ N := le_max_right M N
  have hmS : S ≤ s m := by
    have L : (S : ℝ) ≤ (2 : ℝ) ^ m :=
      hN.le.trans (pow_le_pow_right₀ (by norm_num) hmN)
    exact le_trans (by exact_mod_cast L) (hlower m)
  refine ⟨m, hmS, ?_⟩
  let sm := s m
  let bsm := bs m
  have habsorb : (C : ℝ) ^ (3201 : ℕ) ≤ (b / r) ^ m :=
    hM.le.trans (pow_le_pow_right₀ hratio.le hmM)
  have hv : (C : ℝ) ^ (3201 : ℕ) * r ^ m ≤ b ^ m :=
    (le_div_iff₀ (pow_pos rpos m)).mp (by simpa only [div_pow] using habsorb)
  have hs : (sm : ℝ) ≤ (C : ℝ) * (Lean214.sensitivityFactor144 : ℝ) ^ m := by
    exact_mod_cast hupper m
  have hb : (Lean214.blockFactor144 : ℝ) ^ m ≤ (bsm : ℝ) := by
    exact_mod_cast hblock m
  have hp : (sm : ℝ) ^ (3201 : ℕ) ≤ (bsm : ℝ) ^ (1493 : ℕ) := by
    calc
      (sm : ℝ) ^ (3201 : ℕ) ≤ ((C : ℝ) * (Lean214.sensitivityFactor144 : ℝ) ^ m) ^ (3201 : ℕ) := by gcongr
      _ = (C : ℝ) ^ (3201 : ℕ) * r ^ m := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm m 3201, pow_mul]
      _ ≤ b ^ m := hv
      _ = ((Lean214.blockFactor144 : ℝ) ^ m) ^ (1493 : ℕ) := by
        dsimp only [b]
        rw [← pow_mul, Nat.mul_comm 1493 m, pow_mul]
      _ ≤ (bsm : ℝ) ^ (1493 : ℕ) := by gcongr
  have hsn : 0 ≤ (sm : ℝ) := Nat.cast_nonneg _
  have h := Real.rpow_le_rpow (pow_nonneg hsn 3201) hp
    (by norm_num : 0 ≤ ((1493 : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by decide : (1493 : ℕ) ≠ 0)] at h
  simpa only [← Real.rpow_natCast_mul hsn, Nat.cast_ofNat, div_eq_mul_inv] using h

open Lean214.Concrete144 in
theorem solution : SensitivityCampaign.AchievesExponent ((3201 : ℝ) / 1493) := by
  classical
  intro ε εpos S hS
  let cert := Lean214.Concrete144.concreteCert3201
  let s := fun m => Lean214.sensitivity (Lean214.Mixed144.func cert.gates (10*m))
  let bs := fun m => Lean214.blockSensitivity (Lean214.Mixed144.func cert.gates (10*m))
  have sl : ∀ m, 2 ^ m ≤ s m := fun m =>
    (cert.sockets_at_period m).trans (Lean214.Mixed144.func_sensitivity cert.gates (by decide) _)
  have bl : ∀ m, Lean214.blockFactor144 ^ m ≤ bs m := fun m =>
    (cert.rows_at_period m).trans (Lean214.Mixed144.func_blockSensitivity cert.gates (by decide) _)
  obtain ⟨m, hm, hx⟩ := gap3201 s bs cert.prefactor sl cert.sensitivity_upper bl S
  let e := Fintype.equivFin (Lean214.Mixed144.Coord cert.gates (10*m))
  let f := Lean214.reindex e (Lean214.Mixed144.func cert.gates (10*m))
  have hs_eq : Lean214.sensitivity f = s m := Lean214.sensitivity_reindex _ _
  have hb_ge : bs m ≤ Lean214.blockSensitivity f := Lean214.blockSensitivity_reindex_ge _ _
  have hs : S ≤ Lean214.sensitivity f := hs_eq.symm ▸ hm
  have hbase : 1 ≤ (Lean214.sensitivity f : ℝ) := by exact_mod_cast (show 1 ≤ Lean214.sensitivity f by omega)
  have hex : (Lean214.sensitivity f : ℝ) ^ (((3201 : ℝ) / 1493)) ≤ (Lean214.blockSensitivity f : ℝ) := by
    rw [hs_eq]
    exact hx.trans (by exact_mod_cast hb_ge)
  have hpow := (Real.rpow_le_rpow_of_exponent_le hbase (by linarith : ((3201 : ℝ) / 1493) - ε ≤ ((3201 : ℝ) / 1493))).trans hex
  exact ⟨_, f, by simpa [Lean214.sensitivity_campaign] using hs,
    by simpa [Lean214.sensitivity_campaign, Lean214.blockSensitivity_campaign] using hpow⟩
