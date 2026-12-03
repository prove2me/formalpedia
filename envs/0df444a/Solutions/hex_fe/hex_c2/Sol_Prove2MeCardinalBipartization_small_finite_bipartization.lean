-- Prove2me | solution 1 for Prove2MeCardinalBipartization.small_finite_bipartization
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T19:10:43.792607+00:00
-- url     : https://prove2.me/submissions/a0a11583-d923-4c5f-ae13-92ac24602fd8

import Definitions.hex_13.hex_bf.Def_Prove2MeCardinalBipartization
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Order.Fin.Tuple
import Mathlib.Order.PiLex
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Prove2MeCardinalBipartization.ShiftProof

universe u v

/-- An order-`r` vertex has `r + 1` strictly increasing entries. -/
def Tuple (I : Type u) [LinearOrder I] (r : ℕ) :=
  {x : Fin (r + 1) → I // StrictMono x}

variable {I : Type u} [LinearOrder I] {r : ℕ}

/-- A forward arc shifts the tuple by one position and increases its first entry. -/
def Forward (x y : Tuple I r) : Prop :=
  x.val 0 < y.val 0 ∧ ∀ i : Fin r, x.val i.succ = y.val i.castSucc

theorem forward_asymm {x y : Tuple I r} (h : Forward x y) : ¬ Forward y x :=
  fun h' => (not_lt_of_gt h.1) h'.1

/-- The undirected shift graph has an edge for either direction of a forward arc. -/
def shiftGraph (I : Type u) [LinearOrder I] (r : ℕ) : SimpleGraph (Tuple I r) where
  Adj x y := Forward x y ∨ Forward y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun h => lt_irrefl _ h.1) (fun h => lt_irrefl _ h.1)⟩

@[simp] theorem shiftGraph_adj {x y : Tuple I r} :
    (shiftGraph I r).Adj x y ↔ Forward x y ∨ Forward y x :=
  Iff.rfl

/-- The source is the prefix obtained by removing the last entry. -/
def src (a : Tuple I (r + 1)) : Tuple I r :=
  ⟨fun i => a.val i.castSucc, fun _ _ h => a.property (Fin.castSucc_lt_castSucc_iff.mpr h)⟩

/-- The destination is the suffix obtained by removing the first entry. -/
def dst (a : Tuple I (r + 1)) : Tuple I r :=
  ⟨fun i => a.val i.succ, fun _ _ h => a.property (Fin.succ_lt_succ_iff.mpr h)⟩

@[simp] theorem src_apply (a : Tuple I (r + 1)) (i : Fin (r + 1)) :
    (src a).val i = a.val i.castSucc := rfl

@[simp] theorem dst_apply (a : Tuple I (r + 1)) (i : Fin (r + 1)) :
    (dst a).val i = a.val i.succ := rfl

theorem forward_src_dst (a : Tuple I (r + 1)) : Forward (src a) (dst a) :=
  ⟨a.property (Fin.castSucc_lt_succ_iff.mpr le_rfl), fun _ => rfl⟩

theorem forward_iff_dst_eq_src {a b : Tuple I (r + 1)} :
    Forward a b ↔ dst a = src b := by
  constructor
  · intro h
    exact Subtype.ext (funext h.2)
  · intro h
    have overlap (i : Fin (r + 1)) : a.val i.succ = b.val i.castSucc :=
      congrArg (fun t : Tuple I r => t.val i) h
    refine ⟨?_, overlap⟩
    calc
      a.val 0 < a.val (0 : Fin (r + 1)).succ :=
        a.property (by simp)
      _ = b.val 0 := overlap 0

theorem endpoints_injective :
    Function.Injective (fun a : Tuple I (r + 1) => (src a, dst a)) := by
  intro a b h
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact congrArg (fun t : Tuple I r => t.val 0) (congrArg Prod.fst h)
  · exact congrArg (fun t : Tuple I r => t.val j) (congrArg Prod.snd h)

theorem endpoints_not_reversed {a b : Tuple I (r + 1)}
    (hsrc : src a = dst b) (hdst : dst a = src b) : False := by
  have h := forward_src_dst b
  rw [← hsrc, ← hdst] at h
  exact forward_asymm (forward_src_dst a) h

/-- Prepend the first entry of the source to the destination of a forward arc. -/
def glue {x y : Tuple I r} (h : Forward x y) : Tuple I (r + 1) :=
  ⟨Fin.cons (x.val 0) y.val, Fin.strictMono_cons.mpr
    ⟨fun i => h.1.trans_le (y.property.monotone (Fin.zero_le i)), y.property⟩⟩

@[simp] theorem src_glue {x y : Tuple I r} (h : Forward x y) : src (glue h) = x := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change Fin.cons (α := fun _ : Fin (r + 2) => I) (x.val 0) y.val 0 = x.val 0
    exact Fin.cons_zero ..
  · change Fin.cons (α := fun _ : Fin (r + 2) => I) (x.val 0) y.val j.castSucc.succ = x.val j.succ
    simpa only [Fin.cons_succ] using (h.2 j).symm

@[simp] theorem dst_glue {x y : Tuple I r} (h : Forward x y) : dst (glue h) = y := by
  apply Subtype.ext
  funext i
  change Fin.cons (α := fun _ : Fin (r + 2) => I) (x.val 0) y.val i.succ = y.val i
  exact Fin.cons_succ ..

/-- An upper tuple is uniquely determined by its forward arc in the lower graph. -/
def shift_arc_equiv (I : Type u) [LinearOrder I] (r : ℕ) :
    Tuple I (r + 1) ≃ {p : Tuple I r × Tuple I r // Forward p.1 p.2} where
  toFun a := ⟨(src a, dst a), forward_src_dst a⟩
  invFun p := glue p.property
  left_inv a := endpoints_injective (Prod.ext (src_glue (forward_src_dst a)) (dst_glue _))
  right_inv p := Subtype.ext (Prod.ext (src_glue p.property) (dst_glue p.property))

/-- A color descends to the set of colors of all arcs leaving a vertex. -/
def drop_palette {C : Type v} (c : (shiftGraph I (r + 1)).Coloring C) :
    (shiftGraph I r).Coloring (Set C) := by
  let outgoing (x : Tuple I r) : Set C := {color | ∃ a, src a = x ∧ c a = color}
  have different {x y : Tuple I r} (h : Forward x y) : outgoing x ≠ outgoing y := by
    let a := glue h
    have ha : c a ∈ outgoing x := ⟨a, src_glue h, rfl⟩
    intro heq
    rw [heq] at ha
    obtain ⟨b, hb, hcolor⟩ := ha
    have hab : Forward a b := forward_iff_dst_eq_src.mpr ((dst_glue h).trans hb.symm)
    exact c.valid (shiftGraph_adj.mpr (Or.inl hab)) hcolor.symm
  exact SimpleGraph.Coloring.mk outgoing fun h =>
    (shiftGraph_adj.mp h).elim different (fun h => (different h).symm)

/-- The palette bound after taking `r` successive power sets. -/
def paletteCardinal : ℕ → Cardinal.{u} → Cardinal.{u}
  | 0, κ => κ
  | r + 1, κ => paletteCardinal r (2 ^ κ)

private def singletonTuple (x : I) : Tuple I 0 :=
  ⟨fun _ => x, by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    change i.val < j.val at h
    omega⟩

private theorem singletonTuple_adj {x y : I} (h : x ≠ y) :
    (shiftGraph I 0).Adj (singletonTuple x) (singletonTuple y) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact Or.inl ⟨h, fun i => Fin.elim0 i⟩
  · exact Or.inr ⟨h, fun i => Fin.elim0 i⟩

/-- A proper coloring gives a cardinal bound on the underlying index order. -/
theorem cardinal_le_paletteCardinal {C : Type u} (c : (shiftGraph I r).Coloring C) :
    Cardinal.mk I ≤ paletteCardinal r (Cardinal.mk C) := by
  induction r generalizing C with
  | zero =>
      exact Cardinal.mk_le_of_injective (c.injective_comp_of_pairwise_adj _
        fun _ _ h => singletonTuple_adj h)
  | succ r ih =>
      simpa only [paletteCardinal, Cardinal.mk_set] using ih (drop_palette c)

theorem no_coloring_of_cardinal_lt {C : Type u}
    (h : paletteCardinal r (Cardinal.mk C) < Cardinal.mk I) :
    ¬ Nonempty ((shiftGraph I r).Coloring C) :=
  fun ⟨c⟩ => (not_le_of_gt h) (cardinal_le_paletteCardinal c)

/-- A canonical index order of the size required by Cantor's theorem. -/
abbrev ShiftIndex (r : ℕ) (κ : Cardinal.{u}) : Type u :=
  (2 ^ paletteCardinal r κ : Cardinal.{u}).ord.ToType

/-- For every shift order and every cardinal `κ`, the chosen ordered index set
rules out a proper coloring by a palette of cardinality `κ`. -/
theorem no_coloring_shiftIndex (r : ℕ) (κ : Cardinal.{u}) {C : Type u}
    (hC : Cardinal.mk C = κ) : ¬ Nonempty ((shiftGraph (ShiftIndex r κ) r).Coloring C) := by
  apply no_coloring_of_cardinal_lt
  simpa only [ShiftIndex, Cardinal.mk_ord_toType, hC] using Cardinal.cantor (paletteCardinal r κ)

/-- The obstruction in the form of a vertex function into the representative `κ.out`. -/
theorem no_small_coloring (r : ℕ) (κ : Cardinal.{u}) :
    ¬ ∃ c : Tuple (ShiftIndex r κ) r → κ.out,
      ∀ ⦃x y⦄, (shiftGraph (ShiftIndex r κ) r).Adj x y → c x ≠ c y :=
  fun ⟨c, hc⟩ =>
    no_coloring_shiftIndex r κ (Cardinal.mk_out κ) ⟨SimpleGraph.Coloring.mk c (fun h => hc h)⟩

end Prove2MeCardinalBipartization.ShiftProof

open scoped BigOperators Classical

namespace CardinalLineGraph

variable {V A : Type*} [DecidableEq V]

/-- The centers with strictly more than `T` arcs in each direction. -/
noncomputable def heavyCenters (S : Finset A) (src dst : A → V) (T : ℝ) : Finset V :=
  (S.image dst).filter fun v =>
    T < ((S.filter fun a => dst a = v).card : ℝ) ∧
    T < ((S.filter fun a => src a = v).card : ℝ)

/-- Each edge on `S` has exactly one direction, and every directed edge is supported on `S`. -/
def IsOrientationOn {X : Type*} (S : Finset X) (edge R : X → X → Prop) : Prop :=
  (∀ ⦃x y⦄, R x y → x ∈ S ∧ y ∈ S ∧ edge x y) ∧
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → edge x y → (R x y ∧ ¬ R y x) ∨ (R y x ∧ ¬ R x y)

theorem mem_heavyCenters {S : Finset A} {src dst : A → V} {T : ℝ} {v : V} (hT : 0 ≤ T) :
    v ∈ heavyCenters S src dst T ↔
      T < ((S.filter fun a => dst a = v).card : ℝ) ∧
      T < ((S.filter fun a => src a = v).card : ℝ) := by
  refine ⟨fun hv => (Finset.mem_filter.mp hv).2, ?_⟩
  intro h
  have hNonempty : (S.filter fun a => dst a = v).Nonempty := by
    apply Finset.card_pos.mp
    exact Nat.pos_of_ne_zero fun hz => by
      have hin := h.1
      rw [hz, Nat.cast_zero] at hin
      exact (not_lt_of_ge hT) hin
  obtain ⟨a, ha⟩ := hNonempty
  obtain ⟨haS, haDst⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, haS, haDst⟩, h⟩

/-- The incoming fibers of heavy centers fit inside the set of arcs. -/
theorem heavyCenters_card_mul_le (S : Finset A) (src dst : A → V) (T : ℝ) :
    ((heavyCenters S src dst T).card : ℝ) * T ≤ (S.card : ℝ) := by
  calc
    ((heavyCenters S src dst T).card : ℝ) * T = ∑ v ∈ heavyCenters S src dst T, T := by
      simp
    _ ≤ ∑ v ∈ heavyCenters S src dst T, ((S.filter fun a => dst a = v).card : ℝ) :=
      Finset.sum_le_sum fun _ hv => (Finset.mem_filter.mp hv).2.1.le
    _ ≤ ∑ v ∈ S.image dst, ((S.filter fun a => dst a = v).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        Nat.cast_nonneg _
    _ = (S.card : ℝ) := by rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_image dst S]

variable [DecidableEq A]

/-- An orientation on the monochromatic edges of the heavy centers gives an orientation of
monochromatic consecutive arcs, with outdegree at most `2 * max T B`. The no-reverse condition
also excludes loops by taking the same arc twice. -/
theorem lineGraph_defect_step (S : Finset A) (src dst : A → V) (T B : ℝ)
    (hT : 0 ≤ T) (_hB : 0 ≤ B)
    (hNoReverse : ∀ ⦃a a'⦄, a ∈ S → a' ∈ S → ¬ (dst a = src a' ∧ dst a' = src a))
    (hEndpoints : Set.InjOn (fun a => (src a, dst a)) (↑S : Set A))
    (b : V → Bool) (R : V → V → Prop)
    (hR : IsOrientationOn (heavyCenters S src dst T)
      (fun v w => ((∃ a ∈ S, src a = v ∧ dst a = w) ∨
                   (∃ a ∈ S, src a = w ∧ dst a = v)) ∧ b v = b w) R)
    (hBound : ∀ v ∈ heavyCenters S src dst T,
      (((heavyCenters S src dst T).filter (R v)).card : ℝ) ≤ B) :
    ∃ (c : A → Bool) (Q : A → A → Prop),
      IsOrientationOn S (fun a a' => (dst a = src a' ∨ dst a' = src a) ∧ c a = c a') Q ∧
      ∀ a ∈ S, ((S.filter (Q a)).card : ℝ) ≤ 2 * max T B := by
  let H := heavyCenters S src dst T
  let incoming := fun v => S.filter fun a => dst a = v
  let outgoing := fun v => S.filter fun a => src a = v
  let preferSource := fun a => src a ∈ H ∧ (dst a ∉ H ∨ R (dst a) (src a))
  let color := fun a => if preferSource a then !b (src a) else if dst a ∈ H then b (dst a) else false
  let failed := fun v => S.filter fun a =>
    (dst a = v ∧ color a ≠ b v) ∨ (src a = v ∧ color a = b v)
  let eligible := fun v => if v ∈ H then failed v else
    if (incoming v).card ≤ (outgoing v).card then incoming v else outgoing v
  let other := fun v a => if dst a = v then src a else dst a
  have hNoLoop {a : A} (ha : a ∈ S) : dst a ≠ src a :=
    fun h => hNoReverse ha ha ⟨h, h⟩
  -- The other endpoint of each failed arc is a distinct outneighbor of its heavy center.
  have hFailed (v : V) (hv : v ∈ H) : ((failed v).card : ℝ) ≤ B := by
    have hOtherEnds {a : A} (ha : a ∈ failed v) :
        (dst a = v ∧ src a = other v a) ∨ (src a = v ∧ dst a = other v a) := by
      obtain ⟨haS, hin | hout⟩ := Finset.mem_filter.mp ha
      · exact Or.inl ⟨hin.1, by simp [other, hin.1]⟩
      · have hne : dst a ≠ v := fun he => hNoLoop haS (he.trans hout.1.symm)
        exact Or.inr ⟨hout.1, by simp [other, hne]⟩
    have hMaps : Set.MapsTo (other v) (↑(failed v) : Set A) (↑(H.filter (R v)) : Set V) := by
      intro a ha
      change a ∈ failed v at ha
      obtain ⟨haS, ⟨hin, hfail⟩ | ⟨hout, hfail⟩⟩ := Finset.mem_filter.mp ha
      · have hp : preferSource a := by
          by_contra hp
          exact hfail (by simp [color, hp, hin, hv])
        have hrel : R v (src a) := by
          rcases hp.2 with hlight | hrel
          · exact (hlight (by simpa only [hin] using hv)).elim
          · simpa only [hin] using hrel
        change other v a ∈ H.filter (R v)
        simpa only [other, if_pos hin, Finset.mem_filter] using ⟨(hR.1 hrel).2.1, hrel⟩
      · have hne : dst a ≠ v := fun he => hNoLoop haS (he.trans hout.symm)
        have hs : src a ∈ H := by simpa only [hout] using hv
        have hp : ¬ preferSource a := by
          intro hp
          exact (Bool.not_eq_self _).mp (by simpa only [color, if_pos hp, hout] using hfail)
        have hd : dst a ∈ H := by
          by_contra hd
          exact hp ⟨hs, Or.inl hd⟩
        have hrev : ¬ R (dst a) v := fun hr => hp ⟨hs, Or.inr (by simpa only [hout] using hr)⟩
        have hcolor : b (dst a) = b v := by simpa only [color, if_neg hp, if_pos hd] using hfail
        obtain h | h := hR.2 hv hd ⟨Or.inl ⟨a, haS, hout, rfl⟩, hcolor.symm⟩
        · change other v a ∈ H.filter (R v)
          simpa only [other, if_neg hne, Finset.mem_filter] using ⟨hd, h.1⟩
        · exact (hrev h.1).elim
    have hInj : Set.InjOn (other v) (↑(failed v) : Set A) := by
      intro a ha a' ha' he
      have haS := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
      have ha'S := (Finset.mem_filter.mp (Finset.mem_coe.mp ha')).1
      obtain ⟨had, has⟩ | ⟨has, had⟩ := hOtherEnds (Finset.mem_coe.mp ha)
      <;> obtain ⟨ha'd, ha's⟩ | ⟨ha's, ha'd⟩ := hOtherEnds (Finset.mem_coe.mp ha')
      · exact hEndpoints haS ha'S (Prod.ext (has.trans (he.trans ha's.symm)) (had.trans ha'd.symm))
      · exact (hNoReverse haS ha'S ⟨had.trans ha's.symm, ha'd.trans (he.symm.trans has.symm)⟩).elim
      · exact (hNoReverse haS ha'S ⟨had.trans (he.trans ha's.symm), ha'd.trans has.symm⟩).elim
      · exact hEndpoints haS ha'S (Prod.ext (has.trans ha's.symm) (had.trans (he.trans ha'd.symm)))
    exact (Nat.cast_le.mpr (Finset.card_le_card_of_injOn (other v) hMaps hInj)).trans (hBound v hv)
  have hEligible (v : V) : ((eligible v).card : ℝ) ≤ max T B := by
    by_cases hv : v ∈ H
    · simpa only [eligible, if_pos hv] using (hFailed v hv).trans (le_max_right T B)
    have hLight : ¬ (T < ((incoming v).card : ℝ) ∧ T < ((outgoing v).card : ℝ)) :=
      fun h => hv ((mem_heavyCenters hT).2 h)
    by_cases hsmall : (incoming v).card ≤ (outgoing v).card
    · have hle : ((incoming v).card : ℝ) ≤ T := le_of_not_gt fun hin =>
        hLight ⟨hin, hin.trans_le (Nat.cast_le.mpr hsmall)⟩
      simpa only [eligible, if_neg hv, if_pos hsmall] using hle.trans (le_max_left T B)
    · have hle : ((outgoing v).card : ℝ) ≤ T := le_of_not_gt fun hout =>
        hLight ⟨hout.trans_le (Nat.cast_le.mpr (le_of_not_ge hsmall)), hout⟩
      simpa only [eligible, if_neg hv, if_neg hsmall] using hle.trans (le_max_left T B)
  have hCover {a a' : A} (ha : a ∈ S) (ha' : a' ∈ S) (hstep : dst a = src a')
      (hc : color a = color a') : a ∈ eligible (dst a) ∨ a' ∈ eligible (dst a) := by
    let v := dst a
    change a ∈ eligible v ∨ a' ∈ eligible v
    by_cases hv : v ∈ H
    · by_cases hIn : color a = b v
      · apply Or.inr
        simp only [eligible, if_pos hv, failed, Finset.mem_filter]
        exact ⟨ha', Or.inr ⟨hstep.symm, hc.symm.trans hIn⟩⟩
      · apply Or.inl
        simp only [eligible, if_pos hv, failed, Finset.mem_filter]
        exact ⟨ha, Or.inl ⟨rfl, hIn⟩⟩
    · by_cases hsmall : (incoming v).card ≤ (outgoing v).card
      · exact Or.inl (by simp [eligible, hv, hsmall, incoming, ha, v])
      · exact Or.inr (by simp [eligible, hv, hsmall, outgoing, ha', ← hstep, v])
  -- Prefer the forward direction when both endpoints are eligible.
  let Q := fun a a' => a ∈ S ∧ a' ∈ S ∧ color a = color a' ∧
    ((dst a = src a' ∧ a' ∈ eligible (dst a)) ∨
     (dst a' = src a ∧ a' ∈ eligible (src a) ∧ a ∉ eligible (src a)))
  have hForward {a a' : A} (ha : a ∈ S) (ha' : a' ∈ S) (hstep : dst a = src a')
      (hc : color a = color a') : (Q a a' ∧ ¬ Q a' a) ∨ (Q a' a ∧ ¬ Q a a') := by
    have hNoBack : dst a' ≠ src a := fun h => hNoReverse ha ha' ⟨hstep, h⟩
    by_cases he : a' ∈ eligible (dst a)
    · refine Or.inl ⟨⟨ha, ha', hc, Or.inl ⟨hstep, he⟩⟩, ?_⟩
      rintro ⟨_, _, _, ⟨h, _⟩ | ⟨_, _, h⟩⟩
      · exact hNoBack h
      · exact h (hstep ▸ he)
    · have he' := (hCover ha ha' hstep hc).resolve_right he
      refine Or.inr ⟨⟨ha', ha, hc.symm, Or.inr ⟨hstep, hstep ▸ he', fun h => he (hstep.symm ▸ h)⟩⟩, ?_⟩
      rintro ⟨_, _, _, ⟨_, h⟩ | ⟨h, _, _⟩⟩
      · exact he h
      · exact hNoBack h
  refine ⟨color, Q, ⟨?_, ?_⟩, ?_⟩
  · rintro a a' ⟨ha, ha', hc, ⟨h, _⟩ | ⟨h, _, _⟩⟩
    · exact ⟨ha, ha', Or.inl h, hc⟩
    · exact ⟨ha, ha', Or.inr h, hc⟩
  · rintro a a' ha ha' ⟨h | h, hc⟩
    · exact hForward ha ha' h hc
    · exact (hForward ha' ha h hc.symm).symm
  · intro a _
    let decideOutgoing : DecidablePred (Q a) := fun a' => Classical.propDecidable (Q a a')
    let neighbors := @Finset.filter A (Q a) decideOutgoing S
    change (neighbors.card : ℝ) ≤ _
    have hsub : neighbors ⊆ eligible (dst a) ∪ eligible (src a) := by
      intro a' ha'
      have hq := ((@Finset.mem_filter A (Q a) decideOutgoing S a').mp ha').2
      obtain ⟨_, _, _, ⟨_, h⟩ | ⟨_, h, _⟩⟩ := hq
      · exact Finset.mem_union.mpr (Or.inl h)
      · exact Finset.mem_union.mpr (Or.inr h)
    calc
      (neighbors.card : ℝ) ≤ ((eligible (dst a) ∪ eligible (src a)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ ((eligible (dst a)).card : ℝ) + ((eligible (src a)).card : ℝ) := by
        rw [← Nat.cast_add]
        exact Nat.cast_le.mpr (Finset.card_union_le _ _)
      _ ≤ 2 * max T B := by rw [two_mul]; exact add_le_add (hEligible _) (hEligible _)

end CardinalLineGraph

namespace Prove2MeCardinalBipartization.ShiftProof

/-- If every heavy center uses at least `T` incidences, its recursive threshold is at most `T`. -/
theorem heavy_threshold {n H k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hcount : (H : ℝ) * (n : ℝ) ^ (1 / ((k+1 : ℕ) : ℝ)) ≤ n) :
    (H : ℝ) ^ (1 / (k : ℝ)) ≤ (n : ℝ) ^ (1 / ((k+1 : ℕ) : ℝ)) := by
  let T := (n : ℝ) ^ (1 / ((k+1 : ℕ) : ℝ))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hks : (0 : ℝ) < ((k+1 : ℕ) : ℝ) := by positivity
  have ht : 0 < T := Real.rpow_pos_of_pos hn' _
  have hpn : T ^ (k+1) = (n : ℝ) := by
    rw [← Real.rpow_natCast]
    simpa only [T, one_div] using Real.rpow_inv_rpow hn'.le hks.ne'
  have hH : (H : ℝ) ≤ T ^ k := by
    apply le_of_mul_le_mul_right _ ht
    rw [← pow_succ, hpn]
    exact hcount
  have ht' : T ^ k = T ^ (k : ℝ) := (Real.rpow_natCast T k).symm
  have := Real.rpow_le_rpow (show (0 : ℝ) ≤ H by positivity) hH (show 0 ≤ 1 / (k : ℝ) by positivity)
  rw [ht', one_div, Real.rpow_rpow_inv ht.le hk'.ne'] at this
  simpa only [T, one_div] using this

end Prove2MeCardinalBipartization.ShiftProof

open scoped Classical

namespace Prove2MeCardinalBipartization.ShiftProof

universe u v
open CardinalLineGraph

/-- There is an orientation of the monochromatic edges with a uniform outdegree bound. -/
theorem shiftDefect {I : Type u} [LinearOrder I] (r : ℕ) (S : Finset (Tuple I r)) :
    ∃ (c : Tuple I r → Bool) (R : Tuple I r → Tuple I r → Prop),
      IsOrientationOn S (fun a b => (shiftGraph I r).Adj a b ∧ c a = c b) R ∧
      ∀ a ∈ S, ((S.filter (R a)).card : ℝ) ≤
        (2 : ℝ)^r * (S.card : ℝ)^(1 / ((r+1 : ℕ) : ℝ)) := by
  classical
  induction r with
  | zero =>
    refine ⟨fun _ => false, fun a b => a ∈ S ∧ b ∈ S ∧ Forward a b, ⟨?_, ?_⟩, ?_⟩
    · intro a b h
      exact ⟨h.1,h.2.1,Or.inl h.2.2,rfl⟩
    · intro a b ha hb h
      rcases shiftGraph_adj.mp h.1 with h | h
      · exact Or.inl ⟨⟨ha,hb,h⟩,fun h' => forward_asymm h h'.2.2⟩
      · exact Or.inr ⟨⟨hb,ha,h⟩,fun h' => forward_asymm h h'.2.2⟩
    · intro a ha
      simp only [pow_zero, Nat.zero_add, Nat.cast_one, div_one, Real.rpow_one, one_mul]
      exact_mod_cast (Finset.card_filter_le S (fun b => a ∈ S ∧ b ∈ S ∧ Forward a b))
  | succ r ih =>
    rcases S.eq_empty_or_nonempty with hS | hS
    · subst S
      exact ⟨fun _ => false, fun _ _ => False, ⟨by simp, by simp⟩, by simp⟩
    let T := (S.card : ℝ) ^ (1 / ((r+1+1 : ℕ) : ℝ))
    let H := heavyCenters S src dst T
    let B := (2 : ℝ)^r * (H.card : ℝ)^(1 / ((r+1 : ℕ) : ℝ))
    have hT : 0 ≤ T := Real.rpow_nonneg (by positivity) _
    have hB : 0 ≤ B := by dsimp [B]; positivity
    obtain ⟨b,R,hR,hBound⟩ := ih H
    have hr : IsOrientationOn H (fun v w => ((∃ a ∈ S, src a = v ∧ dst a = w) ∨
                 (∃ a ∈ S, src a = w ∧ dst a = v)) ∧ b v = b w)
        (fun v w => R v w ∧ ((∃ a ∈ S, src a = v ∧ dst a = w) ∨
                 (∃ a ∈ S, src a = w ∧ dst a = v))) := by
      constructor
      · intro v w h
        obtain ⟨hv,hw,_,he⟩ := hR.1 h.1
        exact ⟨hv,hw,h.2,he⟩
      · intro v w hv hw h
        have he (a : Tuple I (r+1)) {x y : Tuple I r} (hx : src a = x) (hy : dst a = y) :
            Forward x y := by simpa only [hx, hy] using forward_src_dst a
        have hf : (shiftGraph I r).Adj v w := by
          rcases h.1 with ⟨a,_,hx,hy⟩ | ⟨a,_,hx,hy⟩
          · exact Or.inl (he a hx hy)
          · exact Or.inr (he a hx hy)
        have hs := h.1.elim Or.inr Or.inl
        rcases hR.2 hv hw ⟨hf,h.2⟩ with hvr | hwr
        · exact Or.inl ⟨⟨hvr.1,h.1⟩,fun h' => hvr.2 h'.1⟩
        · exact Or.inr ⟨⟨hwr.1,hs⟩,fun h' => hwr.2 h'.1⟩
    obtain ⟨c,Q,hQ,hqBound⟩ := lineGraph_defect_step S src dst T B hT hB
      (by intro a a' _ _ h; exact endpoints_not_reversed h.2.symm h.1)
      endpoints_injective.injOn b _ hr (by
        intro v hv
        apply le_trans _ (hBound v hv)
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro w hw
        simp only [Finset.mem_filter] at hw ⊢
        exact ⟨hw.1,hw.2.1⟩)
    refine ⟨c,Q,?_,?_⟩
    · have he : (fun a a' : Tuple I (r+1) => (dst a = src a' ∨ dst a' = src a) ∧ c a = c a') =
          (fun a a' : Tuple I (r+1) => (shiftGraph I (r+1)).Adj a a' ∧ c a = c a') := by
        funext a a'
        simp only [shiftGraph_adj, forward_iff_dst_eq_src]
      rw [← he]
      exact hQ
    · intro a ha
      have hroot : (H.card : ℝ)^(1 / ((r+1 : ℕ) : ℝ)) ≤ T :=
        heavy_threshold hS.card_pos (by omega) (heavyCenters_card_mul_le S src dst T)
      have hc : 1 ≤ (2 : ℝ)^r := one_le_pow₀ (by norm_num)
      have hmax : max T B ≤ (2 : ℝ)^r * T := max_le
        (le_mul_of_one_le_left hT hc) (mul_le_mul_of_nonneg_left hroot (by positivity))
      calc
        _ ≤ 2 * max T B := hqBound a ha
        _ ≤ 2 * ((2 : ℝ)^r * T) := mul_le_mul_of_nonneg_left hmax (by norm_num)
        _ = _ := by change _ = (2 : ℝ)^(r+1) * T; rw [pow_succ]; ring

/-- The orientation and its bound pull back along an injective graph homomorphism. -/
theorem pullbackOrientation {V : Type u} {W : Type v} {G : SimpleGraph V} {J : SimpleGraph W}
    (φ : G →g J) (hφ : Function.Injective φ) (S : Finset V) (B : ℝ) (c : W → Bool)
    (R : W → W → Prop) (hR : IsOrientationOn (S.map ⟨φ,hφ⟩)
      (fun x y => J.Adj x y ∧ c x = c y) R)
    (hB : ∀ x ∈ S.map ⟨φ,hφ⟩, (((S.map ⟨φ,hφ⟩).filter (R x)).card : ℝ) ≤ B) :
    ∃ Q : V → V → Prop, (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c (φ x) = c (φ y) → Q x y ∨ Q y x) ∧
      ∀ x ∈ S, ((S.filter (Q x)).card : ℝ) ≤ B := by
  classical
  have mem {x : V} (hx : x ∈ S) : φ x ∈ S.map ⟨φ,hφ⟩ := Finset.mem_map.mpr ⟨x,hx,rfl⟩
  refine ⟨fun x y => R (φ x) (φ y), ?_, ?_⟩
  · intro x hx y hy hadj hc
    exact (hR.2 (mem hx) (mem hy) ⟨φ.map_adj hadj,hc⟩).elim
      (fun t => Or.inl t.1) (fun t => Or.inr t.1)
  · intro x hx
    refine le_trans ?_ (hB _ (mem hx))
    exact_mod_cast Finset.card_le_card_of_injOn φ (fun y hy => by
      obtain ⟨hys, hyR⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨mem hys,hyR⟩) hφ.injOn

end Prove2MeCardinalBipartization.ShiftProof

namespace Prove2MeCardinalBipartization.ShiftProof

universe u

variable {I : Type u} [LinearOrder I] {r d : ℕ}

private def windowIndex (i : Fin (r + 1)) (j : Fin (d + 1)) : Fin (r + d + 1) :=
  ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩

/-- Replace an upper tuple by its `r + 1` consecutive windows of length `d + 1`. -/
noncomputable def windowTuple (x : Tuple I (r + d)) : Tuple (Lex (Fin (d + 1) → I)) r :=
  ⟨fun i => toLex (fun j => x.val (windowIndex i j)), by
    intro i k hik
    refine ⟨0, fun j hj => (Fin.not_lt_zero j hj).elim, ?_⟩
    change x.val (windowIndex i 0) < x.val (windowIndex k 0)
    apply x.property
    change i.val + 0 < k.val + 0
    simpa only [Nat.add_zero] using (show i.val < k.val from hik)⟩

theorem windowTuple_injective : Function.Injective (windowTuple (I := I) (r := r) (d := d)) := by
  intro x y h
  apply Subtype.ext
  funext t
  let i : Fin (r + 1) := ⟨min t.val r, by omega⟩
  let j : Fin (d + 1) := ⟨t.val - min t.val r, by have := t.isLt; omega⟩
  have ht : windowIndex i j = t := Fin.ext (by dsimp [windowIndex, i, j]; omega)
  have hval := congrArg (fun z : Tuple (Lex (Fin (d + 1) → I)) r => ofLex (z.val i) j) h
  change x.val (windowIndex i j) = y.val (windowIndex i j) at hval
  simpa only [ht] using hval

theorem windowTuple_forward {x y : Tuple I (r + d)} (h : Forward x y) :
    Forward (windowTuple x) (windowTuple y) := by
  constructor
  · refine ⟨0, fun j hj => (Fin.not_lt_zero j hj).elim, ?_⟩
    simpa [windowTuple, windowIndex] using h.1
  · intro i
    apply congrArg (toLex : (Fin (d + 1) → I) → Lex (Fin (d + 1) → I))
    funext j
    let t : Fin (r + d) := ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
    change x.val (windowIndex i.succ j) = y.val (windowIndex i.castSucc j)
    have hs : windowIndex i.succ j = t.succ := Fin.ext (by dsimp [windowIndex, t]; omega)
    have hc : windowIndex i.castSucc j = t.castSucc := rfl
    rw [hs, hc]
    exact h.2 t

/-- With at least two windows, their overlap recovers the upper forward arc. -/
theorem windowTuple_forward_iff (hr : 0 < r) {x y : Tuple I (r + d)} :
    Forward (windowTuple x) (windowTuple y) ↔ Forward x y := by
  refine ⟨fun h => ?_, windowTuple_forward⟩
  have overlap (t : Fin (r + d)) : x.val t.succ = y.val t.castSucc := by
    have ht := t.isLt
    let i : Fin r := ⟨min t.val (r - 1), by omega⟩
    let j : Fin (d + 1) := ⟨t.val - min t.val (r - 1), by omega⟩
    have hval := congrArg (fun w : Lex (Fin (d + 1) → I) => ofLex w j) (h.2 i)
    change x.val (windowIndex i.succ j) = y.val (windowIndex i.castSucc j) at hval
    have hs : windowIndex i.succ j = t.succ := Fin.ext (by dsimp [windowIndex, i, j]; omega)
    have hc : windowIndex i.castSucc j = t.castSucc :=
      Fin.ext (by dsimp [windowIndex, i, j]; omega)
    simpa only [hs, hc] using hval
  refine ⟨?_, overlap⟩
  let first : Fin (r + d) := ⟨0, by omega⟩
  calc
    x.val 0 < x.val first.succ := x.property (show 0 < 1 by decide)
    _ = y.val 0 := overlap first

/-- Consecutive windows preserve adjacency between upper shift tuples. -/
noncomputable def windowHom (I : Type u) [LinearOrder I] (r d : ℕ) :
    (shiftGraph I (r + d)) →g (shiftGraph (Lex (Fin (d + 1) → I)) r) where
  toFun := windowTuple
  map_rel' := fun h => h.elim (fun h => Or.inl (windowTuple_forward h))
    (fun h => Or.inr (windowTuple_forward h))

theorem windowHom_injective : Function.Injective (windowHom I r d) :=
  windowTuple_injective

theorem windowHom_adj_iff (hr : 0 < r) {x y : Tuple I (r + d)} :
    (shiftGraph (Lex (Fin (d + 1) → I)) r).Adj (windowHom I r d x) (windowHom I r d y) ↔
      (shiftGraph I (r + d)).Adj x y :=
  or_congr (windowTuple_forward_iff hr) (windowTuple_forward_iff hr)

end Prove2MeCardinalBipartization.ShiftProof

namespace Prove2MeCardinalBipartization.ShiftProof

open scoped BigOperators
universe u

/-- A bound on the outgoing monochromatic edges bounds the ordered count. -/
theorem ordered_count_le {V : Type u} (G : SimpleGraph V) (S : Finset V)
    (color : V → Bool) (R : V → V → Prop) [DecidableRel R] (B : ℝ)
    (cover : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → color x = color y → R x y ∨ R y x)
    (bound : ∀ x ∈ S, ((S.filter (fun y => R x y)).card : ℝ) ≤ B) :
    (orderedSameColorEdges G S color : ℝ) ≤ 2 * (S.card : ℝ) * B := by
  classical
  let E := (S ×ˢ S).filter (fun p => R p.1 p.2)
  have hsub : (S ×ˢ S).filter (fun p => G.Adj p.1 p.2 ∧ color p.1 = color p.2) ⊆
      E ∪ E.image Prod.swap := by
    intro p hp
    obtain ⟨⟨hx, hy⟩, he, hc⟩ := Finset.mem_filter.mp hp |>.imp Finset.mem_product.mp id
    rcases cover p.1 hx p.2 hy he hc with hf | hr
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hf⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy,hx⟩,hr⟩, Prod.swap_swap p⟩)
  have hcard : orderedSameColorEdges G S color ≤ 2 * E.card := by
    unfold orderedSameColorEdges
    have him : (E.image Prod.swap).card ≤ E.card := Finset.card_image_le
    have h := (Finset.card_le_card hsub).trans (Finset.card_union_le E (E.image Prod.swap))
    omega
  have hfiber : E.card = ∑ x ∈ S, (S.filter (fun y => R x y)).card := by
    have hmem : ∀ p ∈ E, p.1 ∈ S := fun p hp =>
      (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    rw [Finset.card_eq_sum_card_fiberwise hmem]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.card_bij (fun p _ => p.2)
    · intro p hp
      obtain ⟨he, hpx⟩ := Finset.mem_filter.mp hp
      obtain ⟨hps, hr⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hps).2, hpx ▸ hr⟩
    · intro p hp q hq hpq
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) hpq
    · intro y hy
      obtain ⟨hys, hyr⟩ := Finset.mem_filter.mp hy
      exact ⟨(x,y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx,hys⟩,hyr⟩,rfl⟩,rfl⟩
  have hE : (E.card : ℝ) ≤ (S.card : ℝ) * B := by
    rw [hfiber, Nat.cast_sum]
    calc
      _ ≤ ∑ _x ∈ S, B := Finset.sum_le_sum bound
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  calc
    _ ≤ 2 * (E.card : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * ((S.card : ℝ) * B) := mul_le_mul_of_nonneg_left hE (by norm_num)
    _ = _ := by ring

theorem choose_threshold {ε : ℝ} (hε : 0 < ε) : ∃ k N : ℕ, 0 < k ∧ 0 < N ∧
    ∀ n : ℕ, N ≤ n →
      2 * (n : ℝ) * ((2 : ℝ) ^ (k-1) * (n : ℝ) ^ (1 / (k : ℝ))) <
        2 * (n : ℝ) ^ (1 + ε) := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  let k := m+1
  have hk : 0 < k := by omega
  have hδ : 0 < ε - 1 / (k : ℝ) := by exact sub_pos.mpr (by simpa [k, Nat.cast_add] using hm)
  let δ := ε - 1 / (k : ℝ)
  let C : ℝ := 2 ^ (k-1)
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (C ^ δ⁻¹))
  have hN0 : 0 < N := by
    have : (1 : ℝ) < N := (le_max_left _ _).trans_lt hN
    exact_mod_cast (by linarith : (0 : ℝ) < N)
  refine ⟨k, N, hk, hN0, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hN0.trans_le hn
  have hb : C ^ δ⁻¹ < (n : ℝ) := (le_max_right _ _).trans_lt
    (hN.trans_le (by exact_mod_cast hn))
  have hδ' : 0 < δ := hδ
  have hc : C < (n : ℝ) ^ δ := by
    simpa only [Real.rpow_inv_rpow hC.le hδ'.ne'] using
      Real.rpow_lt_rpow (by positivity : 0 ≤ C ^ δ⁻¹) hb hδ'
  have he : (1 : ℝ) + ε = 1 + 1 / k + δ := by dsimp [δ]; ring
  rw [he, Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_one]
  have hmul := mul_lt_mul_of_pos_left hc
    (show 0 < 2 * (n : ℝ) * (n : ℝ) ^ (1 / (k : ℝ)) by positivity)
  calc
    _ = (2 * (n : ℝ) * (n : ℝ) ^ (1 / (k : ℝ))) * C := by dsimp [C]; ring
    _ < (2 * (n : ℝ) * (n : ℝ) ^ (1 / (k : ℝ))) * (n : ℝ) ^ δ := hmul
    _ = _ := by ring

end Prove2MeCardinalBipartization.ShiftProof

namespace Prove2MeCardinalBipartization.ShiftProof

universe u v
variable {I : Type u} [LinearOrder I] {r : ℕ}

private theorem stepCoordinate {a b : Tuple I r} (h : (shiftGraph I r).Adj a b)
    (i : Fin (r+1)) (hi0 : 0 < i.val) (hi1 : i.val < r) :
    ∃ j : Fin (r+1), b.val j = a.val i ∧ (j.val + 1 = i.val ∨ i.val + 1 = j.val) := by
  rcases (shiftGraph_adj).mp h with hf | hf
  · let k : Fin r := ⟨i.val-1, by omega⟩
    have he : k.succ = i := Fin.ext (by dsimp [k]; omega)
    refine ⟨k.castSucc, ?_, Or.inl (by dsimp [k]; omega)⟩
    rw [← he]
    exact (hf.2 k).symm
  · let k : Fin r := ⟨i.val, hi1⟩
    have he : k.castSucc = i := Fin.ext rfl
    exact ⟨k.succ, (hf.2 k).trans (congrArg a.val he), Or.inr rfl⟩

private theorem walkCoordinate {V : Type v} {G : SimpleGraph V}
    (φ : G →g shiftGraph I r) {x y : V} (p : G.Walk x y)
    (i : Fin (r+1)) (hlo : p.length ≤ i.val) (hhi : i.val + p.length ≤ r) :
    ∃ j : Fin (r+1), (φ y).val j = (φ x).val i ∧
      j.val ≤ i.val + p.length ∧ i.val ≤ j.val + p.length := by
  induction p generalizing i with
  | nil => exact ⟨i, rfl, by simp, by simp⟩
  | @cons x z y h p ih =>
    simp only [SimpleGraph.Walk.length_cons] at hlo hhi ⊢
    obtain ⟨j, he, hj⟩ := stepCoordinate (φ.map_adj h) i (by omega) (by omega)
    have h₀ : p.length ≤ j.val := by rcases hj with h|h <;> omega
    have h₁ : j.val + p.length ≤ r := by rcases hj with h|h <;> omega
    obtain ⟨k, hk, hkl, hku⟩ := ih j h₀ h₁
    exact ⟨k, hk.trans he, by rcases hj with h|h <;> omega, by rcases hj with h|h <;> omega⟩

/-- A small induced subgraph of a long shift graph is bipartite. -/
theorem smallInduceColoring (S : Finset (Tuple I r)) (hr : 2*S.card ≤ r) :
    ∃ c : Tuple I r → Bool, ∀ x ∈ S, ∀ y ∈ S, (shiftGraph I r).Adj x y → c x ≠ c y := by
  classical
  let G := (shiftGraph I r).induce (↑S : Set (Tuple I r))
  let φ : G →g shiftGraph I r := ⟨Subtype.val, fun h => h⟩
  have root_exists (C : G.ConnectedComponent) : ∃ x, G.connectedComponentMk x = C :=
    Quot.mk_surjective C
  let root (C : G.ConnectedComponent) := (root_exists C).choose
  have root_mem (C : G.ConnectedComponent) : G.connectedComponentMk (root C) = C :=
    (root_exists C).choose_spec
  let mid : Fin (r+1) := ⟨S.card, by omega⟩
  let label (C : G.ConnectedComponent) := (φ (root C)).val mid
  have label_exists (x : ↑(↑S : Set (Tuple I r))) :
      ∃ i : Fin (r+1), (φ x).val i = label (G.connectedComponentMk x) ∧ 0 < i.val ∧ i.val < r := by
    let C := G.connectedComponentMk x
    have hreach : G.Reachable (root C) x := SimpleGraph.ConnectedComponent.exact (root_mem C)
    obtain ⟨p, hp⟩ := hreach.exists_isPath
    have hlen : p.length < S.card := by simpa [G] using hp.length_lt
    have hm : mid.val = S.card := rfl
    obtain ⟨i, hi, hil, hiu⟩ := walkCoordinate φ p mid (by omega) (by omega)
    exact ⟨i, hi, by omega, by omega⟩
  let index (x : ↑(↑S : Set (Tuple I r))) := (label_exists x).choose
  have index_spec (x : ↑(↑S : Set (Tuple I r))) := (label_exists x).choose_spec
  let c (x : Tuple I r) : Bool := if hx : x ∈ S then decide ((index ⟨x, hx⟩).val % 2 = 0) else false
  refine ⟨c, fun x hx y hy h => ?_⟩
  let a : ↑(↑S : Set (Tuple I r)) := ⟨x, hx⟩
  let b : ↑(↑S : Set (Tuple I r)) := ⟨y, hy⟩
  have hab : G.Adj a b := h
  have hl := congrArg label (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hab)
  obtain ⟨j, hj, hstep⟩ := stepCoordinate h (index a) (index_spec a).2.1 (index_spec a).2.2
  have hji : j = index b := y.property.injective
    (hj.trans ((index_spec a).1.trans (hl.trans (index_spec b).1.symm)))
  subst j
  simp only [c, dif_pos hx, dif_pos hy]
  change decide ((index a).val % 2 = 0) ≠ decide ((index b).val % 2 = 0)
  rcases hstep with h|h <;>
    by_cases ha : (index a).val % 2 = 0 <;> by_cases hb : (index b).val % 2 = 0 <;>
    simp [ha,hb] <;> omega

end Prove2MeCardinalBipartization.ShiftProof

open Prove2MeCardinalBipartization Prove2MeCardinalBipartization.ShiftProof

universe u

theorem solution (ε : ℝ) (hε : 0 < ε) (κ : Cardinal.{u}) (_hκ : Cardinal.aleph0 ≤ κ) :
    ∃ (V : Type u) (G : SimpleGraph V),
      (¬ ∃ c : V → κ.out, ∀ ⦃v w⦄, G.Adj v w → c v ≠ c w) ∧
      ∀ S : Finset V, S.Nonempty → ∃ c : V → Bool,
        (orderedSameColorEdges G S c : ℝ) < 2 * (S.card : ℝ) ^ (1 + ε) := by
  classical
  obtain ⟨k,N,hk,hN,threshold⟩ := choose_threshold hε
  let d := 2*N
  let r := k-1+d
  let I := ShiftIndex r κ
  refine ⟨Tuple I r, shiftGraph I r, no_small_coloring r κ, ?_⟩
  intro S hS
  by_cases hn : N ≤ S.card
  · let φ := windowHom I (k-1) d
    have hinj : Function.Injective φ := windowHom_injective
    let U := S.map ⟨φ,hinj⟩
    obtain ⟨c,R,hr,hB⟩ := shiftDefect (k-1) U
    let B := (2 : ℝ)^(k-1) * (S.card : ℝ)^(1 / (k : ℝ))
    have hg : ∀ x ∈ U, ((U.filter (R x)).card : ℝ) ≤ B := by
      intro x hx
      have he : k-1+1 = k := by omega
      simpa only [B, U, Finset.card_map, he] using hB x hx
    obtain ⟨Q,hcover,hbound⟩ := pullbackOrientation φ hinj S B c R hr hg
    refine ⟨fun x => c (φ x), ?_⟩
    exact (ordered_count_le (shiftGraph I r) S (fun x => c (φ x)) Q B hcover hbound).trans_lt (threshold _ hn)
  · have hsize : 2*S.card ≤ r := by dsimp [r,d]; omega
    obtain ⟨c,hc⟩ := smallInduceColoring S hsize
    refine ⟨c, ?_⟩
    have hzero : orderedSameColorEdges (shiftGraph I r) S c = 0 := by
      unfold orderedSameColorEdges
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨hmem,hadj,heq⟩ := Finset.mem_filter.mp hp
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hmem
      exact (hc p.1 hx p.2 hy hadj) heq
    rw [hzero, Nat.cast_zero]
    have hpos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    positivity

#print axioms solution
