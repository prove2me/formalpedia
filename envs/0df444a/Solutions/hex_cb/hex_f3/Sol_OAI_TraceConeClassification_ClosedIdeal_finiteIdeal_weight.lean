-- Prove2me | solution 1 for OAI.TraceConeClassification.ClosedIdeal.finiteIdeal_weight
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T14:48:30.026465+00:00
-- url     : https://prove2.me/submissions/a946dae4-6a35-4b1e-a24e-ce963bf4f1d4

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Definitions.hex_cf.hex_93.Def_TraceIdealTransportClosedIdeal
import Theorems.hex_dc.hex_4f.Thm_OAI_TraceConeClassification_closed_ideal_weight_exists

set_option autoImplicit false

namespace OAI

theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
theorem _root_.CStarAlgebra.norm_le_norm_of_le_of_nonneg {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {a b : A} (hab : a ≤ b) (ha : 0 ≤ a) : ‖a‖ ≤ ‖b‖ :=
  CStarAlgebra.norm_le_norm_of_nonneg_of_le ha hab

/-- Mathlib d13f23b's `Unitization.inr_le_inr_iff`: the order of a C⋆-algebra is the one of its unitization
(TraceCone FiniteIdeal, q526). -/
theorem _root_.Unitization.inr_le_inr_iff {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a b : A} : (a : Unitization ℂ A) ≤ b ↔ a ≤ b := by
  rw [← sub_nonneg, ← Unitization.inr_sub, Unitization.inr_nonneg_iff, sub_nonneg]

noncomputable section
open Filter Topology Classical Unitization CStarAlgebra
open scoped NNReal ENNReal

namespace TraceConeClassification
universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma residual_norm_bound {x b e : A} (hb : 0 ≤ b)
    (hxb : star x * x ≤ b) (he : IsSelfAdjoint e) (he1 : ‖e‖ ≤ 1) :
    ‖x - x * e‖ ^ 2 ≤ 2 * ‖b - e * b‖ := by
  have heS : star e = e := he.star_eq
  have hr : 0 ≤ b - e * b - b * e + e * b * e := by
    rw [← inr_nonneg_iff (A := A)]
    have hn := star_left_conjugate_nonneg (Unitization.inr_nonneg_iff.mpr hb) (1 - (e : A⁺¹))
    convert hn using 1
    all_goals try with_reducible_and_instances rfl
    simp only [inr_add, inr_sub, inr_mul, star_sub, star_one, ← inr_star, heS]
    noncomm_ring
  have hle : star (x - x * e) * (x - x * e) ≤ b - e * b - b * e + e * b * e := by
    rw [← inr_le_inr_iff]
    have hh := star_left_conjugate_le_conjugate
      (inr_le_inr_iff.mpr hxb) (1 - (e : A⁺¹))
    convert hh using 1 <;>
      simp only [inr_add, inr_sub, inr_mul, star_sub, star_one, ← inr_star, star_mul, heS] <;>
      noncomm_ring
  calc
    ‖x - x * e‖ ^ 2 = ‖star (x - x * e) * (x - x * e)‖ := by
      rw [CStarRing.norm_star_mul_self, pow_two]
    _ ≤ ‖b - e * b - b * e + e * b * e‖ := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (star_mul_self_nonneg _)
    _ = ‖(b - e * b) - (b - e * b) * e‖ := by congr 1; noncomm_ring
    _ ≤ ‖b - e * b‖ + ‖(b - e * b) * e‖ := norm_sub_le _ _
    _ ≤ ‖b - e * b‖ + ‖b - e * b‖ * ‖e‖ := add_le_add_right (norm_mul_le _ _) _
    _ ≤ 2 * ‖b - e * b‖ := by nlinarith [norm_nonneg (b - e * b)]

lemma closed_ideal_mem_of_square_le
    (I : NonUnitalStarSubalgebra ℂ A) (hI : IsClosed (I : Set A))
    (hleft : ∀ (x y : A), y ∈ I → x * y ∈ I)
    {x b : A} (hb : 0 ≤ b) (hxb : star x * x ≤ b) (hbI : b ∈ I) : x ∈ I := by
  let : IsClosed (I : Set A) := hI
  let : PartialOrder I := CStarAlgebra.spectralOrder I
  let : StarOrderedRing I := CStarAlgebra.spectralOrderedRing I
  let l := CStarAlgebra.approximateUnit I
  have hl : l.IsIncreasingApproximateUnit := CStarAlgebra.increasingApproximateUnit I
  have : l.NeBot := hl.toIsApproximateUnit.neBot
  have hbt : Tendsto (fun e : I => (e : A) * b) l (𝓝 b) := by
    have h := hl.tendsto_mul_right (⟨b, hbI⟩ : I)
    exact continuous_subtype_val.tendsto _ |>.comp h
  have hzero : Tendsto (fun e : I => 2 * ‖b - (e : A) * b‖) l (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := b)).sub hbt).norm.const_mul (2 : ℝ))
  have hsq : Tendsto (fun e : I => ‖x - x * (e : A)‖ ^ 2) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) _ hzero
    filter_upwards [hl.eventually_isSelfAdjoint, hl.eventually_norm] with e he he1
    exact residual_norm_bound hb hxb (he.map (NonUnitalStarSubalgebraClass.subtype I)) he1
  have hn : Tendsto (fun e : I => ‖x - x * (e : A)‖) l (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h
  have hxlim : Tendsto (fun e : I => x * (e : A)) l (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [norm_sub_rev] using hn
  exact hI.mem_of_tendsto hxlim (Eventually.of_forall fun e => hleft x e e.2)

namespace ExtendedTrace

section
variable (τ : ExtendedTrace A)

lemma positive_mem_finiteIdeal_of_finite (a : Positive A) (ha : τ a < ∞) :
    a.1 ∈ τ.finiteIdeal := by
  have hs : CFC.sqrt a.1 ∈ τ.finiteSquareAlgebra := by
    have heq : Positive.starMul (CFC.sqrt a.1) = a := by
      apply Subtype.ext
      dsimp [Positive.starMul]
      rw [(CFC.sqrt_nonneg a.1).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ a.2]
    change τ (Positive.starMul (CFC.sqrt a.1)) < ∞
    rwa [heq]
  have hm : CFC.sqrt a.1 * CFC.sqrt a.1 ∈ τ.finiteSquareAlgebra :=
    τ.finiteSquareAlgebra.mul_mem hs hs
  rw [CFC.sqrt_mul_sqrt_self _ a.2] at hm
  exact NonUnitalStarSubalgebra.le_topologicalClosure _ hm

lemma finiteIdeal_le_iff (J : NonUnitalStarSubalgebra ℂ A)
    (hJ : IsClosed (J : Set A))
    (hleft : ∀ (x y : A), y ∈ J → x * y ∈ J)
    (_hright : ∀ (x y : A), x ∈ J → x * y ∈ J) :
    τ.finiteIdeal ≤ J ↔ ∀ a : Positive A, τ a < ∞ → a.1 ∈ J := by
  constructor
  · intro h a ha
    exact h (τ.positive_mem_finiteIdeal_of_finite a ha)
  · intro h
    apply NonUnitalStarSubalgebra.topologicalClosure_minimal _ (ht := hJ)
    intro x hx
    exact closed_ideal_mem_of_square_le J hJ hleft (star_mul_self_nonneg x) le_rfl
      (h (Positive.starMul x) hx)

end

end ExtendedTrace

namespace ClosedIdeal

lemma weight_apply (I : ClosedIdeal A) (a : Positive A) :
    I.weight a = if a.1 ∈ I.1 then 0 else ∞ :=
  (closed_ideal_weight_exists I.1 I.2.1 I.2.2.1 I.2.2.2).choose_spec a

@[simp] theorem finiteIdeal_weight_oai (I : ClosedIdeal A) : I.weight.finiteIdeal = I.1 := by
  apply le_antisymm
  · apply (ExtendedTrace.finiteIdeal_le_iff _ I.1 I.2.1 I.2.2.1 I.2.2.2).mpr
    intro a ha
    by_contra hn
    rw [weight_apply, ite_eq_right hn] at ha
    exact lt_irrefl _ ha
  · intro x hx
    apply NonUnitalStarSubalgebra.le_topologicalClosure I.weight.finiteSquareAlgebra
    change I.weight (Positive.starMul x) < ∞
    simp only [weight_apply, Positive.starMul, ite_eq_left (I.2.2.1 (star x) x hx)]
    exact ENNReal.zero_lt_top

end ClosedIdeal

end TraceConeClassification
end
end OAI

theorem solution : type_of% @OAI.TraceConeClassification.ClosedIdeal.finiteIdeal_weight_oai := @OAI.TraceConeClassification.ClosedIdeal.finiteIdeal_weight_oai
