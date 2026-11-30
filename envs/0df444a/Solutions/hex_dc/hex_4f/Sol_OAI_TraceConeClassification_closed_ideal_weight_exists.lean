-- Prove2me | solution 1 for OAI.TraceConeClassification.closed_ideal_weight_exists
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T14:25:46.512456+00:00
-- url     : https://prove2.me/submissions/4ae99272-1a68-479d-b8bf-bd833ad9f49e

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Definitions.hex_a5.hex_ba.Def_TraceIdealTransportSupport

set_option autoImplicit false

namespace OAI

theorem _root_.CStarAlgebra.norm_le_norm_of_le_of_nonneg {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {a b : A} (hab : a ≤ b) (ha : 0 ≤ a) : ‖a‖ ≤ ‖b‖ :=
  CStarAlgebra.norm_le_norm_of_nonneg_of_le ha hab

/-- Mathlib d13f23b's `Unitization.inr_le_inr_iff`: the order of a C⋆-algebra is the one of its unitization
(TraceCone FiniteIdeal, q526). -/
theorem _root_.Unitization.inr_le_inr_iff {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a b : A} : (a : Unitization ℂ A) ≤ b ↔ a ≤ b := by
  rw [← sub_nonneg, ← Unitization.inr_sub, Unitization.inr_nonneg_iff, sub_nonneg]

noncomputable section
open Filter Topology Unitization CStarAlgebra
open scoped NNReal ENNReal

namespace TraceConeClassification

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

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

theorem closed_ideal_hereditary
    (I : NonUnitalStarSubalgebra ℂ A) (hI : IsClosed (I : Set A))
    (hleft : ∀ (x y : A), y ∈ I → x * y ∈ I)
    (_hright : ∀ (x y : A), x ∈ I → x * y ∈ I)
    {a b : A} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ∈ I) : a ∈ I := by
  have hsq : star (CFC.sqrt a) * CFC.sqrt a = a := by
    rw [(CFC.sqrt_nonneg a).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ ha]
  have hs : CFC.sqrt a ∈ I := closed_ideal_mem_of_square_le I hI hleft (ha.trans hab)
    (by rw [hsq]; exact hab) hb
  have hsS : star (CFC.sqrt a) ∈ I := star_mem hs
  have hm : star (CFC.sqrt a) * CFC.sqrt a ∈ I := I.mul_mem hsS hs
  rwa [hsq] at hm

lemma closed_ideal_star_mul_mem_iff
    (I : NonUnitalStarSubalgebra ℂ A) (hI : IsClosed (I : Set A))
    (hleft : ∀ (x y : A), y ∈ I → x * y ∈ I) (x : A) :
    star x * x ∈ I ↔ x ∈ I := by
  constructor
  · exact closed_ideal_mem_of_square_le I hI hleft (star_mul_self_nonneg x) le_rfl
  · exact hleft (star x) x

open Classical in
theorem closed_ideal_weight_exists_oai
    (I : NonUnitalStarSubalgebra ℂ A) (hI : IsClosed (I : Set A))
    (hleft : ∀ (x y : A), y ∈ I → x * y ∈ I)
    (hright : ∀ (x y : A), x ∈ I → x * y ∈ I) :
    ∃ τ : ExtendedTrace A, ∀ a : Positive A, τ a = if a.1 ∈ I then 0 else ∞ := by
  classical
  let f : Positive A → ℝ≥0∞ := fun a => if a.1 ∈ I then 0 else ∞
  have hadd (a b : Positive A) : (a.1 + b.1 ∈ I) ↔ (a.1 ∈ I ∧ b.1 ∈ I) := by
    constructor
    · intro h
      exact ⟨closed_ideal_hereditary I hI hleft hright a.2 (le_add_of_nonneg_right b.2) h,
        closed_ideal_hereditary I hI hleft hright b.2 (le_add_of_nonneg_left a.2) h⟩
    · exact fun h => I.add_mem h.1 h.2
  have hscale (r : ℝ) (a : A) (ha : a ∈ I) : r • a ∈ I := by
    have h : (r : ℂ) • a ∈ I := I.smul_mem (r : ℂ) ha
    simpa only [Complex.coe_smul] using h
  have hscale_iff (r : ℝ≥0) (hr : 0 < r) (a : Positive A) :
      (Positive.scale r a).1 ∈ I ↔ a.1 ∈ I := by
    constructor
    · intro h
      have hm := hscale (r : ℝ)⁻¹ _ h
      simpa only [Positive.scale, inv_smul_smul₀ (show (r : ℝ) ≠ 0 by exact_mod_cast hr.ne')] using hm
    · exact hscale r a.1
  refine ⟨{
    toFun := f
    map_zero := by simp [f, Positive.zero]
    map_add := ?_
    map_scale := ?_
    tracial := ?_
    lowerSemicontinuous := ?_ }, fun _ => rfl⟩
  · intro a b
    dsimp [f, Positive.add]
    rw [hadd]
    by_cases ha : a.1 ∈ I <;> by_cases hb : b.1 ∈ I <;> simp [ha, hb]
  · intro r hr a
    dsimp [f]
    rw [hscale_iff r hr a]
    by_cases ha : a.1 ∈ I
    · simp [ha]
    · simp [ha, ENNReal.coe_ne_zero.mpr hr.ne']
  · intro x
    have hm : star x * x ∈ I ↔ x * star x ∈ I := by
      rw [closed_ideal_star_mul_mem_iff I hI hleft x]
      constructor
      · intro hx
        exact hleft x (star x) (star_mem hx)
      · intro hx
        have hs : star x ∈ I := (closed_ideal_star_mul_mem_iff I hI hleft (star x)).mp (by simpa using hx)
        simpa only [star_star] using star_mem hs
    simp only [f, Positive.starMul, Positive.mulStar, hm]
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    by_cases hy : y = ∞
    · subst y
      simp
    · have heq : f ⁻¹' Set.Iic y = {a : Positive A | a.1 ∈ I} := by
        ext a
        by_cases ha : a.1 ∈ I <;> simp [f, ha, hy]
      rw [heq]
      exact hI.preimage continuous_subtype_val

end TraceConeClassification
end
end OAI

theorem solution : type_of% @OAI.TraceConeClassification.closed_ideal_weight_exists_oai := @OAI.TraceConeClassification.closed_ideal_weight_exists_oai
