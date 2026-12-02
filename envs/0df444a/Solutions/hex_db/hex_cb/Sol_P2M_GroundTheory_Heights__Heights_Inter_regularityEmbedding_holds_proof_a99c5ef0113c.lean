-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_regularityEmbedding_holds_proof_a99c5ef0113c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T16:14:50.027177+00:00
-- url     : https://prove2.me/submissions/9568fdc8-1927-46b9-84c9-bc442c163d68

import Mathlib
import Definitions.hex_06.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ExistsFunFieldMulEq
import Definitions.hex_37.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ArithVarZero
import Definitions.hex_bb.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsHorizontalOfDimOne
import Definitions.hex_d2.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotMemOfNonZeroDivisor
import Theorems.hex_d8.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityEmbedding_holds_toFrac_eq_zero_5eaebcef54dc
import Theorems.hex_cc.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityEmbedding_holds_isMultiHomog_X_single_a0b16b086578
import Theorems.hex_e5.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityEmbedding_holds_sigmaAt_spec_262a729a5dab
import Theorems.hex_a6.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityEmbedding_holds_funField_hom_ext_8fb52f33d4ed
import Theorems.hex_20.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityEmbedding_holds_chart_eval_1bd45c2a4563
import Theorems.hex_55.hex_38.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityEmbedding_holds_toFrac_prod_ne_zero_82f3e7b02aa9
import Theorems.hex_e1.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityEmbedding_holds_chartHom_mul_d94a61c7c2a6
import Theorems.hex_a9.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_Inter_arithVarZero_56f17dda19d2
import Theorems.hex_9e.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_Inter_eval_ne_zero_of_dimOne_f8457492f4a3
import Theorems.hex_22.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_Inter_exists_funField_mul_eq_b362b07af96f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
open regularityEmbedding_holds
namespace GroundTheory.Heights₂.Heights.Inter
namespace regularityEmbedding_holds
theorem _root_.solution : regularityEmbedding_holds.Statement := by
  intro K _ ι _ P R hP hR hRu
  classical
  have : P.IsPrime := hP.2.1.1
  have hne : ∀ t ∈ mcPts P, ∀ (v : MRing ι) (a : K → ℕ), IsMultiHomog v a → v ∉ P →
      eval t (map (Int.castRingHom ℂ) v) ≠ 0 := fun t ht v a hv hvP =>
    eval_ne_zero_of_dimOne arithVarZero hP
      (A := HermLine.ofMetrics (fun k => fsMetric (ι k)) (fun k => (a k : ℤ))) ⟨a, fun _ => rfl, hv, hvP⟩ ht
  let σ : R → (funField P →+* ℂ) := fun t => sigmaAt P (t : (Σ k, ι k) → ℂ) (hR t t.2) (hne t (hR t t.2))
  have hσ : ∀ (t : R) (x : funField P) (u v : MRing ι),
      (x : FractionRing (MRing ι ⧸ P)) * toFrac P v = toFrac P u →
      σ t x * eval (t : (Σ k, ι k) → ℂ) (map (Int.castRingHom ℂ) v) =
        eval (t : (Σ k, ι k) → ℂ) (map (Int.castRingHom ℂ) u) :=
    fun t x u v hx => sigmaAt_spec (hR t t.2) (hne t (hR t t.2)) x hx

  have hratio : ∀ (t : R) (k : K) (i i0 : ι k) (x : funField P),
      (x : FractionRing (MRing ι ⧸ P)) * toFrac P (X ⟨k, i0⟩) = toFrac P (X ⟨k, i⟩) →
      σ t x * (t : (Σ k, ι k) → ℂ) ⟨k, i0⟩ = (t : (Σ k, ι k) → ℂ) ⟨k, i⟩ := by
    intro t k i i0 x hx
    simpa using hσ t x _ _ hx
  have hinj : Function.Injective σ := by
    intro t s hts
    have hc : ∀ k, ∃ c : ℂ, c ≠ 0 ∧ ∀ i, (t : (Σ k, ι k) → ℂ) ⟨k, i⟩ = c * (s : (Σ k, ι k) → ℂ) ⟨k, i⟩ := by
      intro k
      obtain ⟨i0, hi0⟩ := (hR t t.2).1 k
      have hXP : (X ⟨k, i0⟩ : MRing ι) ∉ P := fun h => hi0 (by simpa using (hR t t.2).2 _ h)
      have hs0 : (s : (Σ k, ι k) → ℂ) ⟨k, i0⟩ ≠ 0 := by
        simpa using hne s (hR s s.2) _ _ (isMultiHomog_X_single k i0) hXP
      refine ⟨(t : (Σ k, ι k) → ℂ) ⟨k, i0⟩ / (s : (Σ k, ι k) → ℂ) ⟨k, i0⟩, div_ne_zero hi0 hs0, fun i => ?_⟩
      obtain ⟨x, hx⟩ := exists_funField_mul_eq (isMultiHomog_X_single k i) (isMultiHomog_X_single k i0) hXP
      have h1 := hratio t k i i0 x hx
      have h2 := hratio s k i i0 x hx
      rw [hts] at h1
      rw [← h1, ← h2, div_mul_eq_mul_div, eq_div_iff hs0]
      ring
    choose c hc0 hc using hc
    have hSO : SameOrbit (t : (Σ k, ι k) → ℂ) (s : (Σ k, ι k) → ℂ) := ⟨c, hc0, funext fun p => hc p.1 p.2⟩
    have hSO' : SameOrbit (t : (Σ k, ι k) → ℂ) (t : (Σ k, ι k) → ℂ) :=
      ⟨fun _ => 1, fun _ => one_ne_zero, by simp⟩
    exact Subtype.ext ((hRu t (hR t t.2)).unique ⟨t.2, hSO'⟩ ⟨s.2, hSO⟩)
  have hsurj : Function.Surjective σ := by
    intro τ
    choose j hj using hP.2.1.2.2
    have hr : ∀ p : Σ k, ι k, ∃ x : funField P,
        (x : FractionRing (MRing ι ⧸ P)) * toFrac P (X ⟨p.1, j p.1⟩) = toFrac P (X p) := fun p =>
      exists_funField_mul_eq (isMultiHomog_X_single p.1 p.2) (isMultiHomog_X_single p.1 (j p.1)) (hj p.1)
    choose r hr using hr
    have hrj : ∀ k, r ⟨k, j k⟩ = 1 := fun k => by
      have h0 : toFrac P (X ⟨k, j k⟩) ≠ 0 := fun h => hj k (toFrac_eq_zero.mp h)
      exact Subtype.ext (mul_right_cancel₀ h0 ((hr ⟨k, j k⟩).trans (one_mul _).symm))
    set z : (Σ k, ι k) → ℂ := fun p => τ (r p) with hzdef
    have hzj : ∀ k, z ⟨k, j k⟩ = 1 := fun k => by simp [z, hrj]
    have hz : z ∈ mcPts P := by
      refine ⟨fun k => ⟨j k, by rw [hzj]; exact one_ne_zero⟩, fun f hf => ?_⟩
      obtain ⟨S, hS, hPS⟩ := hP.2.1.2.1
      have hle : Ideal.span S ≤ RingHom.ker (τ.comp (chartHom r)) := by
        refine Ideal.span_le.mpr fun g hg => ?_
        obtain ⟨a, ha⟩ := hS g hg
        have hgP : g ∈ P := by rw [hPS]; exact Ideal.subset_span hg
        have h1 := chartHom_mul j r hr ha
        rw [toFrac_eq_zero.mpr hgP] at h1
        have hφ : chartHom r g = 0 :=
          Subtype.ext ((mul_eq_zero.mp h1).resolve_right (toFrac_prod_ne_zero j hj a))
        rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, hφ, map_zero]
      rw [hPS] at hf
      have := hle hf
      rw [RingHom.mem_ker, RingHom.comp_apply, chart_eval] at this
      exact this
    obtain ⟨t, ⟨htR, hzt⟩, -⟩ := hRu z hz
    refine ⟨⟨t, htR⟩, ?_⟩
    obtain ⟨c, -, hczt⟩ := hzt
    have hσr : ∀ p, σ ⟨t, htR⟩ (r p) = z p := by
      intro p
      have h1 := hratio ⟨t, htR⟩ p.1 p.2 (j p.1) (r p) (hr p)
      have hzp := congrFun hczt p
      have hzj' := congrFun hczt ⟨p.1, j p.1⟩
      rw [hzj] at hzj'
      simp only at h1 hzp hzj'
      rw [hzp, ← h1]
      calc σ ⟨t, htR⟩ (r p) = σ ⟨t, htR⟩ (r p) * (c p.1 * t ⟨p.1, j p.1⟩) := by rw [← hzj', mul_one]
        _ = c p.1 * (σ ⟨t, htR⟩ (r p) * t ⟨p.1, j p.1⟩) := by ring
    have hagree : ∀ f, σ ⟨t, htR⟩ (chartHom r f) = τ (chartHom r f) := by
      intro f
      rw [chart_eval, chart_eval]
      exact congrArg (fun w => eval w (map (Int.castRingHom ℂ) f)) (funext hσr)
    refine funField_hom_ext fun x u v a hu hv hvP hx => ?_
    have hxφ : x * chartHom r v = chartHom r u := by
      apply Subtype.ext
      apply mul_right_cancel₀ (toFrac_prod_ne_zero j hj a)
      rw [Subring.coe_mul, mul_assoc, chartHom_mul j r hr hv, hx, chartHom_mul j r hr hu]
    have hv0 : τ (chartHom r v) ≠ 0 := by
      rw [chart_eval]
      exact hne z hz v a hv hvP
    have e1 := congrArg (σ ⟨t, htR⟩) hxφ
    have e2 := congrArg τ hxφ
    rw [map_mul] at e1 e2
    rw [hagree, hagree] at e1
    exact mul_right_cancel₀ hv0 (e1.trans e2.symm)
  exact ⟨Equiv.ofBijective σ ⟨hinj, hsurj⟩, fun t u v a _ _ _ x hx => hσ t x u v hx⟩
end regularityEmbedding_holds
end GroundTheory.Heights₂.Heights.Inter
