-- Prove2me | solution 1 for CoverDenseAlt.gram_map_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:12:05.073161+00:00
-- url     : https://prove2.me/submissions/65c9a70e-2b07-455c-8918-5721a72f7c88

import Definitions.hex_00.hex_eb.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SpanLeOfMem
import Definitions.hex_ad.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PNormComparison
import Definitions.hex_e5.hex_fd.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_NormDegreeLeOfMetricBoundedMap
import Theorems.hex_ad.hex_f9.Thm_CoverDenseAlt_norm_sq_eq_sqAt
import Theorems.hex_d0.hex_26.Thm_P2M_GroundTheory_Heights__Heights_FibreSpace_inner_equiv_9aa4479f01dc
import Theorems.hex_68.hex_16.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_gramDet_le_of_norm_le_dc01248d9686
import Theorems.hex_10.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_gramDet_comap_641348eb9df1
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
open CoverDenseAlt
variable {K : Type} [Field K] [NumberField K]
namespace CoverDenseAlt
theorem _root_.solution (E E' : HermitianBundle.{0} K) (φ : E.carrier →ₗ[𝓞 K] E'.carrier) (c : ℝ)
    (hφ : Function.Injective φ) (hc : 0 < c) (σ : K →+* ℂ)
    (h : ∀ x : Fibre σ E.carrier, sqAt E' σ (φ.lTensor (ComplexAt σ) x) ≤ c * sqAt E σ x)
    {r : ℕ} {s : Fin r → E.carrier} (hs : LinearIndependent (𝓞 K) s) :
    gramDet E'.metric σ (fun i => φ (s i)) ≤ c ^ r * gramDet E.metric σ s := by
  have hnorm : ∀ x : Fibre σ E.carrier,
      ‖FibreSpace.equiv (E'.metric.comap φ hφ) σ x‖ ≤ Real.sqrt c * ‖FibreSpace.equiv E.metric σ x‖ := by
    intro x
    have h1 : ‖FibreSpace.equiv (E'.metric.comap φ hφ) σ x‖ ^ 2 = sqAt E' σ (φ.lTensor (ComplexAt σ) x) := by
      rw [← CoverDenseAlt.norm_sq_eq_sqAt, @norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, FibreSpace.inner_equiv,
        FibreSpace.inner_equiv, HermitianMetric.comap_inner E'.metric φ hφ σ]
      rfl
    have h2 := h x
    rw [← h1, ← CoverDenseAlt.norm_sq_eq_sqAt] at h2
    have h3 : ‖FibreSpace.equiv (E'.metric.comap φ hφ) σ x‖ ^ 2 ≤
        (Real.sqrt c * ‖FibreSpace.equiv E.metric σ x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc.le]
      exact h2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) two_ne_zero).mp h3
  have key := LatticeLemmas.gramDet_le_of_norm_le E.metric (E'.metric.comap φ hφ) σ (Real.sqrt c) hnorm hs
  rw [gramDet_comap] at key
  rwa [max_eq_left (Real.sqrt_nonneg c), Real.sq_sqrt hc.le] at key
end CoverDenseAlt
