-- Prove2me | solution 1 for GlobalTheory.isOpenUnits_and_eventually_sq_normed
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T20:41:17.312544+00:00
-- url     : https://prove2.me/submissions/23483470-5d1f-4612-8c40-362f5b8535fa

import Mathlib
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTestRep
import Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteNormedAlgebraEqModuleTopology

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR MeasureTheory Filter Topology
open GlobalTheory
open MeasureTheory Filter Topology
namespace GlobalTheory
namespace _root_.GlobalTheory
theorem _root_.solution (F : Type) [NontriviallyNormedField F]
    [CompleteSpace F] [CharZero F] (R : Type) [NormedCommRing R] [NormedAlgebra F R]
    [Module.Finite F R] :
    IsOpenUnits R ∧ ∀ᶠ v in 𝓝 (1 : R), ∃ s : R, s ^ 2 = v := by
  haveI : CompleteSpace R := FiniteDimensional.complete F R
  refine ⟨⟨Units.isOpenEmbedding_val⟩, ?_⟩
  have hd := hasStrictFDerivAt_pow (𝕜 := F) 2 (x := (1 : R))
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hsurj : LinearMap.range
      ((((2 : ℕ) • (1 : R) ^ (2 - 1)) • ContinuousLinearMap.id F R : R →L[F] R) : R →ₗ[F] R)
        = ⊤ := by
    refine LinearMap.range_eq_top.2 fun v => ⟨(2 : F)⁻¹ • v, ?_⟩
    have hc : ((2 : ℕ) • (1 : R) ^ (2 - 1)) = algebraMap F R 2 := by
      simp [two_smul, map_ofNat, one_add_one_eq_two]
    simp only [ContinuousLinearMap.coe_smul', ContinuousLinearMap.coe_id', Pi.smul_apply,
      id_eq, hc, ContinuousLinearMap.coe_coe, smul_eq_mul]
    rw [← Algebra.smul_def, smul_smul, mul_inv_cancel₀ h2, one_smul]
  have hmap := hd.map_nhds_eq_of_surj hsurj
  rw [one_pow] at hmap
  rw [← hmap, Filter.eventually_map]
  exact Filter.Eventually.of_forall fun s => ⟨s, rfl⟩
end _root_.GlobalTheory
end GlobalTheory
