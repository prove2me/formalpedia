-- Prove2me | solution 1 for GlobalTheory.LTLog.isLift_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:27:14.26201+00:00
-- url     : https://prove2.me/submissions/a7ee5808-90dd-48b9-8648-7a748046b16e

import Mathlib
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_d4.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffMapEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LTLog
open MvPowerSeries GroundTheory.LocalField.FormalGroup
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {π : A}
  (K : Type*) [Field K] [Algebra A K] [FaithfulSMul A K]
variable (hπ : Irreducible π) {f g : PowerSeries A} (hf : IsLubinTateSeries π f)
  (hg : IsLubinTateSeries π g)
omit [IsDomain A] [IsDiscreteValuationRing A] [FaithfulSMul A K]
namespace GlobalTheory.LTLog
theorem _root_.solution {σ : Type*} [Finite σ] {u v : PowerSeries A}
    (hv : PowerSeries.constantCoeff v = 0) {ℓ φ : MvPowerSeries σ A}
    (h : IsLubinTateLift u v ℓ φ) :
    IsLubinTateLift (PowerSeries.map (algebraMap A K) u) (PowerSeries.map (algebraMap A K) v)
      (map (algebraMap A K) ℓ) (map (algebraMap A K) φ) := by
  obtain ⟨h0, h2, he⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h0,
      map_zero]
  · rw [← map_sub]
    have h3 : ((2 : ℕ) : ℕ∞) ≤ order (map (algebraMap A K) (φ - ℓ)) :=
      nat_le_order fun d hd => by
        rw [coeff_map, coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd) h2), map_zero]
    exact_mod_cast h3
  · have := congrArg (map (algebraMap A K)) he
    rw [PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero h0),
      map_subst (hasSubst_substEach hv)] at this
    rw [this]
    congr 1
    funext i
    rw [substEach_apply, substEach_apply, PowerSeries.map_subst (PowerSeries.HasSubst.X i), map_X]
end GlobalTheory.LTLog
