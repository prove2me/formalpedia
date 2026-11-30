-- Prove2me | solution 1 for SheetDecomposition.norm_det_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:52:02.746009+00:00
-- url     : https://prove2.me/submissions/5544e492-64b6-46bd-ae74-48cba73c9574

import Mathlib
import Definitions.hex_73.hex_89.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsFundSet
import Definitions.hex_87.hex_dc.Def_Development_WeilBound_CoreStatements_VolumeEquality_ContDiffAtBallPot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open MeasureTheory Filter Topology Matrix GlobalTheory.CompanionTheory.Ar.Cusp
open scoped ENNReal ComplexOrder
variable {Ψ : Type} [Fintype Ψ] {j j' n : ℕ}
namespace SheetDecomposition
theorem _root_.solution (σ : Equiv.Perm (Fin n)) (t : Fin n → ℂ) :
    ‖LinearMap.det ((fderiv ℂ (fun (t : Fin n → ℂ) i => t (σ i)) t : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :
      (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))‖ = 1 := by
  set L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (σ.permMatrix ℂ)) with hLdef
  have hL : (fun (t : Fin n → ℂ) i => t (σ i)) = ⇑L := by
    funext s
    simp [L, Matrix.toLin'_apply, Matrix.permMatrix_mulVec]
    rfl
  rw [hL, L.fderiv]
  have hdet : LinearMap.det (L : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
    simp [L, LinearMap.det_toLin', Matrix.det_permutation]
  rw [hdet]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
end SheetDecomposition
