-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BmuTorBound.torBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:06:46.661081+00:00
-- url     : https://prove2.me/submissions/bafa4bbb-1b45-452c-8bc4-829a5e555969

import Mathlib
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_95.hex_20.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_IwaCore
import Definitions.hex_4d.hex_2d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TorBound
import Theorems.hex_71.hex_bd.Thm_GlobalTheory_CompanionTheory_BmuTorBound_ratio_le
import Theorems.hex_80.hex_93.Thm_GlobalTheory_CompanionTheory_BmuTorBound_unitary_conj_le
import Theorems.hex_ec.hex_b1.Thm_CompanionTheory_D_Upq_Sm_IsSm_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix CompanionTheory.Bmu Formalism.QuantumDeterminants CompanionTheory.D.Upq.Sm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BmuTorBound
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.BmuTorBound
theorem _root_.solution : TorBound := by
  intro k r d R A M _ hd hR hM ha hA
  have hpos := hd.1
  have hinv : (dg d * R)⁻¹ = Rᴴ * dg (fun i => (d i)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    have : dg (fun i => (d i)⁻¹) * dg d = 1 := by
      unfold dg
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hpos i).ne', Complex.ofReal_one]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (dg _), this, Matrix.one_mul, hR]
  have e : (dg d * R)⁻¹ * A * (dg d * R) = Rᴴ * (dg (fun i => (d i)⁻¹) * A * dg d) * R := by
    rw [hinv]; simp only [Matrix.mul_assoc]
  rw [e]
  refine (unitary_conj_le R _ hR).trans ?_
  rw [mul_assoc _ ‖A‖]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j
  unfold dg
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hu : up k r i j
  · rw [hA i j hu]
    simp only [mul_zero, zero_mul, norm_zero]
    positivity
  · have hr := ratio_le k r d M hd hM ha i j hu
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hpos j).le,
      Real.norm_of_nonneg (inv_pos.mpr (hpos i)).le]
    have h2 : (d i)⁻¹ * d j ≤ M ^ (2 * r + k + 1) := by
      rw [inv_mul_le_iff₀ (hpos i), mul_comm]; exact hr
    have hi := hpos i
    have hj := hpos j
    calc (d i)⁻¹ * ‖A i j‖ * d j = ‖A i j‖ * ((d i)⁻¹ * d j) := by ring
      _ ≤ ‖A‖ * M ^ (2 * r + k + 1) :=
        mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A) h2 (by positivity) (norm_nonneg _)
end GlobalTheory.CompanionTheory.BmuTorBound
