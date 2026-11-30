-- Prove2me | solution 1 for GlobalTheory.SgInf.Dilation.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:08:01.876624+00:00
-- url     : https://prove2.me/submissions/85be625a-1d96-4aff-a244-31b45a674450

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_13.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentUpperFacts
import Definitions.hex_b0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootDilationNormalizesContractsUnipotent
import Theorems.hex_c5.hex_23.Thm_GlobalTheory_SgInf_Dilation_dil_inv
import Theorems.hex_ae.hex_a1.Thm_GlobalTheory_SgInf_Dilation_dil_mem
import Theorems.hex_8c.hex_c1.Thm_GlobalTheory_SgInf_Dilation_dil_comm
import Theorems.hex_c4.hex_a0.Thm_GlobalTheory_SgInf_Dilation_conj_mem
import Theorems.hex_ba.hex_fc.Thm_GlobalTheory_SgInf_Dilation_contract

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.Dilation
variable {k r : ℕ}
namespace GlobalTheory.SgInf.Dilation
theorem _root_.solution : ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ), inWb k r z → (∀ τ : ℝ, 0 < τ → dil k r τ ∈ GG k r ∧ (∀ h ∈ UWset k r z, dil k r τ * h = h * dil k r τ) ∧ (∀ m ∈ Nset k r, dil k r τ * m * (dil k r τ)⁻¹ ∈ Nset k r ∧ (dil k r τ)⁻¹ * m * dil k r τ ∈ Nset k r)) ∧ (∀ τ : ℝ, 1 ≤ τ → ∀ m ∈ Nset k r, ∀ i j, ‖((dil k r τ)⁻¹ * m * dil k r τ - 1) i j‖ ≤ τ⁻¹ * ‖(m - 1) i j‖) := by
  intro k r z _
  refine ⟨fun τ hτ => ⟨dil_mem hτ.ne', fun h hh => dil_comm τ hh, fun m hm => ⟨?_, ?_⟩⟩,
    fun τ hτ m hm i j => contract hτ hm i j⟩
  · rw [dil_inv hτ.ne']
    exact conj_mem hτ.ne' hm
  · have e := conj_mem (inv_ne_zero hτ.ne') hm
    rwa [inv_inv, ← dil_inv hτ.ne'] at e
end GlobalTheory.SgInf.Dilation
