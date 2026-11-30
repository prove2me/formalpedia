-- Prove2me | solution 1 for GlobalTheory.EisM.CharTwist.exists_coeffs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:52:35.666202+00:00
-- url     : https://prove2.me/submissions/eb7fc3a3-79b0-4923-b1ef-0bac92114082

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_13.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspFormCoeffSeqDirichletTwistLevelMulSq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.CharTwist
namespace GlobalTheory.EisM.CharTwist
theorem _root_.solution {M : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M) :
    ∃ c : ZMod M → ℂ, (∀ n : ZMod M, ∑ u, c u * ZMod.stdAddChar (u * n) = ψ n) ∧
      ∀ d u : ZMod M, IsUnit d → c u = ψ d * c (d * u) := by
  refine ⟨fun u => (M : ℂ)⁻¹ * ZMod.dft (fun j => ψ j) u, fun n => ?_, fun d u hd => ?_⟩
  · have h := ZMod.invDFT_apply (ZMod.dft (fun j => ψ j)) n
    rw [LinearEquiv.symm_apply_apply] at h
    rw [h, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [smul_eq_mul]; ring
  · obtain ⟨d, rfl⟩ := hd
    have h := ZMod.dft_comp_unitMul (fun j => ψ j) d (d * u)
    simp only [map_mul] at h
    rw [ZMod.dft_const_mul, Units.inv_mul_cancel_left] at h
    simp only [← h]; ring
end GlobalTheory.EisM.CharTwist
