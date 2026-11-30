-- Prove2me | solution 1 for GlobalTheory.EisM.ConjForm.refl_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:17:29.42059+00:00
-- url     : https://prove2.me/submissions/8f33f2e5-4bec-4d54-9a8f-25abf0c80f35

import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_d4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormConjugateCoefficientsInvChar
import Theorems.hex_ef.hex_dd.Thm_GlobalTheory_EisM_ConjForm_coe_refl
import Theorems.hex_e9.hex_94.Thm_GlobalTheory_EisM_ConjForm_im_refl
import Theorems.hex_ce.hex_26.Thm_GlobalTheory_EisM_ConjForm_twist_00
import Theorems.hex_66.hex_ba.Thm_GlobalTheory_EisM_ConjForm_twist_01
import Theorems.hex_7f.hex_fb.Thm_GlobalTheory_EisM_ConjForm_twist_10
import Theorems.hex_a4.hex_0e.Thm_GlobalTheory_EisM_ConjForm_twist_11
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


attribute [local simp] GlobalTheory.EisM.ConjForm.coe_refl
attribute [local simp] GlobalTheory.EisM.ConjForm.im_refl
attribute [local simp] GlobalTheory.EisM.ConjForm.twist_00
attribute [local simp] GlobalTheory.EisM.ConjForm.twist_01
attribute [local simp] GlobalTheory.EisM.ConjForm.twist_10
attribute [local simp] GlobalTheory.EisM.ConjForm.twist_11

set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.ConjForm
namespace GlobalTheory.EisM.ConjForm
theorem _root_.solution (γ : SL(2, ℤ)) (τ : ℍ) : refl (γ • τ) = twist γ • refl τ := by
  apply UpperHalfPlane.ext
  have e := UpperHalfPlane.coe_specialLinearGroup_apply γ τ
  have e2 := UpperHalfPlane.coe_specialLinearGroup_apply (twist γ) (refl τ)
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at e e2
  have hd := UpperHalfPlane.denom_ne_zero γ τ
  rw [UpperHalfPlane.denom] at hd
  simp at hd
  rw [coe_refl, e, e2, coe_refl, map_div₀]
  have hd' : conj (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) ≠ 0 := (map_ne_zero _).2 hd
  have hd'' : ((twist γ 1 0 : ℤ) : ℂ) * (-conj (τ : ℂ)) + ((twist γ 1 1 : ℤ) : ℂ) =
      conj (((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)) := by
    simp [map_add, map_mul, map_intCast]
  rw [hd'', neg_div', div_left_inj' hd']
  simp [map_add, map_mul, map_intCast]
  ring
end GlobalTheory.EisM.ConjForm
