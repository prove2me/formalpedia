-- Prove2me | solution 1 for GlobalTheory.DepletedValue.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:30:56.661953+00:00
-- url     : https://prove2.me/submissions/b3e885f9-1806-41d8-8837-18e10856eea2

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_84.hex_3e.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_Chapter
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_b2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeVOperatorRaisesLevelStatement
import Definitions.hex_6b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqEqOfPosCoeffEqStatement
import Definitions.hex_2e.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsModularFormCoeffSeqHeckeUAndDepletionStatement
import Definitions.hex_32.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinPeriodicWeightsIsModularFormStatement
import Definitions.hex_2b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffEisensteinSeriesTwistedHeckeUHeckeVStatement
import Definitions.hex_19.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeUVCauchyProductIdentitiesStatement
import Definitions.hex_68.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DirichletCharFiniteFourierTransformPropertiesStatement
import Definitions.hex_9e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqLinearStructureStatement
import Definitions.hex_17.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqMulAndQExpansionStatement
import Definitions.hex_f8.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZsEqMulDepEisStatement
import Definitions.hex_aa.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepletedEisensteinProductValueNeZeroOfRankin
import Theorems.hex_97.hex_f8.Thm_GlobalTheory_DepletedValue_mul_smul_left
import Theorems.hex_2d.hex_5e.Thm_GlobalTheory_DepletedValue_lam_smul
import Theorems.hex_bc.hex_85.Thm_GlobalTheory_DepletedValue_lam_sub
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_0b.Thm_GlobalTheory_T_coeffHecke_UV_cauchyProduct_identities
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
open GlobalTheory GlobalTheory.DepletedValue
namespace GlobalTheory.DepletedValue
theorem _root_.solution {l : ℕ} (hl : 0 < l) (B : ℕ) (c : ℕ → ℂ) (α t₀ : ℂ) (F E : ℕ → ℂ) (hF : Uo l F = t₀ • F) (hE : Uo l E = E)
    (hU : lam B c (Uo l (mul F E)) = α * lam B c (mul F E)) (h0 : lam B c (mul F E) ≠ 0) (hα : α ≠ t₀) (hα0 : α ≠ 0) :
    val B c l α 1 (mul (dep l F) (dep l E)) ≠ 0 := by
  simp only [val, Function.iterate_one, pow_one]
  rw [(GlobalTheory.T.coeffHecke_UV_cauchyProduct_identities ℂ l hl).2.1, hF, hE, mul_smul_left, lam_sub, lam_smul, hU, ← sub_mul]
  exact mul_ne_zero (inv_ne_zero hα0) (mul_ne_zero (sub_ne_zero.mpr hα) h0)
end GlobalTheory.DepletedValue
