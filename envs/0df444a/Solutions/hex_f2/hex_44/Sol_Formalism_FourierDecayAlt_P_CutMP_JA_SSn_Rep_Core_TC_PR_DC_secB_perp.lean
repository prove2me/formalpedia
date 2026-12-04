-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.DC.secB_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:59:00.484898+00:00
-- url     : https://prove2.me/submissions/6569fd5e-7770-4c21-8de5-30b911861531

import Definitions.hex_0f.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPolyRadialCut
import Definitions.hex_24.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheSectionStab
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Definitions.hex_cd.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoFrameLoc
import Definitions.hex_ae.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRDatumConst
import Theorems.hex_aa.hex_1f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Rep_Core_TC_PR_DC_gB_adj
import Theorems.hex_b9.hex_f4.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_smul_right
import Theorems.hex_88.hex_d6.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_smul_right
import Theorems.hex_f8.hex_3a.Thm_Formalism_FourierDecayAlt_P_B2x7_herm_smul_right
import Theorems.hex_b5.hex_08.Thm_Formalism_FourierDecayAlt_P_B2x8_herm_smul_right
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_f0.hex_12.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_smul_right
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_15.hex_8d.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_form_of_unitary
import Theorems.hex_36.hex_c8.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_herm_Hb_right
import Theorems.hex_84.hex_19.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_herm_smul_right
import Theorems.hex_76.hex_1e.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_nu_mulVec
import Theorems.hex_b7.hex_cd.Thm_Formalism_FourierDecayAlt_P_TheSec_gB_spec
import Theorems.hex_cd.hex_53.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_smul_right
import Theorems.hex_bb.hex_60.Thm_PI_PolynomialProperness_CoreW_herm_smul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.DC
open Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.SettingConstruction Formalism.FourierDecayAlt.P.TwoByOneBlock Formalism.FourierDecayAlt.P.TheSec Formalism.FourierDecayAlt.P.TheSecStab
variable {k : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.DC
theorem _root_.solution {a b : Fin (k + 1) → ℂ} {T T' : ℝ} (hT' : 0 < T') (hb : herm (Hb k) b b = -(T' : ℂ)) (ζ : ℂ)
    {x : Fin (k + 1) → ℂ} (hxb : herm (Hb k) x b = 0) (hx0 : herm (Hb k) x ((gB k b T')⁻¹ *ᵥ Pi.single 0 1) = 0) :
    theSecB k a b T T' ζ *ᵥ x = gA k a T *ᵥ (gB k b T' *ᵥ x) := by
  have hne : ((Real.sqrt T' : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hT').ne'
  have c0 : (gB k b T' *ᵥ x) 0 = 0 := by
    rw [gB_adj hT' hb, herm_Hb_right] at hx0
    have hs : (if (0 : Fin (k + 1)) = Fin.last k then (-1 : ℂ) else 1) ≠ 0 := by split_ifs <;> norm_num
    exact (mul_eq_zero.1 hx0).resolve_left hs
  have cl : (gB k b T' *ᵥ x) (Fin.last k) = 0 := by
    rw [← form_of_unitary (Hb k) (gB_spec k hT' hb).1, (gB_spec k hT' hb).2, herm_smul_right, herm_Hb_right, if_pos rfl] at hxb
    have h1 : star ((Real.sqrt T' : ℝ) : ℂ) ≠ 0 := by rw [show star ((Real.sqrt T' : ℝ) : ℂ) = _ from Complex.conj_ofReal _]; exact hne
    have h2 := (mul_eq_zero.1 hxb).resolve_left h1
    exact (mul_eq_zero.1 h2).resolve_left (by norm_num)
  unfold theSecB
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, nu_mulVec, c0, cl, zero_smul, zero_smul, add_zero, add_zero]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.DC
