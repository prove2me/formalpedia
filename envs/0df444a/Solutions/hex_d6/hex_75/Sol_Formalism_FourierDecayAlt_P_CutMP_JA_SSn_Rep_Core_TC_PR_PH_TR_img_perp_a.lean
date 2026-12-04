-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH.TR.img_perp_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:26:52.047493+00:00
-- url     : https://prove2.me/submissions/ba6099e7-405e-44c5-b82f-3773152df9cc

import Definitions.hex_75.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRPHPhaseSec
import Definitions.hex_33.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepThtFacts
import Definitions.hex_27.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRPHThtRot
import Theorems.hex_b9.hex_f4.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_smul_right
import Theorems.hex_88.hex_d6.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_smul_right
import Theorems.hex_f8.hex_3a.Thm_Formalism_FourierDecayAlt_P_B2x7_herm_smul_right
import Theorems.hex_b5.hex_08.Thm_Formalism_FourierDecayAlt_P_B2x8_herm_smul_right
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_f0.hex_12.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_smul_right
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_15.hex_8d.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_form_of_unitary
import Theorems.hex_84.hex_19.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_herm_smul_right
import Theorems.hex_86.hex_30.Thm_Formalism_FourierDecayAlt_P_TheSec_gA_spec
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
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q NumberField
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH.TR
open Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.SettingConstruction Formalism.FourierDecayAlt.P.TwoByOneBlock Formalism.FourierDecayAlt.P.TheSec Formalism.FourierDecayAlt.P.TheSecStab
variable {k : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH.TR
theorem _root_.solution {a b : Fin (k + 1) → ℂ} {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') (ha : herm (Hb k) a a = -(T : ℂ))
    (hb : herm (Hb k) b b = -(T' : ℂ)) {x : Fin (k + 1) → ℂ} (hxb : herm (Hb k) x b = 0) :
    herm (Hb k) (gA k a T *ᵥ (gB k b T' *ᵥ x)) a = 0 := by
  have hne : ((Real.sqrt T' : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hT').ne'
  have hne' : star ((Real.sqrt T' : ℝ) : ℂ) ≠ 0 := by
    rw [show star ((Real.sqrt T' : ℝ) : ℂ) = _ from Complex.conj_ofReal _]; exact hne
  have h1 : herm (Hb k) (gB k b T' *ᵥ x) (Pi.single (Fin.last k) 1) = 0 := by
    rw [← form_of_unitary (Hb k) (gB_spec k hT' hb).1, (gB_spec k hT' hb).2, herm_smul_right] at hxb
    exact (mul_eq_zero.1 hxb).resolve_left hne'
  have h2 := form_of_unitary (Hb k) (gA_spec k hT ha).1 (gB k b T' *ᵥ x)
    (((Real.sqrt T : ℝ) : ℂ) • Pi.single (Fin.last k) 1)
  rw [(gA_spec k hT ha).2] at h2
  rw [h2, herm_smul_right, h1, mul_zero]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH.TR
