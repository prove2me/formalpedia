-- Prove2me | Theorems.hex_31.hex_25.Thm_GlobalTheory_TautFlag_detUnit_eq_g_of_iso
-- name    : GlobalTheory.TautFlag.detUnit_eq_g_of_iso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:10:42.917495+00:00
-- url     : https://prove2.me/theorems/3125ca33-ccea-5e4e-8080-bfaa1d191ccc
-- title:
--   Taut Flag: det Unit eq g of iso
-- statement:
--   The Taut Flag construction uses the det Unit eq g of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedSecondIsometricO1.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedSecondIsometricO1.lean#L31-L37

import Mathlib
import Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_f2.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSecondIsometricO1
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_58.hex_00.Thm_GlobalTheory_resG_resG
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ProjSpace GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.ChartGlue GlobalTheory.Points
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.Twist (resM)
open GlobalTheory GlobalTheory.TautFlag

theorem GlobalTheory.TautFlag.detUnit_eq_g_of_iso {X : Scheme.{0}} {L : LB X} (hL : L.IsLB) {F : X.Modules} (φ : F ≅ toMod L)
    (i j : L.ι) {e : Fin 1 → Γ(F, L.U i)} {f : Fin 1 → Γ(F, L.U j)} (h : IsFrame e) (k : IsFrame f)
    (he : e = fun _ => φ.inv.app _ (LB.chartSec hL i)) (hf : f = fun _ => φ.inv.app _ (LB.chartSec hL j)) :
    h.detUnit k inf_le_left inf_le_right = L.g i j := by sorry
