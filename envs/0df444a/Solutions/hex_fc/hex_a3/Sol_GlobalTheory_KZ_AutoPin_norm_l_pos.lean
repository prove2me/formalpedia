-- Prove2me | solution 1 for GlobalTheory.KZ.AutoPin.norm_l_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T16:36:05.583908+00:00
-- url     : https://prove2.me/submissions/9be66238-92bd-43f7-8b13-86dbc2cb37a8

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_83.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralIffNormLeOne
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_2f.hex_a0.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_inv_pos
import Theorems.hex_5e.hex_59.Thm_Formalism_MainNotions_OrbitPlaces_norm_p
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_50.hex_e6.Thm_GlobalTheory_GLq_LabelModel_pos
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.Ord2 UpperTheory.V.HV Formalism.ConjugateSelfDual PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.AutoPin
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.KZ.AutoPin
theorem _root_.solution : 0 < ‖((l : ℕ) : Qbar l)‖ := by
  have h := PadicAlgCl.norm_extends l (l : ℚ_[l])
  rw [map_natCast] at h
  rw [h, Padic.norm_p]
  exact inv_pos.2 (by exact_mod_cast (Fact.out : l.Prime).pos)
end GlobalTheory.KZ.AutoPin
