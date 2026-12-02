-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.second_chain_of_modified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:50:10.515152+00:00
-- url     : https://prove2.me/submissions/a2b52fa7-9fbb-4217-b269-ff213ac43a46

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_d9.hex_65.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_setting
import Theorems.hex_8d.hex_43.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_eComp5
import Theorems.hex_f4.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_hComp
import Theorems.hex_0d.hex_93.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_count5
import Theorems.hex_1f.hex_fc.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_slopes
import Theorems.hex_7b.hex_66.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_losses5
import Theorems.hex_4d.hex_95.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_hhBound
import Theorems.hex_91.hex_84.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_errWindows
import Theorems.hex_6f.hex_d9.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sc_b
import Theorems.hex_ac.hex_f9.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sc_a
import Theorems.hex_24.hex_e2.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sc_Xp
import Theorems.hex_d2.hex_90.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sc_bp
import Theorems.hex_1c.hex_0d.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sc_Xpp
import Theorems.hex_c1.hex_f8.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_modified_field_eq
import Theorems.hex_b0.hex_7a.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_card_f
import Theorems.hex_39.hex_f8.Thm_Formalism_LFunctionChainParameters_LatticeToWeightTransfer_Model_setting
import Theorems.hex_ac.hex_cd.Thm_Formalism_LFunctionChainParameters_LatticeToWeightTransfer_Model_slopes
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_d2.hex_c5.Thm_Formalism_MainNotions_Lnk_Mod_s_sc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
open Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LHost
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ} (M : Lnk.Mod Fm x) (hx : Fm.x1 < x)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution : Chain2OfMod := by
  intro eps Fm x M A ell C cT N η θ etaB eB eK K CL hx hl hT hSet hDIV hEC hHC hCnt hSl hLoss hHH hFP hWin hRest hCost
    hSize hLat hPl hSz
  have hE := modified_field_eq M A ell N C.cHH etaB eB hx hl hT
  have a1 := hE.setting C hSet
  have a2 := hE.div C hDIV
  have a3 := hE.eComp5 C hEC
  have a4 := hE.hComp C hHC
  have a5 := hE.count5 C hCnt
  have a6 := hE.slopes C hSl
  have a8 := hE.losses5 C hLoss
  have a10 := hE.hhBound C hHH
  have hWin' := hE.errWindows C _ eK K hWin
  rw [sc_Xpp M hx etaB eB] at hWin'
  rw [sc_b M hx, sc_bp M hx, sc_Xp M hx] at hRest
  rw [sc_b M hx] at hCost
  rw [sc_b M hx, sc_a M hx] at hSize
  refine ⟨⟨hLat, fun u0 => ?_, hSz, a1.2.2.2.2.2.1, a1.2.2.2.2.2.2.2.2.2.1, a1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, a2, a3, a4, a5,
    a6, fun u0 => (a10 u0).1, fun u0 => ⟨(hE.del u0).symm.trans_le (hFP u0).1, (hFP u0).2.1, (hFP u0).2.2⟩, hWin', hRest,
    hCost, hSize⟩, a8⟩
  have h := hPl u0
  rw [card_f M u0, M.s_sc hx u0, sc_b M hx] at h
  exact h
end Formalism.L2.GlobalTheoryTheory.FamRec
