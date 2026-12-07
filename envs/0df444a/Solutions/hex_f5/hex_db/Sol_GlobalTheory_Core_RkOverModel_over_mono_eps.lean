-- Prove2me | solution 1 for GlobalTheory.Core.RkOverModel.over_mono_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:42:43.476382+00:00
-- url     : https://prove2.me/submissions/6cd3fcfa-9c8d-4fbd-b1fc-54536345c5ae

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_17.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HypOver
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_9e.hex_a1.Thm_GlobalTheory_Core_Rk_PhiInt_mono
import Theorems.hex_a5.hex_72.Thm_GlobalTheory_Core_Rk_Pts_RKRoomOver_mono
import Theorems.hex_1f.hex_a2.Thm_GlobalTheory_Core_Rk_Pts_RKWeakOver_mono
import Theorems.hex_6f.hex_ef.Thm_GlobalTheory_Core_Rk_Pts_SomeAt_mono
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.RkOverModel
open Formalism.BasicNotions GlobalTheory.Core.Rk GlobalTheory.Core.Rk.FamInh
namespace GlobalTheory.Core.RkOverModel
theorem _root_.solution {F : Pts} {Tr : ℝ → D7 → Prop} {ε ε' : ℝ} (h : F.RKRoomOver Tr ε) (hε : ε ≤ ε') : F.RKRoomOver Tr ε' := by
  obtain ⟨CR, CT, h⟩ := h
  refine ⟨|CR|, |CT|, h.mono 1 fun x hx i u ⟨D', u', h1, h2, ⟨h3, h4⟩, h5⟩ => ⟨D', u', h1, h2, ⟨?_, ?_⟩, h5⟩⟩
  all_goals
    have a1 : x ^ ε ≤ x ^ ε' := Real.rpow_le_rpow_of_exponent_le hx hε
    have a2 : 0 ≤ x ^ ε := by positivity
  · have : CR * x ^ ε ≤ |CR| * x ^ ε' := mul_le_mul (le_abs_self _) a1 a2 (abs_nonneg _)
    linarith
  · refine h4.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) a1 a2 (by positivity))
end GlobalTheory.Core.RkOverModel
