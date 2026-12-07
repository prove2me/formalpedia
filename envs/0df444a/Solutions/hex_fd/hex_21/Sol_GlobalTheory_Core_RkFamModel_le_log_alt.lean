-- Prove2me | solution 1 for GlobalTheory.Core.RkFamModel.le_log_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:56:04.923663+00:00
-- url     : https://prove2.me/submissions/8b12fa44-36b0-43b0-9853-94cdc2b9d2af

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_17.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HypOver
import Theorems.hex_96.hex_e9.Thm_GlobalTheory_Core_RkFamModel_xu_pos
import Theorems.hex_2f.hex_1e.Thm_GlobalTheory_Core_RkFamModel_fk_pos
import Theorems.hex_43.hex_00.Thm_GlobalTheory_Core_RkFamModel_log_tstar
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.RkFamModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ GlobalTheory.Core.Rk NumberField Module
namespace GlobalTheory.Core.RkFamModel
theorem _root_.solution {D : D7} (L : SizeData₂ D) (u : D.what₂.Word) :
    Real.log (D.mem u).A.Xu - 2 * L.CGam * (D.R.m : ℝ) ^ 5 / D.R.k * L.sc.L ≤ Real.log ((D.mem u).A.T : ℝ) := by
  have hG : 0 < (D.mem u).A.GamP := lt_trans one_pos (D.mem u).A.one_lt_gammaP
  have hs : 0 < (D.mem u).A.Tstar := mul_pos (xu_pos D u) (Real.rpow_pos_of_pos hG _)
  have h1 := Real.log_le_log hs (D.T_win u).1
  rw [log_tstar, L.Gam_eq u] at h1
  have hf := fk_pos D.R
  have hf1 : (D.R.f : ℝ) ≠ 0 := left_ne_zero_of_mul hf.ne'
  have hk1 : (D.R.k : ℝ) ≠ 0 := right_ne_zero_of_mul hf.ne'
  have e : 2 / ((D.R.f : ℝ) * D.R.k) * (L.CGam * (D.R.m : ℝ) ^ 5 * D.R.f * L.sc.L) =
      2 * L.CGam * (D.R.m : ℝ) ^ 5 / D.R.k * L.sc.L := by field_simp
  linarith
end GlobalTheory.Core.RkFamModel
