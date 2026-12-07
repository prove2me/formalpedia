-- Prove2me | Theorems.hex_16.hex_5c.Thm_GlobalTheory_Core_Rk_FamInh_room_used
-- name    : GlobalTheory.Core.Rk.FamInh.room_used
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:15:01.649069+00:00
-- url     : https://prove2.me/theorems/165c1458-43f4-57c0-9cd4-46be765d2a87
-- title:
--   Fam Inh: room used
-- statement:
--   The Fam Inh construction uses the room used property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/RankConditionRankOneIffEqZero.lean#L351-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/RankConditionRankOneIffEqZero.lean#L351-L365

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdOfEqMulIntegral
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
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
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ NumberField Module
open GlobalTheory.Core.Rk.FamInh
variable (p : LvP)

theorem GlobalTheory.Core.Rk.FamInh.room_used {ε : ℝ} (hε : 0 ≤ ε) :
    (∃ (F : Pts) (Tr : ℝ → D7 → Prop), F.RKRoomOver Tr ε ∧ ¬ F.RKWin ∧ ∀ x i u D' u', Tr x D' →
      (1 + 1 / (((F.D x i).R.f : ℝ) * (F.D x i).R.k)) * ((F.D x i).mem u).A.Xu < ((D'.mem u').A.T : ℝ)) ∧
    (∃ (F : Pts) (Tr : ℝ → D7 → Prop), F.RKRoomOver Tr ε ∧ ¬ F.RKWin ∧ ∀ x i u D' u', Tr x D' →
      ((D'.mem u').A.T : ℝ) < ((F.D x i).mem u).A.Tstar) := by sorry
