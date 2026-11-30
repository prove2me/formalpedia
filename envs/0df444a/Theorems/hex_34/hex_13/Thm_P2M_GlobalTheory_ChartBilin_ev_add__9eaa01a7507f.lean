-- Prove2me | Theorems.hex_34.hex_13.Thm_P2M_GlobalTheory_ChartBilin_ev_add__9eaa01a7507f
-- name    : P2M_GlobalTheory_ChartBilin_ev_add__9eaa01a7507f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:08:34.812829+00:00
-- url     : https://prove2.me/theorems/3413c665-99c7-5f97-a49c-a9bdd6c42a46
-- title:
--   P2 M Global Theory Chart Bilin ev add  9eaa01a7507f: P2 M Global Theory Chart Bilin ev add  9eaa01a7507f
-- statement:
--   The P2 M Global Theory Chart Bilin ev add  9eaa01a7507f construction uses the P2 M Global Theory Chart Bilin ev add  9eaa01a7507f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/ExistsBiadditiveSeriesJetEqOfBiadditiveJet.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/ExistsBiadditiveSeriesJetEqOfBiadditiveJet.lean#L62-L63

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_f5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalCompApplyEqMvPowerSeriesSubst
import Definitions.hex_fe.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_PderivSecondEvFirstPointEqZero
import Definitions.hex_8e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetEqBilinearSeriesOfBiadditiveStatement
import Definitions.hex_21.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesJetEqCalculus
import Definitions.hex_ed.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalGroupLogEndomorphismLinear
import Definitions.hex_7a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsBiadditiveSeriesJetEqOfBiadditiveJet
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
open MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dLin IsInvPair)
open GlobalTheory.ChartCmp GlobalTheory.FBMap
open GlobalTheory GlobalTheory.ChartBilin
variable {k : Type} [CommRing k] {d : ℕ}

theorem P2M_GlobalTheory_ChartBilin_ev_add__9eaa01a7507f {m n : ℕ} {b : Fin m → Pt k n d} (hb : ∀ j, NoConst (b j)) (f g : PS k m d) :
    ev b (f + g) = ev b f + ev b g := by sorry

alias «GlobalTheory».«ChartBilin».«ev_add'» := P2M_GlobalTheory_ChartBilin_ev_add__9eaa01a7507f
