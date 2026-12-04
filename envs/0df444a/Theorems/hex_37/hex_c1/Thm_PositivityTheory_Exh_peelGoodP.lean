-- Prove2me | Theorems.hex_37.hex_c1.Thm_PositivityTheory_Exh_peelGoodP
-- name    : PositivityTheory.Exh.peelGoodP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:42:59.781858+00:00
-- url     : https://prove2.me/theorems/37c16cd0-fbf3-52b4-8b73-1f91830e03b0
-- title:
--   Exh: peel Good P
-- statement:
--   The Exh construction uses the peel Good P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LanglandsExhaustion/IsLAddSegmentOfInjectiveOfNotPrecedes.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LanglandsExhaustion/IsLAddSegmentOfInjectiveOfNotPrecedes.lean#L48-L51

import Definitions.hex_af.hex_c9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_CuspEmbP
import Definitions.hex_9a.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOrderedFormSnoc
import Definitions.hex_3c.hex_39.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_IsLAddSegmentOfInjectiveOfNotPrecedes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc GlobalTheory.CompanionTheory.ExhGood
open PositivityTheory PositivityTheory.Exh
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.Exh.peelGoodP (h1 : GlobalTheory.Published.StandardCosocleGL) (h2 : Zc.LSocleGL k) (_h3 : RefineP k) [CharZero k] :
    Zc.PeelGoodP k := by sorry
