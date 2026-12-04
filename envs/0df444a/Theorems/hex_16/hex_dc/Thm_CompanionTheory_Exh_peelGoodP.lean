-- Prove2me | Theorems.hex_16.hex_dc.Thm_CompanionTheory_Exh_peelGoodP
-- name    : CompanionTheory.Exh.peelGoodP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:01:56.711961+00:00
-- url     : https://prove2.me/theorems/16dc8716-9c7e-5f76-82a1-e16bd8f19bcd
-- title:
--   Exh: peel Good P
-- statement:
--   The Exh construction uses the peel Good P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/CuspidalExhaustion/IsLAddSegmentOfInjectiveOfNotPrecedes.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/CuspidalExhaustion/IsLAddSegmentOfInjectiveOfNotPrecedes.lean#L49-L52

import Definitions.hex_b8.hex_62.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_CuspEmbP
import Mathlib
import Definitions.hex_9a.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOrderedFormSnoc
import Definitions.hex_f7.hex_46.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_IsLAddSegmentOfInjectiveOfNotPrecedes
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
open CompanionTheory CompanionTheory.Exh
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem CompanionTheory.Exh.peelGoodP (h1 : GlobalTheory.Published.StandardCosocleGL) (h2 : Zc.LSocleGL k) (_h3 : RefineP k) [CharZero k] :
    Zc.PeelGoodP k := by sorry
