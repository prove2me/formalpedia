-- Prove2me | Theorems.hex_0d.hex_72.Thm_GlobalTheory_GoodDepth_thl_nonneg_leaf
-- name    : GlobalTheory.GoodDepth.thl_nonneg_leaf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:51:08.554607+00:00
-- url     : https://prove2.me/theorems/0d728407-083a-5410-9a5d-a39072dd008e
-- title:
--   Good Depth: thl nonneg leaf
-- statement:
--   The Good Depth construction uses the thl nonneg leaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DepthTableGoodPrimeLeaf.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DepthTableGoodPrimeLeaf.lean#L15-L19

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_7e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalizedLatticeExponentEqRoundedDepthGoodPlaceStatement
import Definitions.hex_de.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ForcedContentBoundsProgrammeValueGoodPrimeStatement
import Definitions.hex_cf.hex_52.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GoodPlaceDepthBoundProofStatement
import Definitions.hex_2a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumLevelTailMulLogPrimesLeStatement
import Definitions.hex_9f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DepthTableGoodPrimeLeaf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.GoodDepth
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthCond

theorem GlobalTheory.GoodDepth.thl_nonneg_leaf (k l : ℕ) : 0 ≤ thl k l := by sorry
