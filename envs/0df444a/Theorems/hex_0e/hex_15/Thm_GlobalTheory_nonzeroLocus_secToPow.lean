-- Prove2me | Theorems.hex_0e.hex_15.Thm_GlobalTheory_nonzeroLocus_secToPow
-- name    : GlobalTheory.nonzeroLocus_secToPow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:25:02.881416+00:00
-- url     : https://prove2.me/theorems/0e15d33a-d82d-4291-8099-fcf77598e2ab
-- title:
--   Global Theory: nonzero Locus sec To Pow
-- statement:
--   The Global Theory construction uses the nonzero Locus sec To Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L333-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L333-L336

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X Y Y' Z : Scheme.{0}}
variable {L : LB X} {l m n : ℕ}

theorem GlobalTheory.nonzeroLocus_secToPow (s : L.Sec) (hn : 1 ≤ n) : nonzeroLocus (secToPow s n) = nonzeroLocus s := by sorry
