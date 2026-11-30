-- Prove2me | Theorems.hex_3b.hex_49.Thm_GlobalTheory_nonzeroLocus_secToPowPow
-- name    : GlobalTheory.nonzeroLocus_secToPowPow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:35:24.458254+00:00
-- url     : https://prove2.me/theorems/3b49e3f4-c944-481c-b8ae-89ef057fd636
-- title:
--   Global Theory: nonzero Locus sec To Pow Pow
-- statement:
--   The Global Theory construction uses the nonzero Locus sec To Pow Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L398-L398
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemNonzeroLocusIffPowFn.lean#L398-L398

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
variable {L : LB X} {m n : ℕ}

theorem GlobalTheory.nonzeroLocus_secToPowPow (s : (lbPow L (m * n)).Sec) : nonzeroLocus (secToPowPow s) = nonzeroLocus s := by sorry
