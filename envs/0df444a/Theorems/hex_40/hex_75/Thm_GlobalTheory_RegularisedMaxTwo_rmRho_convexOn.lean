-- Prove2me | Theorems.hex_40.hex_75.Thm_GlobalTheory_RegularisedMaxTwo_rmRho_convexOn
-- name    : GlobalTheory.RegularisedMaxTwo.rmRho_convexOn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:58:30.960116+00:00
-- url     : https://prove2.me/theorems/4075e343-417a-4c7a-b458-96ba9206ff54
-- title:
--   Regularised Max Two: rm Rho convex On
-- statement:
--   The Regularised Max Two construction uses the rm Rho convex On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothAbsOfLeAbs.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothAbsOfLeAbs.lean#L47-L49

import Mathlib
import Definitions.hex_bd.hex_d9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_RegMaxA
import Definitions.hex_f0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAbsOfLeAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.RegularisedMaxTwo
open ReciprocityTheory.L2DbarEstimates.Y
noncomputable section

theorem GlobalTheory.RegularisedMaxTwo.rmRho_convexOn : ConvexOn ℝ Set.univ rmRho := by sorry
