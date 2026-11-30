-- Prove2me | Theorems.hex_12.hex_ba.Thm_GlobalTheory_T_self_intersection_limit_at_zero
-- name    : GlobalTheory.T.self_intersection_limit_at_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:49:45.548635+00:00
-- url     : https://prove2.me/theorems/12baff38-8aab-554f-9d4c-2af80a84149b
-- title:
--   T: self intersection limit at zero
-- statement:
--   The T construction uses the self intersection limit at zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfIntersectionLimitAtZeroStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfIntersectionLimitAtZeroStatement.lean#L8-L9

import Mathlib
import Definitions.hex_49.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionLimitAtZero
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_29.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionLimitAtZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.self_intersection_limit_at_zero : ∀ (D : D7) (Y : ShimX D.what₂.Tau), ∀ (A : SlopeTestRemainingChoices Y), Agree A → ∀ B : ℝ, 2 ≤ B → ∀ u : Wt Y, IsRat Y u → RegDom u → ∀ c, Tendsto (fun s : ℚ => Y.arSelfC (Y.Mbar B u s) c) (𝓝[>] (0 : ℚ)) (𝓝 (evS Y (A.Ps B c) u 0)) := by sorry
