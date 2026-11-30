-- Prove2me | Theorems.hex_41.hex_c7.Thm_GlobalTheory_FlagPoly_CoinvTop_homogeneousComponent_mul_of_left
-- name    : GlobalTheory.FlagPoly.CoinvTop.homogeneousComponent_mul_of_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:23:35.274617+00:00
-- url     : https://prove2.me/theorems/41c7b563-0872-5e6c-8e9c-bea239126843
-- title:
--   Coinv Top: homogeneous Component mul of left
-- statement:
--   The Coinv Top construction uses the homogeneous Component mul of left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerSumDecompositionHomogeneous.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerSumDecompositionHomogeneous.lean#L11-L22

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_e1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighDegreeInPowerSumIdealStatement
import Definitions.hex_0d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumDecompositionHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.CoinvTop

theorem GlobalTheory.FlagPoly.CoinvTop.homogeneousComponent_mul_of_left {σ : Type} {k : ℕ} (n : ℕ) {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous k)
    (Q : MvPolynomial σ ℝ) :
    homogeneousComponent n (P * Q) = if k ≤ n then P * homogeneousComponent (n - k) Q else 0 := by sorry
