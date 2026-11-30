-- Prove2me | Theorems.hex_0e.hex_28.Thm_GlobalTheory_FlagCurveCore_sum_fin_ite
-- name    : GlobalTheory.FlagCurveCore.sum_fin_ite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:10:31.448969+00:00
-- url     : https://prove2.me/theorems/0e28e29d-5f97-5e20-a028-35dd9fadd2d5
-- title:
--   Flag Curve Core: sum fin ite
-- statement:
--   The Flag Curve Core construction uses the sum fin ite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumCoeffWindowCrossingFiberPoint.lean#L246-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumCoeffWindowCrossingFiberPoint.lean#L246-L251

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_1e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve GlobalTheory.FlagFormDeg Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagCurveCore
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem GlobalTheory.FlagCurveCore.sum_fin_ite (p : ℕ → Prop) [DecidablePred p] (l u : ℕ) (h : ∀ b, (b < N ∧ p b) ↔ (l ≤ b ∧ b < u)) :
    ∑ b : Fin N, (if p b then 1 else 0 : ℕ) = u - l := by sorry
