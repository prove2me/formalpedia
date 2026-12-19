-- Prove2me | Theorems.hex_0e.hex_90.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePairB_rpow
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.largePairB_rpow
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T08:45:18.143343+00:00
-- url     : https://prove2.me/theorems/0e90174f-d818-507e-808e-993813273c92
-- title:
--   largePairB_rpow
-- statement:
--   The unchanged pinned real-power lemma largePairB_rpow.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Comparison/LargePairBase.lean; Git blob d485606941cedd4d3272260690b43833f9a44b1d; source SHA-256 6d71d4b9afaede688a6621cb3650d117a75035c627876ce5ce3264b0618cc5fb; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Original statement/data, namespace/import/public-name qualification only.

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.Compact
import Definitions.hex_1c.hex_f7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairBase
import Theorems.hex_c4.hex_e0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePair_base_pos

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.largePairB_rpow {p T : ℝ} (hp : 0 < p) (hT : 0 < T) (hT1 : T < 1) :
    largePairB p T ^ p = 1 - T ^ p := by sorry
