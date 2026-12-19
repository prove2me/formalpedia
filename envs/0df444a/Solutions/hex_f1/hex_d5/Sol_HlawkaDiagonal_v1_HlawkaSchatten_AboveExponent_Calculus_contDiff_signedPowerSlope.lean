-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.contDiff_signedPowerSlope
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T01:49:23.062507+00:00
-- url     : https://prove2.me/submissions/7cafe436-af95-44e5-9842-e6a534b11d2f

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_e7.hex_cb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_hasDerivAt_signedPowerSlope

open Filter
open scoped Topology ContDiff
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus

theorem solution {p : ℝ} (hp : 2 < p) :
    ContDiff ℝ 1 (fun x : ℝ => |x| ^ (p - 2) * x) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_signedPowerSlope hp x).differentiableAt, ?_⟩
  have he : deriv (fun x : ℝ => |x| ^ (p - 2) * x) =
      fun x => (p - 1) * |x| ^ (p - 2) :=
    funext fun x => (hasDerivAt_signedPowerSlope hp x).deriv
  rw [he]
  exact continuous_const.mul
    (continuous_abs.rpow_const fun _ => Or.inr (by linarith))
