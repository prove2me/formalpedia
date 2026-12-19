-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.reciprocalGap_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T14:32:39.450719+00:00
-- url     : https://prove2.me/submissions/c93b66e2-8688-4d68-91b0-154938df246f

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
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
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Definitions.hex_1b.hex_9c.Def_HlawkaSchatten_ScalarBregman
import Theorems.hex_cd.hex_87.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_add
import Theorems.hex_e5.hex_16.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_nonneg
import Theorems.hex_6b.hex_21.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_normalized_power_deficit_le
import Theorems.hex_ee.hex_f6.Thm_HlawkaSchatten_DiagonalConstruction_weighted_lp_power

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus

namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
/-- `b^p / a^(p-1) ≤ b` when `b ≤ a`. -/
private theorem normalized_power_le {p a b : ℝ} (hp : 1 < p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) :
    b ^ p / a ^ (p - 1) ≤ b := by
  by_cases h : a = 0
  · have hb0 : b = 0 := le_antisymm (h ▸ hba) hb
    simp [h, hb0, (zero_lt_one.trans hp).ne']
  have ha0 : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
  apply (div_le_iff₀ (Real.rpow_pos_of_pos ha0 (p - 1))).mpr
  have hpow := Real.rpow_le_rpow hb hba (sub_nonneg.mpr hp.le)
  have he : b ^ p = b * b ^ (p - 1) := by
    by_cases hb0 : b = 0
    · simp [hb0, (zero_lt_one.trans hp).ne']
    · rw [Real.rpow_sub (lt_of_le_of_ne hb (Ne.symm hb0)), Real.rpow_one]
      field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left hpow hb
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction

namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
/-- A rough but uniform bound, also controlling triples with zero pair deficit. -/
private theorem lp_hlawka_le_exponent {p : ℝ} (hp : 1 < p) (x y z : ι → ℝ) :
    _root_.HlawkaSchatten.tripleGap (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z ≤ p * _root_.HlawkaSchatten.pairGapSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z := by
  have hx := lpNorm_nonneg p x
  have hy := lpNorm_nonneg p y
  have hz := lpNorm_nonneg p z
  have hxy := lpNorm_add hp.le x y
  have hxz := lpNorm_add hp.le x z
  have hyz := lpNorm_add hp.le y z
  have htotal : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (x + y + z) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p x + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p y + _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p z :=
    (lpNorm_add hp.le (x + y) z).trans (add_le_add hxy le_rfl)
  have h0 := _root_.HlawkaSchatten.DiagonalConstruction.weighted_lp_power hp x y z
  have h1 := normalized_power_deficit_le hp (add_nonneg hx hy)
    (lpNorm_nonneg p (x + y)) hxy
  have h2 := normalized_power_deficit_le hp (add_nonneg hx hz)
    (lpNorm_nonneg p (x + z)) hxz
  have h3 := normalized_power_deficit_le hp (add_nonneg hy hz)
    (lpNorm_nonneg p (y + z)) hyz
  have h4 := normalized_power_le hp (add_nonneg (add_nonneg hx hy) hz)
    (lpNorm_nonneg p (x + y + z)) htotal
  dsimp only [_root_.HlawkaSchatten.tripleGap, _root_.HlawkaSchatten.pairGapSum, _root_.HlawkaSchatten.pairGap]
  nlinarith
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
open HlawkaDiagonal_v1.HlawkaSchatten HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
/-- The rough global inequality gives a positive lower bound for every admissible gap quotient. -/

theorem solution {p : ℝ} (hp : 1 < p) (x y z : ι → ℝ)
    (hD : 0 < _root_.HlawkaSchatten.tripleGap (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z) :
    1 / p ≤ _root_.HlawkaSchatten.pairGapSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z / _root_.HlawkaSchatten.tripleGap (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) x y z := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  apply (div_le_div_iff₀ hp0 hD).2
  nlinarith [lp_hlawka_le_exponent hp x y z]
