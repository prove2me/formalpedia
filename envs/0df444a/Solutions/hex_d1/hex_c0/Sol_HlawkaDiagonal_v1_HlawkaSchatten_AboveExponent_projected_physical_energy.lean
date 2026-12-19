-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.projected_physical_energy
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T21:54:36.828089+00:00
-- url     : https://prove2.me/submissions/ba7cc914-3b3f-488d-818a-a0b25660d9e8

import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed

namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

/-- The two other entries are taken in the fixed cyclic order. -/
private noncomputable def projectionSkew (e : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (e (projectionNext i) - e (projectionPrev i)) / 2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

/-- The two projections permit an independent shift along each reference row. -/
private theorem projection_shift {u d τ : ℝ} (hd : d = τ * u)
    (e : Fin 3 → ℝ) (i : Fin 3) (f : ℝ) :
    projectionDiag τ (fun m => e m - f * projectionStar u d i m) i = projectionDiag τ e i ∧
      projectionSkew (fun m => e m - f * projectionStar u d i m) i = projectionSkew e i := by
  subst d
  fin_cases i <;> constructor <;>
    simp [projectionDiag, projectionSkew, projectionStar, projectionNext, projectionPrev] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

/-- The pair sum and difference retain the fixed cyclic skew signs. -/
private theorem projection_pair_identities (x : Fin 3 → Fin 3 → ℝ) (n : Fin 3 → ℝ)
    {u d τ r : ℝ} (hd : d = τ * u) (hτ : τ + 2 * r = 1) (a : ℝ) (i : Fin 3) :
    let E := projectionInputError x n u d
    let W := projectionTotalError x a
    let Z := projectionPairError x r
    let Δ := fun k => projectionDiag τ (E k) k
    let R := fun k => projectionSkew (E k) k
    Z i (projectionNext i) + Z i (projectionPrev i) =
        Δ (projectionNext i) + (1 + 2 * r) * R (projectionNext i) +
          Δ (projectionPrev i) - (1 + 2 * r) * R (projectionPrev i) ∧
      Z i (projectionNext i) - Z i (projectionPrev i) =
        W (projectionNext i) - W (projectionPrev i) - 2 * R i := by
  subst d
  have ht : τ = 1 - 2 * r := by linarith
  fin_cases i <;> constructor <;>
    simp [projectionInputError, projectionTotalError, projectionPairError, projectionTotal,
      projectionDiag, projectionSkew, projectionStar, projectionNext, projectionPrev,
      Fin.sum_univ_three, ht] <;> ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

private theorem weighted_two_square {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (c d x y : ℝ) :
    (c * x + d * y) ^ 2 ≤ (c ^ 2 / A + d ^ 2 / B) * (A * x ^ 2 + B * y ^ 2) := by
  have heq (q z w : ℝ) (hw : w ≠ 0) : (q * z) ^ 2 = (q ^ 2 / w) * (w * z ^ 2) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hw]
    ring
  have hh := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ)
    (r := (![c * x, d * y] : Fin 2 → ℝ))
    (f := (![c ^ 2 / A, d ^ 2 / B] : Fin 2 → ℝ))
    (g := (![A * x ^ 2, B * y ^ 2] : Fin 2 → ℝ))
    (by
      intro i _
      fin_cases i
      · change 0 ≤ c ^ 2 / A
        exact div_nonneg (sq_nonneg c) hA.le
      · change 0 ≤ d ^ 2 / B
        exact div_nonneg (sq_nonneg d) hB.le)
    (by
      intro i _
      fin_cases i
      · change 0 ≤ A * x ^ 2
        exact mul_nonneg hA.le (sq_nonneg x)
      · change 0 ≤ B * y ^ 2
        exact mul_nonneg hB.le (sq_nonneg y))
    (by
      intro i _
      fin_cases i
      · simpa using (heq c x A hA.ne').le
      · simpa using (heq d y B hB.ne').le)
  simpa [Fin.sum_univ_two] using hh
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

/-- A single fixed quadratic pays the diagonal and skew projections. -/
private theorem projection_row_cauchy {cd co D M τ h : ℝ}
    (hcd : 0 < cd) (hco : 0 < co) (hD : 0 < D)
    (hbound : 1 / cd + τ ^ 2 / (2 * co) ≤ D) (hM : h ^ 2 / D + M ≤ 2 * co)
    (e : Fin 3 → ℝ) (i : Fin 3) :
    (projectionDiag τ e i ^ 2 + h ^ 2 * projectionSkew e i ^ 2) / D +
        M * projectionSkew e i ^ 2 ≤
      cd * e i ^ 2 + co * (e (projectionNext i) ^ 2 + e (projectionPrev i) ^ 2) := by
  let s := (e (projectionNext i) + e (projectionPrev i)) / 2
  let R := projectionSkew e i
  let Q := cd * e i ^ 2 + (2 * co) * s ^ 2
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hcs := weighted_two_square (A := cd) (B := 2 * co) hcd
    (mul_pos (by norm_num : (0 : ℝ) < 2) hco) 1 τ (e i) s
  have hdiagEq : projectionDiag τ e i = e i + τ * s := by
    dsimp [projectionDiag, s]
    ring
  have hsq : projectionDiag τ e i ^ 2 ≤ D * Q := by
    have hh : projectionDiag τ e i ^ 2 ≤ (1 / cd + τ ^ 2 / (2 * co)) * Q := by
      rw [hdiagEq]
      simpa only [one_mul, one_pow] using hcs
    exact hh.trans (mul_le_mul_of_nonneg_right hbound hQ)
  have hdiag : projectionDiag τ e i ^ 2 / D ≤ Q := by
    apply (div_le_iff₀ hD).2
    simpa only [mul_comm] using hsq
  calc
    (projectionDiag τ e i ^ 2 + h ^ 2 * projectionSkew e i ^ 2) / D +
        M * projectionSkew e i ^ 2 =
        projectionDiag τ e i ^ 2 / D + (h ^ 2 / D + M) * R ^ 2 := by dsimp [R]; ring
    _ ≤ Q + (2 * co) * R ^ 2 :=
      add_le_add hdiag (mul_le_mul_of_nonneg_right hM (sq_nonneg R))
    _ = cd * e i ^ 2 + co * (e (projectionNext i) ^ 2 + e (projectionPrev i) ^ 2) := by
      dsimp [Q, s, R, projectionSkew]
      ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

/-- Any common shift supplies the three-point difference bound. -/
private theorem projection_total_difference_le (W : Fin 3 → ℝ) (γ : ℝ) :
    (∑ i, (W (projectionNext i) - W (projectionPrev i)) ^ 2) ≤
      3 * ∑ i, (W i - γ) ^ 2 := by
  simp only [Fin.sum_univ_three, projectionNext, projectionPrev]
  norm_num
  simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg ((W 0 - γ) + (W 1 - γ) + (W 2 - γ))]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

/-- All six off-diagonal squares are paid, under the exact sum/difference identities. -/
private theorem projection_energy_bound (Δ R W : Fin 3 → ℝ) (Z : Fin 3 → Fin 3 → ℝ)
    (h γ : ℝ) {D M cw : ℝ} (hD : 0 < D) (hM : 0 < M) (hcw : 0 < cw)
    (hsum : ∀ i, Z i (projectionNext i) + Z i (projectionPrev i) =
      Δ (projectionNext i) + h * R (projectionNext i) +
        Δ (projectionPrev i) - h * R (projectionPrev i))
    (hdiff : ∀ i, Z i (projectionNext i) - Z i (projectionPrev i) =
      W (projectionNext i) - W (projectionPrev i) - 2 * R i) :
    projectionCoefficient D M cw *
        (∑ i, (Z i (projectionNext i) ^ 2 + Z i (projectionPrev i) ^ 2)) ≤
      (∑ i, (Δ i ^ 2 + h ^ 2 * R i ^ 2)) / D +
        M * (∑ i, R i ^ 2) + cw * ∑ i, (W i - γ) ^ 2 := by
  let A := ∑ i, (Δ i ^ 2 + h ^ 2 * R i ^ 2)
  let T := ∑ i, R i ^ 2
  let S := ∑ i, (W i - γ) ^ 2
  let B := cw * S + M * T
  let C := (3 / 2 : ℝ) / cw + 2 / M
  let plus := ∑ i, (Z i (projectionNext i) + Z i (projectionPrev i)) ^ 2 / 2
  let minus := ∑ i, (Z i (projectionNext i) - Z i (projectionPrev i)) ^ 2 / 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => by positivity
  have hB : 0 ≤ B := by
    have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
    exact add_nonneg (mul_nonneg hcw.le hS) (mul_nonneg hM.le hT)
  have hC : 0 < C := add_pos (div_pos (by norm_num) hcw) (div_pos (by norm_num) hM)
  have hz0 : 0 ≤ projectionCoefficient D M cw := by
    exact le_min (one_div_nonneg.mpr (by positivity)) (one_div_nonneg.mpr hC.le)
  have hplus : plus ≤ 2 * A := by
    calc
      plus ≤ ∑ i, ((Δ (projectionNext i) + h * R (projectionNext i)) ^ 2 +
          (Δ (projectionPrev i) - h * R (projectionPrev i)) ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        rw [hsum i]
        nlinarith [sq_nonneg ((Δ (projectionNext i) + h * R (projectionNext i)) -
          (Δ (projectionPrev i) - h * R (projectionPrev i)))]
      _ = 2 * A := by
        simp [A, Fin.sum_univ_three, projectionNext, projectionPrev]
        ring
  have hfactor : (1 : ℝ) ^ 2 / (cw / 3) + (-2 : ℝ) ^ 2 / M = 2 * C := by
    dsimp [C]
    field_simp
  have hpoint (i : Fin 3) :
      (Z i (projectionNext i) - Z i (projectionPrev i)) ^ 2 / 2 ≤
        C * ((cw / 3) * (W (projectionNext i) - W (projectionPrev i)) ^ 2 + M * R i ^ 2) := by
    have hh := weighted_two_square (A := cw / 3) (B := M)
      (div_pos hcw (by norm_num : (0 : ℝ) < 3)) hM 1 (-2)
      (W (projectionNext i) - W (projectionPrev i)) (R i)
    rw [hfactor] at hh
    rw [hdiff i]
    nlinarith [hh]
  have hraw : minus ≤ C * ((cw / 3) *
      (∑ i, (W (projectionNext i) - W (projectionPrev i)) ^ 2) + M * T) := by
    calc
      minus ≤ ∑ i, C * ((cw / 3) *
          (W (projectionNext i) - W (projectionPrev i)) ^ 2 + M * R i ^ 2) :=
        Finset.sum_le_sum fun i _ => hpoint i
      _ = C * ((cw / 3) *
          (∑ i, (W (projectionNext i) - W (projectionPrev i)) ^ 2) + M * T) := by
        simp only [T, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.mul_sum]
  have hW : (cw / 3) * (∑ i, (W (projectionNext i) - W (projectionPrev i)) ^ 2) ≤ cw * S := by
    have hh := mul_le_mul_of_nonneg_left (projection_total_difference_le W γ)
      (div_nonneg hcw.le (by norm_num : (0 : ℝ) ≤ 3))
    dsimp [S]
    nlinarith [hh]
  have hminus : minus ≤ C * B := by
    exact hraw.trans (mul_le_mul_of_nonneg_left (add_le_add hW (le_refl (M * T))) hC.le)
  have hp : projectionCoefficient D M cw * plus ≤ A / D := by
    calc
      projectionCoefficient D M cw * plus ≤ projectionCoefficient D M cw * (2 * A) :=
        mul_le_mul_of_nonneg_left hplus hz0
      _ ≤ (1 / (2 * D)) * (2 * A) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = A / D := by field_simp
  have hm : projectionCoefficient D M cw * minus ≤ B := by
    calc
      projectionCoefficient D M cw * minus ≤ projectionCoefficient D M cw * (C * B) :=
        mul_le_mul_of_nonneg_left hminus hz0
      _ ≤ (1 / C) * (C * B) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_nonneg hC.le hB)
      _ = B := by rw [← mul_assoc, one_div, inv_mul_cancel₀ hC.ne', one_mul]
  have hoff : (∑ i, (Z i (projectionNext i) ^ 2 + Z i (projectionPrev i) ^ 2)) =
      plus + minus := by
    dsimp [plus, minus]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hoff, mul_add]
  have hh := add_le_add hp hm
  dsimp [A, B, S, T] at hh
  linarith
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten Geometry
/-- Independent row shifts and the total shift combine through the original shared allocation. -/
theorem _root_.solution
    (x : Fin 3 → Fin 3 → ℝ) (n : Fin 3 → ℝ) (inputEnergy : Fin 3 → ℝ)
    {u d tau r a cd co D M cw totalEnergy : ℝ}
    (hd : d = tau*u) (htau : tau+2*r = 1)
    (hcd : 0 < cd) (hco : 0 < co) (hD : 0 < D) (hM : 0 < M) (hcw : 0 < cw)
    (hbound : 1/cd + tau^2/(2*co) ≤ D)
    (hMbound : (1+2*r)^2/D + M ≤ 2*co)
    (hinput : ∀ i : Fin 3, ∃ f : ℝ,
      let e := fun m => projectionInputError x n u d i m - f*projectionStar u d i m
      cd*(e i)^2 + co*((e (projectionNext i))^2+(e (projectionPrev i))^2) ≤ inputEnergy i)
    (htotal : ∃ gamma : ℝ,
      cw*(∑ m, (projectionTotalError x a m-gamma)^2) ≤ totalEnergy) :
    projectionCoefficient D M cw *
      (∑ i, ((projectionPairError x r i (projectionNext i))^2 +
        (projectionPairError x r i (projectionPrev i))^2)) ≤ (∑ i, inputEnergy i)+totalEnergy := by
  let E := projectionInputError x n u d
  let W := projectionTotalError x a
  let Z := projectionPairError x r
  let delta := fun i => projectionDiag tau (E i) i
  let skew := fun i => projectionSkew (E i) i
  have hrow (i : Fin 3) :
      ((delta i)^2+(1+2*r)^2*(skew i)^2)/D + M*(skew i)^2 ≤ inputEnergy i := by
    obtain ⟨f, hf⟩ := hinput i
    have hs := projection_shift hd (E i) i f
    have hc := projection_row_cauchy hcd hco hD hbound hMbound
      (fun m => E i m-f*projectionStar u d i m) i
    rw [hs.1, hs.2] at hc
    exact hc.trans hf
  have hrows := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  have hrows' : (∑ i, ((delta i)^2+(1+2*r)^2*(skew i)^2))/D +
      M*(∑ i, (skew i)^2) ≤ ∑ i, inputEnergy i := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hrows
    exact hrows
  obtain ⟨gamma, htotal⟩ := htotal
  have hsum (i : Fin 3) : Z i (projectionNext i)+Z i (projectionPrev i) =
      delta (projectionNext i)+(1+2*r)*skew (projectionNext i)+
        delta (projectionPrev i)-(1+2*r)*skew (projectionPrev i) :=
    (projection_pair_identities x n hd htau a i).1
  have hdiff (i : Fin 3) : Z i (projectionNext i)-Z i (projectionPrev i) =
      W (projectionNext i)-W (projectionPrev i)-2*skew i :=
    (projection_pair_identities x n hd htau a i).2
  have he := projection_energy_bound delta skew W Z (1+2*r) gamma hD hM hcw hsum hdiff
  exact he.trans (add_le_add hrows' htotal)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
