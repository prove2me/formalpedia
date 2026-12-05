-- Prove2me | solution 1 for Hlawka290.activation_uniform_row_cap
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T16:16:07.772987+00:00
-- url     : https://prove2.me/submissions/d9a1f941-09cf-485b-9aef-74fc7327be25

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.MeanInequalitiesPow
import Definitions.hex_a8.hex_96.Def_Hlawka290RealMissionGeometry

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal

section
/- Portions adapted from the accepted Prove2Me proofs e2a20870, 936285f6, 5be64096 and 80c17568 (Apache-2.0). -/
/- Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa,
bwdaugherty and Yuxuan Xu. All new numerical implications are checked below. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The coordinate `p`-norm is nonnegative. -/
theorem lpNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- The coordinate `p`-norm agrees with the `PiLp` norm. -/
theorem lpNorm_eq_piLp {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  rw [PiLp.norm_eq_sum (by simpa only [ENNReal.toReal_ofReal hp.le] using hp)]
  simp [lpNorm, ENNReal.toReal_ofReal hp.le]

/-- The `p`-norm of zero is zero. -/
@[simp]
theorem lpNorm_zero {p : ℝ} (hp : 0 < p) : lpNorm p (0 : ι → E) = 0 := by
  simp [lpNorm, hp.ne']

/-- The `p`-norm is invariant under negation. -/
@[simp]
theorem lpNorm_neg (p : ℝ) (x : ι → E) : lpNorm p (-x) = lpNorm p x := by
  simp [lpNorm]

/-- Minkowski's inequality for the coordinate `p`-norm. -/
theorem lpNorm_add {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [lpNorm_eq_piLp hp0, ← WithLp.toLp_add] using
    norm_add_le (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) y)

/-- Each coordinate norm is at most the `p`-norm. -/
theorem norm_apply_le_lpNorm {p : ℝ} (hp : 1 ≤ p) (x : ι → E) (i : ι) :
    ‖x i‖ ≤ lpNorm p x := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [lpNorm_eq_piLp hp0]
  exact PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal p) x) i

/-- Raising the `p`-norm to the `p`-th power recovers the sum of `p`-th powers. -/
theorem lpNorm_rpow {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x ^ p = ∑ i, ‖x i‖ ^ p := by
  unfold lpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm vanishes iff the vector is zero. -/
theorem lpNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hs : (∑ i, ‖x i‖ ^ p) = 0 := by
      rw [← lpNorm_rpow hp x, h, Real.zero_rpow hp.ne']
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)).mp hs
    funext i
    exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg (x i)) hp.ne').mp
      (hi i (Finset.mem_univ i)))
  · rintro rfl
    exact lpNorm_zero hp

/-- A nonzero vector has strictly positive `p`-norm. -/
theorem lpNorm_pos {p : ℝ} (hp : 0 < p) {x : ι → E} (hx : x ≠ 0) :
    0 < lpNorm p x :=
  lt_of_le_of_ne (lpNorm_nonneg p x) (Ne.symm ((lpNorm_eq_zero_iff hp x).not.mpr hx))


/-- The `p`-norm scales homogeneously. -/
theorem lpNorm_smul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    (c : ℝ) (x : ι → E) : lpNorm p (c • x) = |c| * lpNorm p x := by
  unfold lpNorm
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]











/-- The pair deficit is nonneg for `p ≥ 1` by Minkowski. -/
theorem pairGap_nonneg {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    0 ≤ pairGap (lpNorm p) x y := sub_nonneg.mpr (lpNorm_add hp x y)

/-- The sum of pair deficits is nonneg for `p ≥ 1`. -/
theorem pairGapSum_nonneg {p : ℝ} (hp : 1 ≤ p) (x y z : ι → E) :
    0 ≤ pairGapSum (lpNorm p) x y z :=
  add_nonneg (add_nonneg (pairGap_nonneg hp x y) (pairGap_nonneg hp x z))
    (pairGap_nonneg hp y z)

end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff12
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators







end HlawkaSchatten.DiagonalCutoff12


set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6












end HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6







end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4







end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff4





end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalConstruction
variable {ι : Type*} [Fintype ι]
theorem hlawkaDeficit_eq (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x y z =
      K * pairGapSum (lpNorm p) x y z - tripleGap (lpNorm p) x y z := by
  unfold hlawkaDeficit pairGapSum pairGap tripleGap
  ring
end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalFailureBundle.Failure
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
section Deficit
variable {ι : Type*} [Fintype ι]


theorem hlawkaDeficit_swap_left (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K y x z = hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, add_comm, add_left_comm, add_assoc]

theorem hlawkaDeficit_swap_right (p K : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K x z y = hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, add_comm, add_left_comm, add_assoc]

theorem hlawkaDeficit_smul {p : ℝ} (hp : 0 < p) (K c : ℝ) (x y z : ι → ℝ) :
    hlawkaDeficit p K (c • x) (c • y) (c • z) = |c| * hlawkaDeficit p K x y z := by
  simp only [hlawkaDeficit, ← smul_add, lpNorm_smul hp]
  ring



theorem failure_ne_zero {p K : ℝ} (hp : 1 ≤ p) (hK : 1 ≤ K)
    (x y z : ι → ℝ) (hf : hlawkaDeficit p K x y z < 0) :
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
  have hfirst (u v w : ι → ℝ) (h : hlawkaDeficit p K u v w < 0) : u ≠ 0 := by
    intro hu
    subst u
    simp only [hlawkaDeficit, lpNorm_zero (zero_lt_one.trans_le hp), zero_add] at h
    have ht := lpNorm_add hp v w
    have hm := mul_nonneg (sub_nonneg.mpr hK)
      (show 0 ≤ lpNorm p v + lpNorm p w - lpNorm p (v + w) by linarith)
    nlinarith
  refine ⟨hfirst x y z hf, hfirst y x z ?_, hfirst z x y ?_⟩
  · rwa [hlawkaDeficit_swap_left]
  · rwa [hlawkaDeficit_swap_left, hlawkaDeficit_swap_right]




end Deficit



end HlawkaSchatten.DiagonalFailureBundle.Failure
namespace HlawkaSchatten.DiagonalFailureBundle
end HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff8
end HlawkaSchatten.DiagonalCutoff8
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalFailureBundle
namespace HlawkaSchatten.DiagonalCutoff4



















end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4






end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4


namespace HlawkaSchatten.DiagonalCutoff12
end HlawkaSchatten.DiagonalCutoff12
namespace HlawkaSchatten.DiagonalCutoff6
end HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalConstruction













end HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4








end HlawkaSchatten.DiagonalCutoff4
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalCutoff4
end HlawkaSchatten.DiagonalCutoff4

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6


end HlawkaSchatten.DiagonalCutoff6
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4


open Set Filter
open scoped Topology BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalFailureBundle HlawkaSchatten.DiagonalRealBundle

namespace HlawkaSchatten.DiagonalCutoff4

noncomputable section






end
end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section






















end
end HlawkaSchatten.DiagonalCutoff4




namespace HlawkaSchatten.DiagonalCutoff4
noncomputable section






end
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
















































































































































end HlawkaSchatten.DiagonalCutoff4
end

section
/- Derivative facts adapted from the Prove2Me submissions 4753aff4-c621-4df6-9535-63c865f87fd0
   and de577b6b-0253-45ac-9b17-ccf002bb69a6. Authors Ezzeri Esa, bwdaugherty and Yuxuan Xu.
   Distributed under Apache-2.0. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace HlawkaSchatten.DiagonalConstruction

variable {ι : Type*} [Fintype ι]

/-- The power sum is nonneg. -/
theorem powerSum_nonneg (p : ℝ) (v : ι → ℝ) : 0 ≤ powerSum p v :=
  Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (v i)) p

/-- The power sum equals the `p`-norm raised to `p`. -/
theorem powerSum_eq_lpNorm_rpow {p : ℝ} (hp : 0 < p) (v : ι → ℝ) :
    powerSum p v = lpNorm p v ^ p := by
  rw [lpNorm_rpow hp]
  rfl

/-- The power sum is strictly positive for nonzero `v`. -/
theorem powerSum_pos {p : ℝ} (hp : 0 < p) {v : ι → ℝ} (hv : v ≠ 0) : 0 < powerSum p v := by
  rw [powerSum_eq_lpNorm_rpow hp]
  exact Real.rpow_pos_of_pos (lpNorm_pos hp hv) p

omit [Fintype ι] in
private theorem abs_rpow_mul_sq {q : ℝ} (hq : 0 < q) (x : ℝ) :
    |x| ^ q * x ^ 2 = |x| ^ (q + 2) := by
  by_cases hx : x = 0
  · simp [hx, hq.ne', show q + 2 ≠ 0 by linarith]
  · rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_add (abs_pos.mpr hx)]

/-- The quadratic form at `h = v` equals the power sum. -/
theorem powerQuad_self {p : ℝ} (hp : 2 < p) (v : ι → ℝ) :
    powerQuad p v v = powerSum p v := by
  unfold powerQuad powerSum
  apply Finset.sum_congr rfl
  intro i _
  simpa only [sub_add_cancel] using abs_rpow_mul_sq (by linarith : 0 < p - 2) (v i)

/-- The power residual decomposes into radial and tangential parts. -/
theorem powerResidual_eq {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (a : ℝ) :
    powerResidual p v h a = powerQuad p v h - 2 * a * powerPair p v h + a ^ 2 * powerSum p v := by
  rw [← powerQuad_self hp v]
  simp only [powerResidual, powerQuad, powerPair, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The optimal radial coefficient minimizes the residual. -/
theorem powerResidual_radial {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (hv : v ≠ 0) :
    powerResidual p v h (radialCoefficient p v h) =
      powerQuad p v h - powerPair p v h ^ 2 / powerSum p v := by
  rw [powerResidual_eq hp, radialCoefficient]
  field_simp [(powerSum_pos (by linarith : 0 < p) hv).ne']
  ring

/-- The residual at the optimal coefficient is minimal. -/
theorem powerResidual_min {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (hv : v ≠ 0) (a : ℝ) :
    powerResidual p v h (radialCoefficient p v h) ≤ powerResidual p v h a := by
  have hS := powerSum_pos (by linarith : 0 < p) hv
  rw [powerResidual_radial hp v h hv, powerResidual_eq hp]
  have hn := mul_nonneg hS.le (sq_nonneg (a - powerPair p v h / powerSum p v))
  have hmul : powerSum p v * (powerPair p v h / powerSum p v) = powerPair p v h :=
    mul_div_cancel₀ _ hS.ne'
  have hmul2 : powerSum p v * (powerPair p v h / powerSum p v) ^ 2 =
      powerPair p v h ^ 2 / powerSum p v := by field_simp
  nlinarith [congrArg (fun x : ℝ ↦ a * x) hmul]

/-- The power residual is nonneg. -/
theorem powerResidual_nonneg (p : ℝ) (v h : ι → ℝ) (a : ℝ) : 0 ≤ powerResidual p v h a :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (Real.rpow_nonneg (abs_nonneg (v i)) (p - 2)) (sq_nonneg (h i - a * v i))

/-- The norm Hessian is nonneg for `p ≥ 1`. -/
theorem normHessian_nonneg {p : ℝ} (hp : 1 ≤ p) (v h : ι → ℝ) : 0 ≤ normHessian p v h :=
  mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) (Real.rpow_nonneg (powerSum_nonneg p v) _))
    (powerResidual_nonneg p v h _)

/-- The norm Hessian is bounded by the power residual. -/
theorem normHessian_le_residual {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (hv : v ≠ 0) (a : ℝ) :
    normHessian p v h ≤ (p - 1) * powerSum p v ^ (1 / p - 1) * powerResidual p v h a := by
  exact mul_le_mul_of_nonneg_left (powerResidual_min hp v h hv a)
    (mul_nonneg (by linarith) (Real.rpow_nonneg (powerSum_nonneg p v) _))

omit [Fintype ι] in
private theorem hasDerivAt_abs_power_slope {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ (p - 2) * x) ((p - 1) * |x| ^ (p - 2)) x := by
  have hq : 0 < p-2 := by linarith
  by_cases hx : x = 0
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have he : (fun t : ℝ ↦ t⁻¹ • (|0+t|^(p-2)*(0+t)-|0|^(p-2)*0)) =
        (fun t : ℝ ↦ |t|^(p-2)) := by
      funext t
      by_cases ht : t = 0
      · simp [ht,Real.zero_rpow hq.ne']
      · simp only [zero_add,mul_zero,sub_zero,smul_eq_mul]
        field_simp
    rw [he]
    have hc : ContinuousAt (fun t : ℝ ↦ |t|^(p-2)) 0 :=
      continuousAt_id.abs.rpow_const (Or.inr hq.le)
    simpa [Real.zero_rpow hq.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · have h := ((hasDerivAt_abs hx).rpow_const (p := p-2)
      (Or.inl (abs_pos.mpr hx).ne')).mul (hasDerivAt_id x)
    have he : |x|^(p-2-1)*|x| = |x|^(p-2) := by
      rw [← Real.rpow_add_one (abs_pos.mpr hx).ne']
      congr 1
      ring
    have hsign : (SignType.sign x : ℝ)*x = |x| := by
      rcases lt_or_gt_of_ne hx with hn | hp
      · simp [hn, abs_of_neg hn]
      · simp [hp, abs_of_pos hp]
    have hd : ((SignType.sign x : ℝ)*(p-2)*|x|^(p-2-1))*x+|x|^(p-2)*1 =
        (p-1)*|x|^(p-2) := by
      calc
        _ = (p-2)*(|x|^(p-2-1)*((SignType.sign x : ℝ)*x))+|x|^(p-2) := by ring
        _ = (p-1)*|x|^(p-2) := by rw [hsign,he]; ring
    convert! h using 1
    simpa only [id_eq] using hd.symm


/-- Differentiability of the power sum along a line. -/
theorem hasDerivAt_powerSum_line {p : ℝ} (hp : 1 < p) (v h : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ powerSum p (v + s • h))
      (p * powerPair p (v + t • h) h) t := by
  have hi (i : ι) : HasDerivAt (fun s : ℝ ↦ |v i + s * h i| ^ p)
      (p * |v i + t * h i| ^ (p - 2) * (v i + t * h i) * h i) t := by
    simpa only [one_mul, id_eq, Function.comp_def] using
      (hasDerivAt_abs_rpow _ hp).comp t (((hasDerivAt_id t).mul_const (h i)).const_add (v i))
  simpa only [powerSum, powerPair, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_assoc] using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hi i)

/-- Differentiability of the first-order form along a line. -/
theorem hasDerivAt_powerPair_line {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ powerPair p (v + s • h) h)
      ((p - 1) * powerQuad p (v + t • h) h) t := by
  have hi (i : ι) := ((hasDerivAt_abs_power_slope hp (v i + t * h i)).comp t
    (((hasDerivAt_id t).mul_const (h i)).const_add (v i))).mul_const (h i)
  simpa only [powerPair, powerQuad, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    pow_two, mul_assoc, Function.comp_def, id_eq, one_mul] using
      HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hi i)

/-- Differentiability of the `p`-norm along a line. -/
theorem hasDerivAt_lpNorm_line {p : ℝ} (hp : 1 < p) (v h : ι → ℝ) (t : ℝ)
    (hv : v + t • h ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ lpNorm p (v + s • h)) (normSlope p (v + t • h) h) t := by
  have hp0 := zero_lt_one.trans hp
  have hh := (hasDerivAt_powerSum_line hp v h t).rpow_const (p := 1 / p)
    (Or.inl (powerSum_pos hp0 hv).ne')
  have he : p * powerPair p (v + t • h) h * (1 / p) * powerSum p (v + t • h) ^ (1 / p - 1) =
      normSlope p (v + t • h) h := by
    unfold normSlope
    field_simp
  convert hh using 1
  · rfl
  · exact he.symm




/-- The `(p-1)/p`-th power of the power sum root. -/
theorem powerSum_root_pred {p : ℝ} (hp : 0 < p) (v : ι → ℝ) :
    powerSum p v ^ (1 / p - 1) = (lpNorm p v ^ (p - 1))⁻¹ := by
  rw [powerSum_eq_lpNorm_rpow hp, ← Real.rpow_mul (lpNorm_nonneg p v),
    show p * (1 / p - 1) = -(p - 1) by field_simp; ring,
    Real.rpow_neg (lpNorm_nonneg p v)]

/-- The norm Hessian as a ratio of quadratic form to power sum. -/
theorem normHessian_eq_div {p : ℝ} (hp : 0 < p) (v h : ι → ℝ) :
    normHessian p v h = (p - 1) / lpNorm p v ^ (p - 1) *
      powerResidual p v h (radialCoefficient p v h) := by
  rw [normHessian, powerSum_root_pred hp]
  rfl

end HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalConstruction





end HlawkaSchatten.DiagonalRealBundle

open scoped BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.HessianCertificate

noncomputable def crossSquare (p : ℝ) (v z : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  |v i|^(p-2)*|v j|^(p-2)*(v i*z j-v j*z i)^2

noncomputable def crossSum (p : ℝ) (v z : Fin 3 → ℝ) : ℝ :=
  crossSquare p v z 0 1+crossSquare p v z 0 2+crossSquare p v z 1 2

theorem crossSum_eq {p : ℝ} (hp : 2 < p) (v z : Fin 3 → ℝ) :
    crossSum p v z = powerSum p v*powerQuad p v z-powerPair p v z^2 := by
  rw [← powerQuad_self hp v]
  simp only [crossSum,crossSquare,powerQuad,powerPair,Fin.sum_univ_three]
  ring

theorem normHessian_cross {p : ℝ} (hp : 2 < p) (v z : Fin 3 → ℝ) (hv : v ≠ 0) :
    normHessian p v z = (p-1)*(crossSum p v z / powerSum p v^(2-1/p)) := by
  have hs := powerSum_pos (by linarith only [hp] : 0 < p) hv
  have hres : powerResidual p v z (radialCoefficient p v z) = crossSum p v z/powerSum p v := by
    rw [powerResidual_radial hp v z hv,crossSum_eq hp]
    field_simp [hs.ne']
  rw [normHessian,hres]
  have hpow : powerSum p v^(1/p-1) / powerSum p v = 1 / powerSum p v^(2-1/p) := by
    calc
      _ = powerSum p v^(1/p-1-1) := by rw [Real.rpow_sub hs (1/p-1) 1,Real.rpow_one]
      _ = powerSum p v^(-(2-1/p)) := by congr 1; ring
      _ = _ := by simp only [Real.rpow_neg hs.le,one_div]
  calc
    _ = (p-1)*(crossSum p v z*(powerSum p v^(1/p-1)/powerSum p v)) := by ring
    _ = _ := by rw [hpow]; ring




end HlawkaSchatten.HessianCertificate
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.HessianCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

/-- The mass of a single coordinate controls the loss from using its ratio
in place of the minimizing radial coefficient. -/
theorem pivot_powerResidual_lower {p : ℝ} (hp : 2 < p) (w m : Fin 3 → ℝ)
    (j : Fin 3) (hwj : w j ≠ 0) :
    (|w j|^p / powerSum p w) * powerResidual p w m (m j / w j) ≤
      powerResidual p w m (radialCoefficient p w m) := by
  have positive := powerSum_pos (by linarith only [hp] : 0 < p)
    (show w ≠ 0 from fun zero => hwj (congrFun zero j))
  have pair (i k : Fin 3) : 0 ≤ crossSquare p w m i k := by
    unfold crossSquare
    positivity
  have diagonal (i : Fin 3) : crossSquare p w m i i = 0 := by
    simp [crossSquare]
  have symmetric (i k : Fin 3) : crossSquare p w m i k = crossSquare p w m k i := by
    unfold crossSquare
    ring
  have subset : (∑ k, crossSquare p w m j k) ≤ crossSum p w m := by
    fin_cases j
    · change (∑ k, crossSquare p w m 0 k) ≤ crossSum p w m
      rw [Fin.sum_univ_three, diagonal, crossSum]
      linarith only [pair 1 2]
    · change (∑ k, crossSquare p w m 1 k) ≤ crossSum p w m
      rw [Fin.sum_univ_three, symmetric 1 0, diagonal, crossSum]
      linarith only [pair 0 2]
    · change (∑ k, crossSquare p w m 2 k) ≤ crossSum p w m
      rw [Fin.sum_univ_three, symmetric 2 0, symmetric 2 1, diagonal, crossSum]
      linarith only [pair 0 1]
  have product : |w j|^p * powerResidual p w m (m j / w j) =
      ∑ k, crossSquare p w m j k := by
    unfold powerResidual
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have weight : |w j|^p = |w j|^(p-2) * (w j)^2 := by
      rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_add (abs_pos.mpr hwj)]
      congr 1
      ring
    have det : (w j)^2 * (m k - m j / w j * w k)^2 =
        (w j * m k - w k * m j)^2 := by
      field_simp [hwj]
    rw [weight, crossSquare]
    calc
      _ = |w j|^(p-2) * |w k|^(p-2) *
          ((w j)^2 * (m k - m j / w j * w k)^2) := by ring
      _ = _ := by rw [det]
  have minimum : powerResidual p w m (radialCoefficient p w m) =
      crossSum p w m / powerSum p w := by
    rw [powerResidual_radial hp w m (fun zero => hwj (congrFun zero j)), crossSum_eq hp]
    field_simp [positive.ne']
  rw [minimum, div_mul_eq_mul_div, product]
  exact div_le_div_of_nonneg_right subset positive.le

/-- For a common substantial pivot, curvature in the difference of two
directions is paid for by their mean or by a weighted coordinate difference. -/
theorem pivot_weighted_curvature {p : ℝ} (hp : 2 < p) (hpUpper : p ≤ 11/4)
    (w u v : Fin 3 → ℝ) (j : Fin 3) (hwj : w j ≠ 0)
    (pivotMass : (1/5:ℝ) ≤ |w j|^p / powerSum p w)
    (pivotRatio : (5/48:ℝ) ≤ |((u j+v j)/2) / w j|)
    (scale : (p-1) / lpNorm p w^(p-1) ≤ 11/6) :
    normHessian p w ((1/2:ℝ)•(u-v))-normHessian p w ((1/2:ℝ)•(u+v)) ≤
      (11/3) * ∑ i, (|u i|+|v i|)^(p-2)*(u i-v i)^2 := by
  let m := (1/2:ℝ)•(u+v)
  let e := (1/2:ℝ)•(u-v)
  let ratio := m j / w j
  let A := (p-1) / lpNorm p w^(p-1)
  let W (i : Fin 3) := (|u i|+|v i|)^(p-2)*(u i-v i)^2
  have hp₀ : 0 < p := by linarith only [hp]
  have hw : w ≠ 0 := fun zero => hwj (congrFun zero j)
  have A₀ : 0 ≤ A := div_nonneg (by linarith only [hp])
    (Real.rpow_nonneg (lpNorm_nonneg p w) _)
  have W₀ (i : Fin 3) : 0 ≤ W i := by dsimp [W]; positivity
  have ratioLower : (5/48:ℝ) ≤ |ratio| := by
    change (5/48:ℝ) ≤ |((1/2)*(u j+v j))/w j|
    rw [show (1/2)*(u j+v j)=(u j+v j)/2 by ring]
    exact pivotRatio
  have pivot : (1/5:ℝ) * powerResidual p w m ratio ≤
      powerResidual p w m (radialCoefficient p w m) :=
    (mul_le_mul_of_nonneg_right pivotMass (powerResidual_nonneg p w m ratio)).trans
      (pivot_powerResidual_lower hp w m j hwj)
  have point (i : Fin 3) : |w i|^(p-2)*e i^2 ≤
      (1/5:ℝ) * (|w i|^(p-2)*(m i-ratio*w i)^2) + 2*W i := by
    let S := |u i|+|v i|
    have S₀ : 0 ≤ S := by dsimp [S]; positivity
    have abs_e : |e i| ≤ S/2 := by
      have h := abs_sub (u i) (v i)
      dsimp only [e,S,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
      linarith only [h]
    have abs_m : |m i| ≤ S/2 := by
      have h := abs_add_le (u i) (v i)
      dsimp only [m,S,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
      linarith only [h]
    by_cases far : 16*S ≤ |w i|
    · have tri := abs_add_le (ratio*w i - m i) (m i)
      rw [sub_add_cancel, abs_sub_comm (ratio*w i) (m i), abs_mul] at tri
      have scaled := mul_le_mul_of_nonneg_right ratioLower (abs_nonneg (w i))
      have residual : (7/96)*|w i| ≤ |m i-ratio*w i| := by
        linarith only [scaled,tri,abs_m,far]
      have lowSquare : ((7/96)*|w i|)^2 ≤ (m i-ratio*w i)^2 := by
        rw [← sq_abs (m i-ratio*w i)]
        exact pow_le_pow_left₀ (by positivity) residual 2
      have highSquare : (e i)^2 ≤ (|w i|/32)^2 := by
        rw [← sq_abs (e i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [abs_e,far]) 2
      have compare : (e i)^2 ≤ (1/5:ℝ)*(m i-ratio*w i)^2 := by
        nlinarith only [lowSquare,highSquare,sq_nonneg |w i|]
      have bound := mul_le_mul_of_nonneg_left compare (Real.rpow_nonneg (abs_nonneg (w i)) (p-2))
      nlinarith only [bound,W₀ i]
    · have weight := Real.rpow_le_rpow (abs_nonneg (w i)) (le_of_lt (lt_of_not_ge far))
        (by linarith only [hp] : 0 ≤ p-2)
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 16) S₀] at weight
      have c : (16:ℝ)^(p-2) ≤ 8 := by
        calc
          _ ≤ (16:ℝ)^(3/4:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hpUpper])
          _ = _ := by
            rw [show (16:ℝ)=2^4 by norm_num, ← Real.rpow_natCast (2:ℝ) 4,
              ← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
            norm_num [Real.rpow_natCast]
      have bound := weight.trans (mul_le_mul_of_nonneg_right c (Real.rpow_nonneg S₀ _))
      have squared := mul_le_mul_of_nonneg_right bound (sq_nonneg (e i))
      have identity : (8*S^(p-2))*(e i)^2 = 2*W i := by
        dsimp only [e,W,S,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
        ring
      rw [identity] at squared
      exact squared.trans (le_add_of_nonneg_left (by positivity))
  have points := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at points
  have residual_sum : powerResidual p w e 0 ≤
      (1/5:ℝ)*powerResidual p w m ratio+2*∑ i, W i := by
    simpa only [powerResidual,zero_mul,sub_zero] using points
  have total : powerResidual p w e (radialCoefficient p w e) -
      powerResidual p w m (radialCoefficient p w m) ≤ 2*∑ i, W i := by
    have upper := powerResidual_min hp w e hw 0
    linarith only [residual_sum,pivot,upper]
  rw [normHessian_eq_div hp₀,normHessian_eq_div hp₀]
  change A * powerResidual p w e (radialCoefficient p w e) -
    A * powerResidual p w m (radialCoefficient p w m) ≤ (11/3)*∑ i, W i
  have reduced := mul_le_mul_of_nonneg_left total A₀
  have scaled := mul_le_mul_of_nonneg_right scale
    (show 0 ≤ 2*∑ i, W i from mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => W₀ i))
  change A * (2*∑ i, W i) ≤ (11/6:ℝ)*(2*∑ i, W i) at scaled
  nlinarith only [reduced,scaled]


end HlawkaSchatten.MiddlePrimal
end

section
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {ι : Type*} [Fintype ι]

theorem powerQuad_le_norm_powers {p : ℝ} (hp : 2<p) (v h : ι → ℝ) :
    powerQuad p v h≤lpNorm p v^(p-2)*lpNorm p h^2 := by
  let a : ℝ := p/(p-2)
  let b : ℝ := p/2
  have hp₀ : 0<p := by linarith only [hp]
  have hsub : 0<p-2 := by linarith only [hp]
  have hb : 1<b := by dsimp [b]; linarith only [hp]
  have conj := Real.HolderConjugate.conjExponent hb
  have e : b/(b-1)=a := by
    dsimp [a,b]
    have h' : p/2-1≠0 := by linarith only [hp]
    field_simp [h',hsub.ne'] <;> ring
  change b.HolderConjugate (b/(b-1)) at conj
  rw [e] at conj
  let f (i : ι) := |v i|^(p-2)
  let g (i : ι) := (h i)^2
  have hf (i : ι) : |f i|^a=|v i|^p := by
    dsimp [f]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),←Real.rpow_mul (abs_nonneg _)]
    rw [show (p-2)*a=p by dsimp [a]; field_simp [hsub.ne'] <;> ring]
  have hg (i : ι) : |g i|^b=|h i|^p := by
    dsimp [g]
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs,←Real.rpow_two,←Real.rpow_mul (abs_nonneg _)]
    rw [show 2*b=p by dsimp [b]; ring]
  have H := Real.inner_le_Lp_mul_Lq Finset.univ f g conj.symm
  simp_rw [hf,hg] at H
  change powerQuad p v h≤powerSum p v^(1/a)*powerSum p h^(1/b) at H
  rw [powerSum_eq_lpNorm_rpow hp₀ v,powerSum_eq_lpNorm_rpow hp₀ h,
    ←Real.rpow_mul (lpNorm_nonneg p v),←Real.rpow_mul (lpNorm_nonneg p h)] at H
  have ea : p*(1/a)=p-2 := by dsimp [a]; field_simp [hp₀.ne',hsub.ne'] <;> ring
  have eb : p*(1/b)=2 := by dsimp [b]; field_simp [hp₀.ne'] <;> ring
  simpa only [ea,eb,Real.rpow_two] using H

/-- A dimension-independent upper curvature bound for the real `p`-norm. -/
theorem normHessian_le_norm_sq_div {p : ℝ} (hp : 2<p) (v h : ι → ℝ) (hv : v≠0) :
    normHessian p v h≤(p-1)*lpNorm p h^2/lpNorm p v := by
  have hp₀ : 0<p := by linarith only [hp]
  have hn : 0<lpNorm p v := lpNorm_pos hp₀ hv
  have he : powerResidual p v h 0=powerQuad p v h := by
    rw [powerResidual_eq hp]
    ring
  have H := normHessian_le_residual hp v h hv 0
  rw [he,powerSum_root_pred hp₀] at H
  have hcoef : 0≤(p-1)*(lpNorm p v^(p-1))⁻¹ := by
    exact mul_nonneg (by linarith only [hp]) (inv_nonneg.mpr (Real.rpow_nonneg hn.le _))
  refine H.trans ((mul_le_mul_of_nonneg_left (powerQuad_le_norm_powers hp v h) hcoef).trans_eq ?_)
  have hpow : lpNorm p v^(p-1)=lpNorm p v^(p-2)*lpNorm p v := by
    calc
      _ = lpNorm p v^((p-2)+1) := by congr 1 <;> ring
      _ = _ := by rw [Real.rpow_add hn,Real.rpow_one]
  rw [hpow]
  field_simp [hn.ne',(Real.rpow_pos_of_pos hn (p-2)).ne'] <;> ring




end HlawkaSchatten.DiagonalConstruction
end

section
open Set HlawkaSchatten.DiagonalConstruction
open HlawkaSchatten.DiagonalFailureBundle
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal






theorem norm_power_loss_bounds {p n : ℝ} (hp : 2 ≤ p) (hn : 0 ≤ n) (hn₁ : n ≤ 1) :
    p*n^(p-1)*(1-n) ≤ 1-n^p ∧ 1-n^p ≤ p*(1-n) := by
  rcases hn₁.eq_or_lt with rfl | hb
  · simp
  have hdiff : Differentiable ℝ (fun x : ℝ ↦ x^p) := Real.differentiable_rpow_const (by linarith only [hp])
  obtain ⟨x,hx,eq⟩ := exists_deriv_eq_slope (fun x : ℝ ↦ x^p) hb hdiff.continuous.continuousOn
    hdiff.differentiableOn
  rw [Real.deriv_rpow_const, Real.one_rpow] at eq
  have hx₀ := hn.trans hx.1.le
  have hp₀ : 0 ≤ p := by linarith only [hp]
  have exponent : 0 ≤ p-1 := by linarith only [hp]
  have lower := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn hx.1.le exponent) hp₀
  have upper := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx₀ hx.2.le exponent) hp₀
  rw [Real.one_rpow,mul_one] at upper
  rw [eq] at lower upper
  exact ⟨(le_div_iff₀ (sub_pos.mpr hb)).mp lower, (div_le_iff₀ (sub_pos.mpr hb)).mp upper⟩









end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem abs_power_line_first {p : ℝ} (hp : 1 < p) (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => |a+s*b|^p) (p*|a+t*b|^(p-2)*(a+t*b)*b) t := by
  simpa only [Function.comp_def, id_eq, one_mul] using
    (hasDerivAt_abs_rpow (a+t*b) hp).comp t (((hasDerivAt_id t).mul_const b).const_add a)

theorem abs_power_line_second {p : ℝ} (hp : 2 < p) (a b t : ℝ) :
    HasDerivAt (deriv (fun s : ℝ => |a+s*b|^p)) (p*(p-1)*|a+t*b|^(p-2)*b^2) t := by
  let v : Fin 1 → ℝ := fun _ => a
  let h : Fin 1 → ℝ := fun _ => b
  have first : (deriv (fun s : ℝ => |a+s*b|^p)) =
      (fun s : ℝ => p * powerPair p (v+s•h) h) := by
    funext s
    rw [(abs_power_line_first (by linarith only [hp]) a b s).deriv]
    simp only [powerPair, Fin.sum_univ_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v, h]
    ring
  rw [first]
  simpa only [powerQuad, Fin.sum_univ_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, v, h, mul_assoc]
    using (hasDerivAt_powerPair_line hp v h t).const_mul p










end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false


private theorem centered_cubic_gap_left {c t : ℝ} (c₁ : c≤1) (t₀ : 0≤t) (tc : t≤c) :
    t*(1-t)/2 ≤ (1-t)*c^3+t*(1-c)^3-|t-c|^3 := by
  rw [abs_of_nonpos (sub_nonpos.mpr tc), neg_sub]
  let A : ℝ := 1/2-3*c+6*c^2-2*c^3+(1/2-3*c)*t+t^2
  have factor : (1-t)*c^3+t*(1-c)^3-(c-t)^3-t*(1-t)/2=t*A := by
    dsimp only [A]
    ring
  have lower : 0≤A := by
    rcases le_total c (1/2) with h | h
    · have eq : A = (t-(3*c-1/2)/2)^2+(1/2-c)^2*(7/4-2*c) := by
        dsimp only [A]
        ring
      rw [eq]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (by linarith only [h]))
    · have eq : A=2*(1-c)*(c-1/2)^2+(c-t)*(2*c-1/2-t) := by
        dsimp only [A]
        ring
      rw [eq]
      exact add_nonneg (mul_nonneg (by linarith only [c₁]) (sq_nonneg _))
        (mul_nonneg (sub_nonneg.mpr tc) (by linarith only [h,tc]))
  linarith only [factor,mul_nonneg t₀ lower]

/-- Uniform Jensen inequality for a cubic absolute moment with arbitrary center in the unit interval. -/
theorem centered_cubic_gap {c t : ℝ} (hc : c∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
    t*(1-t)/2 ≤ (1-t)*c^3+t*(1-c)^3-|t-c|^3 := by
  rcases le_total t c with h | h
  · exact centered_cubic_gap_left hc.2 ht.1 h
  · have swapped := centered_cubic_gap_left (c:=1-c) (t:=1-t)
      (by linarith only [hc.1]) (by linarith only [ht.2]) (by linarith only [h])
    rw [show 1-(1-t)=t by ring, show 1-(1-c)=c by ring, show 1-t-(1-c)=c-t by ring,
      abs_sub_comm c t] at swapped
    linarith only [swapped]

/-- Coordinatewise Jensen lower bound retaining the quadratic difference
and the scale of the two scalar inputs. -/
theorem weighted_scalar_power_gap_cubic {p : ℝ} (hp : 2<p) (hp₃ : p≤3)
    (u v : ℝ) {t : ℝ} (t₀ : 0≤t) (t₁ : t≤1) :
    p*(p-1)/12*t*(1-t)*(|u|+|v|)^(p-2)*(u-v)^2 ≤
      (1-t)*|u|^p+t*|v|^p-|(1-t)*u+t*v|^p := by
  let U := |u|+|v|
  let d := v-u
  have hp₁ : 1<p := by linarith only [hp]
  have U₀ : 0≤U := add_nonneg (abs_nonneg u) (abs_nonneg v)
  rcases U₀.eq_or_lt with zero | pos
  · have uz : u=0 := abs_eq_zero.mp (by linarith only [zero,abs_nonneg v,abs_nonneg u])
    have vz : v=0 := abs_eq_zero.mp (by linarith only [zero,abs_nonneg v,abs_nonneg u])
    simp [uz,vz,Real.zero_rpow (by linarith only [hp] : p≠0)]
  let c := |u|/U
  let K := p*(p-1)*U^(p-2)*d^2/6
  let g (s : ℝ) := |u+s*d|^p
  let q (s : ℝ) := |s-c|^3
  let f (s : ℝ) := g s-K*q s
  have c₀ : 0≤c := div_nonneg (abs_nonneg u) pos.le
  have c₁ : c≤1 := (div_le_one pos).2 (by dsimp only [U]; linarith only [abs_nonneg v])
  have K₀ : 0≤K := by dsimp only [K]; positivity
  have qEq : q=(fun s : ℝ ↦ |-c+s*1|^(3:ℝ)) := by
    funext s
    simp only [q,mul_one,neg_add_eq_sub]
    exact (Real.rpow_natCast _ 3).symm
  have qFirst (s : ℝ) : DifferentiableAt ℝ q s := by
    rw [qEq]
    exact (abs_power_line_first (p:=3) (by norm_num) (-c) 1 s).differentiableAt
  have qSecond (s : ℝ) : HasDerivAt (deriv q) (6*|s-c|) s := by
    rw [qEq]
    simpa only [mul_one,one_pow,neg_add_eq_sub,show (3:ℝ)-2=1 by norm_num,
      show (3:ℝ)*(3-1)=6 by norm_num, Real.rpow_one] using
      abs_power_line_second (p:=3) (by norm_num) (-c) 1 s
  have fFirst (s : ℝ) : DifferentiableAt ℝ f s :=
    (abs_power_line_first hp₁ u d s).differentiableAt.sub ((qFirst s).const_mul K)
  have first : deriv f = fun s ↦ deriv g s-K*deriv q s := by
    funext s
    change deriv (fun t ↦ g t-K*q t) s=_
    rw [deriv_fun_sub (abs_power_line_first hp₁ u d s).differentiableAt ((qFirst s).const_mul K),
      deriv_const_mul K (qFirst s)]
  have second (s : ℝ) : HasDerivAt (deriv f)
      (p*(p-1)*|u+s*d|^(p-2)*d^2-K*(6*|s-c|)) s := by
    rw [first]
    exact (abs_power_line_second hp u d s).sub ((qSecond s).const_mul K)
  have convex : ConvexOn ℝ (Icc (0:ℝ) 1) f := by
    apply convexOn_of_deriv2_nonneg' (convex_Icc 0 1)
      (fun s _ ↦ (fFirst s).differentiableWithinAt)
      (fun s _ ↦ (second s).differentiableAt.differentiableWithinAt)
    intro s hs
    change 0≤deriv (deriv f) s
    rw [(second s).deriv]
    have h : U*|s-c|≤|u+s*d| := by
      have hs₀ := hs.1
      have hs₁ := hs.2
      have rev := abs_abs_sub_abs_le_abs_sub ((1-s)*u) (-(s*v))
      rw [abs_neg,abs_mul (1-s),abs_mul s,abs_of_nonneg (sub_nonneg.mpr hs₁),
        abs_of_nonneg hs₀, sub_neg_eq_add] at rev
      have uc : U*c=|u| := by
        dsimp only [c]
        field_simp [pos.ne']
      have val : (1-s)*|u|-s*|v|=-(U*(s-c)) := by
        rw [mul_sub,uc]
        dsimp only [U]
        ring
      rw [val,abs_neg,abs_mul,abs_of_pos pos] at rev
      exact rev.trans_eq (by dsimp only [d]; congr 1; ring)
    have distance : |s-c|≤1 := abs_le.mpr ⟨by linarith only [hs.1,c₁],by linarith only [hs.2,c₀]⟩
    have floor : |s-c|≤|s-c|^(p-2) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' (y:=1) (abs_nonneg (s-c)) distance
          (by linarith only [hp]) (by linarith only [hp₃])
    have radius := Real.rpow_le_rpow (mul_nonneg U₀ (abs_nonneg (s-c))) h
      (by linarith only [hp] : 0≤p-2)
    rw [Real.mul_rpow U₀ (abs_nonneg (s-c))] at radius
    have curvature := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left floor (Real.rpow_nonneg U₀ _)).trans radius)
      (show 0≤p*(p-1)*d^2 by positivity)
    dsimp only [K]
    nlinarith only [curvature]
  have average := convex.2 (show (0:ℝ)∈Icc 0 1 by norm_num)
    (show (1:ℝ)∈Icc 0 1 by norm_num) (sub_nonneg.mpr t₁) t₀ (by ring : 1-t+t=1)
  simp only [smul_eq_mul,mul_zero,zero_add,mul_one] at average
  have g₀ : g 0=|u|^p := by simp [g]
  have g₁ : g 1=|v|^p := by simp [g,d]
  have gt : g t=|(1-t)*u+t*v|^p := by dsimp only [g,d]; congr 2; ring
  have q₀ : q 0=c^3 := by simp only [q,zero_sub,abs_neg,abs_of_nonneg c₀]
  have q₁ : q 1=(1-c)^3 := by simp only [q,abs_of_nonneg (sub_nonneg.mpr c₁)]
  dsimp only [f] at average
  rw [g₀,g₁,gt,q₀,q₁] at average
  have weight := mul_le_mul_of_nonneg_left (centered_cubic_gap ⟨c₀,c₁⟩ ⟨t₀,t₁⟩) K₀
  have coefficient : K*(t*(1-t)/2)=p*(p-1)/12*t*(1-t)*U^(p-2)*(u-v)^2 := by
    dsimp only [K,d]
    ring
  rw [coefficient] at weight
  change _ ≤ (1-t)*|u|^p+t*|v|^p-|(1-t)*u+t*v|^p
  change _ ≤ K*((1-t)*c^3+t*(1-c)^3-q t) at weight
  nlinarith only [weight,average]

/-- Strengthened weighted lower bound on the triangle gap of two unit directions. -/
theorem weighted_short_pair_cubic_gap {p a b : ℝ} (hp : 5/2≤p) (hp₃ : p≤3)
    (ha : 0<a) (hb : 0<b) (u v : Fin 3 → ℝ)
    (hu : lpNorm p u=1) (hv : lpNorm p v=1) :
    a*b/(8*(a+b))*(∑ i, (|u i|+|v i|)^(p-2)*(u i-v i)^2) ≤
      a+b-lpNorm p (a•u+b•v) := by
  let S := a+b
  let t := b/S
  let z := (1-t)•u+t•v
  let n := lpNorm p z
  let W := ∑ i, (|u i|+|v i|)^(p-2)*(u i-v i)^2
  have hp₂ : 2<p := by linarith only [hp]
  have hp₁ : 1≤p := by linarith only [hp]
  have hp₀ : 0<p := by linarith only [hp]
  have S₀ : 0<S := add_pos ha hb
  have t₀ : 0≤t := div_nonneg hb.le S₀.le
  have t₁ : t≤1 := (div_le_one S₀).2 (by dsimp only [S]; linarith only [ha])
  have W₀ : 0≤W := Finset.sum_nonneg (fun i _ ↦ by positivity)
  have nmax : n≤1 := by
    have triangle := lpNorm_add hp₁ ((1-t)•u) (t•v)
    rwa [lpNorm_smul hp₀,lpNorm_smul hp₀,abs_of_nonneg (sub_nonneg.mpr t₁),abs_of_nonneg t₀,
      hu,hv,mul_one,mul_one,sub_add_cancel] at triangle
  have sum := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ ↦ weighted_scalar_power_gap_cubic hp₂ hp₃ (u i) (v i) t₀ t₁)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc] at sum
  have bound : (p*(p-1)/12*t*(1-t))*W ≤
      (1-t)*powerSum p u+t*powerSum p v-powerSum p z := by
    simpa only [powerSum,W,z,Pi.smul_apply,Pi.add_apply,smul_eq_mul,mul_assoc] using sum
  rw [powerSum_eq_lpNorm_rpow hp₀,powerSum_eq_lpNorm_rpow hp₀,powerSum_eq_lpNorm_rpow hp₀,
    hu,hv,Real.one_rpow,mul_one,mul_one,sub_add_cancel] at bound
  have loss := (norm_power_loss_bounds hp₂.le (lpNorm_nonneg p z) nmax).2
  have reduced : ((p-1)/12*t*(1-t))*W ≤ 1-n := by
    apply (mul_le_mul_iff_of_pos_left hp₀).1
    nlinarith only [bound,loss]
  have lower := mul_le_mul_of_nonneg_right (show (1/8:ℝ) ≤ (p-1)/12 by linarith only [hp])
    (mul_nonneg (mul_nonneg t₀ (sub_nonneg.mpr t₁)) W₀)
  have scaled := mul_le_mul_of_nonneg_left reduced S₀.le
  have scaledLower := mul_le_mul_of_nonneg_left lower S₀.le
  have scalar : S*((1/8:ℝ)*(t*(1-t)*W))=a*b/(8*S)*W := by
    dsimp only [t,S]
    field_simp [S₀.ne']
    ring
  rw [scalar] at scaledLower
  have zscale : S•z=a•u+b•v := by
    ext i
    simp only [z, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    dsimp only [t,S]
    field_simp [S₀.ne']
    ring
  have normScale : lpNorm p (a•u+b•v) = S*n := by
    rw [← zscale,lpNorm_smul hp₀,abs_of_pos S₀]
  rw [normScale]
  change _ ≤ S-S*n
  nlinarith only [scaled,scaledLower]


end HlawkaSchatten.MiddlePrimal
end

section
open Set Filter Topology
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private theorem hasDerivAt_mixed_abs_power_slope {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ (p - 2) * x) ((p - 1) * |x| ^ (p - 2)) x := by
  have hq : 0 < p-2 := by linarith
  by_cases hx : x = 0
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have he : (fun t : ℝ ↦ t⁻¹ • (|0+t|^(p-2)*(0+t)-|0|^(p-2)*0)) =
        (fun t : ℝ ↦ |t|^(p-2)) := by
      funext t
      by_cases ht : t = 0
      · simp [ht,Real.zero_rpow hq.ne']
      · simp only [zero_add,mul_zero,sub_zero,smul_eq_mul]
        field_simp
    rw [he]
    have hc : ContinuousAt (fun t : ℝ ↦ |t|^(p-2)) 0 :=
      continuousAt_id.abs.rpow_const (Or.inr hq.le)
    simpa [Real.zero_rpow hq.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · have h := ((hasDerivAt_abs hx).rpow_const (p := p-2)
      (Or.inl (abs_pos.mpr hx).ne')).mul (hasDerivAt_id x)
    have he : |x|^(p-2-1)*|x| = |x|^(p-2) := by
      rw [← Real.rpow_add_one (abs_pos.mpr hx).ne']
      congr 1
      ring
    have hsign : (SignType.sign x : ℝ)*x = |x| := by
      rcases lt_or_gt_of_ne hx with hn | hp
      · simp [hn, abs_of_neg hn]
      · simp [hp, abs_of_pos hp]
    have hd : ((SignType.sign x : ℝ)*(p-2)*|x|^(p-2-1))*x+|x|^(p-2)*1 =
        (p-1)*|x|^(p-2) := by
      calc
        _ = (p-2)*(|x|^(p-2-1)*((SignType.sign x : ℝ)*x))+|x|^(p-2) := by ring
        _ = (p-1)*|x|^(p-2) := by rw [hsign,he]; ring
    convert! h using 1
    simpa only [id_eq] using hd.symm


noncomputable def mixedPowerQuad (p : ℝ) (v x y : ι → ℝ) : ℝ :=
  ∑ i, |v i|^(p-2)*x i*y i

noncomputable def mixedNormHessian (p : ℝ) (v x y : ι → ℝ) : ℝ :=
  (p-1)*powerSum p v^(1/p-1)*
    (mixedPowerQuad p v x y-powerPair p v x*powerPair p v y/powerSum p v)

theorem hasDerivAt_mixedNormSlope {p : ℝ} (hp : 2<p)
    (v x y : ι → ℝ) (t : ℝ) (hv : v+t•x ≠ 0) :
    HasDerivAt (fun s ↦ normSlope p (v+s•x) y) (mixedNormHessian p (v+t•x) x y) t := by
  have hS := powerSum_pos (by linarith only [hp] : 0<p) hv
  have term (i : ι) := ((hasDerivAt_mixed_abs_power_slope hp (v i+t*x i)).comp t
    (((hasDerivAt_id t).mul_const (x i)).const_add (v i))).mul_const (y i)
  have pair : HasDerivAt (fun s ↦ powerPair p (v+s•x) y)
      ((p-1)*mixedPowerQuad p (v+t•x) x y) t := by
    simpa only [powerPair,mixedPowerQuad,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Finset.mul_sum,mul_assoc,Function.comp_def,id_eq,one_mul] using
      HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ term i)
  have der := ((hasDerivAt_powerSum_line (by linarith only [hp]) v x t).rpow_const
    (p := 1/p-1) (Or.inl hS.ne')).mul pair
  have pow : powerSum p (v+t•x)^(1/p-1-1) =
      powerSum p (v+t•x)^(1/p-1)/powerSum p (v+t•x) := by
    rw [Real.rpow_sub hS,Real.rpow_one]
  change HasDerivAt (fun s ↦ normSlope p (v+s•x) y) _ t at der
  convert der using 1
  rw [mixedNormHessian,pow]
  field_simp [hS.ne',show p ≠ 0 by linarith only [hp]]
  ring

private theorem powerPair_smul_right (p c : ℝ) (v x : ι → ℝ) :
    powerPair p v (c•x)=c*powerPair p v x := by
  simp only [powerPair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem mixedNormHessian_polarize {p : ℝ} (hp : 2<p) (v x y : ι → ℝ) (hv : v ≠ 0) :
    2*mixedNormHessian p v x y = normHessian p v (x+y)-normHessian p v x-normHessian p v y := by
  have pair : powerPair p v (x+y)=powerPair p v x+powerPair p v y := by
    simp only [powerPair,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  have quad : powerQuad p v (x+y)=powerQuad p v x+powerQuad p v y+2*mixedPowerQuad p v x y := by
    simp only [powerQuad,mixedPowerQuad,Pi.add_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [normHessian,powerResidual_radial hp _ _ hv,mixedNormHessian,pair,quad]
  ring

theorem mixedNormHessian_smul (p a b : ℝ) (v x y : ι → ℝ) :
    mixedNormHessian p v (a•x) (b•y) = a*b*mixedNormHessian p v x y := by
  have inner : mixedPowerQuad p v (a•x) (b•y)=a*b*mixedPowerQuad p v x y := by
    simp only [mixedPowerQuad,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [mixedNormHessian,inner,powerPair_smul_right]
  ring


private theorem mixed_difference_point {p : ℝ} (hp : 2<p) (z x y : ι → ℝ)
    (short : lpNorm p x+lpNorm p y < lpNorm p z) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ lpNorm p z-lpNorm p x-lpNorm p y≤lpNorm p v ∧
      (mixedNormHessian p v y x = lpNorm p (z+x+y)-lpNorm p (z+x)-lpNorm p (z+y)+lpNorm p z) ∧
      ∃ s∈Icc (0:ℝ) 1, ∃ t∈Icc (0:ℝ) 1, v=z+s•x+t•y := by
  have hp₀ : 0<p := by linarith only [hp]
  have hp₁ : 1<p := by linarith only [hp]
  let N : (ι → ℝ) → ℝ := lpNorm p
  let A := N z-N x-N y
  have Apos : 0<A := by dsimp [A,N]; linarith only [short]
  have rect (s t : ℝ) (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
      A≤N (z+t•y+s•x) := by
    have tri := lpNorm_add hp₁.le (z+t•y+s•x) (-(t•y+s•x))
    rw [show z+t•y+s•x+ -(t•y+s•x)=z by abel,lpNorm_neg] at tri
    have step := lpNorm_add hp₁.le (t•y) (s•x)
    rw [lpNorm_smul hp₀,lpNorm_smul hp₀,abs_of_nonneg ht.1,abs_of_nonneg hs.1] at step
    change N z≤N (z+t•y+s•x)+N (t•y+s•x) at tri
    change N (t•y+s•x)≤t*N y+s*N x at step
    dsimp only [A]
    linarith only [tri,step,mul_le_of_le_one_left (lpNorm_nonneg p x) hs.2,
      mul_le_of_le_one_left (lpNorm_nonneg p y) ht.2]
  have nz (s t : ℝ) (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) : z+t•y+s•x≠0 := by
    intro zero
    have bound := rect s t hs ht
    change A≤lpNorm p (z+t•y+s•x) at bound
    rw [zero,lpNorm_zero hp₀] at bound
    exact Apos.not_ge bound
  let f (s : ℝ) := N ((z+y)+s•x)-N (z+s•x)
  have df (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      HasDerivAt f (normSlope p (z+y+s•x) x-normSlope p (z+s•x) x) s := by
    have first := nz s 1 hs (right_mem_Icc.mpr zero_le_one)
    have second := nz s 0 hs (left_mem_Icc.mpr zero_le_one)
    simp only [one_smul,zero_smul,add_zero] at first second
    exact (hasDerivAt_lpNorm_line hp₁ (z+y) x s first).sub
      (hasDerivAt_lpNorm_line hp₁ z x s second)
  obtain ⟨s,hs,e₁⟩ := exists_deriv_eq_slope f zero_lt_one
    (fun u hu ↦ (df u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (df u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt)
  rw [(df s (Ioo_subset_Icc_self hs)).deriv,sub_zero,div_one] at e₁
  let g (t : ℝ) := normSlope p ((z+s•x)+t•y) x
  have dg (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      HasDerivAt g (mixedNormHessian p ((z+s•x)+t•y) y x) t :=
    hasDerivAt_mixedNormSlope hp (z+s•x) y x t
      (by rw [show z+s•x+t•y=z+t•y+s•x by abel]; exact nz s t (Ioo_subset_Icc_self hs) ht)
  obtain ⟨t,ht,e₂⟩ := exists_deriv_eq_slope g zero_lt_one
    (fun u hu ↦ (dg u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (dg u (Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt)
  rw [(dg t (Ioo_subset_Icc_self ht)).deriv,sub_zero,div_one] at e₂
  have rearrange : z+s•x+t•y=z+t•y+s•x := by abel
  have identity : g 1-g 0 = f 1-f 0 := by
    simp only [g,one_smul,zero_smul,add_zero]
    rw [show z+s•x+y=z+y+s•x by abel]
    exact e₁
  have finish : f 1-f 0 = N (z+x+y)-N (z+x)-N (z+y)+N z := by
    simp only [f,zero_smul,one_smul,add_zero]
    rw [show z+y+x=z+x+y by abel]
    ring
  refine ⟨z+s•x+t•y,?_,?_,e₂.trans (identity.trans finish),
    ⟨s,Ioo_subset_Icc_self hs,t,Ioo_subset_Icc_self ht,rfl⟩⟩
  · rw [rearrange]
    exact nz s t (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht)
  · rw [rearrange]
    exact rect s t (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht)


/-- When two steps are nearly positively proportional, their difference after
rescaling controls the possible negative mixed difference. -/
theorem lpNorm_mixed_difference_lower_scaled_quarter {p a b : ℝ} (hp : 2<p) (ha : 0<a) (hb : 0<b)
    (z x y : ι → ℝ) (short : lpNorm p x+lpNorm p y < lpNorm p z) :
    -(p-1)*lpNorm p (a•x-b•y)^2/(4*a*b*(lpNorm p z-lpNorm p x-lpNorm p y)) ≤
      lpNorm p (z+x+y)-lpNorm p (z+x)-lpNorm p (z+y)+lpNorm p z := by
  let N : (ι → ℝ) → ℝ := lpNorm p
  let A := N z-N x-N y
  let D := a•x-b•y
  let L := (p-1)*N D^2
  have Apos : 0<A := by dsimp [A,N]; linarith only [short]
  obtain ⟨v,v_ne,bound,eq,_⟩ := mixed_difference_point hp z x y short
  have vpos : 0<N v := lpNorm_pos (by linarith only [hp]) v_ne
  have hmass : 0<4*a*b := mul_pos (mul_pos (by norm_num) ha) hb
  have hL : 0≤L := mul_nonneg (by linarith only [hp]) (sq_nonneg _)
  have positive := normHessian_nonneg (by linarith only [hp] : 1≤p) v (b•y+a•x)
  have plus := mixedNormHessian_polarize hp v (b•y) (a•x) v_ne
  have minus := mixedNormHessian_polarize hp v (b•y) ((-a)•x) v_ne
  rw [mixedNormHessian_smul] at plus minus
  rw [show (-a)•x= -(a•x) by simp] at minus
  have even : normHessian p v (-(a•x))=normHessian p v (a•x) := by
    have pair : powerPair p v (-(a•x)) = -powerPair p v (a•x) := by
      rw [← neg_one_smul ℝ (a•x),powerPair_smul_right,neg_one_mul]
    have quad : powerQuad p v (-(a•x)) = powerQuad p v (a•x) := by
      simp [powerQuad]
    simp only [normHessian,powerResidual_radial hp _ _ v_ne,pair,quad,neg_sq]
  rw [even] at minus
  rw [← neg_smul] at minus
  have vector : b•y+(-a)•x = -D := by dsimp [D]; rw [neg_smul]; abel
  have curv := normHessian_le_norm_sq_div hp v (b•y+(-a)•x) v_ne
  rw [vector,lpNorm_neg] at curv
  change normHessian p v (-D)≤L/N v at curv
  rw [vector] at minus
  have multiplied : -(L/N v)≤(4*a*b)*mixedNormHessian p v y x := by
    linarith only [plus,minus,curv,positive]
  have loss : -(L/N v)/(4*a*b)≤mixedNormHessian p v y x := by
    apply (div_le_iff₀ hmass).2
    simpa only [mul_comm (mixedNormHessian p v y x)] using multiplied
  have reciprocal := one_div_le_one_div_of_le Apos bound
  have scaled := mul_le_mul_of_nonneg_left reciprocal (div_nonneg hL hmass.le)
  change -(p-1)*N D^2/(4*a*b*A) ≤ _
  calc
    _ = -(L/(4*a*b)*(1/A)) := by dsimp [L]; field_simp [ha.ne',hb.ne',Apos.ne']
    _ ≤ -(L/(4*a*b)*(1/N v)) := neg_le_neg scaled
    _ = -(L/N v)/(4*a*b) := by field_simp [ha.ne',hb.ne',vpos.ne']
    _ ≤ _ := loss.trans_eq eq




end HlawkaSchatten.DiagonalConstruction
end

section
open Set

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem shifted_abs_rpow_moment (r : ℝ) :
    (1/3 : ℝ) ≤ ∫ t in (0 : ℝ)..1, |r+t| ^ (3/4 : ℝ) := by
  let f (x : ℝ) := |x| ^ (3/4 : ℝ)
  have hf : Continuous f := continuous_abs.rpow_const (fun _ ↦ Or.inr (by norm_num))
  let I (x : ℝ) := ∫ t in (0 : ℝ)..x, f t
  have hI (x : ℝ) : HasDerivAt I (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  let F (c : ℝ) := I (c+1/2) - I (c-1/2)
  have hF (c : ℝ) : HasDerivAt F (f (c+1/2)-f (c-1/2)) c := by
    have add : HasDerivAt (fun t : ℝ ↦ I (t+1/2)) (f (c+1/2)) c := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (hI (c+1/2)).comp c ((hasDerivAt_id c).add_const (1/2))
    have sub : HasDerivAt (fun t : ℝ ↦ I (t-1/2)) (f (c-1/2)) c := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (hI (c-1/2)).comp c ((hasDerivAt_id c).sub_const (1/2))
    exact add.fun_sub sub
  have same (c : ℝ) : F c = ∫ t in c-1/2..c+1/2, f t := by
    have add := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hf.intervalIntegrable 0 (c-1/2)) (hf.intervalIntegrable (c-1/2) (c+1/2))
    change I (c-1/2) + _ = I (c+1/2) at add
    dsimp only [F]
    linarith only [add]
  have minCenter (c : ℝ) : F 0 ≤ F c := by
    rcases le_total 0 c with nonnegative | nonpositive
    · have mono : MonotoneOn F (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici _) (fun x _ ↦ (hF x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hF x).differentiableAt.differentiableWithinAt) (fun x hx ↦ by
            rw [interior_Ici] at hx
            rw [(hF x).deriv]
            apply sub_nonneg.mpr
            apply Real.rpow_le_rpow (abs_nonneg _) _ (by norm_num)
            exact abs_le.mpr ⟨by linarith only [show 0 < x from hx, le_abs_self (x+1/2)],
              by linarith only [le_abs_self (x+1/2)]⟩)
      exact mono (by simp) nonnegative nonnegative
    · have anti : AntitoneOn F (Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic _) (fun x _ ↦ (hF x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hF x).differentiableAt.differentiableWithinAt) (fun x hx ↦ by
            rw [interior_Iic] at hx
            rw [(hF x).deriv]
            apply sub_nonpos.mpr
            apply Real.rpow_le_rpow (abs_nonneg _) _ (by norm_num)
            exact abs_le.mpr ⟨by linarith only [neg_abs_le (x-1/2)],
              by linarith only [show x < 0 from hx, neg_le_abs (x-1/2)]⟩)
      exact anti nonpositive (by simp) nonpositive
  have center : F 0 = (4/7) * (1/2 : ℝ)^ (3/4 : ℝ) := by
    have hpos : (∫ t in (0 : ℝ)..1/2, f t) = (1/2 : ℝ)^ (7/4 : ℝ) / (7/4) := by
      rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦ t ^ (3/4 : ℝ)) ?_,
        integral_rpow (Or.inl (by norm_num))]
      · norm_num [Real.zero_rpow]
      · intro t ht
        rw [uIcc_of_le (by norm_num)] at ht
        simp only [f, abs_of_nonneg ht.1]
    have hneg : (∫ t in (-1/2 : ℝ)..0, f t) = ∫ t in (0 : ℝ)..1/2, f t := by
      simpa only [f, abs_neg, neg_zero, neg_div, neg_neg] using
        (intervalIntegral.integral_comp_neg f (a := (-1/2 : ℝ)) (b := 0))
    rw [same, show (0 : ℝ)-1/2=-1/2 by ring, zero_add]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-1/2) 0) (hf.intervalIntegrable 0 (1/2)), hneg, hpos,
      show (7/4 : ℝ)=3/4+1 by norm_num, Real.rpow_add_one (by norm_num)]
    ring
  have fourth : ((7/12 : ℝ) ^ 4) < ((1/2 : ℝ) ^ (3/4 : ℝ)) ^ 4 := by
    rw [← Real.rpow_natCast ((1/2 : ℝ) ^ (3/4 : ℝ)) 4,
      ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num [Real.rpow_ofNat]
  have lower : (7/12 : ℝ) ≤ (1/2 : ℝ) ^ (3/4 : ℝ) := by
    by_contra! hn
    exact fourth.not_ge (pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hn.le _)
  have translated : F (r+1/2) = ∫ t in (0 : ℝ)..1, f (r+t) := by
    rw [same, show r+(1/2 : ℝ)-1/2=r by ring, show r+(1/2 : ℝ)+1/2=1+r by ring]
    simpa only [add_comm r, zero_add] using
      (intervalIntegral.integral_comp_add_right f (a := (0 : ℝ)) (b := 1) r).symm
  have h := minCenter (r+1/2)
  rw [center, translated] at h
  linarith only [h, lower]

/-- Interval average of a three-quarter moment, including intervals that cross zero. -/
theorem affine_abs_rpow_moment_lower (r ℓ : ℝ) :
    |ℓ| ^ (3/4 : ℝ) / 3 ≤ ∫ t in (0 : ℝ)..1, |r+t*ℓ| ^ (3/4 : ℝ) := by
  by_cases hℓ : ℓ = 0
  · subst ℓ
    simp [Real.zero_rpow (by norm_num : (3/4 : ℝ) ≠ 0), Real.rpow_nonneg]
  have factored (t : ℝ) : |r+t*ℓ| ^ (3/4 : ℝ) =
      |ℓ| ^ (3/4 : ℝ) * |r/ℓ+t| ^ (3/4 : ℝ) := by
    rw [show r+t*ℓ=(r/ℓ+t)*ℓ by field_simp,
      abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_comm]
  simp_rw [factored]
  rw [intervalIntegral.integral_const_mul, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (shifted_abs_rpow_moment (r/ℓ)) (Real.rpow_nonneg (abs_nonneg _) _)


end HlawkaSchatten.MiddlePrimal
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false


private theorem normHessian_smul_direction {p : ℝ} (hp : 2<p)
    (w r : Fin 3 → ℝ) (hw : w≠0) (a : ℝ) :
    normHessian p w (a•r) = a^2 * normHessian p w r := by
  open HlawkaSchatten.HessianCertificate in
  rw [normHessian_cross hp _ _ hw, normHessian_cross hp _ _ hw]
  open HlawkaSchatten.HessianCertificate in
  simp only [crossSum, crossSquare, Pi.smul_apply, smul_eq_mul]
  ring

private theorem mixed_mean_sub_difference {p : ℝ} (hp : 2<p)
    (w u v : Fin 3 → ℝ) (hw : w≠0) :
    mixedNormHessian p w u v =
      normHessian p w ((1/2 : ℝ) • (u+v)) -
        normHessian p w ((1/2 : ℝ) • (u-v)) := by
  have plus := mixedNormHessian_polarize hp w u v hw
  have minus := mixedNormHessian_polarize hp w u ((-1 : ℝ) • v) hw
  have scaled := mixedNormHessian_smul p 1 (-1) w u v
  rw [one_smul] at scaled
  rw [scaled, normHessian_smul_direction hp _ _ hw, neg_one_smul,
    show u + -v = u-v from (sub_eq_add_neg u v).symm] at minus
  simp only [normHessian_smul_direction hp _ _ hw, show (-1 : ℝ)^2 = 1 by norm_num, one_mul] at *
  nlinarith only [plus, minus]

private theorem continuousOn_mixedNormHessian_affine {p : ℝ} (hp : 2<p)
    (v x u r : Fin 3 → ℝ) {s : Set ℝ} (h : ∀ t∈s, v+t•x≠0) :
    ContinuousOn (fun t : ℝ ↦ mixedNormHessian p (v+t•x) u r) s := by
  let w (t : ℝ) := v+t•x
  have coord (i : Fin 3) : Continuous (fun t : ℝ ↦ w t i) := by
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact continuous_const.add (continuous_id.mul continuous_const)
  have powers : Continuous (fun t : ℝ ↦ powerSum p (w t)) := by
    exact continuous_finsetSum _ fun i _ ↦ (coord i).abs.rpow_const
      (fun _ ↦ Or.inr (by linarith only [hp]))
  have weights (i : Fin 3) : Continuous (fun t : ℝ ↦ |w t i|^(p-2)) :=
    (coord i).abs.rpow_const (fun _ ↦ Or.inr (by linarith only [hp]))
  have pairs (r : Fin 3 → ℝ) : Continuous (fun t : ℝ ↦ powerPair p (w t) r) := by
    exact continuous_finsetSum _ fun i _ ↦ ((weights i).mul (coord i)).mul continuous_const
  have quad : Continuous (fun t : ℝ ↦ mixedPowerQuad p (w t) u r) :=
    continuous_finsetSum _ fun i _ ↦ ((weights i).mul continuous_const).mul continuous_const
  have nonzero (t : ℝ) (ht : t∈s) : powerSum p (w t)≠0 :=
    (powerSum_pos (by linarith only [hp]) (h t ht)).ne'
  exact (continuousOn_const.mul (powers.continuousOn.rpow_const
    (fun t ht ↦ Or.inl (nonzero t ht)))).mul
    (quad.continuousOn.sub (((pairs u).mul (pairs r)).continuousOn.div powers.continuousOn nonzero))

/-- A norm mixed difference equals an average of the polarized Hessian
along the first step, at one intermediate point on the second step. -/
theorem lpNorm_mixed_difference_integral {p a b : ℝ} (hp : 2<p)
    (z u v : Fin 3 → ℝ) (short : lpNorm p (a•u)+lpNorm p (b•v)<lpNorm p z) :
    ∃ s ∈ Ioo (0:ℝ) 1, let x := a•u; let y := b•v
      let curvature (t : ℝ) :=
        let w := z+s•y+t•x
        normHessian p w ((1/2 : ℝ) • (u+v)) -
          normHessian p w ((1/2 : ℝ) • (u-v))
      IntervalIntegrable curvature MeasureTheory.volume 0 1 ∧
      lpNorm p (z+x+y)-lpNorm p (z+x)-lpNorm p (z+y)+lpNorm p z =
        a*b*(∫ t in (0:ℝ)..1, curvature t) := by
  let N (w : Fin 3 → ℝ) := lpNorm p w
  let x := a•u
  let y := b•v
  have hp₀ : 0<p := by linarith only [hp]
  have hp₁ : 1<p := by linarith only [hp]
  have nonzero (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      z+s•y+t•x≠0 := by
    intro eq
    have eq' : z=-(s•y+t•x) := by
      rw [add_assoc] at eq
      exact eq_neg_of_add_eq_zero_left eq
    have h := lpNorm_add hp₁.le (s•y) (t•x)
    rw [lpNorm_smul hp₀ s y, lpNorm_smul hp₀ t x, abs_of_nonneg hs.1, abs_of_nonneg ht.1] at h
    rw [eq', lpNorm_neg] at short
    linarith only [h, short, mul_le_of_le_one_left (lpNorm_nonneg p y) hs.2,
      mul_le_of_le_one_left (lpNorm_nonneg p x) ht.2]
  let F (s : ℝ) := N (z+x+s•y)-N (z+s•y)
  have derivative (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      HasDerivAt F (normSlope p (z+x+s•y) y-normSlope p (z+s•y) y) s := by
    have nz₁ : z+x+s•y≠0 := by
      have h := nonzero s hs 1 (by norm_num)
      rwa [one_smul, add_right_comm] at h
    have nz₀ : z+s•y≠0 := by
      simpa only [zero_smul, add_zero] using nonzero s hs 0 (by norm_num)
    exact (hasDerivAt_lpNorm_line hp₁ (z+x) y s nz₁).fun_sub
      (hasDerivAt_lpNorm_line hp₁ z y s nz₀)
  obtain ⟨s, hs, eq⟩ := exists_deriv_eq_slope F zero_lt_one
    (fun t ht ↦ (derivative t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (derivative t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  have hs' := Ioo_subset_Icc_self hs
  rw [(derivative s hs').deriv, sub_zero, div_one] at eq
  let W (t : ℝ) := z+s•y+t•x
  let G (t : ℝ) := normSlope p (W t) y
  have hg (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt G (mixedNormHessian p (W t) x y) t := by
    rw [uIcc_of_le zero_le_one] at ht
    exact hasDerivAt_mixedNormSlope hp (z+s•y) x y t (nonzero s hs' t ht)
  have hc : IntervalIntegrable (fun t : ℝ ↦ mixedNormHessian p (W t) x y)
      MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_mixedNormHessian_affine hp (z+s•y) x x y (nonzero s hs')
  have integrated := intervalIntegral.integral_eq_sub_of_hasDerivAt hg hc
  simp only [G, W, one_smul, zero_smul, add_zero] at integrated
  rw [add_right_comm z (s•y) x, eq] at integrated
  have continuousCurvature : ContinuousOn (fun t : ℝ ↦
      normHessian p (W t) ((1/2 : ℝ) • (u+v)) -
        normHessian p (W t) ((1/2 : ℝ) • (u-v))) (Icc (0:ℝ) 1) :=
    (continuousOn_mixedNormHessian_affine hp (z+s•y) x u v (nonzero s hs')).congr
      (fun t ht ↦ (mixed_mean_sub_difference hp (W t) u v (nonzero s hs' t ht)).symm)
  refine ⟨s,hs,continuousCurvature.intervalIntegrable_of_Icc zero_le_one,?_⟩
  change N (z+x+y)-N (z+x)-N (z+y)+N z = _
  have finish : F 1-F 0 = N (z+x+y)-N (z+x)-N (z+y)+N z := by
    simp only [F, one_smul, zero_smul, add_zero]
    ring
  rw [← finish, ← integrated, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  exact (mixedNormHessian_smul p a b (W t) u v).trans
    (congrArg (fun q : ℝ ↦ a*b*q)
      (mixed_mean_sub_difference hp (W t) u v (nonzero s hs' t ht)))

/-- A three-quarter moment lower bound on the polarized Hessian implies
nonnegative mixed difference when its average covers the curvature error. -/
theorem lpNorm_mixed_difference_of_curvature_moment {p a b C E : ℝ} (hp : 2<p)
    (ha : 0≤a) (hb : 0≤b) (hC : 0≤C) (z u v : Fin 3 → ℝ) (i : Fin 3)
    (short : lpNorm p (a•u)+lpNorm p (b•v)<lpNorm p z)
    (point : ∀ s∈Icc (0:ℝ) 1, ∀ t∈Icc (0:ℝ) 1, let w := z+s•(b•v)+t•(a•u)
      C * |w i| ^ (3/4 : ℝ) - E ≤ normHessian p w ((1/2 : ℝ) • (u+v)) -
        normHessian p w ((1/2 : ℝ) • (u-v)))
    (averaged : E ≤ C * (|(a•u) i| ^ (3/4 : ℝ) / 3)) :
    lpNorm p (z+a•u+b•v)-lpNorm p (z+a•u)-lpNorm p (z+b•v)+lpNorm p z ≥ 0 := by
  obtain ⟨s,hs,integrable,eq⟩ := lpNorm_mixed_difference_integral hp z u v short
  let r := (z+s•(b•v)) i
  let ℓ := (a•u) i
  let lower (t : ℝ) := C * |r+t*ℓ| ^ (3/4 : ℝ) - E
  have moment : Continuous (fun t : ℝ ↦ |r+t*ℓ| ^ (3/4 : ℝ)) :=
    (continuous_const.add (continuous_id.mul continuous_const)).abs.rpow_const
      (fun _ ↦ Or.inr (by norm_num))
  have lowCont : Continuous lower := (continuous_const.mul moment).sub continuous_const
  have lowInt : IntervalIntegrable lower MeasureTheory.volume 0 1 := lowCont.intervalIntegrable 0 1
  have compare := intervalIntegral.integral_mono_on zero_le_one lowInt integrable
    (fun t ht ↦ by
      simpa only [lower, r, ℓ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        point s (Ioo_subset_Icc_self hs) t ht)
  have nonnegative : 0 ≤ ∫ t in (0:ℝ)..1, lower t := by
    dsimp only [lower]
    rw [intervalIntegral.integral_sub (μ := MeasureTheory.volume) ((moment.const_mul C).intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, one_smul]
    have h := HlawkaSchatten.MiddlePrimal.affine_abs_rpow_moment_lower r ℓ
    exact sub_nonneg.mpr (averaged.trans (mul_le_mul_of_nonneg_left h hC))
  rw [eq]
  exact mul_nonneg (mul_nonneg ha hb) (nonnegative.trans compare)


end HlawkaSchatten.DiagonalConstruction
end

section
open HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem hlawkaDeficit_eq_smallPair_mixed {p K : ℝ} (x y z : Fin 3 → ℝ) :
    hlawkaDeficit p K x y z =
      (lpNorm p x+lpNorm p y-lpNorm p (x+y)+(K-1)*pairGapSum (lpNorm p) x y z)+
        (lpNorm p (x+y+z)-lpNorm p (x+z)-lpNorm p (y+z)+lpNorm p z) := by
  rw [hlawkaDeficit_eq]
  simp only [tripleGap,pairGapSum,pairGap]
  ring


/-- Nearly proportional short rows yield a stronger constraint on their pair
gap. The two positive scales can be chosen separately in each chart. -/
theorem smallPair_scaled_of_failure_quarter {p K a b : ℝ} (hp : 2<p) (ha : 0<a) (hb : 0<b)
    (x y z : Fin 3 → ℝ) (short : lpNorm p x+lpNorm p y<lpNorm p z)
    (failure : hlawkaDeficit p K x y z<0) :
    (lpNorm p x+lpNorm p y-lpNorm p (x+y)+(K-1)*pairGapSum (lpNorm p) x y z)*
        (lpNorm p z-lpNorm p x-lpNorm p y) < (p-1)*lpNorm p (a•x-b•y)^2/(4*a*b) := by
  let N : (Fin 3 → ℝ) → ℝ := lpNorm p
  let A := N z-N x-N y
  let L := (p-1)*N (a•x-b•y)^2/(4*a*b)
  have Apos : 0<A := by dsimp [A,N]; linarith only [short]
  have mixed := lpNorm_mixed_difference_lower_scaled_quarter hp ha hb z x y short
  rw [show z+x+y=x+y+z by abel,add_comm z x,add_comm z y] at mixed
  have eq : -(p-1)*N (a•x-b•y)^2/(4*a*b*A)= -(L/A) := by
    dsimp [L]
    field_simp [ha.ne',hb.ne',Apos.ne']
  have bound : -(L/A)≤N (x+y+z)-N (x+z)-N (y+z)+N z := eq ▸ mixed
  rw [hlawkaDeficit_eq_smallPair_mixed] at failure
  apply (lt_div_iff₀ Apos).1
  change N x+N y-N (x+y)+(K-1)*pairGapSum N x y z < L/A
  change _+(N (x+y+z)-N (x+z)-N (y+z)+N z)<0 at failure
  linarith only [failure,bound]




end HlawkaSchatten.MiddlePrimal
end

section
open Set MeasureTheory
open scoped Interval

namespace HlawkaDualPairQuadratic

set_option autoImplicit false






private theorem abs_power_square (p x : ℝ) : (x^2)^(p/2)=|x|^p := by
  rw [← sq_abs,← Real.rpow_two,← Real.rpow_mul (abs_nonneg x),show (2:ℝ)*(p/2)=p by ring]

theorem clarkson_two {p : ℝ} (hp : 2≤p) (u v : ℝ) :
    |u-v|^p+|u+v|^p≤(2:ℝ)^(p-1)*(|u|^p+|v|^p) := by
  have superadd := Real.add_rpow_le_rpow_add (sq_nonneg (u-v)) (sq_nonneg (u+v)) (show 1≤p/2 by linarith)
  rw [abs_power_square,abs_power_square,show (u-v)^2+(u+v)^2=2*(u^2+v^2) by ring,
    Real.mul_rpow (by norm_num) (add_nonneg (sq_nonneg u) (sq_nonneg v))] at superadd
  have conv : (u^2+v^2)^(p/2)≤(2:ℝ)^(p/2-1)*((u^2)^(p/2)+(v^2)^(p/2)) := by
    have h := NNReal.rpow_add_le_mul_rpow_add_rpow (⟨u^2,sq_nonneg u⟩ : NNReal)
      ⟨v^2,sq_nonneg v⟩ (show 1≤p/2 by linarith)
    exact_mod_cast h
  rw [abs_power_square,abs_power_square] at conv
  have h := mul_le_mul_of_nonneg_left conv (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) (p/2))
  rw [← mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ)<2),show p/2+(p/2-1)=p-1 by ring] at h
  exact superadd.trans h




end HlawkaDualPairQuadratic
end

section
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem midpoint_power_gap {p q : ℝ} (hp : 2≤p) (hpq : p≤q) (u v : Fin 3 → ℝ)
    (hu : lpNorm p u=1) (hv : lpNorm p v=1) :
    (lpNorm p (u-v)/2)^q≤p*(1-lpNorm p ((1/2:ℝ)•(u+v))) := by
  let N : (Fin 3 → ℝ) → ℝ := lpNorm p
  let d := N (u-v)/2
  let m := N ((1/2:ℝ)•(u+v))
  have hp₀ : 0<p := by linarith only [hp]
  have hp₁ : 1≤p := by linarith only [hp]
  have d₀ : 0≤d := div_nonneg (lpNorm_nonneg p _) (by norm_num)
  have m₀ : 0≤m := lpNorm_nonneg p _
  have mval : m=N (u+v)/2 := by
    dsimp [m,N]
    rw [lpNorm_smul hp₀,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    ring
  have dmax : d≤1 := by
    have tri := lpNorm_add hp₁ u (-v)
    rw [← sub_eq_add_neg,lpNorm_neg,hu,hv] at tri
    dsimp [d,N]
    linarith only [tri]
  have mmax : m≤1 := by
    have tri := lpNorm_add hp₁ u v
    rw [hu,hv] at tri
    rw [mval]
    change lpNorm p (u+v)/2≤1
    linarith only [tri]
  have sum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ HlawkaDualPairQuadratic.clarkson_two hp (u i) (v i))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at sum
  change powerSum p (u-v)+powerSum p (u+v)≤(2:ℝ)^(p-1)*(powerSum p u+powerSum p v) at sum
  simp only [powerSum_eq_lpNorm_rpow hp₀,hu,hv,Real.one_rpow] at sum
  have two : (0:ℝ)<2 := by norm_num
  rw [show (1:ℝ)+1=2 by norm_num,← Real.rpow_add_one two.ne',sub_add_cancel] at sum
  change (N (u-v))^p+(N (u+v))^p≤(2:ℝ)^p at sum
  have powers : d^p+m^p≤1 := by
    rw [mval]
    dsimp only [d]
    rw [Real.div_rpow (lpNorm_nonneg p _) two.le,Real.div_rpow (lpNorm_nonneg p _) two.le,← add_div]
    exact (div_le_one (Real.rpow_pos_of_pos two p)).2 sum
  have power : d^q≤d^p := Real.rpow_le_rpow_of_exponent_ge' d₀ dmax hp₀.le hpq
  have loss := (norm_power_loss_bounds hp m₀ mmax).2
  change d^q≤p*(1-m)
  linarith only [powers,power,loss]

private theorem two_unit_gap_of_order {p q r s : ℝ} (hp : 2≤p) (hpq : p≤q) (hr : 0≤r) (hrs : r≤s)
    (u v : Fin 3 → ℝ) (hu : lpNorm p u=1) (hv : lpNorm p v=1) :
    r*lpNorm p (u-v)^q≤((2:ℝ)^q/2)*p*(r+s-lpNorm p (r•u+s•v)) := by
  let N : (Fin 3 → ℝ) → ℝ := lpNorm p
  let m := N ((1/2:ℝ)•(u+v))
  let d := N (u-v)
  have hp₀ : 0<p := by linarith only [hp]
  have hp₁ : 1≤p := by linarith only [hp]
  have point : r•u+s•v=(2*r)•((1/2:ℝ)•(u+v))+(s-r)•v := by
    ext i
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  have triangle := lpNorm_add hp₁ ((2*r)•((1/2:ℝ)•(u+v))) ((s-r)•v)
  rw [← point,lpNorm_smul hp₀ (2*r) ((1/2:ℝ)•(u+v)),lpNorm_smul hp₀ (s-r) v,
    abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hr),abs_of_nonneg (sub_nonneg.mpr hrs),hv,
    mul_one] at triangle
  change N (r•u+s•v) ≤ 2*r*m+(s-r) at triangle
  have power := midpoint_power_gap hp hpq u v hu hv
  change (d/2)^q≤p*(1-m) at power
  rw [Real.div_rpow (lpNorm_nonneg p _) (by norm_num : (0:ℝ)≤2)] at power
  have scaled := (div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) q)).1 power
  have scaled_power := mul_le_mul_of_nonneg_left scaled hr
  have c₀ : 0≤((2:ℝ)^q/2)*p := mul_nonneg (by positivity) hp₀.le
  have scaled_tri := mul_le_mul_of_nonneg_left triangle c₀
  change r*d^q≤((2:ℝ)^q/2)*p*(r+s-N (r•u+s•v))
  nlinarith only [scaled_power,scaled_tri]

private theorem unit_pair_gap_power_le {p q r s : ℝ} (hp : 2≤p) (hpq : p≤q) (hr : 0≤r) (hs : 0≤s)
    (u v : Fin 3 → ℝ) (hu : lpNorm p u=1) (hv : lpNorm p v=1) :
    min r s*lpNorm p (u-v)^q≤((2:ℝ)^q/2)*p*(r+s-lpNorm p (r•u+s•v)) := by
  rcases le_total r s with hrs | hsr
  · rw [min_eq_left hrs]
    exact two_unit_gap_of_order hp hpq hr hrs u v hu hv
  rw [min_eq_right hsr,add_comm r s,add_comm (r•u) (s•v),
    show u-v=-(v-u) by abel,lpNorm_neg]
  exact two_unit_gap_of_order hp hpq hs hsr v u hv hu

private theorem short_pair_norm_bounds_quarter {p q K : ℝ} (hp : 2<p) (pUpper : p≤q)
    (x y z : Fin 3 → ℝ) (hx : 0<lpNorm p x) (hy : 0<lpNorm p y)
    (short : lpNorm p x+lpNorm p y<lpNorm p z) (failure : hlawkaDeficit p K x y z<0) :
    let N : (Fin 3 → ℝ) → ℝ := lpNorm p
    let a := N x
    let b := N y
    let d := N (a⁻¹•x-b⁻¹•y)
    let A := N z-a-b
    let δ := a+b-N (x+y)
    min a b*d^q≤((2:ℝ)^q/2)*p*δ ∧
      (δ+(K-1)*pairGapSum N x y z)*A<(p-1)*(a*b)*d^2/4 := by
  let N : (Fin 3 → ℝ) → ℝ := lpNorm p
  let a := N x
  let b := N y
  let u := a⁻¹•x
  let v := b⁻¹•y
  let d := N (u-v)
  let A := N z-a-b
  let δ := a+b-N (x+y)
  have hp₀ : 0<p := by linarith only [hp]
  have ha : 0<a := hx
  have hb : 0<b := hy
  have unit (s : ℝ) (w : Fin 3 → ℝ) (hs : 0<s) (hw : N w=s) :
      N (s⁻¹•w)=1 := by
    change lpNorm p (s⁻¹•w)=1
    rw [lpNorm_smul hp₀,abs_of_pos (inv_pos.mpr hs),show lpNorm p w=s from hw,inv_mul_cancel₀ hs.ne']
  have scale (s : ℝ) (w : Fin 3 → ℝ) (hs : 0<s) : s•s⁻¹•w=w := by
    rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
  have comparison := unit_pair_gap_power_le hp.le pUpper ha.le hb.le u v
    (unit a x ha rfl) (unit b y hb rfl)
  rw [show a•u=x from scale a x ha,show b•v=y from scale b y hb] at comparison
  change min a b*d^q≤((2:ℝ)^q/2)*p*δ at comparison
  have balanced : b•x-a•y=(a*b)•(u-v) := by
    simp only [u,v,smul_sub,smul_smul]
    rw [show a*b*a⁻¹=b by field_simp [ha.ne'],show a*b*b⁻¹=a by field_simp [hb.ne']]
  have balanced_norm : N (b•x-a•y)=a*b*d := by
    rw [balanced]
    change lpNorm p ((a*b)•(u-v))=a*b*d
    rw [lpNorm_smul hp₀,abs_of_pos (mul_pos ha hb)]
  have mixed := smallPair_scaled_of_failure_quarter hp hb ha x y z short failure
  change (δ+(K-1)*pairGapSum N x y z)*A<(p-1)*N (b•x-a•y)^2/(4*b*a) at mixed
  rw [balanced_norm,show (p-1)*(a*b*d)^2/(4*b*a)=(p-1)*(a*b)*d^2/4 by
    field_simp [ha.ne',hb.ne']] at mixed
  exact ⟨comparison,mixed⟩



/-- The fractional power in the convexity bound constrains short row directions
more tightly when their masses are small compared with the dominant row. -/
theorem short_pair_directions_power_bound {p K : ℝ} (hp : 2<p) (pUpper : p≤11/4) (hK : 1≤K)
    (x y z : Fin 3 → ℝ) (hx : 0<lpNorm p x) (hy : 0<lpNorm p y)
    (short : lpNorm p x+lpNorm p y<lpNorm p z) (failure : hlawkaDeficit p K x y z<0) :
    let N : (Fin 3 → ℝ) → ℝ := lpNorm p
    N ((N x)⁻¹•x-(N y)⁻¹•y)^3*(N z-N x-N y)^4 < (5*max (N x) (N y))^4 := by
  let N : (Fin 3 → ℝ) → ℝ := lpNorm p
  let a := N x
  let b := N y
  let d := N (a⁻¹•x-b⁻¹•y)
  let A := N z-a-b
  let δ := a+b-N (x+y)
  have hp₁ : 1≤p := by linarith only [hp]
  have hp₀ : 0<p := by linarith only [hp]
  have ha : 0<a := hx
  have hb : 0<b := hy
  have Apos : 0<A := by dsimp [A,a,b,N]; linarith only [short]
  have δ₀ : 0≤δ := sub_nonneg.mpr (lpNorm_add hp₁ x y)
  obtain ⟨comparison,mixed⟩ := short_pair_norm_bounds_quarter (q := 11/4) hp pUpper x y z hx hy short failure
  change min a b*d^(11/4:ℝ)≤((2:ℝ)^(11/4:ℝ)/2)*p*δ at comparison
  change (δ+(K-1)*pairGapSum N x y z)*A<(p-1)*(a*b)*d^2/4 at mixed
  have two : (2:ℝ)^(11/4:ℝ)≤8 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (by norm_num : (11/4:ℝ)≤3)
    exact h.trans (by norm_num [Real.rpow_ofNat])
  have modulus : min a b*d^(11/4:ℝ)≤4*p*δ := by
    have h := mul_le_mul_of_nonneg_right two (mul_nonneg hp₀.le δ₀)
    nlinarith only [comparison,h]
  have gain := mul_nonneg (sub_nonneg.mpr hK) (pairGapSum_nonneg hp₁ x y z)
  have deficit := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right gain) Apos.le).trans_lt mixed
  change δ*A<(p-1)*(a*b)*d^2/4 at deficit
  have d₀ : 0≤d := lpNorm_nonneg p _
  have dpos : 0<d := by
    by_contra! h
    rw [le_antisymm h d₀] at deficit
    norm_num at deficit
    exact deficit.not_ge (mul_nonneg δ₀ Apos.le)
  have prod : a*b=min a b*max a b := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab,max_eq_right hab]
    · rw [min_eq_right hba,max_eq_left hba,mul_comm a b]
  have split : d^(11/4:ℝ)=d^2*d^(3/4:ℝ) := by
    rw [← Real.rpow_natCast d 2,← Real.rpow_add dpos]
    norm_num
  have bound : min a b*d^2*(d^(3/4:ℝ)*A) < min a b*d^2*(p*(p-1)*max a b) := by
    calc
      _ = (min a b*d^(11/4:ℝ))*A := by rw [split]; ring
      _ ≤ (4*p*δ)*A := mul_le_mul_of_nonneg_right modulus Apos.le
      _ = (4*p)*(δ*A) := by ring
      _ < (4*p)*((p-1)*(a*b)*d^2/4) := mul_lt_mul_of_pos_left deficit (by positivity)
      _ = _ := by rw [prod]; ring
  have root := (mul_lt_mul_iff_of_pos_left (mul_pos (lt_min ha hb) (sq_pos_of_pos dpos))).1 bound
  have pBound : p*(p-1)≤5 := by
    have pred : 0≤p-1 := sub_nonneg.mpr hp₁
    nlinarith only [mul_le_mul_of_nonneg_right pUpper pred,pUpper]
  have strong := root.trans_le (mul_le_mul_of_nonneg_right pBound (ha.le.trans (le_max_left a b)))
  have raised := pow_lt_pow_left₀ strong (mul_nonneg (Real.rpow_nonneg d₀ _) Apos.le) (by decide : (4:ℕ)≠0)
  rw [mul_pow,← Real.rpow_natCast (d^(3/4:ℝ)) 4,← Real.rpow_mul d₀,
    show (3/4:ℝ)*(4:ℕ)=3 by norm_num,Real.rpow_ofNat] at raised
  exact raised









end HlawkaSchatten.MiddlePrimal
end

section
open Set MeasureTheory HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem close_short_directions {d A M : ℝ} (M₀ : 0 ≤ M)
    (largeA : (63/64:ℝ)≤A) (smallM : M≤1/64) (power : d^3*A^4 < (5*M)^4) : d≤1/28 := by
  by_contra! large
  have cube := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/28) large.le 3
  have fourth := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤63/64) largeA 4
  have big := mul_le_mul cube fourth (by positivity) (pow_nonneg (by linarith only [large]) 3)
  have upper := pow_le_pow_left₀ (show 0 ≤ 5*M by positivity)
    (show 5*M≤5/64 by linarith only [smallM]) 4
  have compare : (5/64:ℝ)^4 ≤ (1/28:ℝ)^3*(63/64:ℝ)^4 := by norm_num
  exact (power.trans_le (upper.trans (compare.trans big))).false

private theorem pivot_parameters {p : ℝ} (hp : 5/2 ≤ p) (hpUpper : p ≤ 11/4)
    (w u v : Fin 3 → ℝ) (j : Fin 3) (lower : (63/64:ℝ) ≤ lpNorm p w)
    (upper : lpNorm p w ≤ 65/64) (big : (3/5:ℝ) ≤ |w j|)
    (overlap : (1/8:ℝ) ≤ |u j|) (close : |u j-v j| ≤ 1/28) :
    w j ≠ 0 ∧ (1/5:ℝ) ≤ |w j|^p / powerSum p w ∧
      (5/48:ℝ) ≤ |((u j+v j)/2)/w j| ∧ (p-1)/lpNorm p w^(p-1) ≤ 11/6 := by
  let n := lpNorm p w
  let r := |w j|/n
  have hp₀ : 0 < p := by linarith only [hp]
  have hp₁ : 1 ≤ p := by linarith only [hp]
  have hp₃ : p ≤ 3 := by linarith only [hpUpper]
  have n₀ : 0 < n := (by norm_num : (0:ℝ)<63/64).trans_le lower
  have w₀ : 0 < |w j| := (by norm_num : (0:ℝ)<3/5).trans_le big
  have coord : |w j| ≤ n := by simpa only [Real.norm_eq_abs] using norm_apply_le_lpNorm hp₁ w j
  have r₀ : 0 < r := div_pos w₀ n₀
  have r₁ : r ≤ 1 := (div_le_one n₀).2 coord
  have rmin : (192/325:ℝ) ≤ r := by
    apply (le_div_iff₀ n₀).2
    linarith only [big,upper]
  have mass : (1/5:ℝ) ≤ |w j|^p / powerSum p w := by
    rw [powerSum_eq_lpNorm_rpow hp₀, ← Real.div_rpow (abs_nonneg _) (lpNorm_nonneg p w)]
    change (1/5:ℝ) ≤ r^p
    calc
      _ ≤ (192/325:ℝ)^3 := by norm_num
      _ ≤ r^3 := pow_le_pow_left₀ (by norm_num) rmin 3
      _ = r^(3:ℝ) := (Real.rpow_natCast r 3).symm
      _ ≤ r^p := Real.rpow_le_rpow_of_exponent_ge r₀ r₁ hp₃
  have ratio : (5/48:ℝ) ≤ |((u j+v j)/2)/w j| := by
    have h := abs_add_le ((u j+v j)/2) ((u j-v j)/2)
    rw [show (u j+v j)/2+(u j-v j)/2=u j by ring,abs_div (u j-v j),
      abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    rw [abs_div]
    apply (le_div_iff₀ w₀).2
    linarith only [h,overlap,close,coord,upper]
  have power : (63/64:ℝ)^2 ≤ n^(p-1) := by
    calc
      _ = (63/64:ℝ)^(2:ℝ) := (Real.rpow_natCast _ 2).symm
      _ ≤ (63/64:ℝ)^(p-1) := Real.rpow_le_rpow_of_exponent_ge
        (by norm_num) (by norm_num) (by linarith only [hp₃])
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) lower (by linarith only [hp])
  have scale : (p-1)/n^(p-1) ≤ 11/6 := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos n₀ _)).2
    linarith only [power,hpUpper]
  exact ⟨abs_pos.mp w₀,mass,ratio,scale⟩

/-- A normalized dominant row and two sufficiently short rows with a
substantial shared pivot cannot violate Hlawka's inequality. -/
theorem short_pair_overlap_nonnegative {p K : ℝ} (hp : 5/2 ≤ p) (hpUpper : p ≤ 11/4)
    (hK : 1 ≤ K) (x y z : Fin 3 → ℝ) (hx : 0 < lpNorm p x) (hy : 0 < lpNorm p y)
    (hz : lpNorm p z = 1) (small : lpNorm p x+lpNorm p y ≤ 1/64)
    (j : Fin 3) (hbig : (5/8:ℝ) ≤ |z j|)
    (overlap : (1/8:ℝ) ≤ |((lpNorm p x)⁻¹•x) j|) : 0 ≤ hlawkaDeficit p K x y z := by
  by_contra! failure
  let N : (Fin 3 → ℝ) → ℝ := lpNorm p
  let a := N x
  let b := N y
  let S := a+b
  let u := a⁻¹•x
  let v := b⁻¹•y
  let W := ∑ i, (|u i|+|v i|)^(p-2)*(u i-v i)^2
  have W₀ : 0 ≤ W := Finset.sum_nonneg (fun i _ => by positivity)
  have hp₂ : 2 < p := by linarith only [hp]
  have hp₁ : 1 ≤ p := by linarith only [hp]
  have hp₀ : 0 < p := by linarith only [hp]
  have hp₃ : p ≤ 3 := by linarith only [hpUpper]
  have ha : 0 < a := hx
  have hb : 0 < b := hy
  have S₀ : 0 < S := add_pos ha hb
  change S ≤ 1/64 at small
  have short : S < N z := by change N z = 1 at hz; linarith only [small,hz]
  have aScale : a•u=x := by dsimp [u]; rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  have bScale : b•v=y := by dsimp [v]; rw [smul_smul,mul_inv_cancel₀ hb.ne',one_smul]
  have hu : N u = 1 := by
    change lpNorm p (a⁻¹•x)=1
    rw [lpNorm_smul hp₀,abs_of_pos (inv_pos.mpr ha),show lpNorm p x=a from rfl,inv_mul_cancel₀ ha.ne']
  have hv : N v = 1 := by
    change lpNorm p (b⁻¹•y)=1
    rw [lpNorm_smul hp₀,abs_of_pos (inv_pos.mpr hb),show lpNorm p y=b from rfl,inv_mul_cancel₀ hb.ne']
  let M := max a b
  let A := N z-a-b
  let d := N (u-v)
  have M₀ : 0 ≤ M := ha.le.trans (le_max_left _ _)
  have maxBound : M ≤ S := max_le (by dsimp [S]; linarith only [hb]) (by dsimp [S]; linarith only [ha])
  have A_min : (63/64:ℝ)≤A := by change N z=1 at hz; dsimp [A]; linarith only [small,hz]
  have power : d^3*A^4 < (5*M)^4 :=
    short_pair_directions_power_bound hp₂ hpUpper hK x y z hx hy short failure
  have dmax : d ≤ 1/28 := close_short_directions M₀ A_min (maxBound.trans small) power
  have close_j : |u j-v j| ≤ 1/28 := by
    have bound := norm_apply_le_lpNorm hp₁ (u-v) j
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using bound.trans dmax
  have wBound (s t : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
      let w := z+s•y+t•x
      (63/64:ℝ)≤N w ∧ N w≤65/64 ∧ (3/5:ℝ)≤|w j| := by
    let w := z+s•y+t•x
    have near : N (w-z) ≤ S := by
      have triangle := lpNorm_add hp₁ (s•y) (t•x)
      rw [lpNorm_smul hp₀,lpNorm_smul hp₀,abs_of_nonneg hs.1,abs_of_nonneg ht.1] at triangle
      change N (s•y+t•x) ≤ s*b+t*a at triangle
      change N (w-z) ≤ S
      rw [show w-z=s•y+t•x by dsimp [w]; abel]
      have sy := mul_le_of_le_one_left hb.le hs.2
      have tx := mul_le_of_le_one_left ha.le ht.2
      exact triangle.trans (by dsimp [S]; linarith only [sy,tx])
    have upper := lpNorm_add hp₁ (w-z) z
    have lower := lpNorm_add hp₁ (z-w) w
    rw [sub_add_cancel] at upper lower
    rw [show z-w=-(w-z) by abel,lpNorm_neg] at lower
    have shift : |w j-z j|≤S := by
      have h := norm_apply_le_lpNorm hp₁ (w-z) j
      simpa only [Pi.sub_apply,Real.norm_eq_abs] using h.trans near
    have coord := abs_add_le (z j-w j) (w j)
    rw [sub_add_cancel, abs_sub_comm (z j) (w j)] at coord
    change N z=1 at hz
    exact ⟨by linarith only [lower,near,hz,small],by linarith only [upper,near,hz,small],
      by linarith only [coord,shift,hbig,small]⟩
  have mixedShort : N (a•u)+N (b•v)<N z := by rw [aScale,bScale]; exact short
  obtain ⟨s,hs,integrable,eq⟩ := lpNorm_mixed_difference_integral hp₂ z u v mixedShort
  have constInt : IntervalIntegrable (fun _ : ℝ => -((11/3)*W)) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have integral := intervalIntegral.integral_mono_on zero_le_one constInt integrable (fun t ht => by
    obtain ⟨lower,upper,big⟩ := wBound s t (Ioo_subset_Icc_self hs) ht
    let w := z+s•y+t•x
    obtain ⟨hwj,mass,ratio,scale⟩ := pivot_parameters hp hpUpper w u v j lower upper big overlap close_j
    have curvature := pivot_weighted_curvature hp₂ hpUpper w u v j hwj mass ratio scale
    dsimp only at ⊢
    rw [aScale,bScale]
    change -((11/3)*W) ≤ normHessian p w ((1/2:ℝ)•(u+v))-normHessian p w ((1/2:ℝ)•(u-v))
    linarith only [curvature])
  rw [intervalIntegral.integral_const,sub_zero,one_smul] at integral
  simp only [aScale,bScale] at eq integral
  have mixed : -(a*b*((11/3)*W)) ≤ N (z+x+y)-N (z+x)-N (z+y)+N z := by
    have scaled := mul_le_mul_of_nonneg_left integral (mul_nonneg ha.le hb.le)
    nlinarith only [scaled,eq]
  have gap := weighted_short_pair_cubic_gap hp hp₃ ha hb u v hu hv
  rw [aScale,bScale] at gap
  change a*b/(8*S)*W ≤ a+b-N (x+y) at gap
  have coeff : (11/3:ℝ) ≤ 1/(8*S) := by
    apply (le_div_iff₀ (by positivity : 0<8*S)).2
    linarith only [small]
  have pay := mul_le_mul_of_nonneg_right coeff (mul_nonneg (mul_nonneg ha.le hb.le) W₀)
  rw [show 1/(8*S)*(a*b*W)=a*b/(8*S)*W by ring] at pay
  have gain := mul_nonneg (sub_nonneg.mpr hK) (pairGapSum_nonneg hp₁ x y z)
  rw [hlawkaDeficit_eq_smallPair_mixed,show x+y+z=z+x+y by abel,add_comm x z,add_comm y z] at failure
  change (a+b-N (x+y)+(K-1)*pairGapSum N x y z)+
    (N (z+x+y)-N (z+x)-N (z+y)+N z)<0 at failure
  nlinarith only [failure, mixed, gap, pay, gain]


end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.HessianCertificate
open Set

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem normHessian_normalized_cross_lower {p : ℝ} (hp : 2<p)
    (w g : Fin 3 → ℝ) (hw : w≠0) (i j : Fin 3) (different : i≠j) :
    let n := lpNorm p w
    let W (k : Fin 3) := w k/n
    (p-1)/n * (|W i|^(p-2)*|W j|^(p-2)*(g i*W j-g j*W i)^2) ≤ normHessian p w g := by
  let n := lpNorm p w
  let W (k : Fin 3) := w k/n
  have hp₀ : 0<p := by linarith only [hp]
  have npos : 0<n := lpNorm_pos hp₀ hw
  have eq (k : Fin 3) : w k=n*W k := by
    dsimp only [W]
    field_simp [npos.ne']
  have absEq (k : Fin 3) : |w k|=n*|W k| := by
    conv_lhs => rw [eq k, abs_mul, abs_of_pos npos]
  have cross_nonneg (k l : Fin 3) : 0≤crossSquare p w g k l := by
    unfold crossSquare
    positivity
  have cross_comm (k l : Fin 3) : crossSquare p w g k l=crossSquare p w g l k := by
    unfold crossSquare
    ring
  have term : crossSquare p w g i j≤crossSum p w g := by
    fin_cases i <;> fin_cases j <;> try contradiction
    all_goals
      first
      | change crossSquare p w g 0 1≤_
      | change crossSquare p w g 0 2≤_
      | change crossSquare p w g 1 0≤_; rw [cross_comm (1:Fin 3) 0]
      | change crossSquare p w g 1 2≤_
      | change crossSquare p w g 2 0≤_; rw [cross_comm (2:Fin 3) 0]
      | change crossSquare p w g 2 1≤_; rw [cross_comm (2:Fin 3) 1]
      rw [crossSum]
      linarith only [cross_nonneg 0 1, cross_nonneg 0 2, cross_nonneg 1 2]
  have denominator : powerSum p w ^ (2-1/p)=n^(p-2)*n^(p-2)*n^2*n := by
    rw [powerSum_eq_lpNorm_rpow hp₀, ← Real.rpow_mul npos.le]
    calc
      _ = n^(p-2+(p-2)+2+1) := by congr 1; field_simp [hp₀.ne']; ring
      _ = _ := by simp only [Real.rpow_add npos, Real.rpow_one, Real.rpow_two]
  have scaled :
      (p-1)*(crossSquare p w g i j / powerSum p w ^ (2-1/p)) =
        (p-1)/n * (|W i|^(p-2)*|W j|^(p-2)*(g i*W j-g j*W i)^2) := by
    have det : w i*g j-w j*g i = -(n*(g i*W j-g j*W i)) := by
      conv_lhs => rw [eq i, eq j]
      ring
    rw [crossSquare, denominator, absEq i, absEq j,
      Real.mul_rpow npos.le (abs_nonneg (W i)), Real.mul_rpow npos.le (abs_nonneg (W j)), det]
    field_simp [npos.ne', (Real.rpow_pos_of_pos npos (p-2)).ne']
  change (p-1)/n * (|W i|^(p-2)*|W j|^(p-2)*(g i*W j-g j*W i)^2)≤_
  rw [← scaled, normHessian_cross hp w g hw]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right term (Real.rpow_nonneg (powerSum_nonneg p w) _))
    (by linarith only [hp])

private theorem normHessian_three_quarter_lower {p : ℝ} (hp : 2<p) (upper : p≤271/100)
    (w g : Fin 3 → ℝ) (hw : w≠0) (i j : Fin 3) (different : i≠j)
    (normUpper : lpNorm p w≤65/64) (pivot : 5/8≤|w j/lpNorm p w|)
    (det : 1/4≤|g i*(w j/lpNorm p w)-g j*(w i/lpNorm p w)|) :
    (p-1)*(5/128)*(64/65)^2*|w i|^(3/4 : ℝ)≤normHessian p w g := by
  let n := lpNorm p w
  let W (k : Fin 3) := w k/n
  have hp₀ : 0<p := by linarith only [hp]
  have hp₁ : 1≤p := by linarith only [hp]
  have pSub : 0≤p-2 := by linarith only [hp]
  have npos : 0<n := lpNorm_pos hp₀ hw
  have nInv : (64/65 : ℝ)≤n⁻¹ := calc
    _ = 1/(65/64 : ℝ) := by norm_num
    _ ≤ 1/n := one_div_le_one_div_of_le npos normUpper
    _ = _ := one_div n
  have coord (k : Fin 3) : |W k|≤1 := by
    change |w k/n|≤1
    rw [abs_div, abs_of_pos npos]
    exact (div_le_one npos).2 (by simpa only [Real.norm_eq_abs] using norm_apply_le_lpNorm hp₁ w k)
  have wi : (64/65 : ℝ) * |w i| ≤ |W i| := by
    change (64/65)*|w i|≤|w i/n|
    rw [abs_div, abs_of_pos npos]
    exact (mul_le_mul_of_nonneg_right nInv (abs_nonneg (w i))).trans_eq (by ring)
  have wipow : (64/65 : ℝ)*|w i|^(3/4 : ℝ)≤|W i|^(p-2) := calc
    _ ≤ (64/65 : ℝ)^(3/4 : ℝ)*|w i|^(3/4 : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (abs_nonneg _) _)
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_ge' (x := (64/65 : ℝ)) (y := 1) (z := 3/4)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    _ = ((64/65 : ℝ)*|w i|)^(3/4 : ℝ) :=
      (Real.mul_rpow (by norm_num) (abs_nonneg _)).symm
    _ ≤ |W i|^(3/4 : ℝ) := Real.rpow_le_rpow (by positivity) wi (by norm_num)
    _ ≤ |W i|^(p-2) := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) (coord i) pSub
      (by linarith only [upper])
  have wjpow : (5/8 : ℝ)≤|W j|^(p-2) := pivot.trans (by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge' (y := 1) (abs_nonneg (W j)) (coord j) pSub
        (by linarith only [upper])))
  have detSq : (1/16 : ℝ)≤(g i*W j-g j*W i)^2 := by
    change (1/4:ℝ)≤|g i*W j-g j*W i| at det
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4) det 2
    simpa only [sq_abs, show (1/4 : ℝ)^2 = 1/16 by norm_num] using h
  have product :
      (64/65 : ℝ)*|w i|^(3/4 : ℝ)*(5/8)*(1/16) ≤
        |W i|^(p-2)*|W j|^(p-2)*(g i*W j-g j*W i)^2 := by
    gcongr
  calc
    _ = (p-1)*(64/65)*((64/65)*|w i|^(3/4 : ℝ)*(5/8)*(1/16)) := by ring
    _ ≤ (p-1)/n * (|W i|^(p-2)*|W j|^(p-2)*(g i*W j-g j*W i)^2) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul (mul_le_mul_of_nonneg_left nInv (by linarith only [hp])) product
        (by positivity) (by positivity)
    _ ≤ _ := normHessian_normalized_cross_lower hp w g hw i j different

private theorem short_pair_direction_error {D M A : ℝ} (d₀ : 0≤D) (m₀ : 0≤M)
    (mCap : M≤1/64) (aFloor : 63/64≤A) (direction : D^3*A^4<(5*M)^4) :
    D≤1/28 ∧ D^2/(4*A)≤M^(3/4 : ℝ)/128 := by
  have a₀ : 0<A := (by norm_num : (0:ℝ)<63/64).trans_le aFloor
  have scaled : 5*M/A≤(320/63)*M := by
    apply (div_le_iff₀ a₀).2
    nlinarith only [mul_le_mul_of_nonneg_left aFloor (show 0≤(320/63 : ℝ)*M by positivity)]
  have h : D^3≤((320/63)*M)^4 := by
    calc
      D^3 ≤ (5*M/A)^4 := by rw [div_pow]; exact (le_div_iff₀ (by positivity)).2 direction.le
      _ ≤ _ := pow_le_pow_left₀ (by positivity) scaled 4
  have one : D≤1/28 := by
    by_contra! fail
    have compare := pow_lt_pow_left₀ fail (by norm_num : (0:ℝ)≤1/28) (by decide : (3:ℕ)≠0)
    have cap : ((320/63 : ℝ)*M)^4≤(5/63)^4 := by
      apply pow_le_pow_left₀ (by positivity) _ 4
      linarith only [mCap]
    exact (compare.trans_le (h.trans cap)).not_ge (by norm_num)
  constructor
  · exact one
  by_contra! fail
  have fail12 := pow_lt_pow_left₀ fail (by positivity) (by decide : (12:ℕ)≠0)
  have d24 := pow_le_pow_left₀ (pow_nonneg d₀ 3) h 8
  rw [← pow_mul, ← pow_mul] at d24
  norm_num at d24
  have right12 : (M^(3/4 : ℝ)/128)^12=M^9*(1/128)^12 := by
    rw [div_pow, ← Real.rpow_natCast (M^(3/4 : ℝ)) 12, ← Real.rpow_mul m₀, div_eq_mul_inv,
      one_div, inv_pow]
    norm_num [Real.rpow_ofNat]
  have m32 : M^32≤M^9*(1/64)^23 := by
    rw [show (32:ℕ)=9+23 by decide, pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ m₀ mCap 23) (pow_nonneg m₀ 9)
  have factor : (1:ℝ)/(4*A)≤16/63 := (div_le_iff₀ (by positivity)).2 (by linarith only [aFloor])
  have cap : (D^2/(4*A))^12≤M^9*(1/128)^12 := calc
    _ = D^24*(1/(4*A))^12 := by ring
    _ ≤ ((320/63)*M)^32*(16/63)^12 := by
      exact mul_le_mul d24 (pow_le_pow_left₀ (by positivity) factor 12) (by positivity) (by positivity)
    _ = M^32*((320/63)^32*(16/63)^12) := by rw [mul_pow]; ring
    _ ≤ M^9*((320/63)^32*(1/64)^23*(16/63)^12) := by
      rw [show M^9*((320/63)^32*(1/64)^23*(16/63)^12)=
        (M^9*(1/64)^23)*((320/63)^32*(16/63)^12) by ring]
      exact mul_le_mul_of_nonneg_right m32 (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by norm_num) (pow_nonneg m₀ _)
  exact (fail12.trans_le cap).not_ge right12.ge

theorem activation_two_thirds_power {p : ℝ}
    (lower : Real.log 3/Real.log (3/2)≤p) : (2/3 : ℝ)^p≤1/3 := by
  have hl : 0<Real.log (3/2) := Real.log_pos (by norm_num)
  have le := (div_le_iff₀ hl).mp lower
  have logA : Real.log (2/3) = -Real.log (3/2) := by
    rw [show (2/3 : ℝ)=(3/2)⁻¹ by norm_num, Real.log_inv]
  have logB : Real.log (1/3) = -Real.log 3 := by
    rw [show (1/3 : ℝ)=3⁻¹ by norm_num, Real.log_inv]
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2/3), ← Real.exp_log (by norm_num : (0:ℝ)<1/3),
    logA, logB]
  exact Real.exp_le_exp.mpr (by linarith only [le])

theorem large_coord_of_unit {p : ℝ} (hp : 0<p)
    (threshold : (2/3 : ℝ)^p ≤ 1/3) (u : Fin 3 → ℝ) (unit : lpNorm p u=1) :
    ∃ i : Fin 3, 2/3≤|u i| := by
  by_contra! h
  have each (i : Fin 3) : |u i|^p < 1/3 :=
    (Real.rpow_lt_rpow (abs_nonneg _) (h i) hp).trans_le threshold
  have powers := powerSum_eq_lpNorm_rpow hp u
  rw [unit, Real.one_rpow] at powers
  simp only [powerSum, Fin.sum_univ_three] at powers
  linarith only [powers, each 0, each 1, each 2]

/-- Uniform small-pair exclusion when a dominant coordinate of the long
row is small in at least one of the short rows' unit directions. -/
theorem hlawka_short_pair_small_pivot_normalized {p K a b : ℝ} (hp : 2<p) (upper : p≤271/100)
    (threshold : (2/3 : ℝ)^p ≤ 1/3) (hK : 1≤K) (ha : 0<a) (hb : 0<b)
    (ordered : b≤a) (mass : a+b≤1/64) (z u v : Fin 3 → ℝ)
    (uz : lpNorm p z=1) (uu : lpNorm p u=1) (uv : lpNorm p v=1)
    (j : Fin 3) (pivot : 2/3≤|z j|) (small : min |u j| |v j|≤1/8) :
    0≤hlawkaDeficit p K (a•u) (b•v) z := by
  let N (w : Fin 3 → ℝ) := lpNorm p w
  let x := a•u
  let y := b•v
  let A := 1-a-b
  let D := N (u-v)
  let g := (1/2 : ℝ) • (u+v)
  let e := (1/2 : ℝ) • (u-v)
  let C := (p-1)*(5/128)*(64/65)^2
  let E := (p-1)*D^2/(4*A)
  have hp₀ : 0<p := by linarith only [hp]
  have hp₁ : 1≤p := by linarith only [hp]
  have hak : 0≤a := ha.le
  have hbk : 0≤b := hb.le
  have nx : N x=a := by simp only [N, x, lpNorm_smul hp₀, abs_of_pos ha, uu, mul_one]
  have ny : N y=b := by simp only [N, y, lpNorm_smul hp₀, abs_of_pos hb, uv, mul_one]
  have short : N x+N y<N z := by rw [nx, ny]; change a+b<lpNorm p z; linarith only [mass, uz]
  have amin : 63/64≤A := by dsimp only [A]; linarith only [mass]
  have apos : 0<A := (by norm_num : (0:ℝ)<63/64).trans_le amin
  by_contra! failure
  change hlawkaDeficit p K x y z<0 at failure
  have xPos : 0<N x := nx.symm ▸ ha
  have yPos : 0<N y := ny.symm ▸ hb
  have dir := short_pair_directions_power_bound hp (upper.trans (by norm_num)) hK
    x y z xPos yPos short failure
  change N ((N x)⁻¹•x-(N y)⁻¹•y)^3*(N z-N x-N y)^4 <
    (5*max (N x) (N y))^4 at dir
  have asU : a⁻¹ • x = u := by rw [show x=a•u from rfl, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  have asV : b⁻¹ • y = v := by rw [show y=b•v from rfl, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
  rw [nx, ny, asU, asV, max_eq_left ordered, show N z=1 from uz] at dir
  obtain ⟨boundD, edBound⟩ := short_pair_direction_error (lpNorm_nonneg p _) ha.le
    (by linarith only [mass, hb]) amin dir
  obtain ⟨i, big⟩ := large_coord_of_unit hp₀ threshold u uu
  have dv (k : Fin 3) : |u k-v k|≤D := by
    simpa only [D, N, Pi.sub_apply, Real.norm_eq_abs] using norm_apply_le_lpNorm hp₁ (u-v) k
  have ug (k : Fin 3) : |g k-u k|≤D/2 := by
    have he : g k-u k=(v k-u k)/2 := by simp only [g, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    rw [he, abs_div, abs_of_nonneg (by norm_num : (0:ℝ)≤2), abs_sub_comm]
    exact div_le_div_of_nonneg_right (dv k) (by norm_num)
  have vg (k : Fin 3) : |g k-v k|≤D/2 := by
    have he : g k-v k=(u k-v k)/2 := by simp only [g, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    rw [he, abs_div, abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact div_le_div_of_nonneg_right (dv k) (by norm_num)
  have ju : |u j|≤1/8+D := by
    rcases le_total |u j| |v j| with hu | hv
    · rw [min_eq_left hu] at small
      linarith only [small, lpNorm_nonneg p (u-v), show 0≤D from lpNorm_nonneg p _]
    · rw [min_eq_right hv] at small
      linarith only [small, dv j, abs_sub_abs_le_abs_sub (u j) (v j)]
  have separate : i≠j := by
    intro eq
    rw [eq] at big
    linarith only [big, ju, boundD]
  have gi : (109/168 : ℝ)≤|g i| := by
    have h := abs_sub_abs_le_abs_sub (u i) (g i)
    rw [abs_sub_comm] at h
    linarith only [big, ug i, boundD, h]
  have gj : |g j|≤1/7 := by
    rcases le_total |u j| |v j| with hu | hv
    · rw [min_eq_left hu] at small
      linarith only [small, boundD, ug j, abs_sub_abs_le_abs_sub (g j) (u j)]
    · rw [min_eq_right hv] at small
      linarith only [small, boundD, vg j, abs_sub_abs_le_abs_sub (g j) (v j)]
  have curvature (r : ℝ) (hr : r∈Icc (0:ℝ) 1) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      let w := z+r•y+s•x
      C*|w i|^(3/4 : ℝ)-E≤normHessian p w g-normHessian p w e := by
    let w := z+r•y+s•x
    let n := N w
    let W (k : Fin 3) := w k/n
    have near : N (w-z)≤a+b := by
      have step := lpNorm_add hp₁ (r•y) (s•x)
      rw [lpNorm_smul hp₀ r y, lpNorm_smul hp₀ s x, abs_of_nonneg hr.1, abs_of_nonneg hs.1] at step
      change N (r•y+s•x)≤r*N y+s*N x at step
      rw [ny, nx] at step
      rw [show w-z=r•y+s•x by dsimp only [w]; abel]
      linarith only [step, mul_le_of_le_one_left hb.le hr.2, mul_le_of_le_one_left ha.le hs.2]
    have triLower := lpNorm_add hp₁ w (-(w-z))
    rw [show w+ -(w-z)=z by abel, lpNorm_neg, uz] at triLower
    have triUpper := lpNorm_add hp₁ (w-z) z
    rw [sub_add_cancel, uz] at triUpper
    have nzLower : A≤n := by dsimp only [A, n]; linarith only [near, triLower]
    have nzUpper : n≤65/64 := by dsimp only [n]; linarith only [near, triUpper, mass]
    have nz : 0<n := apos.trans_le nzLower
    have hw : w≠0 := by
      intro eq
      simp only [n, N, eq, lpNorm_zero hp₀, lt_irrefl] at nz
    have pivotNear : |w j-z j|≤a+b := by
      exact (by simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_apply_le_lpNorm hp₁ (w-z) j :
        |w j-z j|≤N (w-z)).trans near
    have wj : (5/8 : ℝ)≤|W j| := by
      change (5/8 : ℝ)≤|w j/n|
      rw [abs_div, abs_of_pos nz]
      apply (le_div_iff₀ nz).2
      have upperDiff := abs_sub_abs_le_abs_sub (z j) (w j)
      rw [abs_sub_comm] at upperDiff
      linarith only [upperDiff, pivotNear, pivot, mass, nzUpper]
    have wi : |W i|≤1 := by
      change |w i/n|≤1
      rw [abs_div, abs_of_pos nz]
      exact (div_le_one nz).2 (by simpa only [Real.norm_eq_abs] using norm_apply_le_lpNorm hp₁ w i)
    have det : (1/4 : ℝ)≤|g i*W j-g j*W i| := by
      have tri := abs_sub_abs_le_abs_sub (g i*W j) (g j*W i)
      rw [abs_mul, abs_mul] at tri
      have large := mul_le_mul gi wj (by norm_num : (0:ℝ)≤5/8) (abs_nonneg (g i))
      have small := mul_le_mul gj wi (abs_nonneg _) (by norm_num : (0:ℝ)≤1/7)
      linarith only [tri, large, small]
    have gbound := normHessian_three_quarter_lower hp upper w g hw i j separate nzUpper wj det
    have ne : N e = D/2 := by
      simp only [N, e, D, lpNorm_smul hp₀, abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
      ring
    have ebound := normHessian_le_norm_sq_div hp w e hw
    change normHessian p w e≤(p-1)*N e^2/n at ebound
    rw [ne] at ebound
    have uniform : normHessian p w e≤E := ebound.trans (by
      have numerator : 0≤(p-1)*D^2/4 := by positivity
      calc
        _ = ((p-1)*D^2/4)/n := by ring
        _ ≤ ((p-1)*D^2/4)/A := div_le_div_of_nonneg_left numerator apos nzLower
        _ = E := by dsimp only [E]; ring)
    exact sub_le_sub gbound uniform
  have cpos : 0≤C := by dsimp only [C]; positivity
  have gain : (5/8 : ℝ) * a^(3/4 : ℝ) ≤ |x i| ^ (3/4 : ℝ) := by
    have h : (5/8 : ℝ) ≤ |u i|^(3/4 : ℝ) := by
      have first : (5/8 : ℝ)≤(5/8 : ℝ)^(3/4 : ℝ) := by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_ge' (x := (5/8 : ℝ)) (y := 1) (z := 3/4)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      exact first.trans (Real.rpow_le_rpow (by norm_num) (by linarith only [big]) (by norm_num))
    rw [show x i=a*u i from rfl, abs_mul, abs_of_pos ha, Real.mul_rpow ha.le (abs_nonneg _)]
    simpa only [mul_comm (5/8 : ℝ) _] using
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ha.le _)
  have avg : E≤C*(|x i|^(3/4 : ℝ)/3) := calc
    _ = (p-1)*(D^2/(4*A)) := by dsimp only [E]; ring
    _ ≤ (p-1)*(a^(3/4 : ℝ)/128) := mul_le_mul_of_nonneg_left edBound (by linarith only [hp])
    _ ≤ (p-1)*((5/128)*(64/65)^2*((5/8)*a^(3/4 : ℝ)/3)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hp])
      nlinarith only [mul_le_mul_of_nonneg_right
        (show (1/128 : ℝ)≤(5/128)*(64/65)^2*(5/8)/3 by norm_num)
        (Real.rpow_nonneg ha.le (3/4 : ℝ))]
    _ = C*((5/8)*a^(3/4 : ℝ)/3) := by dsimp only [C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right gain (by norm_num)) cpos
  have mixed := lpNorm_mixed_difference_of_curvature_moment hp ha.le hb.le cpos z u v i short curvature avg
  change 0≤lpNorm p (z+x+y)-lpNorm p (z+x)-lpNorm p (z+y)+lpNorm p z at mixed
  rw [show z+x+y=x+y+z by abel, add_comm z x, add_comm z y] at mixed
  rw [hlawkaDeficit_eq_smallPair_mixed] at failure
  have penalty := mul_nonneg (sub_nonneg.mpr hK) (pairGapSum_nonneg hp₁ x y z)
  have triangle := lpNorm_add hp₁ x y
  linarith only [failure, mixed, penalty, triangle]


end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalFailureBundle

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem activation_large_enough {p : ℝ} (threshold : (2/3:ℝ)^p ≤ 1/3) : 5/2 ≤ p := by
  by_contra! small
  have above : (1/3:ℝ) < (2/3:ℝ)^(5/2:ℝ) := by
    have h : ((2/3:ℝ)^(5/2:ℝ))^2 = (2/3:ℝ)^5 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0:ℝ)≤2/3)]
      norm_num [Real.rpow_natCast]
    by_contra! le
    have powers := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2/3) _) le 2
    rw [h] at powers
    norm_num at powers
  have mono := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<2/3)
    (by norm_num : (2/3:ℝ)≤1) small.le
  exact (above.trans_le (mono.trans threshold)).false

private theorem activation_short_pair_ordered {p K : ℝ}
    (threshold : (2/3:ℝ)^p ≤ 1/3) (hpU : p ≤ 271/100) (hK : 1 ≤ K)
    (x y z : Fin 3 → ℝ) (ordered : lpNorm p y ≤ lpNorm p x)
    (small : lpNorm p x+lpNorm p y ≤ lpNorm p z/64) : 0 ≤ hlawkaDeficit p K x y z := by
  by_contra! failure
  let N : (Fin 3 → ℝ) → ℝ := lpNorm p
  have hp := activation_large_enough threshold
  have hp₀ : 0 < p := by linarith only [hp]
  have hp₁ : 1 ≤ p := by linarith only [hp]
  have hp₂ : 2 < p := by linarith only [hp]
  obtain ⟨xn,yn,zn⟩ := Failure.failure_ne_zero hp₁ hK x y z failure
  have nz := lpNorm_pos hp₀ zn
  let c := (N z)⁻¹
  let X := c•x
  let Y := c•y
  let Z := c•z
  have c₀ : 0 < c := inv_pos.mpr nz
  have scale (v : Fin 3 → ℝ) : N (c•v) = c*N v := by
    change lpNorm p (c•v) = c*lpNorm p v
    rw [lpNorm_smul hp₀,abs_of_pos c₀]
  have a₀ : 0 < N X := by change 0<N (c•x); rw [scale]; exact mul_pos c₀ (lpNorm_pos hp₀ xn)
  have b₀ : 0 < N Y := by change 0<N (c•y); rw [scale]; exact mul_pos c₀ (lpNorm_pos hp₀ yn)
  have unit : N Z = 1 := by change N (c•z)=1; rw [scale]; exact inv_mul_cancel₀ nz.ne'
  have small' : N X+N Y ≤ 1/64 := by
    change N (c•x)+N (c•y) ≤ 1/64
    rw [scale,scale,← mul_add]
    calc
      _ ≤ c*(N z/64) := mul_le_mul_of_nonneg_left small c₀.le
      _ = _ := by rw [← mul_div_assoc,show c*N z=1 from inv_mul_cancel₀ nz.ne']
  have ordered' : N Y ≤ N X := by
    change N (c•y)≤N (c•x)
    rw [scale,scale]
    exact mul_le_mul_of_nonneg_left ordered c₀.le
  obtain ⟨j,pivot⟩ := large_coord_of_unit hp₀ threshold Z unit
  let a := N X
  let b := N Y
  let u := a⁻¹•X
  let v := b⁻¹•Y
  have nonnegative : 0 ≤ hlawkaDeficit p K X Y Z := by
    by_cases h : (1/8:ℝ) ≤ |u j|
    · exact short_pair_overlap_nonnegative hp (hpU.trans (by norm_num)) hK X Y Z a₀ b₀ unit small'
        j ((by norm_num : (5/8:ℝ)≤2/3).trans pivot) h
    · have uu : N u = 1 := by
        change lpNorm p (a⁻¹•X)=1
        rw [lpNorm_smul hp₀,abs_of_pos (inv_pos.mpr a₀),show lpNorm p X=a from rfl,inv_mul_cancel₀ a₀.ne']
      have uv : N v = 1 := by
        change lpNorm p (b⁻¹•Y)=1
        rw [lpNorm_smul hp₀,abs_of_pos (inv_pos.mpr b₀),show lpNorm p Y=b from rfl,inv_mul_cancel₀ b₀.ne']
      have low := (min_le_left |u j| |v j|).trans (le_of_lt (lt_of_not_ge h))
      have result := hlawka_short_pair_small_pivot_normalized hp₂ hpU threshold hK a₀ b₀ ordered'
        small' Z u v unit uu uv j pivot low
      change 0 ≤ hlawkaDeficit p K (a•u) (b•v) Z at result
      have an : a ≠ 0 := a₀.ne'
      have bn : b ≠ 0 := b₀.ne'
      simpa only [u,v,smul_smul,mul_inv_cancel₀ an,mul_inv_cancel₀ bn,one_smul] using result
  change 0 ≤ hlawkaDeficit p K (c•x) (c•y) (c•z) at nonnegative
  rw [Failure.hlawkaDeficit_smul hp₀,abs_of_pos c₀] at nonnegative
  exact (mul_neg_of_pos_of_neg c₀ failure).not_ge nonnegative

/-- The excluded short-pair region has a fixed width throughout the
activation interval, including at its left endpoint. -/
theorem activation_short_pair_nonnegative {p K : ℝ}
    (hpL : Real.log 3/Real.log (3/2) ≤ p) (hpU : p ≤ 271/100) (hK : 1 ≤ K)
    (x y z : Fin 3 → ℝ) (small : lpNorm p x+lpNorm p y ≤ lpNorm p z/64) :
    0 ≤ hlawkaDeficit p K x y z := by
  have threshold := activation_two_thirds_power hpL
  rcases le_total (lpNorm p y) (lpNorm p x) with order | order
  · exact activation_short_pair_ordered threshold hpU hK x y z order small
  · rw [← Failure.hlawkaDeficit_swap_left p K x y z]
    exact activation_short_pair_ordered threshold hpU hK y x z order (by rwa [add_comm])

/-- The fixed short-pair exclusion gives the linear row cap on the
normalization used by the activation chart certificates. -/
theorem activation_short_pair_mass3 {p K : ℝ}
    (hpL : Real.log 3/Real.log (3/2) ≤ p) (hpU : p ≤ 271/100) (hK : 1 ≤ K)
    (x y z : Fin 3 → ℝ) (mass : lpNorm p x+lpNorm p y+lpNorm p z = 3)
    (failure : hlawkaDeficit p K x y z < 0) : (3/65:ℝ) < lpNorm p x+lpNorm p y := by
  by_contra! cutoff
  have short : lpNorm p x+lpNorm p y ≤ lpNorm p z/64 := by linarith only [mass,cutoff]
  exact failure.not_ge (activation_short_pair_nonnegative hpL hpU hK x y z short)

theorem activation_uniform_row_cap {p K : ℝ}
    (hpL : Real.log 3/Real.log (3/2) ≤ p) (hpU : p ≤ 271/100) (hK : 1 ≤ K)
    (X : Fin 3 → Fin 3 → ℝ) (mass : (∑ i, lpNorm p (X i)) = 3)
    (failure : tripleDeficit p K X < 0) (i : Fin 3) : lpNorm p (X i) < 192/65 := by
  change hlawkaDeficit p K (X 0) (X 1) (X 2)<0 at failure
  rw [Fin.sum_univ_three] at mass
  have s2 := activation_short_pair_mass3 hpL hpU hK (X 0) (X 1) (X 2) mass failure
  have s1 := activation_short_pair_mass3 hpL hpU hK (X 0) (X 2) (X 1)
    (by linarith only [mass]) (by rwa [Failure.hlawkaDeficit_swap_right])
  have s0 := activation_short_pair_mass3 hpL hpU hK (X 1) (X 2) (X 0) (by linarith only [mass]) (by
    rw [Failure.hlawkaDeficit_swap_right p K (X 1) (X 0) (X 2),
      Failure.hlawkaDeficit_swap_left p K (X 0) (X 1) (X 2)]
    exact failure)
  fin_cases i
  · change lpNorm p (X 0)<192/65
    linarith only [mass,s0]
  · change lpNorm p (X 1)<192/65
    linarith only [mass,s1]
  · change lpNorm p (X 2)<192/65
    linarith only [mass,s2]


end HlawkaSchatten.MiddlePrimal
end

theorem solution {p K : ℝ}
    (hpL : Real.log 3/Real.log (3/2) ≤ p) (hpU : p ≤ 271/100) (hK : 1 ≤ K)
    (X : Fin 3 → Fin 3 → ℝ) (mass : (∑ i, lpNorm p (X i)) = 3)
    (failure : tripleDeficit p K X < 0) (i : Fin 3) : lpNorm p (X i) < 192/65 := by
  exact activation_uniform_row_cap hpL hpU hK X mass failure i
#print axioms solution
