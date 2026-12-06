-- Prove2me | solution 1 for Hlawka290.stationary_one_short_uniform_floor
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T17:37:57.088942+00:00
-- url     : https://prove2.me/submissions/36d866ba-2f84-40b2-b41d-f411bc9e885e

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
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_17.hex_66.Def_Hlawka300BridgeAdverseCommon

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal
open HlawkaSchatten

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

end HlawkaSchatten.MiddlePrimal
end

section
namespace HlawkaSchatten.Threshold

open Set
set_option autoImplicit false

theorem moment_convex {q : ℝ} (hq : 1 ≤ q) : ConvexOn ℝ univ (moment q) := by
  refine ⟨convex_univ, ?_⟩
  intro a _ b _ s t hs ht hst
  simp only [smul_eq_mul,moment]
  have h : |s*a+t*b| ≤ s*|a|+t*|b| := by
    simpa only [abs_mul, abs_of_nonneg hs, abs_of_nonneg ht] using abs_add_le (s*a) (t*b)
  have hj := (convexOn_rpow hq).2
    (show |a| ∈ Ici 0 from abs_nonneg a) (show |b| ∈ Ici 0 from abs_nonneg b) hs ht hst
  exact (Real.rpow_le_rpow (abs_nonneg _) h (zero_le_one.trans hq)).trans hj

end HlawkaSchatten.Threshold
end

section
open Set HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem localReplay4_norm_hessian_sparse_bounds {p R : ℝ} (hp : 2<p) (R₀ : 0≤R)
    (v d : Fin 3→ℝ) (pivot : v 0=1) (tangent : d 0=0)
    (cap : powerSum p v≤1+R) :
    (1-2*R)*(p-1)*powerQuad p v d≤normHessian p v d ∧
      normHessian p v d≤(p-1)*powerQuad p v d := by
  let N := lpNorm p v
  let S := powerSum p v
  let Q := powerQuad p v d
  have hp₀ : 0<p := by linarith only [hp]
  have hp₁ : 1≤p := by linarith only [hp]
  have hcoef : 0≤p-1 := by linarith only [hp]
  have pivotNe : v 0≠0 := by rw [pivot]; norm_num
  have nonzero : v≠0 := fun e ↦ pivotNe (congrFun e 0)
  have n₁ : 1≤N := by
    have h := norm_apply_le_lpNorm hp₁ v 0
    simpa only [Real.norm_eq_abs,pivot,abs_one] using h
  have n₀ : 0<N := zero_lt_one.trans_le n₁
  have s₀ : 0<S := powerSum_pos hp₀ nonzero
  have Q₀ : 0≤Q := by
    dsimp only [Q,powerQuad]
    exact Finset.sum_nonneg fun j _ ↦ by positivity
  have divisor₀ : 0<N^(p-1) := Real.rpow_pos_of_pos n₀ _
  have divisor₁ : 1≤N^(p-1) := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1) n₁ hcoef
  have residualZero : powerResidual p v d 0=Q := by
    change powerResidual p v d 0=powerQuad p v d
    rw [powerResidual_eq hp]
    ring
  have residHi := powerResidual_min hp v d nonzero 0
  rw [residualZero] at residHi
  have residLo := pivot_powerResidual_lower hp v d 0 pivotNe
  rw [pivot,tangent,zero_div,abs_one,Real.one_rpow,residualZero] at residLo
  have expanded : normHessian p v d = (p-1)/N^(p-1)*powerResidual p v d (radialCoefficient p v d) :=
    normHessian_eq_div hp₀ v d
  constructor
  · let B := N^(p-1)*S
    have b₀ : 0<B := mul_pos divisor₀ s₀
    have scaleN : N^(p-1)≤S := by
      change N^(p-1)≤powerSum p v
      rw [powerSum_eq_lpNorm_rpow hp₀]
      exact Real.rpow_le_rpow_of_exponent_le n₁ (by linarith only [hp])
    have b₁ : B≤(1+R)^2 := calc
      _ ≤ S*S := mul_le_mul_of_nonneg_right scaleN s₀.le
      _ = S^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ s₀.le cap 2
    have scalar : 1-2*R≤1/B := calc
      _ ≤ 1/(1+R)^2 := by
        apply (le_div_iff₀ (by positivity : 0<(1+R)^2)).2
        nlinarith only [sq_nonneg R,mul_nonneg R₀ (sq_nonneg R)]
      _ ≤ _ := one_div_le_one_div_of_le b₀ b₁
    rw [expanded]
    calc
      _ = (1-2*R)*((p-1)*Q) := by ring
      _ ≤ (1/B)*((p-1)*Q) := mul_le_mul_of_nonneg_right scalar (mul_nonneg hcoef Q₀)
      _ = ((p-1)/N^(p-1))*((1/S)*Q) := by dsimp only [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left residLo (div_nonneg hcoef divisor₀.le)
  · rw [expanded]
    calc
      _ ≤ ((p-1)/N^(p-1))*Q := mul_le_mul_of_nonneg_left residHi (div_nonneg hcoef divisor₀.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_self hcoef divisor₁) Q₀

theorem convex_scaled_difference (a b : ℝ) (f g f₁ g₁ f₂ g₂ : ℝ→ℝ)
    (hf : ∀ t, HasDerivAt f (f₁ t) t) (hg : ∀ t, HasDerivAt g (g₁ t) t)
    (hf₁ : ∀ t, HasDerivAt f₁ (f₂ t) t) (hg₁ : ∀ t, HasDerivAt g₁ (g₂ t) t)
    (curvature : ∀ t∈Icc (0:ℝ) 1, b*g₂ t≤a*f₂ t) :
    ConvexOn ℝ (Icc (0:ℝ) 1) (fun t ↦ a*f t-b*g t) := by
  let F (t : ℝ) := a*f t-b*g t
  let F₁ (t : ℝ) := a*f₁ t-b*g₁ t
  have d1 (t : ℝ) : HasDerivAt F (F₁ t) t := ((hf t).const_mul a).fun_sub ((hg t).const_mul b)
  have d2 (t : ℝ) : HasDerivAt F₁ (a*f₂ t-b*g₂ t) t :=
    ((hf₁ t).const_mul a).fun_sub ((hg₁ t).const_mul b)
  have derivative : deriv F=F₁ := funext fun t ↦ (d1 t).deriv
  apply convexOn_of_deriv2_nonneg' (convex_Icc 0 1)
    (fun t _ ↦ (d1 t).differentiableAt.differentiableWithinAt)
    (fun t _ ↦ derivative.symm ▸ (d2 t).differentiableAt.differentiableWithinAt)
  intro t ht
  change 0≤deriv (deriv F) t
  rw [derivative,(d2 t).deriv]
  exact sub_nonneg.mpr (curvature t ht)

theorem power_sum_weighted_blend_le {p t : ℝ} (hp : 1≤p) (t₀ : 0≤t) (t₁ : t≤1)
    (u v : Fin 3→ℝ) : powerSum p ((1-t)•v+t•u)≤(1-t)*powerSum p v+t*powerSum p u := by
  have h (i : Fin 3) : |((1-t)•v+t•u) i|^p≤(1-t)*|v i|^p+t*|u i|^p := by
    have convex := (moment_convex hp).2 (mem_univ (v i)) (mem_univ (u i))
      (sub_nonneg.mpr t₁) t₀ (by ring : 1-t+t=1)
    simpa only [moment,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using convex
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ h i)
  simpa only [powerSum,← Finset.mul_sum, Finset.sum_add_distrib] using total

/-- Jensen gaps of the projected norm are comparable to those of the
separable power sum on a bounded common-axis neighborhood. -/
theorem sparse_projected_norm_jensen_bounds {p R r : ℝ} (hp : 2<p) (R₀ : 0≤R)
    (r₀ : 0≤r) (r₁ : r≤1) (u v : Fin 3→ℝ) (uPivot : u 0=1) (vPivot : v 0=1)
    (uCap : powerSum p u≤1+R) (vCap : powerSum p v≤1+R) :
    let w := (1-r)•v+r•u
    (1-2*R)/p*((1-r)*powerSum p v+r*powerSum p u-powerSum p w)≤
      (1-r)*lpNorm p v+r*lpNorm p u-lpNorm p w ∧
    (1-r)*lpNorm p v+r*lpNorm p u-lpNorm p w ≤
      1/p*((1-r)*powerSum p v+r*powerSum p u-powerSum p w) := by
  let d := u-v
  let w (t : ℝ) := v+t•d
  let f (t : ℝ) := lpNorm p (w t)
  let g (t : ℝ) := powerSum p (w t)
  let f₁ (t : ℝ) := normSlope p (w t) d
  let g₁ (t : ℝ) := p*powerPair p (w t) d
  let f₂ (t : ℝ) := normHessian p (w t) d
  let g₂ (t : ℝ) := p*((p-1)*powerQuad p (w t) d)
  have hp₀ : 0<p := by linarith only [hp]
  have hp₁ : 1<p := by linarith only [hp]
  have same (t : ℝ) : w t=(1-t)•v+t•u := by
    ext i
    simp only [w,d,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have dZero : d 0=0 := by simp only [d,Pi.sub_apply,uPivot,vPivot,sub_self]
  have wOne (t : ℝ) : w t 0=1 := by simp only [w,Pi.add_apply,Pi.smul_apply,smul_eq_mul,dZero,mul_zero,
    add_zero,vPivot]
  have wNe (t : ℝ) : w t≠0 := by
    intro zero
    have h := wOne t
    rw [zero,Pi.zero_apply] at h
    norm_num at h
  have cap (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : powerSum p (w t)≤1+R := by
    rw [same]
    exact (power_sum_weighted_blend_le hp₁.le ht.1 ht.2 u v).trans (by
      linarith only [mul_le_mul_of_nonneg_left vCap (sub_nonneg.mpr ht.2),
        mul_le_mul_of_nonneg_left uCap ht.1])
  have derivative_f (t : ℝ) : HasDerivAt f (f₁ t) t :=
    hasDerivAt_lpNorm_line hp₁ v d t (wNe t)
  have derivative_f₁ (t : ℝ) : HasDerivAt f₁ (f₂ t) t :=
    hasDerivAt_normSlope_line hp v d t (wNe t)
  have derivative_g (t : ℝ) : HasDerivAt g (g₁ t) t := hasDerivAt_powerSum_line hp₁ v d t
  have derivative_g₁ (t : ℝ) : HasDerivAt g₁ (g₂ t) t :=
    (hasDerivAt_powerPair_line hp v d t).const_mul p
  have low : ConvexOn ℝ (Icc (0:ℝ) 1) (fun t ↦ 1*f t-((1-2*R)/p)*g t) := by
    apply convex_scaled_difference _ _ _ _ _ _ _ _
      derivative_f derivative_g derivative_f₁ derivative_g₁
    intro t ht
    have bounds := localReplay4_norm_hessian_sparse_bounds hp R₀ (w t) d (wOne t) dZero (cap t ht)
    dsimp only [f₂,g₂]
    rw [one_mul,show (1-2*R)/p*(p*((p-1)*powerQuad p (w t) d)) =
      (1-2*R)*(p-1)*powerQuad p (w t) d by field_simp [hp₀.ne']]
    exact bounds.1
  have high : ConvexOn ℝ (Icc (0:ℝ) 1) (fun t ↦ (1/p)*g t-1*f t) := by
    apply convex_scaled_difference _ _ _ _ _ _ _ _
      derivative_g derivative_f derivative_g₁ derivative_f₁
    intro t ht
    have bounds := localReplay4_norm_hessian_sparse_bounds hp R₀ (w t) d (wOne t) dZero (cap t ht)
    dsimp only [f₂,g₂]
    rw [one_mul,show (1/p)*(p*((p-1)*powerQuad p (w t) d)) =
      (p-1)*powerQuad p (w t) d by field_simp [hp₀.ne']]
    exact bounds.2
  have zero : w 0=v := by simp only [w,zero_smul,add_zero]
  have one : w 1=u := by simp only [w,d,one_smul]; abel
  have use (F : ℝ→ℝ) (convex : ConvexOn ℝ (Icc (0:ℝ) 1) F) :
      F r≤(1-r)*F 0+r*F 1 := by
    simpa only [smul_eq_mul,mul_zero,mul_one,zero_add] using
      convex.2 (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num)
      (sub_nonneg.mpr r₁) r₀ (by ring : 1-r+r=1)
  have lower := use _ low
  have upper := use _ high
  simp only [f,g,one_mul,zero,one,same r] at lower upper
  exact ⟨by linarith only [lower],by linarith only [upper]⟩

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.DiagonalConstruction HlawkaSchatten.HessianCertificate
open scoped Topology

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

noncomputable def supportTwoHessianScale (p s t : ℝ) : ℝ :=
  (p-1)/(1+|s|^p+|t|^p)^(2-1/p)

noncomputable def supportTwoFirstCurvature (p s t : ℝ) : ℝ :=
  supportTwoHessianScale p s t * |s|^(p-2) * (1+|t|^p)

noncomputable def supportTwoSecondCurvature (p s t : ℝ) : ℝ :=
  supportTwoHessianScale p s t * (1+|s|^p)

noncomputable def supportTwoCrossCurvature (p s t : ℝ) : ℝ :=
  supportTwoHessianScale p s t * |s|^(p-2) * s * |t|^((p-2)/2) * t

private theorem localReplay5_support_two_hessian_formula {p : ℝ} (hp : 2<p)
    (v d : Fin 3→ℝ) (v₀ : v 0=1) (d₀ : d 0=0) :
    let s := v 1
    let t := v 2
    let z := |t|^((p-2)/2)*d 2
    normHessian p v d =
      supportTwoFirstCurvature p s t*(d 1)^2+supportTwoSecondCurvature p s t*z^2 -
        2*supportTwoCrossCurvature p s t*d 1*z := by
  let s := v 1
  let t := v 2
  let q := p-2
  let e := |t|^(q/2)
  have nonzero : v≠0 := by
    intro zero
    rw [zero,Pi.zero_apply] at v₀
    norm_num at v₀
  have sumEq : powerSum p v=1+|s|^p+|t|^p := by
    simp only [powerSum,Fin.sum_univ_three,v₀,abs_one,Real.one_rpow,s,t]
  have complete (r : ℝ) : |r|^q*r^2=|r|^p := by
    rw [← sq_abs r,← Real.rpow_two,← Real.rpow_add' (abs_nonneg r) (by dsimp only [q]; linarith only [hp])]
    congr 1
    dsimp only [q]
    ring
  have tSq : e^2=|t|^q := by
    rw [← Real.rpow_natCast e 2]
    dsimp only [e]
    rw [← Real.rpow_mul (abs_nonneg t)]
    congr 1
    norm_num
  have terms : crossSum p v d =
      |s|^q*(1+|t|^p)*(d 1)^2+(1+|s|^p)*(e*d 2)^2-
        2*(|s|^q*s*e*t)*d 1*(e*d 2) := calc
    _ = |s|^q*(d 1)^2+|t|^q*(d 2)^2+|s|^q*|t|^q*(s*d 2-t*d 1)^2 := by
      simp only [crossSum,crossSquare,v₀,d₀,abs_one,Real.one_rpow,one_mul,mul_zero,sub_zero,s,t,q]
    _ = |s|^q*(1+(|t|^q*t^2))*(d 1)^2+(1+(|s|^q*s^2))*|t|^q*(d 2)^2-
        2*(|s|^q*s*|t|^q*t)*d 1*d 2 := by ring
    _ = _ := by
      rw [complete t,complete s,show 2*(|s|^q*s*e*t)*d 1*(e*d 2) =
        2*(|s|^q*s*e^2*t)*d 1*d 2 by ring,mul_pow,tSq]
      ring
  change normHessian p v d =
    supportTwoFirstCurvature p s t*(d 1)^2+supportTwoSecondCurvature p s t*(e*d 2)^2 -
      2*supportTwoCrossCurvature p s t*d 1*(e*d 2)
  rw [normHessian_cross hp v d nonzero,sumEq,terms]
  dsimp only [supportTwoFirstCurvature,supportTwoSecondCurvature,supportTwoCrossCurvature,
    supportTwoHessianScale,q,e]
  ring

/-- A certificate uses ordinary interval bounds on the three normalized
coefficients of the projected Hessian. -/
def SupportTwoHessianCertificate (p γ A B s t : ℝ) : Prop :=
  |supportTwoFirstCurvature p s t-A|≤γ/2*A ∧
    |supportTwoSecondCurvature p s t-B|≤γ/2*B ∧
    |supportTwoCrossCurvature p s t|≤γ/2*min A B

theorem support_two_hessian_comparison {p γ A B : ℝ} (hp : 2<p)
    (γ₀ : 0≤γ) (A₀ : 0<A) (B₀ : 0<B)
    (v d : Fin 3→ℝ) (v₀ : v 0=1) (d₀ : d 0=0)
    (certificate : SupportTwoHessianCertificate p γ A B (v 1) (v 2)) :
    let base := A*(d 1)^2+B*|v 2|^(p-2)*(d 2)^2
    (1-γ)*base≤normHessian p v d ∧ normHessian p v d≤(1+γ)*base := by
  let s := v 1
  let t := v 2
  let x := d 1
  let y := |t|^((p-2)/2)*d 2
  let f := supportTwoFirstCurvature p s t
  let g := supportTwoSecondCurvature p s t
  let h := supportTwoCrossCurvature p s t
  have eSq : y^2=|t|^(p-2)*(d 2)^2 := by
    dsimp only [y]
    rw [mul_pow,← Real.rpow_natCast (|t|^((p-2)/2)) 2,← Real.rpow_mul (abs_nonneg t)]
    norm_num
  obtain ⟨fBound,gBound,hBound⟩ := certificate
  change |f-A|≤γ/2*A at fBound
  change |g-B|≤γ/2*B at gBound
  change |h|≤γ/2*min A B at hBound
  have adjustF : |(f-A)*x^2|≤γ/2*(A*x^2) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg x)]
    have h := mul_le_mul_of_nonneg_right fBound (sq_nonneg x)
    linarith only [h]
  have adjustG : |(g-B)*y^2|≤γ/2*(B*y^2) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg y)]
    have h := mul_le_mul_of_nonneg_right gBound (sq_nonneg y)
    linarith only [h]
  have pair : 2 * |x| * |y| ≤ x^2+y^2 := by
    nlinarith only [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  have cross : |2*h*x*y|≤γ/2*(A*x^2+B*y^2) := calc
    _ = |h| * (2 * |x| * |y|) := by simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]; ring
    _ ≤ (γ/2*min A B)*(x^2+y^2) :=
      mul_le_mul hBound pair (by positivity) (mul_nonneg (div_nonneg γ₀ (by norm_num)) (le_min A₀.le B₀.le))
    _ ≤ _ := by
      have le1 := mul_le_mul_of_nonneg_right (min_le_left A B) (sq_nonneg x)
      have le2 := mul_le_mul_of_nonneg_right (min_le_right A B) (sq_nonneg y)
      have h := mul_le_mul_of_nonneg_left (add_le_add le1 le2) (show 0≤γ/2 by positivity)
      nlinarith only [h]
  have eq := localReplay5_support_two_hessian_formula hp v d v₀ d₀
  change normHessian p v d=f*x^2+g*y^2-2*h*x*y at eq
  change (1-γ)*(A*x^2+B*|t|^(p-2)*(d 2)^2)≤normHessian p v d ∧
    normHessian p v d≤(1+γ)*(A*x^2+B*|t|^(p-2)*(d 2)^2)
  rw [show B*|t|^(p-2)*(d 2)^2=B*y^2 by rw [eSq]; ring,eq]
  exact ⟨by nlinarith only [(abs_le.mp adjustF).1,(abs_le.mp adjustG).1,(abs_le.mp cross).2],
    by nlinarith only [(abs_le.mp adjustF).2,(abs_le.mp adjustG).2,(abs_le.mp cross).1]⟩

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

noncomputable def supportTwoBaseline (p A B : ℝ) (v : Fin 3→ℝ) : ℝ :=
  (A/2)*(v 1)^2+B/(p*(p-1))*|v 2|^p

private theorem localReplay20_projected_baseline_first {p A B : ℝ} (hp : 1<p) (v d : Fin 3→ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ supportTwoBaseline p A B (v+t•d))
      (A*(v 1+t*d 1)*d 1+B/(p*(p-1))*(p*|v 2+t*d 2|^(p-2)*(v 2+t*d 2)*d 2)) t := by
  have inner (i : Fin 3) : HasDerivAt (fun t : ℝ ↦ v i+t*d i) (d i) t := by
    simpa only [one_mul,id_eq] using ((hasDerivAt_id t).mul_const (d i)).const_add (v i)
  have quadratic := ((inner 1).pow 2).const_mul (A/2)
  have power := (abs_power_line_first hp (v 2) (d 2) t).const_mul (B/(p*(p-1)))
  convert! quadratic.fun_add power using 1
  first | rfl | ((try simp only [supportTwoBaseline,Pi.add_apply,Pi.smul_apply,smul_eq_mul]); ring)

private theorem localReplay20_projected_baseline_second {p A B : ℝ} (hp : 2<p) (v d : Fin 3→ℝ) (t : ℝ) :
    HasDerivAt (deriv (fun t : ℝ ↦ supportTwoBaseline p A B (v+t•d)))
      (A*(d 1)^2+B*|v 2+t*d 2|^(p-2)*(d 2)^2) t := by
  have hp₀ : 0<p := by linarith only [hp]
  have hp₁ : 1<p := by linarith only [hp]
  have hsub : p-1≠0 := sub_ne_zero.mpr hp₁.ne'
  have first : deriv (fun t : ℝ ↦ supportTwoBaseline p A B (v+t•d)) =
      (fun t : ℝ ↦ A*(v 1+t*d 1)*d 1+B/(p*(p-1))*deriv (fun s ↦ |v 2+s*d 2|^p) t) := by
    funext t
    rw [(localReplay20_projected_baseline_first hp₁ v d t).deriv,(abs_power_line_first hp₁ (v 2) (d 2) t).deriv]
  rw [first]
  have inner : HasDerivAt (fun t : ℝ ↦ v 1+t*d 1) (d 1) t := by
    simpa only [one_mul,id_eq] using ((hasDerivAt_id t).mul_const (d 1)).const_add (v 1)
  have quadratic := (inner.const_mul A).mul_const (d 1)
  have power := (abs_power_line_second hp (v 2) (d 2) t).const_mul (B/(p*(p-1)))
  exact (quadratic.fun_add power).congr_deriv (by field_simp [hp₀.ne',hsub])

/-- A certificate along a projected segment compares its norm Jensen
gap with a fixed sum of a quadratic and a scalar power gap. -/
theorem support_two_projected_jensen_comparison {p γ A B r : ℝ}
    (hp : 2<p) (γ₀ : 0≤γ) (A₀ : 0<A) (B₀ : 0<B)
    (r₀ : 0≤r) (r₁ : r≤1) (u v : Fin 3→ℝ) (up : u 0=1) (vp : v 0=1)
    (certificate : ∀ t∈Icc (0:ℝ) 1, let w := (1-t)•v+t•u
      SupportTwoHessianCertificate p γ A B (w 1) (w 2)) :
    let w := (1-r)•v+r•u
    let J := (1-r)*supportTwoBaseline p A B v+r*supportTwoBaseline p A B u-supportTwoBaseline p A B w
    let L := (1-r)*lpNorm p v+r*lpNorm p u-lpNorm p w
    (1-γ)*J≤L ∧ L≤(1+γ)*J := by
  let d := u-v
  let w (t : ℝ) := v+t•d
  let f (t : ℝ) := lpNorm p (w t)
  let g (t : ℝ) := supportTwoBaseline p A B (w t)
  let f₁ (t : ℝ) := normSlope p (w t) d
  let g₁ (t : ℝ) := deriv g t
  let f₂ (t : ℝ) := normHessian p (w t) d
  let g₂ (t : ℝ) := A*(d 1)^2+B*|w t 2|^(p-2)*(d 2)^2
  have hp₁ : 1<p := by linarith only [hp]
  have same (t : ℝ) : w t=(1-t)•v+t•u := by
    ext i
    simp only [w,d,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have dZero : d 0=0 := by simp only [d,Pi.sub_apply,up,vp,sub_self]
  have wOne (t : ℝ) : w t 0=1 := by
    simp only [w,Pi.add_apply,Pi.smul_apply,smul_eq_mul,dZero,mul_zero,add_zero,vp]
  have wNe (t : ℝ) : w t≠0 := by
    intro zero
    have h := wOne t
    rw [zero,Pi.zero_apply] at h
    norm_num at h
  have hf (t : ℝ) : HasDerivAt f (f₁ t) t := hasDerivAt_lpNorm_line hp₁ v d t (wNe t)
  have hf₁ (t : ℝ) : HasDerivAt f₁ (f₂ t) t := hasDerivAt_normSlope_line hp v d t (wNe t)
  have hg (t : ℝ) : HasDerivAt g (g₁ t) t := (localReplay20_projected_baseline_first hp₁ v d t).differentiableAt.hasDerivAt
  have hg₁ (t : ℝ) : HasDerivAt g₁ (g₂ t) t := localReplay20_projected_baseline_second hp v d t
  have estimates (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      (1-γ)*g₂ t≤f₂ t ∧ f₂ t≤(1+γ)*g₂ t := by
    have pass : SupportTwoHessianCertificate p γ A B (w t 1) (w t 2) := by
      rw [same]
      exact certificate t ht
    exact support_two_hessian_comparison hp γ₀ A₀ B₀ (w t) d (wOne t) dZero pass
  have low : ConvexOn ℝ (Icc (0:ℝ) 1) (fun t ↦ 1*f t-(1-γ)*g t) := by
    apply convex_scaled_difference _ _ _ _ _ _ _ _ hf hg hf₁ hg₁
    intro t ht
    rw [one_mul]
    exact (estimates t ht).1
  have high : ConvexOn ℝ (Icc (0:ℝ) 1) (fun t ↦ (1+γ)*g t-1*f t) := by
    apply convex_scaled_difference _ _ _ _ _ _ _ _ hg hf hg₁ hf₁
    intro t ht
    rw [one_mul]
    exact (estimates t ht).2
  have zero : w 0=v := by simp only [w,zero_smul,add_zero]
  have one : w 1=u := by simp only [w,d,one_smul]; abel
  have use (F : ℝ→ℝ) (convex : ConvexOn ℝ (Icc (0:ℝ) 1) F) :
      F r≤(1-r)*F 0+r*F 1 := by
    simpa only [smul_eq_mul,mul_zero,mul_one,zero_add] using
      convex.2 (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num)
      (sub_nonneg.mpr r₁) r₀ (by ring : 1-r+r=1)
  have lower := use _ low
  have upper := use _ high
  simp only [f,g,one_mul,zero,one,same r] at lower upper
  exact ⟨by linarith only [lower],by linarith only [upper]⟩

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem localReplay21_centered_cubic_gap_left {c t : ℝ} (c₁ : c≤1) (t₀ : 0≤t) (tc : t≤c) :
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
  · exact localReplay21_centered_cubic_gap_left hc.2 ht.1 h
  · have swapped := localReplay21_centered_cubic_gap_left (c:=1-c) (t:=1-t)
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
open Set Filter MeasureTheory
open scoped Topology

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

noncomputable def scalarPowerBregman (p x y : ℝ) : ℝ :=
  |x|^p-|y|^p-p*|y|^(p-2)*y*(x-y)

private theorem localReplay22_derivative_nonneg_of_nonnegative_right {f : ℝ→ℝ} {d : ℝ}
    (derivative : HasDerivAt f d 0) (zero : f 0=0)
    (nonnegative : ∀ t∈Icc (0:ℝ) 1, 0≤f t) : 0≤d := by
  have limit := (hasDerivWithinAt_iff_tendsto_slope'
    (s := Ioi (0:ℝ)) (by simp)).1 derivative.hasDerivWithinAt
  have right : ∀ᶠ t in 𝓝[>] (0:ℝ), 0≤slope f 0 t := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),
      (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with t ht h1
    rw [slope_def_field,zero,sub_zero,sub_zero]
    exact div_nonneg (nonnegative t ⟨ht.le,h1.le⟩) ht.le
  exact le_of_tendsto_of_tendsto tendsto_const_nhds limit right

private theorem localReplay22_scalar_power_curvature_lower {p : ℝ} (hp : 2<p) (hp₃ : p≤3) (x y : ℝ) :
    p*(p-1)/12*(|x|+|y|)^(p-2)*(x-y)^2 ≤ scalarPowerBregman p x y := by
  let C := p*(p-1)/12*(|x|+|y|)^(p-2)*(x-y)^2
  let f (t : ℝ) := (1-t)*|y|^p+t*|x|^p-|y+t*(x-y)|^p-C*t*(1-t)
  have h0 : HasDerivAt f (scalarPowerBregman p x y-C) 0 := by
    have a := (((hasDerivAt_id (0:ℝ)).const_sub 1).mul_const (|y|^p)).add
      ((hasDerivAt_id (0:ℝ)).mul_const (|x|^p))
    have b := abs_power_line_first (by linarith only [hp]) y (x-y) 0
    have c := ((hasDerivAt_id (0:ℝ)).const_mul C).mul ((hasDerivAt_id (0:ℝ)).const_sub 1)
    convert! ((a.fun_sub b).fun_sub c) using 1 <;>
      first | rfl | (simp only [f, scalarPowerBregman, id_eq, mul_one, one_mul, sub_zero,
        zero_mul, add_zero, neg_mul]; ring)
  have zero : f 0=0 := by simp [f]
  have nonneg (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 0≤f t := by
    have b := weighted_scalar_power_gap_cubic hp hp₃ y x ht.1 ht.2
    rw [show (1-t)*y+t*x=y+t*(x-y) by ring, add_comm |y| |x|,
      show (y-x)^2=(x-y)^2 by ring] at b
    dsimp only [f,C]
    linarith only [b]
  exact sub_nonneg.mp (localReplay22_derivative_nonneg_of_nonnegative_right h0 zero nonneg)

private theorem localReplay22_scalar_power_curvature_upper {p : ℝ} (hp : 2<p) (x y : ℝ)
    {r : ℝ} (r₀ : 0≤r) (r₁ : r≤1) :
    scalarPowerBregman p (y+r*(x-y)) y ≤
      p*(p-1)/2*(|x|+|y|)^(p-2)*(x-y)^2*r^2 := by
  rcases r₀.eq_or_lt with zero | pos
  · rw [← zero]
    simp [scalarPowerBregman]
  let U := |x|+|y|
  let d := x-y
  let C := p*(p-1)*U^(p-2)*d^2
  let g (t : ℝ) := |y+t*d|^p
  let f (t : ℝ) := C*t^2/2-g t
  have p₀ : 0<p := by linarith only [hp]
  have p₁ : 0<p-1 := by linarith only [hp]
  have fFirst (t : ℝ) : HasDerivAt f (C*t-deriv g t) t := by
    have polynomial : HasDerivAt (fun s : ℝ ↦ C*s^2/2) (C*t) t := by
      convert! ((((hasDerivAt_id t).pow 2).const_mul C).div_const 2) using 1 <;>
        first | rfl | (simp; ring)
    exact polynomial.fun_sub (abs_power_line_first (by linarith only [hp]) y d t).differentiableAt.hasDerivAt
  have first : deriv f = fun t ↦ C*t-deriv g t := funext fun t ↦ (fFirst t).deriv
  have second (t : ℝ) : HasDerivAt (deriv f) (C-p*(p-1)*|y+t*d|^(p-2)*d^2) t := by
    rw [first]
    simpa only [mul_one,id_eq] using
      (((hasDerivAt_id t).const_mul C).fun_sub (abs_power_line_second hp y d t))
  have convex : ConvexOn ℝ (Icc (0:ℝ) 1) f := by
    apply convexOn_of_deriv2_nonneg' (convex_Icc 0 1)
      (fun t _ ↦ (fFirst t).differentiableAt.differentiableWithinAt)
      (fun t _ ↦ (second t).differentiableAt.differentiableWithinAt)
    intro t ht
    change 0≤deriv (deriv f) t
    rw [(second t).deriv]
    have ht₀ : 0≤t := ht.1
    have ht₁ : t≤1 := ht.2
    have h : |y+t*d|≤U := by
      rw [show y+t*d=(1-t)*y+t*x by dsimp only [d]; ring]
      have tri := abs_add_le ((1-t)*y) (t*x)
      rw [abs_mul (1-t), abs_mul t,abs_of_nonneg (sub_nonneg.mpr ht₁),abs_of_nonneg ht₀] at tri
      dsimp only [U]
      linarith only [tri, mul_nonneg ht₀ (abs_nonneg y),
        mul_nonneg (sub_nonneg.mpr ht₁) (abs_nonneg x)]
    have hpow := Real.rpow_le_rpow (abs_nonneg (y+t*d)) h (show 0≤p-2 by linarith only [hp])
    have comp := mul_le_mul_of_nonneg_right hpow (show 0≤p*(p-1)*d^2 by positivity)
    dsimp only [C]
    nlinarith only [comp]
  have slopeBound := convex.le_slope_of_hasDerivAt (show (0:ℝ)∈Icc 0 1 by norm_num) ⟨r₀,r₁⟩ pos (fFirst 0)
  rw [slope_def_field,sub_zero] at slopeBound
  have scaled := (le_div_iff₀ pos).1 slopeBound
  rw [(abs_power_line_first (by linarith only [hp]) y d 0).deriv] at scaled
  simp only [f,g,zero_mul,add_zero,zero_pow (by decide : (2:ℕ)≠0)] at scaled
  dsimp only [scalarPowerBregman]
  have disp : y+r*(x-y)-y=r*d := by dsimp only [d]; ring
  rw [disp]
  dsimp only [C, d, U] at scaled ⊢
  nlinarith only [scaled]

theorem scalar_power_bregman_bounds {p : ℝ} (hp : 2<p) (hp₃ : p≤3) (x y : ℝ) :
    p*(p-1)/12*(|x|+|y|)^(p-2)*(x-y)^2 ≤ scalarPowerBregman p x y ∧
      scalarPowerBregman p x y ≤ p*(p-1)/2*(|x|+|y|)^(p-2)*(x-y)^2 := by
  have h := localReplay22_scalar_power_curvature_upper hp x y (r:=1) zero_le_one le_rfl
  rw [show y+1*(x-y)=x by ring,one_pow,mul_one] at h
  exact ⟨localReplay22_scalar_power_curvature_lower hp hp₃ x y,h⟩

/-- A finite short-row weight loses at most a factor six times its
normalized mass when replacing the anchor Bregman gap by a Jensen gap. -/
theorem scalar_short_jensen_bregman_comparison {p : ℝ} (hp : 2<p) (hp₃ : p≤3)
    (x y : ℝ) {r : ℝ} (r₀ : 0≤r) (r₁ : r≤1) :
    r*(1-6*r)*scalarPowerBregman p x y ≤ (1-r)*|y|^p+r*|x|^p-|y+r*(x-y)|^p ∧
      (1-r)*|y|^p+r*|x|^p-|y+r*(x-y)|^p ≤ r*scalarPowerBregman p x y := by
  have p₀ : 0<p := by linarith only [hp]
  have p₁ : 0<p-1 := by linarith only [hp]
  have lower := localReplay22_scalar_power_curvature_lower hp hp₃ x y
  have upper := localReplay22_scalar_power_curvature_upper hp x y r₀ r₁
  have loss := mul_le_mul_of_nonneg_right lower (show 0≤6*r^2 by positivity)
  have smallNonneg : 0≤scalarPowerBregman p (y+r*(x-y)) y :=
    (show 0≤p*(p-1)/12*(|y+r*(x-y)|+|y|)^(p-2)*(y+r*(x-y)-y)^2 by positivity).trans
      (localReplay22_scalar_power_curvature_lower hp hp₃ _ _)
  have eq : (1-r)*|y|^p+r*|x|^p-|y+r*(x-y)|^p =
      r*scalarPowerBregman p x y-scalarPowerBregman p (y+r*(x-y)) y := by
    dsimp only [scalarPowerBregman]
    ring
  rw [eq]
  exact ⟨by nlinarith only [loss,upper],by linarith only [smallNonneg]⟩

end HlawkaSchatten.MiddlePrimal
end

section
open Set MeasureTheory

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem localReplay23_scalar_power_bregman_anchor_derivative {p : ℝ} (hp : 2<p) (x y : ℝ) :
    HasDerivAt (scalarPowerBregman p x) (p*(p-1)*|y|^(p-2)*(y-x)) y := by
  let g (t : ℝ) := |t|^p
  let d (t : ℝ) := p*|t|^(p-2)*t
  have first (t : ℝ) : HasDerivAt g (d t) t := by
    simpa only [g,d,zero_add,mul_one] using abs_power_line_first (p:=p)
      (by linarith only [hp]) 0 1 t
  have derivativeEq : deriv (fun s : ℝ ↦ |0+s*1|^p)=d := by
    funext s
    simp only [zero_add,mul_one]
    exact (first s).deriv
  have derivD : HasDerivAt d (p*(p-1)*|y|^(p-2)) y := by
    have h := abs_power_line_second hp 0 1 y
    rw [derivativeEq] at h
    simpa only [zero_add,mul_one,one_pow] using h
  have step := ((first y).const_sub (|x|^p)).fun_sub
    (derivD.mul ((hasDerivAt_id y).const_sub x))
  convert! step using 1
  first | rfl | (simp only [d,id_eq,mul_one,mul_neg]; ring)

private theorem localReplay23_scalar_power_bregman_anchor_monotone {p : ℝ} (hp : 2<p) (x : ℝ) :
    MonotoneOn (scalarPowerBregman p x) (Ici x) := by
  have hp₀ : 0<p := by linarith only [hp]
  have hp₁ : 0<p-1 := by linarith only [hp]
  exact monotoneOn_of_deriv_nonneg (convex_Ici x)
    (fun y _ ↦ (localReplay23_scalar_power_bregman_anchor_derivative hp x y).continuousAt.continuousWithinAt)
    (fun y _ ↦ (localReplay23_scalar_power_bregman_anchor_derivative hp x y).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ by
      rw [interior_Ici] at hy
      rw [(localReplay23_scalar_power_bregman_anchor_derivative hp x y).deriv]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (show x<y from hy).le))

private theorem localReplay23_scalar_power_bregman_neg (p x y : ℝ) :
    scalarPowerBregman p (-x) (-y)=scalarPowerBregman p x y := by
  simp only [scalarPowerBregman,abs_neg]
  ring

private theorem localReplay23_absolute_interval_integral_floor {a b c : ℝ} (ac : a≤c) (cb : c≤b) :
    (b-a)^2/4 ≤ ∫ t in a..b, |t-c| := by
  have continuous : Continuous (fun t : ℝ ↦ |t-c|) := (continuous_id.sub continuous_const).abs
  have linear : Continuous (fun t : ℝ ↦ t) := continuous_id
  have lower : (∫ t in a..c, |t-c|) = (c-a)^2/2 := by
    have eq : (∫ t in a..c, |t-c|) = ∫ t in a..c, c-t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le ac] at ht
      change |t-c|=c-t
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2),neg_sub]
    rw [eq,intervalIntegral.integral_sub (μ:=volume) (continuous_const.intervalIntegrable a c)
      (linear.intervalIntegrable a c),intervalIntegral.integral_const,integral_id,smul_eq_mul]
    ring
  have upper : (∫ t in c..b, |t-c|) = (b-c)^2/2 := by
    have eq : (∫ t in c..b, |t-c|) = ∫ t in c..b, t-c := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le cb] at ht
      change |t-c|=t-c
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    rw [eq,intervalIntegral.integral_sub (μ:=volume) (linear.intervalIntegrable c b)
      (continuous_const.intervalIntegrable c b),intervalIntegral.integral_const,integral_id,smul_eq_mul]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (continuous.intervalIntegrable a c)
    (continuous.intervalIntegrable c b),lower,upper]
  nlinarith only [sq_nonneg (a+b-2*c)]

private theorem localReplay23_absolute_power_interval_integral_floor {q a b : ℝ} (q₀ : 0≤q) (q₁ : q≤1) (ab : a<b) :
    (b-a)^q*(b-a)/4 ≤ ∫ t in a..b, |t|^q := by
  let h := b-a
  have h₀ : 0<h := sub_pos.mpr ab
  obtain ⟨c,⟨ac,cb⟩,near⟩ : ∃ c∈Icc a b, ∀ t∈Icc a b, |t-c|≤|t| := by
    rcases le_or_gt 0 a with ha | ha
    · refine ⟨a,⟨le_rfl,ab.le⟩,fun t ht ↦ ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1),abs_of_nonneg (ha.trans ht.1)]
      linarith only [ha]
    rcases le_or_gt b 0 with hb | hb
    · refine ⟨b,⟨ab.le,le_rfl⟩,fun t ht ↦ ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2),abs_of_nonpos (ht.2.trans hb)]
      linarith only [hb]
    · exact ⟨0,⟨ha.le,hb.le⟩,fun t _ ↦ by simp⟩
  have point (t : ℝ) (ht : t∈Icc a b) : h^q/h*|t-c|≤|t|^q := by
    have base : 0≤|t-c|/h := div_nonneg (abs_nonneg _) h₀.le
    have cap : |t-c|/h≤1 := (div_le_one h₀).2 (abs_le.mpr
      ⟨by dsimp only [h]; linarith only [ht.1,cb],by dsimp only [h]; linarith only [ht.2,ac]⟩)
    have raised : |t-c|/h≤(|t-c|/h)^q := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' (y:=1) base cap q₀ q₁
    calc
      _ = h^q*(|t-c|/h) := by ring
      _ ≤ h^q*(|t-c|/h)^q := mul_le_mul_of_nonneg_left raised (Real.rpow_nonneg h₀.le _)
      _ = |t-c|^q := by
        rw [← Real.mul_rpow h₀.le base,show h*(|t-c|/h)=|t-c| by field_simp [h₀.ne']]
      _ ≤ _ := Real.rpow_le_rpow (abs_nonneg _) (near t ht) q₀
  have xCont : Continuous (fun t : ℝ ↦ h^q/h*|t-c|) :=
    continuous_const.mul (continuous_id.sub continuous_const).abs
  have yCont : Continuous (fun t : ℝ ↦ |t|^q) := continuous_abs.rpow_const (fun _ ↦ Or.inr q₀)
  have comp := intervalIntegral.integral_mono_on (μ:=volume) ab.le (xCont.intervalIntegrable a b)
    (yCont.intervalIntegrable a b) point
  rw [intervalIntegral.integral_const_mul] at comp
  calc
    _ = (h^q/h)*(b-a)^2/4 := by change h^q*h/4=(h^q/h)*h^2/4; field_simp [h₀.ne']
    _ ≤ h^q/h*(∫ t in a..b, |t-c|) := by
      rw [show h^q/h*(b-a)^2/4=(h^q/h)*((b-a)^2/4) by ring]
      exact mul_le_mul_of_nonneg_left (localReplay23_absolute_interval_integral_floor ac cb)
        (div_nonneg (Real.rpow_nonneg h₀.le _) h₀.le)
    _ ≤ _ := comp

private theorem localReplay23_small_anchor_slab_power {q η x e : ℝ} (q₀ : 0≤q) (q₁ : q≤1)
    (η₀ : 0<η) (η₁ : η≤1/2) (xe : x<e) :
    let R := e-x
    let U := |x|+|e|
    let h := η*R/2
    h*η*U^q/16≤∫ t in e-h..e, |t|^q := by
  let R := e-x
  let U := |x|+|e|
  let h := η*R/2
  have R₀ : 0<R := sub_pos.mpr xe
  have h₀ : 0<h := by dsimp only [h]; positivity
  have U₀ : 0≤U := by dsimp only [U]; positivity
  have rcap : h≤R/4 := by
    dsimp only [h]
    linarith only [mul_le_mul_of_nonneg_right η₁ R₀.le]
  have absX : |x|≤|e|+R := by
    have t := abs_sub_abs_le_abs_sub x e
    rw [abs_of_nonpos (sub_nonpos.mpr xe.le)] at t
    dsimp only [R]
    linarith only [t]
  change h*η*U^q/16≤∫ t in e-h..e, |t|^q
  rcases le_or_gt (R/2) |e| with big | little
  · have floorT (t : ℝ) (ht : t∈Icc (e-h) e) : U/8≤|t| := by
      have diff := abs_sub_abs_le_abs_sub e t
      rw [abs_of_nonneg (sub_nonneg.mpr ht.2)] at diff
      dsimp only [U]
      linarith only [diff,ht.1,big,rcap,absX]
    have point (t : ℝ) (ht : t∈Icc (e-h) e) : U^q/8≤|t|^q := calc
      _ ≤ U^q*(1/8:ℝ)^q := by
        have power : (1/8:ℝ)≤(1/8:ℝ)^q := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge' (y:=1) (by norm_num : (0:ℝ)≤1/8) (by norm_num) q₀ q₁
        rw [show U^q/8=U^q*(1/8) by ring]
        exact mul_le_mul_of_nonneg_left power (Real.rpow_nonneg U₀ _)
      _ = (U/8)^q := by rw [show U/8=U*(1/8) by ring,Real.mul_rpow U₀ (by norm_num)]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (floorT t ht) q₀
    have continuous : Continuous (fun t : ℝ ↦ |t|^q) :=
      continuous_abs.rpow_const (fun _ ↦ Or.inr q₀)
    have comp := intervalIntegral.integral_mono_on (μ:=volume) (show e-h≤e by linarith only [h₀])
      (continuous_const.intervalIntegrable (e-h) e) (continuous.intervalIntegrable (e-h) e) point
    rw [intervalIntegral.integral_const,smul_eq_mul,show e-(e-h)=h by ring] at comp
    have low := mul_le_mul_of_nonneg_right η₁
      (mul_nonneg h₀.le (Real.rpow_nonneg U₀ q))
    linarith only [comp,low,mul_nonneg h₀.le (Real.rpow_nonneg U₀ q)]
  · have comparable : (η/4)*U≤h := by
      dsimp only [h]
      have r : U≤2*R := by dsimp only [U]; linarith only [little,absX]
      nlinarith only [mul_le_mul_of_nonneg_left r η₀.le]
    have pow : (η/4)*U^q≤h^q := calc
      _ ≤ (η/4)^q*U^q := by
        have first : η/4≤(η/4)^q := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' (y:=1)
            (show 0≤η/4 by positivity) (show η/4≤1 by linarith only [η₁]) q₀ q₁
        exact mul_le_mul_of_nonneg_right first (Real.rpow_nonneg U₀ _)
      _ = ((η/4)*U)^q := (Real.mul_rpow (by positivity) U₀).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) comparable q₀
    have moment := localReplay23_absolute_power_interval_integral_floor q₀ q₁ (show e-h<e by linarith only [h₀])
    rw [show e-(e-h)=h by ring] at moment
    have scaled := mul_le_mul_of_nonneg_right pow h₀.le
    linarith only [scaled,moment]

private theorem localReplay23_right_anchor_gain_step {p η x e : ℝ} (hp : 2<p) (hp₃ : p≤3)
    (η₀ : 0<η) (η₁ : η≤1/2) (xe : x<e) :
    let R := e-x
    let U := |x|+|e|
    let h := η*R/2
    (η^2/64)*(p*(p-1)*U^(p-2)*R^2) ≤
      scalarPowerBregman p x e-scalarPowerBregman p x (e-h) := by
  let R := e-x
  let U := |x|+|e|
  let h := η*R/2
  let A := p*(p-1)*(R/2)
  let q := p-2
  have R₀ : 0<R := sub_pos.mpr xe
  have P₀ : 0<p := by linarith only [hp]
  have P₁ : 0<p-1 := by linarith only [hp]
  have A₀ : 0≤A := by dsimp only [A]; positivity
  have h₀ : 0<h := by dsimp only [h]; positivity
  have half : h≤R/2 := by
    dsimp only [h]
    nlinarith only [mul_le_mul_of_nonneg_right η₁ R₀.le, R₀]
  have q₀ : 0≤q := by dsimp only [q]; linarith only [hp]
  have q₁ : q≤1 := by dsimp only [q]; linarith only [hp₃]
  have ab : e-h≤e := by linarith only [h₀]
  have powCont : Continuous (fun t : ℝ ↦ |t|^q) := continuous_abs.rpow_const (fun _ ↦ Or.inr q₀)
  have fCont : Continuous (fun t : ℝ ↦ p*(p-1)*|t|^q*(t-x)) :=
    (continuous_const.mul powCont).mul (continuous_id.sub continuous_const)
  have typed : IntervalIntegrable (fun t : ℝ ↦ p*(p-1)*|t|^q*(t-x)) volume (e-h) e :=
    fCont.intervalIntegrable _ _
  have diff := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ localReplay23_scalar_power_bregman_anchor_derivative hp x t) typed
  have point (t : ℝ) (ht : t∈Icc (e-h) e) : A*|t|^q≤p*(p-1)*|t|^q*(t-x) := by
    have lower : R/2≤t-x := by dsimp only [R] at half ⊢; linarith only [ht.1,half]
    dsimp only [A]
    have comp := mul_le_mul_of_nonneg_left lower (show 0≤p*(p-1)*|t|^q by positivity)
    nlinarith only [comp]
  have lhsContinuous : Continuous (fun t : ℝ ↦ A*|t|^q) := continuous_const.mul powCont
  have integral := intervalIntegral.integral_mono_on ab (lhsContinuous.intervalIntegrable _ _) typed point
  rw [intervalIntegral.integral_const_mul,diff] at integral
  have moment := localReplay23_small_anchor_slab_power q₀ q₁ η₀ η₁ xe
  change h*η*U^q/16≤∫ t in e-h..e, |t|^q at moment
  calc
    _ = A*(h*η*U^q/16) := by dsimp only [A,h,q]; ring
    _ ≤ A*(∫ t in e-h..e, |t|^q) := mul_le_mul_of_nonneg_left moment A₀
    _ ≤ _ := integral

private theorem localReplay23_scalar_bregman_gain_of_right_anchor {p η x y z w : ℝ}
    (hp : 2<p) (hp₃ : p≤3) (η₀ : 0<η) (η₁ : η≤1/2)
    (yw : y≤w) (wz : w≤z) (xw : x≤w) (apart : η*(z-y)≤z-w) :
    scalarPowerBregman p x w≤(1-η^2/32)*(scalarPowerBregman p x y+scalarPowerBregman p x z) := by
  let D (v : ℝ) := scalarPowerBregman p x v
  let q := p-2
  let R := z-x
  let U := |x|+|z|
  let C := p*(p-1)*U^q*R^2
  let δ := η^2/32
  have hp₀ : 0<p := by linarith only [hp]
  have hp₁ : 0<p-1 := by linarith only [hp]
  have δ₀ : 0≤δ := by dsimp only [δ]; positivity
  have δmax : δ≤1/49 := by
    dsimp only [δ]
    nlinarith only [pow_le_pow_left₀ η₀.le η₁ 2]
  have Dy : 0≤D y := (show 0≤p*(p-1)/12*(|x|+|y|)^(p-2)*(x-y)^2 by positivity).trans
    (scalar_power_bregman_bounds hp hp₃ x y).1
  have Dz : 0≤D z := (show 0≤p*(p-1)/12*(|x|+|z|)^(p-2)*(x-z)^2 by positivity).trans
    (scalar_power_bregman_bounds hp hp₃ x z).1
  have mono := localReplay23_scalar_power_bregman_anchor_monotone hp x
  have Dw : D w≤D z := mono xw (xw.trans wz) wz
  have R₀ : 0≤R := sub_nonneg.mpr (xw.trans wz)
  have DzUpper : D z≤C/2 := (scalar_power_bregman_bounds hp hp₃ x z).2.trans_eq
    (by dsimp only [C,U,R,q]; ring)
  change D w≤(1-δ)*(D y+D z)
  rcases R₀.eq_or_lt with zero | Rpos
  · have Czero : C=0 := by dsimp only [C]; rw [← zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
    have DzZero : D z=0 := le_antisymm (by linarith only [DzUpper,Czero]) Dz
    rw [DzZero,add_zero]
    exact (Dw.trans_eq DzZero).trans (mul_nonneg (by linarith only [δmax]) Dy)
  by_cases near : z-y≤R/2
  · have close : R/2≤|x-y| := by
      have xy : x≤y := by dsimp only [R] at near; linarith only [near,R₀]
      rw [abs_of_nonpos (sub_nonpos.mpr xy)]
      dsimp only [R] at near ⊢
      linarith only [near]
    have ucap : U/2≤|x|+|y| := by
      have yz : y≤z := yw.trans wz
      have d1 := abs_sub_abs_le_abs_sub z y
      rw [abs_of_nonneg (sub_nonneg.mpr yz)] at d1
      have d2 := abs_sub z x
      rw [abs_of_nonneg (sub_nonneg.mpr (xw.trans wz))] at d2
      dsimp only [U,R] at near ⊢
      linarith only [near,d1,d2]
    have U₀ : 0≤U := by dsimp only [U]; positivity
    have Wpow : U^q/2≤(|x|+|y|)^q := calc
      _ = U^q*(1/2) := by ring
      _ ≤ U^q*(1/2:ℝ)^q := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg U₀ _)
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' (y:=1)
          (by norm_num : (0:ℝ)≤1/2) (by norm_num)
          (show 0≤q by dsimp only [q]; linarith only [hp])
          (show q≤1 by dsimp only [q]; linarith only [hp₃])
      _ = (U/2)^q := by rw [show U/2=U*(1/2) by ring,Real.mul_rpow U₀ (by norm_num)]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) ucap (by dsimp only [q]; linarith only [hp])
    have sq : (R/2)^2≤(x-y)^2 := by
      rw [← sq_abs (x-y)]
      exact pow_le_pow_left₀ (by positivity) close 2
    have comparison : C/96≤D y := calc
      _ = p*(p-1)/12*(U^q/2)*(R/2)^2 := by dsimp only [C]; ring
      _ ≤ p*(p-1)/12*(|x|+|y|)^q*(x-y)^2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left Wpow (by positivity)) sq (by positivity) (by positivity)
      _ ≤ _ := (scalar_power_bregman_bounds hp hp₃ x y).1
    have comp : D z≤(48/49:ℝ)*(D y+D z) := by linarith only [DzUpper,comparison]
    exact Dw.trans (comp.trans (mul_le_mul_of_nonneg_right
      (by linarith only [δmax] : (48/49:ℝ)≤1-δ) (add_nonneg Dy Dz)))
  · let h := η*R/2
    have shift : w≤z-h := by
      dsimp only [h]
      have distance : R/2≤z-y := (lt_of_not_ge near).le
      linarith only [apart,mul_le_mul_of_nonneg_left distance η₀.le]
    have shiftD : D w≤D (z-h) := mono xw (xw.trans shift) shift
    have gain := localReplay23_right_anchor_gain_step hp hp₃ η₀ η₁ (sub_pos.mp Rpos)
    change (η^2/64)*C≤D z-D (z-h) at gain
    have δD : δ*D z≤(η^2/64)*C := by
      have h := mul_le_mul_of_nonneg_left DzUpper δ₀
      dsimp only [δ] at h ⊢
      nlinarith only [h]
    calc
      D w ≤ (1-δ)*D z := by nlinarith only [shiftD,gain,δD]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left Dy) (by linarith only [δmax])

private theorem localReplay23_scalar_bregman_gain_ordered {p η θ : ℝ} (hp : 2<p) (hp₃ : p≤3)
    (η₀ : 0<η) (η₁ : η≤1/2) (θ₀ : η≤θ) (θ₁ : θ≤1-η)
    (x y z : ℝ) (yz : y≤z) :
    scalarPowerBregman p x ((1-θ)*y+θ*z) ≤
      (1-η^2/32)*(scalarPowerBregman p x y+scalarPowerBregman p x z) := by
  let w := (1-θ)*y+θ*z
  have d₀ : 0≤z-y := sub_nonneg.mpr yz
  have upper : η*(z-y)≤z-w := by
    dsimp only [w]
    linarith only [mul_le_mul_of_nonneg_right (show η≤1-θ by linarith only [θ₁]) d₀]
  have lower : η*(z-y)≤w-y := by
    dsimp only [w]
    linarith only [mul_le_mul_of_nonneg_right θ₀ d₀]
  have gap₀ : 0≤η*(z-y) := mul_nonneg η₀.le d₀
  have yw : y≤w := sub_nonneg.mp (gap₀.trans lower)
  have wz : w≤z := sub_nonneg.mp (gap₀.trans upper)
  rcases le_total x w with xw | wx
  · exact localReplay23_scalar_bregman_gain_of_right_anchor hp hp₃ η₀ η₁ yw wz xw upper
  · have reflected : η*((-y)-(-z))≤(-y)-(-w) := by linarith only [lower]
    have h := localReplay23_scalar_bregman_gain_of_right_anchor hp hp₃ η₀ η₁
      (neg_le_neg wz) (neg_le_neg yw) (neg_le_neg wx) reflected
    simp only [localReplay23_scalar_power_bregman_neg] at h
    simpa only [add_comm (scalarPowerBregman p x z)] using h

/-- Uniform strict control of the anchored Bregman gap at a weighted
average, with no coordinate sign condition and no lower amplitude bound. -/
theorem scalar_bregman_anchor_gain {p η θ : ℝ} (hp : 2<p) (hp₃ : p≤3)
    (η₀ : 0<η) (η₁ : η≤1/2) (θ₀ : η≤θ) (θ₁ : θ≤1-η) (x y z : ℝ) :
    scalarPowerBregman p x ((1-θ)*y+θ*z) ≤
      (1-η^2/32)*(scalarPowerBregman p x y+scalarPowerBregman p x z) := by
  rcases le_total y z with yz | zy
  · exact localReplay23_scalar_bregman_gain_ordered hp hp₃ η₀ η₁ θ₀ θ₁ x y z yz
  · have h := localReplay23_scalar_bregman_gain_ordered hp hp₃ η₀ η₁
      (show η≤1-θ by linarith only [θ₁]) (show 1-θ≤1-η by linarith only [θ₀]) x z y zy
    rw [show (1-(1-θ))*z+(1-θ)*y=(1-θ)*y+θ*z by ring] at h
    exact h.trans_eq (by ring)

end HlawkaSchatten.MiddlePrimal
end

section
namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

noncomputable def weightedPowerJensen (p a b x y : ℝ) : ℝ :=
  a*|x|^p+b*|y|^p-(a+b)*|((a*x+b*y)/(a+b))|^p

private theorem localReplay24_weighted_power_jensen_bregman {p a b : ℝ} (hp : 2<p) (hp₃ : p≤3)
    (ha : 0<a) (hb : 0<b) (x y : ℝ) :
    a*(1-6*(a/(a+b)))*scalarPowerBregman p x y ≤ weightedPowerJensen p a b x y ∧
      weightedPowerJensen p a b x y ≤ a*scalarPowerBregman p x y := by
  let S := a+b
  let r := a/S
  have S₀ : 0<S := add_pos ha hb
  have r₀ : 0≤r := div_nonneg ha.le S₀.le
  have r₁ : r≤1 := (div_le_one S₀).2 (by dsimp only [S]; linarith only [hb])
  have mulA : S*r=a := by dsimp only [r]; field_simp [S₀.ne']
  have mulB : S*(1-r)=b := by
    calc
      _ = S-S*r := by ring
      _ = _ := by rw [mulA]; dsimp only [S]; ring
  have mean : (a*x+b*y)/S=y+r*(x-y) := by
    apply (div_eq_iff S₀.ne').2
    calc
      _ = a*x+b*y := rfl
      _ = S*y+a*(x-y) := by dsimp only [S]; ring
      _ = (y+r*(x-y))*S := by rw [← mulA]; ring
  have expr : weightedPowerJensen p a b x y =
      S*((1-r)*|y|^p+r*|x|^p-|y+r*(x-y)|^p) := by
    change a*|x|^p+b*|y|^p-S*|((a*x+b*y)/S)|^p=_
    rw [mean, ← mulA, ← mulB]
    ring
  have ⟨lower,upper⟩ := scalar_short_jensen_bregman_comparison hp hp₃ x y r₀ r₁
  have lower' := mul_le_mul_of_nonneg_left lower S₀.le
  have upper' := mul_le_mul_of_nonneg_left upper S₀.le
  rw [← expr,show S*(r*(1-6*r)*scalarPowerBregman p x y)=
    a*(1-6*r)*scalarPowerBregman p x y by rw [← mulA]; ring] at lower'
  rw [← expr,show S*(r*scalarPowerBregman p x y)=a*scalarPowerBregman p x y by rw [← mulA]; ring]
    at upper'
  exact ⟨lower',upper'⟩

/-- The scalar perspective has a uniform Jensen margin when one weight
is sufficiently small and its two complementary weights are comparable. -/
theorem scalar_one_short_jensen_ratio {p a b c η : ℝ} (hp : 2<p) (hp₃ : p≤3)
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (η₀ : 0<η) (η₁ : η≤1/2) (lowerB : η≤b/(b+c)) (lowerC : η≤c/(b+c))
    (shortB : a/(a+b)≤η^2/768) (shortC : a/(a+c)≤η^2/768)
    (x y z : ℝ) :
    weightedPowerJensen p a (b+c) x ((b*y+c*z)/(b+c)) ≤
      (1-η^2/64)*(weightedPowerJensen p a b x y+weightedPowerJensen p a c x z) := by
  let θ := c/(b+c)
  let w := (b*y+c*z)/(b+c)
  let δ := η^2/32
  let D (v : ℝ) := scalarPowerBregman p x v
  have hp₀ : 0<p := by linarith only [hp]
  have hp₁ : 0<p-1 := by linarith only [hp]
  have δ₀ : 0≤δ := by dsimp only [δ]; positivity
  have δ₁ : δ≤1 := by
    dsimp only [δ]
    nlinarith only [pow_le_pow_left₀ η₀.le η₁ 2]
  have denom := add_pos hb hc
  have θ₀ : η≤θ := lowerC
  have θ₁ : θ≤1-η := by
    have h : 1-θ=b/(b+c) := by dsimp only [θ]; field_simp [denom.ne']; ring
    linarith only [h,lowerB]
  have mean : (1-θ)*y+θ*z=w := by
    dsimp only [θ,w]
    field_simp [denom.ne']
    ring
  have gain := scalar_bregman_anchor_gain hp hp₃ η₀ η₁ θ₀ θ₁ x y z
  rw [mean] at gain
  have Dy : 0≤D y := (show 0≤p*(p-1)/12*(|x|+|y|)^(p-2)*(x-y)^2 by positivity).trans
    (scalar_power_bregman_bounds hp hp₃ x y).1
  have Dz : 0≤D z := (show 0≤p*(p-1)/12*(|x|+|z|)^(p-2)*(x-z)^2 by positivity).trans
    (scalar_power_bregman_bounds hp hp₃ x z).1
  have jy := (localReplay24_weighted_power_jensen_bregman hp hp₃ ha hb x y).1
  have jz := (localReplay24_weighted_power_jensen_bregman hp hp₃ ha hc x z).1
  have jt := (localReplay24_weighted_power_jensen_bregman hp hp₃ ha denom x w).2
  have ycoef : a*(1-δ/4)≤a*(1-6*(a/(a+b))) := mul_le_mul_of_nonneg_left
    (by dsimp only [δ]; linarith only [shortB]) ha.le
  have zcoef : a*(1-δ/4)≤a*(1-6*(a/(a+c))) := mul_le_mul_of_nonneg_left
    (by dsimp only [δ]; linarith only [shortC]) ha.le
  have other : a*(1-δ/4)*(D y+D z) ≤ weightedPowerJensen p a b x y+weightedPowerJensen p a c x z := by
    rw [mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_right ycoef Dy).trans jy)
      ((mul_le_mul_of_nonneg_right zcoef Dz).trans jz)
  have δcoef : 1-δ≤(1-δ/2)*(1-δ/4) := by nlinarith only [δ₀,sq_nonneg δ]
  rw [show η^2/64=δ/2 by dsimp only [δ]; ring]
  change weightedPowerJensen p a (b+c) x w ≤
    (1-δ/2)*(weightedPowerJensen p a b x y+weightedPowerJensen p a c x z)
  calc
    _ ≤ a*D w := jt
    _ ≤ a*(1-δ)*(D y+D z) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left gain ha.le
    _ ≤ (1-δ/2)*(a*(1-δ/4)*(D y+D z)) := by
      have h := mul_le_mul_of_nonneg_right δcoef (mul_nonneg ha.le (add_nonneg Dy Dz))
      nlinarith only [h]
    _ ≤ _ := mul_le_mul_of_nonneg_left other (by linarith only [δ₁])

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

noncomputable def projectiveBlend (a b : ℝ) (u v : Fin 3→ℝ) : Fin 3→ℝ :=
  (a/(a+b))•u+(b/(a+b))•v

private noncomputable def powerGap (p a b : ℝ) (u v : Fin 3→ℝ) : ℝ :=
  ∑ j, weightedPowerJensen p a b (u j) (v j)

theorem projectiveBlend_coordinate {a b : ℝ} (u v : Fin 3→ℝ) (j : Fin 3) :
    projectiveBlend a b u v j=(a*u j+b*v j)/(a+b) := by
  simp only [projectiveBlend,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_div]
  ring

theorem projectiveBlend_complement {a b : ℝ} (h : 0<a+b) (u v : Fin 3→ℝ) :
    projectiveBlend a b u v=(1-a/(a+b))•v+(a/(a+b))•u := by
  have eq : 1-a/(a+b)=b/(a+b) := by field_simp [h.ne']; ring
  rw [eq,projectiveBlend,add_comm]

theorem projectiveBlend_scale {a b : ℝ} (h : 0<a+b) (u v : Fin 3→ℝ) :
    (a+b)•projectiveBlend a b u v=a•u+b•v := by
  ext j
  rw [Pi.smul_apply,smul_eq_mul,projectiveBlend_coordinate]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [h.ne']

private theorem localReplay27_powerGap_eq (p a b : ℝ) (u v : Fin 3→ℝ) :
    powerGap p a b u v=a*powerSum p u+b*powerSum p v-(a+b)*powerSum p (projectiveBlend a b u v) := by
  simp only [powerGap,weightedPowerJensen,powerSum,projectiveBlend_coordinate,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum]

private theorem localReplay27_powerGap_nonneg {p a b : ℝ} (hp : 1≤p) (ha : 0<a) (hb : 0<b) (u v : Fin 3→ℝ) :
    0≤powerGap p a b u v := by
  let S := a+b
  let r := a/S
  have S₀ : 0<S := add_pos ha hb
  have r₀ : 0≤r := div_nonneg ha.le S₀.le
  have r₁ : r≤1 := (div_le_one S₀).2 (by dsimp only [S]; linarith only [hb])
  have h := power_sum_weighted_blend_le hp r₀ r₁ u v
  rw [← projectiveBlend_complement S₀ u v] at h
  have mulA : S*r=a := by dsimp only [r]; field_simp [S₀.ne']
  have mulB : S*(1-r)=b := by
    calc
      _ = S-S*r := by ring
      _ = _ := by rw [mulA]; dsimp only [S]; ring
  have comp := mul_le_mul_of_nonneg_left h S₀.le
  have split : S*((1-r)*powerSum p v+r*powerSum p u)=a*powerSum p u+b*powerSum p v := calc
    _ = (S*r)*powerSum p u+(S*(1-r))*powerSum p v := by ring
    _ = _ := by rw [mulA,mulB]
  rw [split] at comp
  rw [localReplay27_powerGap_eq]
  change 0≤a*powerSum p u+b*powerSum p v-S*powerSum p (projectiveBlend a b u v)
  exact sub_nonneg.mpr comp

private theorem localReplay27_projective_pair_gap_comparison {p R a b : ℝ} (hp : 2<p) (R₀ : 0≤R)
    (ha : 0<a) (hb : 0<b) (u v : Fin 3→ℝ) (up : u 0=1) (vp : v 0=1)
    (uc : powerSum p u≤1+R) (vc : powerSum p v≤1+R) :
    (1-2*R)/p*powerGap p a b u v≤pairGap (lpNorm p) (a•u) (b•v) ∧
      pairGap (lpNorm p) (a•u) (b•v)≤1/p*powerGap p a b u v := by
  let S := a+b
  let r := a/S
  let w := projectiveBlend a b u v
  have hp₀ : 0<p := by linarith only [hp]
  have S₀ : 0<S := add_pos ha hb
  have r₀ : 0≤r := div_nonneg ha.le S₀.le
  have r₁ : r≤1 := (div_le_one S₀).2 (by dsimp only [S]; linarith only [hb])
  have ⟨lower,upper⟩ := sparse_projected_norm_jensen_bounds hp R₀ r₀ r₁ u v up vp uc vc
  change (1-2*R)/p*((1-r)*powerSum p v+r*powerSum p u - powerSum p ((1-r)•v+r•u)) ≤
    (1-r)*lpNorm p v+r*lpNorm p u-lpNorm p ((1-r)•v+r•u) at lower
  change (1-r)*lpNorm p v+r*lpNorm p u-lpNorm p ((1-r)•v+r•u) ≤
    1/p*((1-r)*powerSum p v+r*powerSum p u-powerSum p ((1-r)•v+r•u)) at upper
  rw [← projectiveBlend_complement S₀ u v] at lower upper
  have mulA : S*r=a := by dsimp only [r]; field_simp [S₀.ne']
  have mulB : S*(1-r)=b := by
    calc
      _ = S-S*r := by ring
      _ = _ := by rw [mulA]; dsimp only [S]; ring
  have powerExpr : powerGap p a b u v=S*((1-r)*powerSum p v+r*powerSum p u-powerSum p w) := by
    rw [localReplay27_powerGap_eq]
    change a*powerSum p u+b*powerSum p v-S*powerSum p w=_
    rw [← mulA,← mulB]
    ring
  have normExpr : pairGap (lpNorm p) (a•u) (b•v)=S*((1-r)*lpNorm p v+r*lpNorm p u-lpNorm p w) := by
    rw [pairGap, ← projectiveBlend_scale S₀ u v,
      lpNorm_smul hp₀,lpNorm_smul hp₀,lpNorm_smul hp₀,abs_of_pos ha,abs_of_pos hb,abs_of_pos S₀]
    change a*lpNorm p u+b*lpNorm p v-S*lpNorm p w=_
    rw [← mulA,← mulB]
    ring
  rw [powerExpr,normExpr]
  have a := mul_le_mul_of_nonneg_left lower S₀.le
  have b := mul_le_mul_of_nonneg_left upper S₀.le
  exact ⟨by nlinarith only [a],by nlinarith only [b]⟩

/-- For a one-short triple projectively near a common coordinate axis,
the Hlawka deficit is nonnegative even when both tails of every row are nonzero. -/
theorem sparse_projective_short_row_nonnegative {p K a b c η R : ℝ} (hp : 2<p) (hp₃ : p≤3)
    (hK : 1≤K) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (η₀ : 0<η) (η₁ : η≤1/2) (bFloor : η≤b/(b+c)) (cFloor : η≤c/(b+c))
    (ab : a/(a+b)≤η^2/768) (ac : a/(a+c)≤η^2/768)
    (R₀ : 0≤R) (R₁ : R≤η^2/128)
    (u v w : Fin 3→ℝ) (up : u 0=1) (vp : v 0=1) (wp : w 0=1)
    (uc : powerSum p u≤1+R) (vc : powerSum p v≤1+R) (wc : powerSum p w≤1+R) :
    0≤hlawkaDeficit p K (a•u) (b•v) (c•w) := by
  let L := b+c
  let m := projectiveBlend b c v w
  let N (x : Fin 3→ℝ) := lpNorm p x
  let x := a•u
  let y := b•v
  let z := c•w
  have hp₀ : 0<p := by linarith only [hp]
  have hp₁ : 1≤p := by linarith only [hp]
  have L₀ : 0<L := add_pos hb hc
  have lm : L•m=y+z := projectiveBlend_scale L₀ v w
  have mpivot : m 0=1 := by
    rw [show m 0=projectiveBlend b c v w 0 from rfl,projectiveBlend_coordinate,vp,wp,mul_one,mul_one]
    exact div_self L₀.ne'
  have mc : powerSum p m≤1+R := by
    rw [show m=projectiveBlend b c v w from rfl,projectiveBlend_complement L₀ v w]
    have r₀ : 0≤b/(b+c) := div_nonneg hb.le L₀.le
    have r₁ : b/(b+c)≤1 := (div_le_one L₀).2 (by linarith only [hc])
    exact (power_sum_weighted_blend_le hp₁ r₀ r₁ v w).trans (by
      linarith only [mul_le_mul_of_nonneg_left wc (sub_nonneg.mpr r₁),mul_le_mul_of_nonneg_left vc r₀])
  have powerRatio : powerGap p a L u m≤(1-η^2/64)*(powerGap p a b u v+powerGap p a c u w) := by
    have each (j : Fin 3) : weightedPowerJensen p a L (u j) (m j) ≤
        (1-η^2/64)*(weightedPowerJensen p a b (u j) (v j)+weightedPowerJensen p a c (u j) (w j)) := by
      rw [show m j=projectiveBlend b c v w j from rfl,projectiveBlend_coordinate]
      exact scalar_one_short_jensen_ratio hp hp₃ ha hb hc η₀ η₁ bFloor cFloor ab ac (u j) (v j) (w j)
    have sum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ ↦ each j)
    simpa only [powerGap,← Finset.mul_sum, Finset.sum_add_distrib] using sum
  have uv := (localReplay27_projective_pair_gap_comparison hp R₀ ha hb u v up vp uc vc).1
  have uw := (localReplay27_projective_pair_gap_comparison hp R₀ ha hc u w up wp uc wc).1
  have across := (localReplay27_projective_pair_gap_comparison hp R₀ ha L₀ u m up mpivot uc mc).2
  rw [lm] at across
  have gapsNonneg := add_nonneg (localReplay27_powerGap_nonneg hp₁ ha hb u v) (localReplay27_powerGap_nonneg hp₁ ha hc u w)
  have adjusted : (1-η^2/64)/p≤(1-2*R)/p := div_le_div_of_nonneg_right (by linarith only [R₁]) hp₀.le
  have pairComparison : pairGap N x (y+z)≤pairGap N x y+pairGap N x z := by
    calc
      _ ≤ 1/p*powerGap p a L u m := across
      _ ≤ (1-η^2/64)/p*(powerGap p a b u v+powerGap p a c u w) := by
        have scaled := mul_le_mul_of_nonneg_left powerRatio (by positivity : 0≤1/p)
        exact scaled.trans_eq (by ring)
      _ ≤ (1-2*R)/p*(powerGap p a b u v+powerGap p a c u w) :=
        mul_le_mul_of_nonneg_right adjusted gapsNonneg
      _ ≤ _ := by rw [mul_add]; exact add_le_add uv uw
  have penalty := mul_nonneg (sub_nonneg.mpr hK) (pairGapSum_nonneg hp₁ x y z)
  change 0≤hlawkaDeficit p K x y z
  rw [hlawkaDeficit_eq]
  have totalGap : tripleGap N x y z=pairGap N y z+pairGap N x (y+z) := by
    unfold tripleGap pairGap
    rw [add_assoc x y z]
    ring
  rw [totalGap]
  unfold pairGapSum at penalty ⊢
  nlinarith only [pairComparison,penalty]

end HlawkaSchatten.MiddlePrimal
end

section
namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem weighted_quadratic_jensen_eq {a b : ℝ} (hs : 0<a+b) (x y : ℝ) :
    weightedPowerJensen 2 a b x y=a*b/(a+b)*(x-y)^2 := by
  simp only [weightedPowerJensen,Real.rpow_two,sq_abs]
  field_simp [hs.ne']
  ring

/-- The quadratic coordinate obeys the same short-row Jensen margin as
the power coordinate. Its direct variance bound needs only the stated mass ratios. -/
theorem scalar_one_short_quadratic_jensen_ratio {a b c η : ℝ}
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (η₀ : 0<η) (η₁ : η≤1/2)
    (lowerB : η≤b/(b+c)) (lowerC : η≤c/(b+c))
    (shortB : a/(a+b)≤η^2/768) (shortC : a/(a+c)≤η^2/768)
    (x y z : ℝ) :
    weightedPowerJensen 2 a (b+c) x ((b*y+c*z)/(b+c)) ≤
      (1-η^2/64)*(weightedPowerJensen 2 a b x y+weightedPowerJensen 2 a c x z) := by
  let θ := c/(b+c)
  let w := (b*y+c*z)/(b+c)
  let δ := η^2/32
  let U := (x-y)^2+(x-z)^2
  have δ₀ : 0≤δ := by dsimp only [δ]; positivity
  have δ₁ : δ≤1 := by dsimp only [δ]; nlinarith only [pow_le_pow_left₀ η₀.le η₁ 2]
  have δsmall : δ≤η := by
    dsimp only [δ]
    nlinarith only [mul_le_mul_of_nonneg_left η₁ η₀.le, η₀]
  have denom := add_pos hb hc
  have θ₀ : η≤θ := lowerC
  have θ₁ : θ≤1-η := by
    have h : 1-θ=b/(b+c) := by dsimp only [θ]; field_simp [denom.ne']; ring
    linarith only [h,lowerB]
  have mean : w=(1-θ)*y+θ*z := by dsimp only [θ,w]; field_simp [denom.ne']; ring
  have variance : (x-w)^2≤(1-θ)*(x-y)^2+θ*(x-z)^2 := by
    rw [mean]
    nlinarith only [mul_nonneg (mul_nonneg (by linarith only [θ₁,η₀] : 0≤1-θ)
      (η₀.le.trans θ₀)) (sq_nonneg (y-z))]
  have recent : (x-w)^2≤(1-δ)*U := calc
    _ ≤ (1-θ)*(x-y)^2+θ*(x-z)^2 := variance
    _ ≤ (1-δ)*(x-y)^2+(1-δ)*(x-z)^2 :=
      add_le_add (mul_le_mul_of_nonneg_right (by linarith only [θ₀,δsmall]) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (by linarith only [θ₁,δsmall]) (sq_nonneg _))
    _ = _ := by dsimp only [U]; ring
  have ycoef : a*(1-δ/4)≤a*b/(a+b) := by
    have frac : 1-a/(a+b)=b/(a+b) := by field_simp [(add_pos ha hb).ne']; ring
    rw [mul_div_assoc,← frac]
    apply mul_le_mul_of_nonneg_left _ ha.le
    dsimp only [δ]
    linarith only [shortB,sq_nonneg η]
  have zcoef : a*(1-δ/4)≤a*c/(a+c) := by
    have frac : 1-a/(a+c)=c/(a+c) := by field_simp [(add_pos ha hc).ne']; ring
    rw [mul_div_assoc,← frac]
    apply mul_le_mul_of_nonneg_left _ ha.le
    dsimp only [δ]
    linarith only [shortC,sq_nonneg η]
  have longCoef : a*(b+c)/(a+(b+c))≤a := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left ((div_le_one (add_pos ha denom)).2 (by linarith only [ha])) ha.le).trans_eq (mul_one a)
  have sumLower : a*(1-δ/4)*U≤a*b/(a+b)*(x-y)^2+a*c/(a+c)*(x-z)^2 := by
    dsimp only [U]
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right ycoef (sq_nonneg _))
      (mul_le_mul_of_nonneg_right zcoef (sq_nonneg _))
  have δcoef : 1-δ≤(1-δ/2)*(1-δ/4) := by nlinarith only [δ₀,sq_nonneg δ]
  rw [weighted_quadratic_jensen_eq (add_pos ha denom), weighted_quadratic_jensen_eq (add_pos ha hb),
    weighted_quadratic_jensen_eq (add_pos ha hc), show η^2/64=δ/2 by dsimp only [δ]; ring]
  calc
    _ ≤ a*(x-w)^2 := mul_le_mul_of_nonneg_right longCoef (sq_nonneg _)
    _ ≤ a*(1-δ)*U := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left recent ha.le
    _ ≤ (1-δ/2)*(a*(1-δ/4)*U) := by
      have h := mul_le_mul_of_nonneg_right δcoef (mul_nonneg ha.le (show 0≤U by dsimp only [U]; positivity))
      nlinarith only [h]
    _ ≤ _ := mul_le_mul_of_nonneg_left sumLower (by linarith only [δ₁])

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

def supportTwoProjectiveBox (s₀ ε : ℝ) (v : Fin 3→ℝ) : Prop :=
  |v 1-s₀|≤ε ∧ |v 2|≤ε

private theorem localReplay29_support_two_box_blend {r s₀ ε : ℝ} (r₀ : 0≤r) (r₁ : r≤1)
    (u v : Fin 3→ℝ) (hu : supportTwoProjectiveBox s₀ ε u) (hv : supportTwoProjectiveBox s₀ ε v) :
    supportTwoProjectiveBox s₀ ε ((1-r)•v+r•u) := by
  have bound (x y shift : ℝ) (a : |x-shift|≤ε) (b : |y-shift|≤ε) :
      |(1-r)*y+r*x-shift|≤ε := by
    rw [show (1-r)*y+r*x-shift=(1-r)*(y-shift)+r*(x-shift) by ring]
    calc
      _ ≤ |(1-r)*(y-shift)|+|r*(x-shift)| := abs_add_le _ _
      _ = (1-r)*|y-shift|+r*|x-shift| := by
        rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr r₁),abs_of_nonneg r₀]
      _ ≤ ε := by
        linarith only [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr r₁),mul_le_mul_of_nonneg_left a r₀]
  refine ⟨bound (u 1) (v 1) s₀ hu.1 hv.1,?_⟩
  have h := bound (u 2) (v 2) 0 (by simpa only [sub_zero] using hu.2)
    (by simpa only [sub_zero] using hv.2)
  simpa only [supportTwoProjectiveBox,sub_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using h

private noncomputable def supportTwoWeightedGap (p A B a b : ℝ) (u v : Fin 3→ℝ) : ℝ :=
  (A/2)*weightedPowerJensen 2 a b (u 1) (v 1)+
    B/(p*(p-1))*weightedPowerJensen p a b (u 2) (v 2)

private theorem localReplay29_projective_jensen_nonnegative {p a b : ℝ} (hp : 1≤p)
    (ha : 0<a) (hb : 0<b) (x y : ℝ) : 0≤weightedPowerJensen p a b x y := by
  let S := a+b
  have S₀ : 0<S := add_pos ha hb
  have wSum : a/S+b/S=1 := by rw [← add_div,show (a+b)/S=1 from div_self S₀.ne']
  have h := (moment_convex hp).2 (mem_univ x) (mem_univ y) (div_nonneg ha.le S₀.le)
    (div_nonneg hb.le S₀.le) wSum
  simp only [moment,smul_eq_mul] at h
  have mean : (a/S)*x+(b/S)*y=(a*x+b*y)/S := by rw [add_div]; ring
  rw [mean] at h
  have scaled := mul_le_mul_of_nonneg_left h S₀.le
  have eq : S*(a/S*|x|^p+b/S*|y|^p)=a*|x|^p+b*|y|^p := by field_simp [S₀.ne']
  rw [eq] at scaled
  exact sub_nonneg.mpr scaled

private theorem localReplay29_support_two_weighted_gap_comparison {p γ A B a b s₀ ε : ℝ}
    (hp : 2<p) (γ₀ : 0≤γ) (A₀ : 0<A) (B₀ : 0<B)
    (ha : 0<a) (hb : 0<b) (u v : Fin 3→ℝ) (up : u 0=1) (vp : v 0=1)
    (hu : supportTwoProjectiveBox s₀ ε u) (hv : supportTwoProjectiveBox s₀ ε v)
    (certificate : ∀ s t : ℝ, |s-s₀|≤ε→|t|≤ε→SupportTwoHessianCertificate p γ A B s t) :
    (1-γ)*supportTwoWeightedGap p A B a b u v≤pairGap (lpNorm p) (a•u) (b•v) ∧
      pairGap (lpNorm p) (a•u) (b•v)≤(1+γ)*supportTwoWeightedGap p A B a b u v := by
  let S := a+b
  let r := a/S
  let w := projectiveBlend a b u v
  let F := supportTwoBaseline p A B
  have hp₀ : 0<p := by linarith only [hp]
  have S₀ : 0<S := add_pos ha hb
  have r₀ : 0≤r := div_nonneg ha.le S₀.le
  have r₁ : r≤1 := (div_le_one S₀).2 (by dsimp only [S]; linarith only [hb])
  have seg (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : let w := (1-t)•v+t•u
      SupportTwoHessianCertificate p γ A B (w 1) (w 2) := by
    have h := localReplay29_support_two_box_blend ht.1 ht.2 u v hu hv
    exact certificate _ _ h.1 h.2
  have ⟨lower,upper⟩ := support_two_projected_jensen_comparison hp γ₀ A₀ B₀ r₀ r₁ u v up vp seg
  change (1-γ)*((1-r)*F v+r*F u-F ((1-r)•v+r•u))≤
    (1-r)*lpNorm p v+r*lpNorm p u-lpNorm p ((1-r)•v+r•u) at lower
  change (1-r)*lpNorm p v+r*lpNorm p u-lpNorm p ((1-r)•v+r•u)≤
    (1+γ)*((1-r)*F v+r*F u-F ((1-r)•v+r•u)) at upper
  rw [← projectiveBlend_complement S₀ u v] at lower upper
  have mulA : S*r=a := by dsimp only [r]; field_simp [S₀.ne']
  have mulB : S*(1-r)=b := by
    calc
      _ = S-S*r := by ring
      _ = _ := by rw [mulA]; dsimp only [S]; ring
  have sumF : supportTwoWeightedGap p A B a b u v=a*F u+b*F v-S*F w := by
    dsimp only [supportTwoWeightedGap,F,supportTwoBaseline,weightedPowerJensen]
    rw [Real.rpow_two,Real.rpow_two,Real.rpow_two,sq_abs,sq_abs,sq_abs]
    change _ = a*((A/2)*(u 1)^2+B/(p*(p-1))*|u 2|^p)+
      b*((A/2)*(v 1)^2+B/(p*(p-1))*|v 2|^p)-S*((A/2)*(w 1)^2+B/(p*(p-1))*|w 2|^p)
    rw [show w=projectiveBlend a b u v from rfl, projectiveBlend_coordinate, projectiveBlend_coordinate]
    ring
  have shapeF : supportTwoWeightedGap p A B a b u v=S*((1-r)*F v+r*F u-F w) := by
    rw [sumF,← mulA,← mulB]
    ring
  have normShape : pairGap (lpNorm p) (a•u) (b•v)=S*((1-r)*lpNorm p v+r*lpNorm p u-lpNorm p w) := by
    rw [pairGap, ← projectiveBlend_scale S₀ u v,
      lpNorm_smul hp₀,lpNorm_smul hp₀,lpNorm_smul hp₀,abs_of_pos ha,abs_of_pos hb,abs_of_pos S₀]
    change a*lpNorm p u+b*lpNorm p v-S*lpNorm p w=_
    rw [← mulA,← mulB]
    ring
  rw [shapeF,normShape]
  have lower' := mul_le_mul_of_nonneg_left lower S₀.le
  have upper' := mul_le_mul_of_nonneg_left upper S₀.le
  exact ⟨by nlinarith only [lower'],by nlinarith only [upper']⟩

/-- Checked coordinate intervals for the three normalized Hessian
coefficients give a one-short Hlawka neighborhood near common support two. -/
theorem support_two_projective_short_row_of_certificate {p K a b c η γ A B s₀ ε : ℝ}
    (hp : 2<p) (hp₃ : p≤3) (hK : 1≤K) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (η₀ : 0<η) (η₁ : η≤1/2) (bFloor : η≤b/(b+c)) (cFloor : η≤c/(b+c))
    (ab : a/(a+b)≤η^2/768) (ac : a/(a+c)≤η^2/768)
    (γ₀ : 0≤γ) (γ₁ : γ≤η^2/128) (A₀ : 0<A) (B₀ : 0<B)
    (u v w : Fin 3→ℝ) (up : u 0=1) (vp : v 0=1) (wp : w 0=1)
    (hu : supportTwoProjectiveBox s₀ ε u) (hv : supportTwoProjectiveBox s₀ ε v)
    (hw : supportTwoProjectiveBox s₀ ε w)
    (certificate : ∀ s t : ℝ, |s-s₀|≤ε→|t|≤ε→SupportTwoHessianCertificate p γ A B s t) :
    0≤hlawkaDeficit p K (a•u) (b•v) (c•w) := by
  let L := b+c
  let m := projectiveBlend b c v w
  let N (x : Fin 3→ℝ) := lpNorm p x
  let x := a•u
  let y := b•v
  let z := c•w
  let J := supportTwoWeightedGap p A B
  have p₀ : 0<p := by linarith only [hp]
  have pminus : 0<p-1 := by linarith only [hp]
  have hp₁ : 1≤p := by linarith only [hp]
  have L₀ : 0<L := add_pos hb hc
  have lm : L•m=y+z := projectiveBlend_scale L₀ v w
  have mpivot : m 0=1 := by
    rw [show m 0=projectiveBlend b c v w 0 from rfl,projectiveBlend_coordinate,vp,wp,mul_one,mul_one]
    exact div_self L₀.ne'
  have hm : supportTwoProjectiveBox s₀ ε m := by
    rw [show m=projectiveBlend b c v w from rfl,projectiveBlend_complement L₀ v w]
    exact localReplay29_support_two_box_blend (div_nonneg hb.le L₀.le)
      ((div_le_one L₀).2 (by linarith only [hc])) v w hv hw
  have ratio : J a L u m≤(1-η^2/64)*(J a b u v+J a c u w) := by
    have q := scalar_one_short_quadratic_jensen_ratio ha hb hc η₀ η₁ bFloor cFloor ab ac (u 1) (v 1) (w 1)
    have pGap := scalar_one_short_jensen_ratio hp hp₃ ha hb hc η₀ η₁ bFloor cFloor ab ac (u 2) (v 2) (w 2)
    rw [← projectiveBlend_coordinate] at q pGap
    dsimp only [J,supportTwoWeightedGap,L,m]
    have qComp := mul_le_mul_of_nonneg_left q (by positivity : 0≤A/2)
    have pComp := mul_le_mul_of_nonneg_left pGap (by positivity : 0≤B/(p*(p-1)))
    nlinarith only [qComp,pComp]
  have uv := (localReplay29_support_two_weighted_gap_comparison hp γ₀ A₀ B₀ ha hb u v up vp hu hv certificate).1
  have uw := (localReplay29_support_two_weighted_gap_comparison hp γ₀ A₀ B₀ ha hc u w up wp hu hw certificate).1
  have across := (localReplay29_support_two_weighted_gap_comparison hp γ₀ A₀ B₀ ha L₀ u m up mpivot hu hm certificate).2
  rw [lm] at across
  have nonneg (a b : ℝ) (ha : 0<a) (hb : 0<b) (u v : Fin 3→ℝ) : 0≤J a b u v :=
    add_nonneg (mul_nonneg (by positivity) (localReplay29_projective_jensen_nonnegative (by norm_num) ha hb _ _))
      (mul_nonneg (by positivity) (localReplay29_projective_jensen_nonnegative hp₁ ha hb _ _))
  have gapNonneg := add_nonneg (nonneg a b ha hb u v) (nonneg a c ha hc u w)
  have coeff : (1+γ)*(1-η^2/64)≤1-γ := by
    have h := mul_nonneg γ₀ (sq_nonneg η)
    nlinarith only [γ₁,h]
  have comparison : pairGap N x (y+z)≤pairGap N x y+pairGap N x z := by
    calc
      _ ≤ (1+γ)*J a L u m := across
      _ ≤ ((1+γ)*(1-η^2/64))*(J a b u v+J a c u w) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ratio (by linarith only [γ₀])
      _ ≤ (1-γ)*(J a b u v+J a c u w) := mul_le_mul_of_nonneg_right coeff gapNonneg
      _ ≤ _ := by rw [mul_add]; exact add_le_add uv uw
  have penalty := mul_nonneg (sub_nonneg.mpr hK) (pairGapSum_nonneg hp₁ x y z)
  change 0≤hlawkaDeficit p K x y z
  rw [hlawkaDeficit_eq]
  have totalGap : tripleGap N x y z=pairGap N y z+pairGap N x (y+z) := by
    unfold tripleGap pairGap
    rw [add_assoc x y z]
    ring
  rw [totalGap]
  unfold pairGapSum at penalty ⊢
  nlinarith only [comparison,penalty]

end HlawkaSchatten.MiddlePrimal
end

section
namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem localReplay30_scale_ratio_bounds {ρ r k : ℝ} (ρ₀ : 0≤ρ) (ρ₁ : ρ≤1/40)
    (r₀ : 0<r) (lo : 1-5*ρ≤r) (hi : r≤1+5*ρ) (k₀ : 0≤k) (k₂ : k≤2) :
    1-10*ρ≤(1/r)^k ∧ (1/r)^k≤1+16*ρ := by
  have a : 0<1+5*ρ := by linarith only [ρ₀]
  have b : 0<1-5*ρ := by linarith only [ρ₁]
  have low : 0<1/(1+5*ρ) := one_div_pos.mpr a
  have high : 1≤1/(1-5*ρ) := (one_le_div b).2 (by linarith only [ρ₀])
  have small : 1/(1+5*ρ)≤1 := (div_le_one a).2 (by linarith only [ρ₀])
  have ρ₂ : ρ^2≤(1/40)*ρ := by nlinarith only [mul_le_mul_of_nonneg_left ρ₁ ρ₀]
  have ρ₃ : 0≤ρ^3 := pow_nonneg ρ₀ _
  constructor
  · calc
      _ ≤ 1/(1+5*ρ)^2 := by
        apply (le_div_iff₀ (by positivity : 0<(1+5*ρ)^2)).2
        nlinarith only [sq_nonneg ρ,ρ₃]
      _ = (1/(1+5*ρ))^(2:ℝ) := by rw [Real.rpow_two,div_pow,one_pow]
      _ ≤ (1/(1+5*ρ))^k := Real.rpow_le_rpow_of_exponent_ge low small k₂
      _ ≤ _ := Real.rpow_le_rpow low.le (one_div_le_one_div_of_le r₀ hi) k₀
  · calc
      _ ≤ (1/(1-5*ρ))^k := Real.rpow_le_rpow (one_div_nonneg.mpr r₀.le)
        (one_div_le_one_div_of_le b lo) k₀
      _ ≤ (1/(1-5*ρ))^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le high k₂
      _ = 1/(1-5*ρ)^2 := by rw [Real.rpow_two,div_pow,one_pow]
      _ ≤ _ := by
        apply (div_le_iff₀ (by positivity : 0<(1-5*ρ)^2)).2
        nlinarith only [ρ₀,ρ₂,ρ₃]

/-- A rational relative radius for the fixed separable Hessian certificate.
The distinguished projective coordinate is 1 and the other nonzero center
coordinate has magnitude at most 1. -/
theorem support_two_hessian_certificate_of_relative_radius {p γ s₀ s t : ℝ}
    (hp : 2<p) (hp₃ : p≤3) (γ₀ : 0<γ) (γ₁ : γ≤1)
    (center : 0 < |s₀|) (unit : |s₀|≤1)
    (hs : |s-s₀|≤(γ/48)*|s₀|) (ht : |t|≤(γ/48)*|s₀|) :
    SupportTwoHessianCertificate p γ (supportTwoFirstCurvature p s₀ 0)
      (supportTwoSecondCurvature p s₀ 0) s t := by
  let ρ := γ/48
  let σ := |s₀|
  let q := p-2
  let k := 2-1/p
  let Y := |t|^p
  let X := |s|^p
  let X₀ := σ^p
  let D := 1+X+Y
  let D₀ := 1+X₀
  let E := (D₀/D)^k
  let P := (|s|/σ)^q
  let A := supportTwoFirstCurvature p s₀ 0
  let B := supportTwoSecondCurvature p s₀ 0
  let c₀ := supportTwoHessianScale p s₀ 0
  have hp₀ : 0<p := by linarith only [hp]
  have hp₁ : 0<p-1 := by linarith only [hp]
  have q₀ : 0≤q := by dsimp only [q]; linarith only [hp]
  have q₁ : q≤1 := by dsimp only [q]; linarith only [hp₃]
  have k₀ : 0≤k := by
    dsimp only [k]
    have frac : 1/p≤1 := (div_le_one hp₀).2 (by linarith only [hp])
    linarith only [frac]
  have k₂ : k≤2 := by dsimp only [k]; linarith only [one_div_nonneg.mpr hp₀.le]
  have ρ₀ : 0≤ρ := by dsimp only [ρ]; positivity
  have ρ₁ : ρ≤1/40 := by dsimp only [ρ]; linarith only [γ₁]
  have ρ₂ : ρ^2≤(1/40)*ρ := by nlinarith only [mul_le_mul_of_nonneg_left ρ₁ ρ₀]
  have ρ₃ : ρ^3≤(1/1600)*ρ := by
    have h := mul_le_mul_of_nonneg_right ρ₂ ρ₀
    linarith only [h,ρ₂]
  have σ₀ : 0<σ := center
  have σ₁ : σ≤1 := unit
  have spread := (abs_abs_sub_abs_le_abs_sub s s₀).trans hs
  have rsLo : 1-ρ≤|s|/σ := (le_div_iff₀ σ₀).2 (by
    change |(|s|-σ)|≤ρ*σ at spread
    linarith only [(abs_le.mp spread).1])
  have rsHi : |s|/σ≤1+ρ := (div_le_iff₀ σ₀).2 (by
    change |(|s|-σ)|≤ρ*σ at spread
    linarith only [(abs_le.mp spread).2])
  have sCap : |s|≤1+ρ := ((div_le_iff₀ σ₀).1 rsHi).trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left σ₁ (show 0≤1+ρ by positivity))
  have tCap : |t|≤ρ := ht.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left σ₁ ρ₀)
  have tUnit : |t|≤1 := tCap.trans (by linarith only [ρ₁])
  have pLo : 1-ρ≤P := calc
    _ = (1-ρ)^(1:ℝ) := (Real.rpow_one _).symm
    _ ≤ (1-ρ)^q := Real.rpow_le_rpow_of_exponent_ge' (by linarith only [ρ₁])
      (by linarith only [ρ₀]) q₀ q₁
    _ ≤ _ := Real.rpow_le_rpow (by linarith only [ρ₁]) rsLo q₀
  have pHi : P≤1+ρ := calc
    _ ≤ (1+ρ)^q := Real.rpow_le_rpow (div_nonneg (abs_nonneg _) σ₀.le) rsHi q₀
    _ ≤ (1+ρ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [ρ₀]) q₁
    _ = _ := Real.rpow_one _
  have relX : X/X₀=(|s|/σ)^p := (Real.div_rpow (abs_nonneg _) σ₀.le p).symm
  have x₀ : 0<X₀ := Real.rpow_pos_of_pos σ₀ _
  have x₁ : X₀≤1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow σ₀.le σ₁ hp₀.le
  have xLo : (1-3*ρ)*X₀≤X := by
    apply (le_div_iff₀ x₀).1
    rw [relX]
    calc
      _ ≤ (1-ρ)^3 := by nlinarith only [ρ₂,mul_nonneg (by linarith only [ρ₁] : 0≤3-ρ) (sq_nonneg ρ)]
      _ = (1-ρ)^(3:ℝ) := (Real.rpow_natCast _ 3).symm
      _ ≤ (1-ρ)^p := Real.rpow_le_rpow_of_exponent_ge (by linarith only [ρ₁])
        (by linarith only [ρ₀]) hp₃
      _ ≤ _ := Real.rpow_le_rpow (by linarith only [ρ₁]) rsLo hp₀.le
  have xHi : X≤(1+4*ρ)*X₀ := by
    apply (div_le_iff₀ x₀).1
    rw [relX]
    calc
      _ ≤ (1+ρ)^p := Real.rpow_le_rpow (div_nonneg (abs_nonneg _) σ₀.le) rsHi hp₀.le
      _ ≤ (1+ρ)^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [ρ₀]) hp₃
      _ = (1+ρ)^3 := Real.rpow_natCast _ 3
      _ ≤ _ := by nlinarith only [ρ₀,ρ₂,ρ₃]
  have y₀ : 0≤Y := Real.rpow_nonneg (abs_nonneg _) _
  have yHi : Y≤ρ := calc
    _ ≤ |t|^(1:ℝ) := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) tUnit zero_le_one
      (by linarith only [hp])
    _ = |t| := Real.rpow_one _
    _ ≤ _ := tCap
  have denom₀ : 0<D₀ := by dsimp only [D₀]; positivity
  have denom : 0<D := by dsimp only [D]; positivity
  have rLo : 1-5*ρ≤D/D₀ := (le_div_iff₀ denom₀).2 (by
    dsimp only [D,D₀]
    nlinarith only [xLo,y₀,ρ₀,mul_nonneg ρ₀ x₀.le])
  have rHi : D/D₀≤1+5*ρ := (div_le_iff₀ denom₀).2 (by
    dsimp only [D,D₀]
    nlinarith only [xHi,yHi,ρ₀,mul_nonneg ρ₀ x₀.le])
  have scale := localReplay30_scale_ratio_bounds ρ₀ ρ₁ (div_pos denom denom₀) rLo rHi k₀ k₂
  rw [one_div_div] at scale
  change 1-10*ρ≤E ∧ E≤1+16*ρ at scale
  have E₀ : 0≤E := Real.rpow_nonneg (div_nonneg denom₀.le denom.le) _
  have P₀ : 0≤P := Real.rpow_nonneg (div_nonneg (abs_nonneg _) σ₀.le) _
  have DenRatio₀ : 1-3*ρ≤(1+X)/D₀ := (le_div_iff₀ denom₀).2 (by dsimp only [D₀]; nlinarith only [xLo,ρ₀])
  have DenRatio₁ : (1+X)/D₀≤1+4*ρ := (div_le_iff₀ denom₀).2 (by dsimp only [D₀]; nlinarith only [xHi,ρ₀])
  have scaleEq : supportTwoHessianScale p s t=c₀*E := by
    have zero : 1+|s₀|^p+|(0:ℝ)|^p=D₀ := by
      simp only [D₀,X₀,σ,abs_zero,Real.zero_rpow hp₀.ne',add_zero]
    change (p-1)/D^k=((p-1)/(1+|s₀|^p+|(0:ℝ)|^p)^k)*(D₀/D)^k
    rw [zero,Real.div_rpow denom₀.le denom.le]
    field_simp [(Real.rpow_pos_of_pos denom₀ k).ne'] <;> ring
  have Aeq : A=c₀*σ^q := by
    simp only [A,supportTwoFirstCurvature,σ,q,c₀,abs_zero,Real.zero_rpow hp₀.ne',add_zero,mul_one]
  have Beq : B=c₀*D₀ := rfl
  have cq : 0<c₀ := by
    dsimp only [c₀,supportTwoHessianScale]
    positivity
  have Apos : 0<A := by rw [Aeq]; exact mul_pos cq (Real.rpow_pos_of_pos σ₀ q)
  have Bpos : 0<B := by rw [Beq]; exact mul_pos cq denom₀
  have factorP : σ^q*P=|s|^q := by
    dsimp only [P]
    rw [Real.div_rpow (abs_nonneg _) σ₀.le]
    field_simp [(Real.rpow_pos_of_pos σ₀ q).ne']
  have firstEq : supportTwoFirstCurvature p s t=A*(E*P*(1+Y)) := by
    rw [supportTwoFirstCurvature,scaleEq,Aeq]
    change c₀*E*|s|^q*(1+Y)=c₀*σ^q*(E*P*(1+Y))
    rw [← factorP]
    ring
  have secondEq : supportTwoSecondCurvature p s t=B*(E*((1+X)/D₀)) := by
    rw [supportTwoSecondCurvature,scaleEq,Beq]
    change c₀*E*(1+X)=c₀*D₀*(E*((1+X)/D₀))
    field_simp [denom₀.ne'] <;> ring
  have crossEq : |supportTwoCrossCurvature p s t|=A*(E*P * |s| * |t|^(q/2) * |t|) := by
    rw [supportTwoCrossCurvature,scaleEq,Aeq]
    change |c₀*E * |s|^q * s * |t|^(q/2) * t|=_
    rw [← factorP]
    simp only [abs_mul,abs_of_nonneg cq.le,abs_of_nonneg E₀,abs_of_nonneg P₀,
      abs_of_nonneg (Real.rpow_nonneg σ₀.le _),abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
    ring
  have firstLo : 1-20*ρ≤E*P*(1+Y) := by
    have h := mul_le_mul scale.1 pLo (by linarith only [ρ₁]) E₀
    have z := mul_le_mul_of_nonneg_left (show 1≤1+Y by linarith only [y₀]) (mul_nonneg E₀ P₀)
    nlinarith only [h,z,sq_nonneg ρ,ρ₀]
  have firstHi : E*P*(1+Y)≤1+20*ρ := by
    have h := mul_le_mul (mul_le_mul scale.2 pHi P₀ (by positivity)) (by linarith only [yHi] : 1+Y≤1+ρ)
      (by positivity : 0≤1+Y) (by positivity : 0≤(1+16*ρ)*(1+ρ))
    nlinarith only [h,ρ₂,ρ₃]
  have secondLo : 1-22*ρ≤E*((1+X)/D₀) := by
    have h := mul_le_mul scale.1 DenRatio₀ (by linarith only [ρ₁]) E₀
    nlinarith only [h,sq_nonneg ρ,ρ₀]
  have secondHi : E*((1+X)/D₀)≤1+22*ρ := by
    have h := mul_le_mul scale.2 DenRatio₁
      (div_nonneg (show 0≤1+X by dsimp only [X]; positivity) denom₀.le) (by positivity : 0≤1+16*ρ)
    nlinarith only [h,ρ₂]
  have crossHi : E*P * |s| * |t|^(q/2) * |t| ≤ 2*ρ := by
    have eBound : E≤7/5 := scale.2.trans (by linarith only [ρ₁])
    have pBound : P≤41/40 := pHi.trans (by linarith only [ρ₁])
    have sBound : |s|≤41/40 := sCap.trans (by linarith only [ρ₁])
    have tBound : |t|^(q/2)≤1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (abs_nonneg _) tUnit
        (show 0≤q/2 by positivity)
    calc
      _ ≤ (7/5)*(41/40)*(41/40)*1*ρ := by gcongr
      _ ≤ _ := by linarith only [ρ₀]
  have minAB : min A B=A := min_eq_left (by
    rw [Aeq,Beq]
    apply mul_le_mul_of_nonneg_left _ cq.le
    have h : σ^q≤1 := by simpa only [Real.one_rpow] using Real.rpow_le_rpow σ₀.le σ₁ q₀
    exact h.trans (by dsimp only [D₀]; linarith only [x₀]))
  change SupportTwoHessianCertificate p γ A B s t
  unfold SupportTwoHessianCertificate
  rw [firstEq,secondEq,crossEq,minAB]
  refine ⟨?_,?_,?_⟩
  · rw [show A*(E*P*(1+Y))-A=A*(E*P*(1+Y)-1) by ring,abs_mul,abs_of_pos Apos]
    have err : |E*P*(1+Y)-1|≤γ/2 := abs_le.mpr
      ⟨by dsimp only [ρ] at firstLo; linarith only [firstLo,γ₀],
       by dsimp only [ρ] at firstHi; linarith only [firstHi,γ₀]⟩
    exact (mul_le_mul_of_nonneg_left err Apos.le).trans_eq (mul_comm _ _)
  · rw [show B*(E*((1+X)/D₀))-B=B*(E*((1+X)/D₀)-1) by ring,abs_mul,abs_of_pos Bpos]
    have err : |E*((1+X)/D₀)-1|≤γ/2 := abs_le.mpr
      ⟨by dsimp only [ρ] at secondLo; linarith only [secondLo,γ₀],
       by dsimp only [ρ] at secondHi; linarith only [secondHi,γ₀]⟩
    exact (mul_le_mul_of_nonneg_left err Bpos.le).trans_eq (mul_comm _ _)
  · have err : E*P * |s| * |t|^(q/2) * |t| ≤ γ/2 :=
      crossHi.trans (by dsimp only [ρ]; linarith only [γ₀])
    exact (mul_le_mul_of_nonneg_left err Apos.le).trans_eq (mul_comm _ _)

/-- Explicit common support-two box for a sufficiently short row. -/
theorem support_two_projective_short_row_explicit {p K a b c η s₀ : ℝ}
    (hp : 2<p) (hp₃ : p≤3) (hK : 1≤K) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (η₀ : 0<η) (η₁ : η≤1/2) (bFloor : η≤b/(b+c)) (cFloor : η≤c/(b+c))
    (ab : a/(a+b)≤η^2/768) (ac : a/(a+c)≤η^2/768) (spos : 0 < |s₀|) (sunit : |s₀|≤1)
    (u v w : Fin 3→ℝ) (up : u 0=1) (vp : v 0=1) (wp : w 0=1)
    (hu : supportTwoProjectiveBox s₀ (η^2*|s₀|/6144) u)
    (hv : supportTwoProjectiveBox s₀ (η^2*|s₀|/6144) v)
    (hw : supportTwoProjectiveBox s₀ (η^2*|s₀|/6144) w) :
    0≤HlawkaSchatten.DiagonalConstruction.hlawkaDeficit p K (a•u) (b•v) (c•w) := by
  let γ := η^2/128
  have γ₀ : 0<γ := by dsimp only [γ]; positivity
  have γ₁ : γ≤1 := by dsimp only [γ]; nlinarith only [pow_le_pow_left₀ η₀.le η₁ 2]
  have hp₀ : 0<p := by linarith only [hp]
  have hp₁ : 0<p-1 := by linarith only [hp]
  have hq : 0<p-2 := by linarith only [hp]
  have fpos : 0<supportTwoFirstCurvature p s₀ 0 := by
    dsimp only [supportTwoFirstCurvature,supportTwoHessianScale]
    positivity
  have gpos : 0<supportTwoSecondCurvature p s₀ 0 := by
    dsimp only [supportTwoSecondCurvature,supportTwoHessianScale]
    positivity
  have radius : η^2*|s₀|/6144=(γ/48)*|s₀| := by dsimp only [γ]; ring
  apply support_two_projective_short_row_of_certificate hp hp₃ hK ha hb hc η₀ η₁ bFloor cFloor ab ac
    γ₀.le le_rfl fpos gpos u v w up vp wp hu hv hw
  intro s t hs ht
  rw [radius] at hs ht
  exact support_two_hessian_certificate_of_relative_radius hp hp₃ γ₀ γ₁ spos sunit hs ht

end HlawkaSchatten.MiddlePrimal
end

section
open Set

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

noncomputable def projectiveMean (a b : ℝ) (x y : Fin 2→ℝ) : Fin 2→ℝ :=
  (a/(a+b))•x+(b/(a+b))•y

noncomputable def projectiveJensen (f : (Fin 2→ℝ)→ℝ) (a b : ℝ) (x y : Fin 2→ℝ) : ℝ :=
  a*f x+b*f y-(a+b)*f (projectiveMean a b x y)

noncomputable def projectiveQuadratic (A B C : ℝ) (x : Fin 2→ℝ) : ℝ :=
  A*x 0^2+2*B*x 0*x 1+C*x 1^2

private theorem localReplay31_mean_mem {D : Set (Fin 2→ℝ)} (Dconv : Convex ℝ D) {x y : Fin 2→ℝ}
    (hx : x∈D) (hy : y∈D) {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (s : 0<a+b) :
    projectiveMean a b x y∈D := by
  apply Dconv hx hy (div_nonneg ha s.le) (div_nonneg hb s.le)
  rw [← add_div,div_self s.ne']

private theorem localReplay31_convex_gap_nonneg {D : Set (Fin 2→ℝ)} {f : (Fin 2→ℝ)→ℝ}
    (convex : ConvexOn ℝ D f) {x y : Fin 2→ℝ} (hx : x∈D) (hy : y∈D)
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (s : 0<a+b) :
    0≤projectiveJensen f a b x y := by
  have norm : a/(a+b)+b/(a+b)=1 := by rw [← add_div,div_self s.ne']
  have Jensen := convex.2 hx hy (div_nonneg ha s.le) (div_nonneg hb s.le) norm
  have bound := mul_le_mul_of_nonneg_left Jensen s.le
  have ax : (a+b)*(a/(a+b))=a := by field_simp [s.ne']
  have bx : (a+b)*(b/(a+b))=b := by field_simp [s.ne']
  change (a+b)*f (projectiveMean a b x y)≤(a+b)*((a/(a+b))*f x+(b/(a+b))*f y) at bound
  rw [mul_add,← mul_assoc,ax,← mul_assoc,bx] at bound
  exact sub_nonneg.mpr bound

private theorem localReplay31_quad_gap (A B C : ℝ) {a b : ℝ} (s : a+b≠0) (x y : Fin 2→ℝ) :
    projectiveJensen (projectiveQuadratic A B C) a b x y =
      a*b/(a+b)*projectiveQuadratic A B C (x-y) := by
  simp only [projectiveJensen,projectiveQuadratic,projectiveMean,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [s]
  ring

private theorem localReplay31_quad_convex {A B C : ℝ} (nonneg : ∀ x, 0≤projectiveQuadratic A B C x) :
    ConvexOn ℝ (univ : Set (Fin 2→ℝ)) (projectiveQuadratic A B C) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  have formula := localReplay31_quad_gap A B C (show a+b≠0 by rw [hab]; exact one_ne_zero) x y
  have sign : 0≤a*b/(a+b)*projectiveQuadratic A B C (x-y) := by
    rw [hab,div_one]
    exact mul_nonneg (mul_nonneg ha hb) (nonneg _)
  rw [← formula] at sign
  simpa only [projectiveJensen,projectiveMean,hab,div_one,one_mul,smul_eq_mul,sub_nonneg]
    using sign

/-- Sandwiching the curvature between fixed multiples of a quadratic
controls the projective Hlawka deficit at a sufficiently short row. -/
theorem projective_short_quadratic_comparison
    {D : Set (Fin 2→ℝ)} {f : (Fin 2→ℝ)→ℝ} {A B C η ε a b c : ℝ}
    (q₀ : ∀ v, 0≤projectiveQuadratic A B C v)
    (below : ConvexOn ℝ D (fun v => f v-(1-ε)*projectiveQuadratic A B C v))
    (above : ConvexOn ℝ D (fun v => (1+ε)*projectiveQuadratic A B C v-f v))
    (η₀ : 0<η) (η₁ : η≤1/2) (ε₀ : 0≤ε) (ε₁ : ε≤η/4)
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (long_b : η≤b/(b+c)) (long_c : η≤c/(b+c))
    (short_b : a/(a+b)≤η/4) (short_c : a/(a+c)≤η/4)
    {x y z : Fin 2→ℝ} (hx : x∈D) (hy : y∈D) (hz : z∈D) :
    projectiveJensen f a (b+c) x (projectiveMean b c y z) ≤
      projectiveJensen f a b x y+projectiveJensen f a c x z := by
  let q := projectiveQuadratic A B C
  let w := projectiveMean b c y z
  have εsmall : 0≤1-ε := by linarith only [ε₁,η₁]
  have hw := localReplay31_mean_mem below.1 hy hz hb.le hc.le (add_pos hb hc)
  have sum_b : 0<a+b := add_pos ha hb
  have sum_c : 0<a+c := add_pos ha hc
  have sum_long : 0<b+c := add_pos hb hc
  have sum_total : 0<a+(b+c) := add_pos ha sum_long
  have comparisonLower {s : ℝ} {u : Fin 2→ℝ} (hs : 0<s) (hu : u∈D) :
      (1-ε)*projectiveJensen q a s x u≤projectiveJensen f a s x u := by
    have sign := localReplay31_convex_gap_nonneg below hx hu ha.le hs.le (add_pos ha hs)
    dsimp only [projectiveJensen,q] at sign ⊢
    linarith only [sign]
  have comparisonUpper : projectiveJensen f a (b+c) x w≤(1+ε)*projectiveJensen q a (b+c) x w := by
    have sign := localReplay31_convex_gap_nonneg above hx hw ha.le sum_long.le sum_total
    dsimp only [projectiveJensen,q] at sign ⊢
    linarith only [sign]
  have q_b : a*(1-η/4)*q (x-y)≤projectiveJensen q a b x y := by
    rw [localReplay31_quad_gap A B C sum_b.ne']
    have eq : a*b/(a+b)=a*(1-a/(a+b)) := by field_simp [sum_b.ne']; ring
    rw [eq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left short_b 1) ha.le) (q₀ _)
  have q_c : a*(1-η/4)*q (x-z)≤projectiveJensen q a c x z := by
    rw [localReplay31_quad_gap A B C sum_c.ne']
    have eq : a*c/(a+c)=a*(1-a/(a+c)) := by field_simp [sum_c.ne']; ring
    rw [eq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left short_c 1) ha.le) (q₀ _)
  have qsum : q (x-w)≤(1-η)*(q (x-y)+q (x-z)) := by
    have long_sum : b/(b+c)+c/(b+c)=1 := by rw [← add_div,div_self sum_long.ne']
    have coord : x-w=(b/(b+c))•(x-y)+(c/(b+c))•(x-z) := by
      ext i
      simp only [w,projectiveMean,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      field_simp [sum_long.ne']
      ring
    have convex := (localReplay31_quad_convex q₀).2 (mem_univ (x-y)) (mem_univ (x-z))
      (div_nonneg hb.le sum_long.le) (div_nonneg hc.le sum_long.le) long_sum
    rw [← coord] at convex
    have bmax : b/(b+c)≤1-η := by linarith only [long_sum,long_c]
    have cmax : c/(b+c)≤1-η := by linarith only [long_sum,long_b]
    exact convex.trans (by
      have one := mul_le_mul_of_nonneg_right bmax (q₀ (x-y))
      have two := mul_le_mul_of_nonneg_right cmax (q₀ (x-z))
      dsimp only [q,smul_eq_mul]
      linarith only [one,two])
  have q_total : projectiveJensen q a (b+c) x w≤a*(1-η)*(q (x-y)+q (x-z)) := by
    rw [localReplay31_quad_gap A B C sum_total.ne']
    have fraction : a*(b+c)/(a+(b+c))≤a := by
      apply (div_le_iff₀ sum_total).2
      nlinarith only [sq_nonneg a]
    have h := mul_le_mul_of_nonneg_right fraction (q₀ (x-w))
    have t := mul_le_mul_of_nonneg_left qsum ha.le
    linarith only [h,t]
  have ratio : (1+ε)*(1-η)≤(1-ε)*(1-η/4) := by
    have left := mul_le_mul_of_nonneg_right (show 1+ε≤1+η/4 by linarith only [ε₁])
      (show 0≤1-η by linarith only [η₁])
    have right := mul_le_mul_of_nonneg_right (show 1-η/4≤1-ε by linarith only [ε₁])
      (show 0≤1-η/4 by linarith only [η₁])
    nlinarith only [left,right,η₀,sq_nonneg η]
  have low_b := mul_le_mul_of_nonneg_left q_b εsmall
  have low_c := mul_le_mul_of_nonneg_left q_c εsmall
  have high := mul_le_mul_of_nonneg_left q_total (show 0≤1+ε by linarith only [ε₀])
  have ratio' := mul_le_mul_of_nonneg_right ratio
    (mul_nonneg ha.le (add_nonneg (q₀ (x-y)) (q₀ (x-z))))
  nlinarith only [low_b,low_c,high,ratio',comparisonLower hb hy,comparisonLower hc hz,comparisonUpper]

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

noncomputable def projectiveAxisPoint (t : Fin 2→ℝ) : Fin 3→ℝ := ![1,t 0,t 1]
noncomputable def projectiveAxisStep (t : Fin 2→ℝ) : Fin 3→ℝ := ![0,t 0,t 1]

private theorem localReplay32_along_projective_axis (u d : Fin 2→ℝ) (t : ℝ) :
    projectiveAxisPoint (u+t•d)=projectiveAxisPoint u+t•projectiveAxisStep d := by
  ext i
  fin_cases i <;> simp [projectiveAxisPoint,projectiveAxisStep,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

private theorem localReplay32_projective_axis_nonzero (u : Fin 2→ℝ) : projectiveAxisPoint u≠0 := by
  intro zero
  have first := congrFun zero (0:Fin 3)
  simp [projectiveAxisPoint] at first

private theorem localReplay32_projective_quadratic_line (A B C : ℝ) (u d : Fin 2→ℝ) :
    ∃ g : ℝ→ℝ,
      (∀ t, HasDerivAt (fun s => projectiveQuadratic A B C (u+s•d)) (g t) t) ∧
      (∀ t, HasDerivAt g (2*projectiveQuadratic A B C d) t) := by
  let Q := projectiveQuadratic A B C
  let linear := 2*A*u 0*d 0+2*B*(u 0*d 1+d 0*u 1)+2*C*u 1*d 1
  let g (t : ℝ) := linear+2*t*Q d
  refine ⟨g,?_,?_⟩
  · intro t
    have formula : (fun s : ℝ => Q (u+s•d))=fun s => Q u+s*linear+s^2*Q d := by
      funext s
      simp only [Q,linear,projectiveQuadratic,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    change HasDerivAt (fun s => Q (u+s•d)) (g t) t
    rw [formula]
    have h := (((hasDerivAt_id t).mul_const linear).const_add (Q u)).add
      (((hasDerivAt_id t).pow 2).mul_const (Q d))
    exact h.congr_deriv (by norm_num [g,id_eq])
  · intro t
    exact ((((hasDerivAt_id t).const_mul 2).mul_const (Q d)).const_add linear).congr_deriv (by norm_num [Q])

private theorem localReplay32_projective_convex_hessian_combination {p : ℝ} (hp : 2<p) {D : Set (Fin 2→ℝ)}
    (convex : Convex ℝ D) (A B C m n : ℝ)
    (curvature : ∀ u∈D, ∀ d, 0≤m*normHessian p (projectiveAxisPoint u) (projectiveAxisStep d)+
      2*n*projectiveQuadratic A B C d) :
    ConvexOn ℝ D (fun x => m*lpNorm p (projectiveAxisPoint x)+n*projectiveQuadratic A B C x) := by
  let F (x : Fin 2→ℝ) := m*lpNorm p (projectiveAxisPoint x)+n*projectiveQuadratic A B C x
  have hp₁ : 1<p := by linarith only [hp]
  refine ⟨convex,?_⟩
  intro u hu v hv a b ha hb hab
  let d := v-u
  let V (t : ℝ) := projectiveAxisPoint u+t•projectiveAxisStep d
  let line (t : ℝ) := F (u+t•d)
  have cap (t : ℝ) : V t=projectiveAxisPoint (u+t•d) := (localReplay32_along_projective_axis u d t).symm
  obtain ⟨gq,gq1,gq2⟩ := localReplay32_projective_quadratic_line A B C u d
  let fst (t : ℝ) := m*normSlope p (V t) (projectiveAxisStep d)+n*gq t
  have h1 (t : ℝ) : HasDerivAt line (fst t) t := by
    have nonzero : V t≠0 := (cap t).symm ▸ localReplay32_projective_axis_nonzero (u+t•d)
    have step := hasDerivAt_lpNorm_line hp₁ (projectiveAxisPoint u) (projectiveAxisStep d) t nonzero
    have h := (step.const_mul m).add ((gq1 t).const_mul n)
    have eq : line=(fun s => m*lpNorm p (V s)+n*projectiveQuadratic A B C (u+s•d)) := by
      funext s
      simp only [line,F,cap]
    rw [eq]
    exact h
  have first : deriv line = fst := funext fun t => (h1 t).deriv
  have h2 (t : ℝ) : HasDerivAt (deriv line)
      (m*normHessian p (V t) (projectiveAxisStep d)+2*n*projectiveQuadratic A B C d) t := by
    rw [first]
    have nonzero : V t≠0 := (cap t).symm ▸ localReplay32_projective_axis_nonzero (u+t•d)
    have step := hasDerivAt_normSlope_line hp (projectiveAxisPoint u) (projectiveAxisStep d) t nonzero
    exact ((step.const_mul m).add ((gq2 t).const_mul n)).congr_deriv (by ring)
  have blend (t : ℝ) : u+t•d=(1-t)•u+t•v := by
    ext i
    simp only [d,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have convexLine : ConvexOn ℝ (Icc (0:ℝ) 1) line := by
    apply convexOn_of_deriv2_nonneg' (convex_Icc 0 1)
      (fun t _ => (h1 t).differentiableAt.differentiableWithinAt)
      (fun t _ => (h2 t).differentiableAt.differentiableWithinAt)
    intro t ht
    change 0≤deriv (deriv line) t
    rw [(h2 t).deriv,cap]
    apply curvature _ _ d
    rw [blend]
    exact convex hu hv (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have path := convexLine.2 (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num) ha hb hab
  simp only [smul_eq_mul,mul_zero,zero_add,mul_one] at path
  have x0 : u+(0:ℝ)•d=u := by simp
  have x1 : u+(1:ℝ)•d=v := by rw [one_smul]; dsimp [d]; abel
  have at_b : u+b•d=a•u+b•v := by rw [blend,show 1-b=a by linarith only [hab]]
  change F (u+b•d)≤a*F (u+(0:ℝ)•d)+b*F (u+(1:ℝ)•d) at path
  rw [x0,x1,at_b] at path
  exact path

private theorem localReplay32_projective_axis_mean {a b : ℝ} (s : 0<a+b) (u v : Fin 2→ℝ) :
    a•projectiveAxisPoint u+b•projectiveAxisPoint v=(a+b)•projectiveAxisPoint (projectiveMean a b u v) := by
  ext i
  fin_cases i <;> simp [projectiveAxisPoint,projectiveMean,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>
    field_simp [s.ne']

/-- A relative Hessian sandwich on the projective coordinate patch gives
the sharp Hlawka inequality there in the one-short-row regime. -/
theorem projective_short_norm_of_hessian_sandwich {p K η ε A B C a b c : ℝ}
    (hp : 2<p) (hK : 1≤K) (η₀ : 0<η) (η₁ : η≤1/2) (ε₀ : 0≤ε) (ε₁ : ε≤η/4)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (long_b : η≤b/(b+c)) (long_c : η≤c/(b+c))
    (short_b : a/(a+b)≤η/4) (short_c : a/(a+c)≤η/4)
    {D : Set (Fin 2→ℝ)} (convex : Convex ℝ D) {u v w : Fin 2→ℝ} (hu : u∈D) (hv : v∈D) (hw : w∈D)
    (nonnegative : ∀ d, 0≤projectiveQuadratic A B C d)
    (sandwich : ∀ v∈D, ∀ d,
      2*(1-ε)*projectiveQuadratic A B C d≤normHessian p (projectiveAxisPoint v) (projectiveAxisStep d) ∧
      normHessian p (projectiveAxisPoint v) (projectiveAxisStep d)≤2*(1+ε)*projectiveQuadratic A B C d) :
    0≤hlawkaDeficit p K (a•projectiveAxisPoint u) (b•projectiveAxisPoint v) (c•projectiveAxisPoint w) := by
  let N := (lpNorm p : (Fin 3→ℝ)→ℝ)
  let f (x : Fin 2→ℝ) := N (projectiveAxisPoint x)
  have lower : ConvexOn ℝ D (fun x => f x-(1-ε)*projectiveQuadratic A B C x) := by
    have H := localReplay32_projective_convex_hessian_combination hp convex A B C 1 (-(1-ε)) (fun x hx d => by
      have bound := (sandwich x hx d).1
      linarith only [bound])
    simpa only [f,N,one_mul,neg_mul,sub_eq_add_neg] using H
  have upper : ConvexOn ℝ D (fun x => (1+ε)*projectiveQuadratic A B C x-f x) := by
    have H := localReplay32_projective_convex_hessian_combination hp convex A B C (-1) (1+ε) (fun x hx d => by
      have bound := (sandwich x hx d).2
      linarith only [bound])
    simpa only [f,N,neg_one_mul,sub_eq_add_neg,add_comm] using H
  have J := projective_short_quadratic_comparison nonnegative lower upper η₀ η₁ ε₀ ε₁ ha hb hc
    long_b long_c short_b short_c hu hv hw
  have hp₀ : 0<p := by linarith only [hp]
  have hp₁ : 1≤p := by linarith only [hp]
  have gap_eq (a b : ℝ) (ha : 0<a) (hb : 0<b) (x y : Fin 2→ℝ) :
      pairGap N (a•projectiveAxisPoint x) (b•projectiveAxisPoint y) = projectiveJensen f a b x y := by
    simp only [pairGap,N,projectiveJensen,f,localReplay32_projective_axis_mean (add_pos ha hb),lpNorm_smul hp₀,
      abs_of_pos ha,abs_of_pos hb,abs_of_pos (add_pos ha hb)]
  let x := a•projectiveAxisPoint u
  let y := b•projectiveAxisPoint v
  let z := c•projectiveAxisPoint w
  have combined : y+z=(b+c)•projectiveAxisPoint (projectiveMean b c v w) := localReplay32_projective_axis_mean (add_pos hb hc) v w
  have comparison : pairGap N x (y+z)≤pairGap N x y+pairGap N x z := by
    rw [combined]
    change pairGap N (a•projectiveAxisPoint u) ((b+c)•projectiveAxisPoint (projectiveMean b c v w))≤
      pairGap N (a•projectiveAxisPoint u) (b•projectiveAxisPoint v)+
      pairGap N (a•projectiveAxisPoint u) (c•projectiveAxisPoint w)
    rw [gap_eq _ _ ha (add_pos hb hc),gap_eq _ _ ha hb,gap_eq _ _ ha hc]
    exact J
  have gain := mul_nonneg (sub_nonneg.mpr hK) (pairGapSum_nonneg hp₁ x y z)
  change 0≤hlawkaDeficit p K x y z
  rw [hlawkaDeficit_eq]
  have split : tripleGap N x y z=pairGap N y z+pairGap N x (y+z) := by
    unfold tripleGap pairGap
    rw [add_assoc x y z]
    ring
  rw [split]
  unfold pairGapSum at gain ⊢
  nlinarith only [comparison,gain]

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.DiagonalConstruction HlawkaSchatten.HessianCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private noncomputable def axisPower (p : ℝ) (u : Fin 2→ℝ) : ℝ :=
  1+|u 0|^p+|u 1|^p

private noncomputable def axisScale (p : ℝ) (u : Fin 2→ℝ) : ℝ :=
  (p-1)/(axisPower p u)^(2-1/p)

private noncomputable def axisWeight (p : ℝ) (u : Fin 2→ℝ) (i : Fin 2) : ℝ :=
  |u i|^(p-2)

private noncomputable def axisA (p : ℝ) (u : Fin 2→ℝ) : ℝ :=
  axisScale p u*(axisWeight p u 0+axisWeight p u 0*axisWeight p u 1*(u 1)^2)/2

private noncomputable def axisB (p : ℝ) (u : Fin 2→ℝ) : ℝ :=
  -(axisScale p u*axisWeight p u 0*axisWeight p u 1*u 0*u 1)/2

private noncomputable def axisC (p : ℝ) (u : Fin 2→ℝ) : ℝ :=
  axisScale p u*(axisWeight p u 1+axisWeight p u 0*axisWeight p u 1*(u 0)^2)/2

private theorem localReplay33_axisPower_pos (p : ℝ) (u : Fin 2→ℝ) : 0<axisPower p u := by
  unfold axisPower
  positivity

private theorem localReplay33_axisHessian_cross {p : ℝ} (hp : 2<p) (u d : Fin 2→ℝ) :
    normHessian p (projectiveAxisPoint u) (projectiveAxisStep d) =
      axisScale p u*(axisWeight p u 0*(d 0)^2+axisWeight p u 1*(d 1)^2+
        axisWeight p u 0*axisWeight p u 1*(u 0*d 1-u 1*d 0)^2) := by
  have nonzero : projectiveAxisPoint u≠0 := by
    intro h
    have h₀ := congrFun h (0:Fin 3)
    simp [projectiveAxisPoint] at h₀
  rw [normHessian_cross hp _ _ nonzero]
  simp [axisScale,axisPower,axisWeight,powerSum,crossSum,crossSquare,Fin.sum_univ_three,
    projectiveAxisPoint,projectiveAxisStep,div_eq_mul_inv]
  ring

private theorem localReplay33_axisHessian_quad {p : ℝ} (hp : 2<p) (u d : Fin 2→ℝ) :
    normHessian p (projectiveAxisPoint u) (projectiveAxisStep d) =
      2*projectiveQuadratic (axisA p u) (axisB p u) (axisC p u) d := by
  rw [localReplay33_axisHessian_cross hp]
  unfold projectiveQuadratic axisA axisB axisC
  ring

private theorem localReplay33_axisCoefficients_continuous {p : ℝ} (hp : 2<p) (u : Fin 2→ℝ) :
    ContinuousAt (fun q : ℝ × (Fin 2→ℝ) => axisA q.1 q.2) (p,u) ∧
    ContinuousAt (fun q : ℝ × (Fin 2→ℝ) => axisB q.1 q.2) (p,u) ∧
    ContinuousAt (fun q : ℝ × (Fin 2→ℝ) => axisC q.1 q.2) (p,u) := by
  let center := (p,u)
  have cp : ContinuousAt (fun q : ℝ × (Fin 2→ℝ) => q.1) center :=
    continuous_fst.continuousAt
  have cu (i : Fin 2) : ContinuousAt (fun q : ℝ × (Fin 2→ℝ) => q.2 i) center :=
    ((continuous_apply i).comp continuous_snd).continuousAt
  have power (i : Fin 2) :
      ContinuousAt (fun q : ℝ × (Fin 2→ℝ) => |q.2 i|^q.1) center :=
    (cu i).abs.rpow cp (Or.inr (by dsimp [center]; linarith only [hp]))
  have weight (i : Fin 2) :
      ContinuousAt (fun q : ℝ × (Fin 2→ℝ) => axisWeight q.1 q.2 i) center :=
    (cu i).abs.rpow (cp.sub continuousAt_const) (Or.inr (by dsimp [center]; linarith only [hp]))
  have base : ContinuousAt (fun q : ℝ × (Fin 2→ℝ) => axisPower q.1 q.2) center :=
    (continuousAt_const.add (power 0)).add (power 1)
  have exponent : ContinuousAt (fun q : ℝ × (Fin 2→ℝ) => 2-1/q.1) center :=
    continuousAt_const.sub (continuousAt_const.div cp (by dsimp [center]; linarith only [hp]))
  have base_ne := (localReplay33_axisPower_pos p u).ne'
  have denom := base.rpow exponent (Or.inl base_ne)
  have scale : ContinuousAt (fun q : ℝ × (Fin 2→ℝ) => axisScale q.1 q.2) center :=
    (cp.sub continuousAt_const).div denom
      (Real.rpow_pos_of_pos (localReplay33_axisPower_pos p u) _).ne'
  have product := (weight 0).mul (weight 1)
  exact ⟨(scale.mul ((weight 0).add (product.mul ((cu 1).pow 2)))).div_const 2,
    ((((scale.mul (weight 0)).mul (weight 1)).mul (cu 0)).mul (cu 1)).neg.div_const 2,
    (scale.mul ((weight 1).add (product.mul ((cu 0).pow 2)))).div_const 2⟩

private theorem localReplay33_axisHessian_coercive {p : ℝ} (hp : 2<p) {u : Fin 2→ℝ}
    (hu₀ : u 0≠0) (hu₁ : u 1≠0) :
    ∃ m>0, ∀ d, m*((d 0)^2+(d 1)^2)≤
      2*projectiveQuadratic (axisA p u) (axisB p u) (axisC p u) d := by
  have scale : 0<axisScale p u :=
    div_pos (by linarith only [hp]) (Real.rpow_pos_of_pos (localReplay33_axisPower_pos p u) _)
  have w₀ : 0<axisWeight p u 0 := Real.rpow_pos_of_pos (abs_pos.mpr hu₀) _
  have w₁ : 0<axisWeight p u 1 := Real.rpow_pos_of_pos (abs_pos.mpr hu₁) _
  let m := min (axisScale p u*axisWeight p u 0) (axisScale p u*axisWeight p u 1)
  refine ⟨m,lt_min (mul_pos scale w₀) (mul_pos scale w₁),fun d => ?_⟩
  have first := mul_le_mul_of_nonneg_right
    (min_le_left (axisScale p u*axisWeight p u 0) (axisScale p u*axisWeight p u 1)) (sq_nonneg (d 0))
  have second := mul_le_mul_of_nonneg_right
    (min_le_right (axisScale p u*axisWeight p u 0) (axisScale p u*axisWeight p u 1)) (sq_nonneg (d 1))
  have last := mul_nonneg (mul_nonneg (mul_nonneg scale.le w₀.le) w₁.le)
    (sq_nonneg (u 0*d 1-u 1*d 0))
  rw [← localReplay33_axisHessian_quad hp,localReplay33_axisHessian_cross hp]
  nlinarith only [first,second,last]

private theorem localReplay33_axisQuadratic_change {A B C A₀ B₀ C₀ δ : ℝ} (hδ : 0≤δ)
    (ea : |A-A₀|≤δ) (eb : |B-B₀|≤δ) (ec : |C-C₀|≤δ) (d : Fin 2→ℝ) :
    |2*projectiveQuadratic A B C d-2*projectiveQuadratic A₀ B₀ C₀ d|≤
      4*δ*((d 0)^2+(d 1)^2) := by
  obtain ⟨ea₁,ea₂⟩ := abs_le.mp ea
  obtain ⟨ec₁,ec₂⟩ := abs_le.mp ec
  have a₁ := mul_le_mul_of_nonneg_right ea₁ (sq_nonneg (d 0))
  have a₂ := mul_le_mul_of_nonneg_right ea₂ (sq_nonneg (d 0))
  have c₁ := mul_le_mul_of_nonneg_right ec₁ (sq_nonneg (d 1))
  have c₂ := mul_le_mul_of_nonneg_right ec₂ (sq_nonneg (d 1))
  have uv : |d 0*d 1|≤((d 0)^2+(d 1)^2)/2 := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (|d 0|-|d 1|),sq_abs (d 0),sq_abs (d 1)]
  have mid : |(B-B₀)*(d 0*d 1)|≤δ*(((d 0)^2+(d 1)^2)/2) := by
    rw [abs_mul]
    exact mul_le_mul eb uv (abs_nonneg _) hδ
  obtain ⟨b₁,b₂⟩ := abs_le.mp mid
  unfold projectiveQuadratic
  exact abs_le.mpr ⟨by nlinarith only [a₁,b₁,c₁],by nlinarith only [a₂,b₂,c₂]⟩

/-- Near a direction with three nonzero coordinates, the short-row comparison is
uniform in both the exponent and the projective coordinates. -/
theorem projective_short_full_support_neighborhood {p₀ η : ℝ} (hp₀ : 2<p₀)
    {center : Fin 2→ℝ} (h₀ : center 0≠0) (h₁ : center 1≠0) (η₀ : 0<η) (η₁ : η≤1/2) :
    ∃ r>0, ∀ {p K a b c : ℝ}, 2<p → dist p p₀<r → 1≤K → 0<a → 0<b → 0<c →
      η≤b/(b+c) → η≤c/(b+c) → a/(a+b)≤η/4 → a/(a+c)≤η/4 →
      ∀ {u v w : Fin 2→ℝ}, u∈Metric.ball center r → v∈Metric.ball center r → w∈Metric.ball center r →
        0≤hlawkaDeficit p K (a•projectiveAxisPoint u) (b•projectiveAxisPoint v) (c•projectiveAxisPoint w) := by
  obtain ⟨m,hm,coercive⟩ := localReplay33_axisHessian_coercive hp₀ h₀ h₁
  obtain ⟨continuousA,continuousB,continuousC⟩ := localReplay33_axisCoefficients_continuous hp₀ center
  let ε := η/4
  have ε₀ : 0<ε := div_pos η₀ (by norm_num)
  let δ := ε*m/4
  have δ₀ : 0<δ := div_pos (mul_pos ε₀ hm) (by norm_num)
  obtain ⟨rA,hrA,localA⟩ := Metric.continuousAt_iff.mp continuousA δ δ₀
  obtain ⟨rB,hrB,localB⟩ := Metric.continuousAt_iff.mp continuousB δ δ₀
  obtain ⟨rC,hrC,localC⟩ := Metric.continuousAt_iff.mp continuousC δ δ₀
  let r := min rA (min rB rC)
  refine ⟨r,lt_min hrA (lt_min hrB hrC),?_⟩
  intro p K a b c hp dp hK ha hb hc lb lc sb sc u v w hu hv hw
  apply projective_short_norm_of_hessian_sandwich hp hK η₀ η₁ ε₀.le (le_refl _) ha hb hc
    lb lc sb sc (convex_ball center r) hu hv hw
  · intro d
    have h := coercive d
    have hn := mul_nonneg hm.le (add_nonneg (sq_nonneg (d 0)) (sq_nonneg (d 1)))
    linarith only [h,hn]
  · intro x hx d
    have joint : dist (p,x) (p₀,center)<r := by
      rw [Prod.dist_eq,max_lt_iff]
      exact ⟨dp,hx⟩
    have ja : dist (p,x) (p₀,center)<rA := lt_of_lt_of_le joint (min_le_left _ _)
    have jb : dist (p,x) (p₀,center)<rB :=
      lt_of_lt_of_le joint ((min_le_right _ _).trans (min_le_left _ _))
    have jc : dist (p,x) (p₀,center)<rC :=
      lt_of_lt_of_le joint ((min_le_right _ _).trans (min_le_right _ _))
    have change := localReplay33_axisQuadratic_change δ₀.le
      (le_of_lt (by simpa only [Real.dist_eq] using localA ja : |axisA p x-axisA p₀ center|<δ))
      (le_of_lt (by simpa only [Real.dist_eq] using localB jb : |axisB p x-axisB p₀ center|<δ))
      (le_of_lt (by simpa only [Real.dist_eq] using localC jc : |axisC p x-axisC p₀ center|<δ)) d
    have margin := mul_le_mul_of_nonneg_left (coercive d) ε₀.le
    obtain ⟨lower,upper⟩ := abs_le.mp change
    rw [localReplay33_axisHessian_quad hp]
    dsimp only [δ] at lower upper
    constructor <;> nlinarith only [lower,upper,margin]

end HlawkaSchatten.MiddlePrimal
end

section
namespace HlawkaSchatten.MiddlePrimal

open HlawkaSchatten.DiagonalConstruction

private theorem localReplay34_ball_coordinate_bound {r : ℝ} (hr : 0<r) {center t : Fin 2→ℝ}
    (h : t∈Metric.ball center r) (j : Fin 2) : |t j-center j|<r := by
  rw [Metric.mem_ball] at h
  simpa only [Real.dist_eq] using ((dist_pi_lt_iff hr).1 h j)

private theorem localReplay34_projective_swap_coordinates (t : Fin 2→ℝ) :
    projectiveAxisPoint (t∘Equiv.swap 0 1)=projectiveAxisPoint t∘Equiv.swap 1 2 := by
  funext j
  fin_cases j <;> rfl

theorem deficit_coordinate_permutation {p K : ℝ} (x y z : Fin 3→ℝ) (e : Fin 3≃Fin 3) :
    hlawkaDeficit p K (x∘e) (y∘e) (z∘e)=hlawkaDeficit p K x y z := by
  have add (u v : Fin 3→ℝ) : u∘e+v∘e=(u+v)∘e := rfl
  simp only [hlawkaDeficit,add,lpNorm_comp_equiv]

private theorem localReplay34_projective_axis_neighborhood {p₀ η : ℝ} (η₀ : 0<η) (η₁ : η≤1/2)
    {center : Fin 2→ℝ} (h₀ : center 0=0) (h₁ : center 1=0) :
    ∃ r>0, ∀ {p K a b c : ℝ}, 2<p → p≤3 → dist p p₀<r → 1≤K → 0<a → 0<b → 0<c →
      η≤b/(b+c) → η≤c/(b+c) → a/(a+b)≤η^2/768 → a/(a+c)≤η^2/768 →
      ∀ {u v w : Fin 2→ℝ}, u∈Metric.ball center r → v∈Metric.ball center r → w∈Metric.ball center r →
        0≤hlawkaDeficit p K (a•projectiveAxisPoint u) (b•projectiveAxisPoint v) (c•projectiveAxisPoint w) := by
  let r := η^2/256
  have hr : 0<r := by dsimp only [r]; positivity
  have hr₁ : r≤1 := by dsimp only [r]; nlinarith only [pow_le_pow_left₀ η₀.le η₁ 2]
  refine ⟨r,hr,?_⟩
  intro p K a b c hp hp₃ _ hK ha hb hc lb lc ab ac u v w hu hv hw
  have hp₁ : 1≤p := by linarith only [hp]
  have tail (t : Fin 2→ℝ) (ht : t∈Metric.ball center r) :
      powerSum p (projectiveAxisPoint t)≤1+η^2/128 := by
    have t₀ : |t 0|≤r := by simpa only [h₀,sub_zero] using (localReplay34_ball_coordinate_bound hr ht 0).le
    have t₁ : |t 1|≤r := by simpa only [h₁,sub_zero] using (localReplay34_ball_coordinate_bound hr ht 1).le
    have q₀ := (Real.rpow_le_self_of_le_one (abs_nonneg (t 0)) (t₀.trans hr₁) hp₁).trans t₀
    have q₁ := (Real.rpow_le_self_of_le_one (abs_nonneg (t 1)) (t₁.trans hr₁) hp₁).trans t₁
    rw [powerSum, Fin.sum_univ_three]
    change |(1:ℝ)|^p + |t 0|^p + |t 1|^p ≤ 1+η^2/128
    rw [abs_one,Real.one_rpow]
    dsimp only [r] at q₀ q₁
    linarith only [q₀,q₁]
  exact sparse_projective_short_row_nonnegative hp hp₃ hK ha hb hc η₀ η₁ lb lc ab ac
    (by positivity) le_rfl _ _ _ rfl rfl rfl (tail u hu) (tail v hv) (tail w hw)

private theorem localReplay34_projective_support_two_neighborhood {p₀ η : ℝ} (η₀ : 0<η) (η₁ : η≤1/2)
    {center : Fin 2→ℝ} (h₀ : center 0≠0) (h₁ : center 1=0) (unit : |center 0|≤1) :
    ∃ r>0, ∀ {p K a b c : ℝ}, 2<p → p≤3 → dist p p₀<r → 1≤K → 0<a → 0<b → 0<c →
      η≤b/(b+c) → η≤c/(b+c) → a/(a+b)≤η^2/768 → a/(a+c)≤η^2/768 →
      ∀ {u v w : Fin 2→ℝ}, u∈Metric.ball center r → v∈Metric.ball center r → w∈Metric.ball center r →
        0≤hlawkaDeficit p K (a•projectiveAxisPoint u) (b•projectiveAxisPoint v) (c•projectiveAxisPoint w) := by
  let r := η^2*|center 0|/6144
  have abspos : 0 < |center 0| := abs_pos.mpr h₀
  have hr : 0<r := by dsimp only [r]; positivity
  refine ⟨r,hr,?_⟩
  intro p K a b c hp hp₃ _ hK ha hb hc lb lc ab ac u v w hu hv hw
  have box {t : Fin 2→ℝ} (ht : t∈Metric.ball center r) :
      supportTwoProjectiveBox (center 0) r (projectiveAxisPoint t) := by
    change |t 0-center 0|≤r ∧ |t 1|≤r
    exact ⟨(localReplay34_ball_coordinate_bound hr ht 0).le, by
      simpa only [h₁,sub_zero] using (localReplay34_ball_coordinate_bound hr ht 1).le⟩
  exact support_two_projective_short_row_explicit hp hp₃ hK ha hb hc η₀ η₁ lb lc ab ac
    abspos unit _ _ _ rfl rfl rfl (box hu) (box hv) (box hw)

/-- Uniformly positive long shares exclude a sufficiently short row near any common direction. -/
theorem projective_short_common_support_neighborhood {p₀ η : ℝ} (hp₀ : 2<p₀)
    (η₀ : 0<η) (η₁ : η≤1/2) (center : Fin 2→ℝ) (unit : ∀ j, |center j|≤1) :
    ∃ r>0, ∀ {p K a b c : ℝ}, 2<p → p≤3 → dist p p₀<r → 1≤K → 0<a → 0<b → 0<c →
      η≤b/(b+c) → η≤c/(b+c) → a/(a+b)≤η^2/768 → a/(a+c)≤η^2/768 →
      ∀ {u v w : Fin 2→ℝ}, u∈Metric.ball center r → v∈Metric.ball center r → w∈Metric.ball center r →
        0≤hlawkaDeficit p K (a•projectiveAxisPoint u) (b•projectiveAxisPoint v) (c•projectiveAxisPoint w) := by
  by_cases h₀ : center 0=0
  · by_cases h₁ : center 1=0
    · exact localReplay34_projective_axis_neighborhood (p₀:=p₀) η₀ η₁ h₀ h₁
    · let e : Fin 2≃Fin 2 := Equiv.swap 0 1
      have h₁' : (center∘e) 0≠0 := h₁
      have h₀' : (center∘e) 1=0 := h₀
      have unit' : |(center∘e) 0|≤1 := unit 1
      obtain ⟨r,hr,theoremAt⟩ := localReplay34_projective_support_two_neighborhood (p₀:=p₀) η₀ η₁ h₁' h₀' unit'
      refine ⟨r,hr,?_⟩
      intro p K a b c hp hp₃ dp hK ha hb hc lb lc ab ac u v w hu hv hw
      have swapBall {t : Fin 2→ℝ} (ht : t∈Metric.ball center r) : t∘e∈Metric.ball (center∘e) r := by
        rw [Metric.mem_ball,dist_pi_lt_iff hr] at ht ⊢
        exact fun j => ht (e j)
      have h := theoremAt hp hp₃ dp hK ha hb hc lb lc ab ac (swapBall hu) (swapBall hv) (swapBall hw)
      dsimp only [e] at h
      simp only [localReplay34_projective_swap_coordinates] at h
      exact (deficit_coordinate_permutation (a•projectiveAxisPoint u) (b•projectiveAxisPoint v)
        (c•projectiveAxisPoint w) (Equiv.swap 1 2)) ▸ h
  · by_cases h₁ : center 1=0
    · exact localReplay34_projective_support_two_neighborhood (p₀:=p₀) η₀ η₁ h₀ h₁ (unit 0)
    · obtain ⟨r,hr,theoremAt⟩ := projective_short_full_support_neighborhood hp₀ h₀ h₁ η₀ η₁
      have bound : η^2/768≤η/4 := by
        have h := mul_le_mul_of_nonneg_left η₁ η₀.le
        nlinarith only [h,η₀]
      refine ⟨r,hr,?_⟩
      intro p K a b c hp _ dp hK ha hb hc lb lc ab ac u v w hu hv hw
      exact theoremAt hp dp hK ha hb hc lb lc (ab.trans bound) (ac.trans bound) hu hv hw

end HlawkaSchatten.MiddlePrimal
end

section
namespace HlawkaSchatten.MiddlePrimal

open Filter HlawkaSchatten.DiagonalConstruction
open scoped Topology

private noncomputable def projectiveTail (x : Fin 3→ℝ) (j : Fin 2) : ℝ :=
  x j.succ/x 0

private theorem localReplay35_pivot_smul_projectiveTail (x : Fin 3→ℝ) (hx : x 0≠0) :
    x 0•projectiveAxisPoint (projectiveTail x)=x := by
  funext j
  fin_cases j
  · change x 0*1=x 0
    exact mul_one _
  · change x 0*(x 1/x 0)=x 1
    field_simp
  · change x 0*(x 2/x 0)=x 2
    field_simp

private theorem localReplay35_tail_tendsto {α : Type*} {l : Filter α} {u : α→Fin 3→ℝ} {U : Fin 3→ℝ}
    (hu : Tendsto u l (𝓝 U)) (hU : U 0≠0) :
    Tendsto (fun n => projectiveTail (u n)) l (𝓝 (projectiveTail U)) := by
  rw [tendsto_pi_nhds]
  intro j
  exact ((tendsto_pi_nhds.1 hu) j.succ).div ((tendsto_pi_nhds.1 hu) 0) hU

private theorem localReplay35_positive_pivot_common_limit {α : Type*} {l : Filter α}
    {p K a b c : α→ℝ} {u v w : α→Fin 3→ℝ} {p₀ B C : ℝ} {U : Fin 3→ℝ}
    (hp₀ : 2<p₀) (hp : Tendsto p l (𝓝 p₀)) (hB : 0<B) (hC : 0<C)
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 B)) (hc : Tendsto c l (𝓝 C))
    (hu : Tendsto u l (𝓝 U)) (hv : Tendsto v l (𝓝 U)) (hw : Tendsto w l (𝓝 U))
    (pivot : 0<U 0) (largest : ∀ j, |U j|≤U 0)
    (event : ∀ᶠ n in l, 2<p n ∧ p n≤3 ∧ 1≤K n ∧ 0<a n ∧ 0<b n ∧ 0<c n) :
    ∀ᶠ n in l, 0≤hlawkaDeficit (p n) (K n) (a n•u n) (b n•v n) (c n•w n) := by
  let A n := a n*u n 0
  let D n := b n*v n 0
  let E n := c n*w n 0
  let D₀ := B*U 0
  let E₀ := C*U 0
  have Dpos : 0<D₀ := mul_pos hB pivot
  have Epos : 0<E₀ := mul_pos hC pivot
  have alim : Tendsto A l (𝓝 0) := by simpa only [A,zero_mul] using ha.mul ((tendsto_pi_nhds.1 hu) 0)
  have dlim : Tendsto D l (𝓝 D₀) := hb.mul ((tendsto_pi_nhds.1 hv) 0)
  have elim : Tendsto E l (𝓝 E₀) := hc.mul ((tendsto_pi_nhds.1 hw) 0)
  let η := min (D₀/(D₀+E₀)/2) (E₀/(D₀+E₀)/2)
  have η₀ : 0<η := lt_min (by positivity) (by positivity)
  have η₁ : η≤1/2 := (min_le_left ..).trans (by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
    norm_num
    exact (div_le_one (add_pos Dpos Epos)).2 (by linarith only [Epos]))
  have bshare : η<D₀/(D₀+E₀) :=
    (min_le_left ..).trans_lt (by linarith only [div_pos Dpos (add_pos Dpos Epos)])
  have cshare : η<E₀/(D₀+E₀) :=
    (min_le_right ..).trans_lt (by linarith only [div_pos Epos (add_pos Dpos Epos)])
  have shortBound : 0<η^2/768 := by positivity
  have shortb : Tendsto (fun n => A n/(A n+D n)) l (𝓝 0) := by
    change Tendsto (A / fun n => A n+D n) l (𝓝 0)
    simpa only [zero_add,zero_div] using alim.div (alim.add dlim) (by simpa using Dpos.ne')
  have shortc : Tendsto (fun n => A n/(A n+E n)) l (𝓝 0) := by
    change Tendsto (A / fun n => A n+E n) l (𝓝 0)
    simpa only [zero_add,zero_div] using alim.div (alim.add elim) (by simpa using Epos.ne')
  have box : ∀ j, |projectiveTail U j|≤1 := by
    intro j
    rw [projectiveTail,abs_div,abs_of_pos pivot]
    exact (div_le_one pivot).2 (largest j.succ)
  obtain ⟨r,hr,localTheorem⟩ := projective_short_common_support_neighborhood hp₀ η₀ η₁ (projectiveTail U) box
  filter_upwards [event, (Metric.tendsto_nhds.1 hp) r hr,
    ((tendsto_pi_nhds.1 hu) 0).eventually_const_lt pivot,
    ((tendsto_pi_nhds.1 hv) 0).eventually_const_lt pivot, ((tendsto_pi_nhds.1 hw) 0).eventually_const_lt pivot,
    (dlim.div (dlim.add elim) (add_pos Dpos Epos).ne').eventually_const_lt bshare,
    (elim.div (dlim.add elim) (add_pos Dpos Epos).ne').eventually_const_lt cshare,
    shortb.eventually_lt_const shortBound, shortc.eventually_lt_const shortBound,
    Metric.tendsto_nhds.1 (localReplay35_tail_tendsto hu pivot.ne') r hr,
    Metric.tendsto_nhds.1 (localReplay35_tail_tendsto hv pivot.ne') r hr,
    Metric.tendsto_nhds.1 (localReplay35_tail_tendsto hw pivot.ne') r hr]
  with n hn dp up vp wp bFloor cFloor sb sc ub vb wb
  have proofAt := localTheorem hn.1 hn.2.1 dp hn.2.2.1
    (mul_pos hn.2.2.2.1 up) (mul_pos hn.2.2.2.2.1 vp) (mul_pos hn.2.2.2.2.2 wp)
    bFloor.le cFloor.le sb.le sc.le
    (Metric.mem_ball.mpr ub) (Metric.mem_ball.mpr vb) (Metric.mem_ball.mpr wb)
  change 0≤hlawkaDeficit (p n) (K n) ((a n*u n 0)•projectiveAxisPoint (projectiveTail (u n)))
    ((b n*v n 0)•projectiveAxisPoint (projectiveTail (v n)))
    ((c n*w n 0)•projectiveAxisPoint (projectiveTail (w n))) at proofAt
  rw [←smul_smul,localReplay35_pivot_smul_projectiveTail _ up.ne',←smul_smul,localReplay35_pivot_smul_projectiveTail _ vp.ne',
    ←smul_smul,localReplay35_pivot_smul_projectiveTail _ wp.ne'] at proofAt
  exact proofAt

/-- A vanishing positive row at a common nonzero direction has eventually nonnegative deficit. -/
theorem projective_common_limit_nonnegative {α : Type*} {l : Filter α}
    {p K a b c : α→ℝ} {u v w : α→Fin 3→ℝ} {p₀ B C : ℝ} {U : Fin 3→ℝ}
    (hp₀ : 2<p₀) (hp : Tendsto p l (𝓝 p₀)) (hB : 0<B) (hC : 0<C)
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 B)) (hc : Tendsto c l (𝓝 C))
    (hu : Tendsto u l (𝓝 U)) (hv : Tendsto v l (𝓝 U)) (hw : Tendsto w l (𝓝 U))
    (hU : U≠0)
    (event : ∀ᶠ n in l, 2<p n ∧ p n≤3 ∧ 1≤K n ∧ 0<a n ∧ 0<b n ∧ 0<c n) :
    ∀ᶠ n in l, 0≤hlawkaDeficit (p n) (K n) (a n•u n) (b n•v n) (c n•w n) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => |U j|) Finset.univ_nonempty
  have largest (j : Fin 3) : |U j|≤|U i| := hi j (Finset.mem_univ j)
  have nz : U i≠0 := by
    intro zero
    apply hU
    funext j
    have h := largest j
    rw [zero,abs_zero,abs_nonpos_iff] at h
    exact h
  let e : Fin 3≃Fin 3 := Equiv.swap 0 i
  let s := (U i)⁻¹
  let f (x : Fin 3→ℝ) : Fin 3→ℝ := s•(x∘e)
  have e₀ : e 0=i := Equiv.swap_apply_left 0 i
  have hcont : Continuous f := by
    apply continuous_pi fun j => ?_
    exact continuous_const.mul (continuous_apply (e j))
  have pivot : f U 0=1 := by
    change (U i)⁻¹*U (e 0)=1
    rw [e₀,inv_mul_cancel₀ nz]
  have fmax (j : Fin 3) : |f U j|≤f U 0 := by
    rw [pivot]
    change |s*U (e j)|≤1
    rw [abs_mul,abs_inv,←div_eq_inv_mul]
    exact (div_le_one (abs_pos.mpr nz)).2 (largest (e j))
  have result := localReplay35_positive_pivot_common_limit hp₀ hp hB hC ha hb hc
    (hcont.continuousAt.tendsto.comp hu) (hcont.continuousAt.tendsto.comp hv)
    (hcont.continuousAt.tendsto.comp hw) (by rw [pivot]; norm_num) fmax event
  filter_upwards [result,event] with n h hn
  have hp' : 0<p n := by linarith only [hn.1]
  change 0≤hlawkaDeficit (p n) (K n) (a n•f (u n)) (b n•f (v n)) (c n•f (w n)) at h
  have scale (m : ℝ) (x : Fin 3→ℝ) : m•f x=s•((m•x)∘e) := by
    funext j
    change m*(s*x (e j))=s*(m*x (e j))
    ring
  have deficitScale (x y z : Fin 3→ℝ) :
      hlawkaDeficit (p n) (K n) (s•x) (s•y) (s•z)=
        |s| * hlawkaDeficit (p n) (K n) x y z := by
    simp only [hlawkaDeficit,←smul_add,lpNorm_smul hp']
    ring
  simp only [scale,deficitScale,deficit_coordinate_permutation] at h
  exact nonneg_of_mul_nonneg_right h (abs_pos.mpr (inv_ne_zero nz))

end HlawkaSchatten.MiddlePrimal
end

section
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

theorem abs_pairMinimumGradient (p : ℝ) (v : Fin 3 → ℝ) (j : Fin 3) :
    |pairMinimumGradient p v j|=(|v j|/lpNorm p v)^(p-1) := by
  have hn := div_nonneg (abs_nonneg (v j)) (lpNorm_nonneg p v)
  unfold pairMinimumGradient
  split_ifs <;> simp only [abs_neg,abs_of_nonneg (Real.rpow_nonneg hn _)]

theorem pairMinimumGradient_inverse {p : ℝ} (hp : 1<p) (v : Fin 3 → ℝ) (j : Fin 3) :
    |pairMinimumGradient p v j|^(1/(p-1))=|v j|/lpNorm p v := by
  have inverse : (p-1)*(1/(p-1))=1 := by
    field_simp [sub_ne_zero.mpr hp.ne']
  rw [abs_pairMinimumGradient,←Real.rpow_mul (div_nonneg (abs_nonneg _) (lpNorm_nonneg p v)),
    inverse,Real.rpow_one]

end HlawkaSchatten.DiagonalConstruction
end

section
open HlawkaSchatten.Threshold
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxRecDepth 2500

noncomputable def signedCoordinatePower (e x : ℝ) : ℝ :=
  if 0≤x then x^e else -((-x)^e)

theorem signedCoordinatePower_inverts_gradient {p : ℝ} (hp : 1<p) {v : Fin 3 → ℝ}
    (hv : v≠0) (j : Fin 3) :
    signedCoordinatePower (1/(p-1)) (pairMinimumGradient p v j)=v j/lpNorm p v := by
  have hN := lpNorm_pos (zero_lt_one.trans hp) hv
  have inverse := pairMinimumGradient_inverse hp v j
  by_cases hx : 0≤v j
  · have nonnegative : 0≤pairMinimumGradient p v j := by
      simp only [pairMinimumGradient,hx,if_true]
      exact Real.rpow_nonneg (div_nonneg (abs_nonneg _) hN.le) _
    simpa only [signedCoordinatePower, nonnegative, if_true, abs_of_nonneg nonnegative, abs_of_nonneg hx] using inverse
  have negative : pairMinimumGradient p v j<0 := by
    unfold pairMinimumGradient
    rw [if_neg hx,neg_lt_zero]
    exact Real.rpow_pos_of_pos (div_pos (abs_pos.mpr (ne_of_lt (lt_of_not_ge hx))) hN) _
  rw [abs_of_neg negative,abs_of_neg (lt_of_not_ge hx),neg_div] at inverse
  unfold signedCoordinatePower
  rw [if_neg (not_le.mpr negative),inverse,neg_neg]

end HlawkaSchatten.DiagonalConstruction
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

theorem signedCoordinatePower_of_nonneg {e x : ℝ} (hx : 0≤x) :
    signedCoordinatePower e x=x^e := by
  simp only [signedCoordinatePower,if_pos hx]

theorem signedCoordinatePower_of_neg {e x : ℝ} (hx : x<0) :
    signedCoordinatePower e x=-((-x)^e) := by
  simp only [signedCoordinatePower,if_neg (not_le.mpr hx)]

end HlawkaSchatten.DiagonalConstruction
end

section
namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option Elab.async false

theorem signedCoordinatePower_rpow_mul {p x : ℝ} (hp : 1<p) :
    signedCoordinatePower (p-1) x=|x|^(p-2)*x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [signedCoordinatePower_of_neg hx,abs_of_neg hx]
    rw [show p-1=(p-2)+1 by ring, Real.rpow_add_one (neg_pos.mpr hx).ne']
    ring
  · subst x
    rw [mul_zero,signedCoordinatePower_of_nonneg (by norm_num),Real.zero_rpow (sub_ne_zero.mpr hp.ne')]
  · rw [signedCoordinatePower_of_nonneg hx.le,abs_of_pos hx]
    rw [show p-1=(p-2)+1 by ring,Real.rpow_add_one hx.ne']

end HlawkaSchatten.DiagonalConstruction
end

section
namespace HlawkaSchatten.MiddlePrimal

open Filter HlawkaSchatten.DiagonalConstruction
open scoped Topology

theorem tendsto_variable_lpNorm {α : Type*} {l : Filter α} {p : α→ℝ} {p₀ : ℝ}
    {v : α→Fin 3→ℝ} {V : Fin 3→ℝ} (p₀pos : 0<p₀)
    (hp : Tendsto p l (𝓝 p₀)) (hv : Tendsto v l (𝓝 V)) :
    Tendsto (fun n => lpNorm (p n) (v n)) l (𝓝 (lpNorm p₀ V)) := by
  apply (tendsto_finsetSum Finset.univ fun i _ => ((tendsto_pi_nhds.1 hv i).norm.rpow hp (Or.inr p₀pos))).rpow
    (tendsto_const_nhds.div hp p₀pos.ne') (Or.inr (one_div_pos.mpr p₀pos))

private theorem localReplay48_gradient_as_signed_power {p : ℝ} (hp : 0<p) {v : Fin 3→ℝ} (hv : v≠0) (j : Fin 3) :
    pairMinimumGradient p v j = signedCoordinatePower (p-1) (v j/lpNorm p v) := by
  have pos := lpNorm_pos hp hv
  rcases le_or_gt 0 (v j) with h | h
  · rw [pairMinimumGradient,if_pos h,signedCoordinatePower_of_nonneg (div_nonneg h pos.le),abs_of_nonneg h]
  · rw [pairMinimumGradient,if_neg (not_le.mpr h),signedCoordinatePower_of_neg (div_neg_of_neg_of_pos h pos),
      abs_of_neg h,neg_div]

theorem tendsto_variable_gradient {α : Type*} {l : Filter α} {p : α→ℝ} {p₀ : ℝ}
    {v : α→Fin 3→ℝ} {V : Fin 3→ℝ} (p₀pos : 2<p₀)
    (hp : Tendsto p l (𝓝 p₀)) (hv : Tendsto v l (𝓝 V)) (Vne : V≠0) (j : Fin 3) :
    Tendsto (fun n => pairMinimumGradient (p n) (v n) j) l (𝓝 (pairMinimumGradient p₀ V j)) := by
  have ppos : 0<p₀ := by linarith only [p₀pos]
  have normLimit := tendsto_variable_lpNorm ppos hp hv
  have normPos := lpNorm_pos ppos Vne
  have ratio := (tendsto_pi_nhds.1 hv j).div normLimit normPos.ne'
  let x (n : α) := v n j/lpNorm (p n) (v n)
  have exp : Tendsto (fun n => p n-2) l (𝓝 (p₀-2)) := hp.sub tendsto_const_nhds
  have lim := ((ratio.abs.rpow exp (Or.inr (sub_pos.mpr p₀pos))).mul ratio)
  rw [localReplay48_gradient_as_signed_power ppos Vne,signedCoordinatePower_rpow_mul (by linarith only [p₀pos] : 1<p₀)]
  have lim' : Tendsto (fun n => |x n|^(p n-2)*x n) l
      (𝓝 (|V j/lpNorm p₀ V|^(p₀-2)*(V j/lpNorm p₀ V))) := lim
  apply lim'.congr'
  filter_upwards [hp.eventually_const_lt p₀pos,normLimit.eventually_const_lt normPos] with n hn vn
  have pn : 0<p n := by linarith only [hn]
  have vz : v n≠0 := by
    intro zero
    rw [zero,lpNorm_zero pn] at vn
    exact (lt_irrefl 0 vn)
  dsimp only [x]
  rw [localReplay48_gradient_as_signed_power pn vz,signedCoordinatePower_rpow_mul (by linarith only [hn] : 1<p n)]

theorem gradient_smul_pos {p a : ℝ} (hp : 0<p) (ha : 0<a) (v : Fin 3→ℝ) (j : Fin 3) :
    pairMinimumGradient p (a•v) j=pairMinimumGradient p v j := by
  have hv : (0≤a*v j) ↔ 0≤v j := mul_nonneg_iff_of_pos_left ha
  unfold pairMinimumGradient
  simp only [Pi.smul_apply,smul_eq_mul,lpNorm_smul hp,abs_mul,abs_of_pos ha,
    mul_div_mul_left _ _ ha.ne',hv]

theorem weighted_units_agree {p b c : ℝ} (hp : 5/2≤p) (hp₃ : p≤3) (hb : 0<b) (hc : 0<c)
    {v w : Fin 3→ℝ} (hv : lpNorm p v=1) (hw : lpNorm p w=1)
    (gap : b+c-lpNorm p (b•v+c•w)=0) : v=w := by
  have bound := weighted_short_pair_cubic_gap hp hp₃ hb hc v w hv hw
  rw [gap] at bound
  have sumNonpos := nonpos_of_mul_nonpos_right bound (by positivity : 0<b*c/(8*(b+c)))
  funext j
  by_contra diff
  have coeffPos : 0 < |v j| + |w j| := by
    by_contra! h
    have hvj : v j=0 := abs_eq_zero.mp (le_antisymm (by linarith only [h,abs_nonneg (w j)]) (abs_nonneg _))
    have hwj : w j=0 := abs_eq_zero.mp (le_antisymm (by linarith only [h,abs_nonneg (v j)]) (abs_nonneg _))
    exact diff (hvj.trans hwj.symm)
  have termPos : 0 < (|v j|+|w j|)^(p-2)*(v j-w j)^2 :=
    mul_pos (Real.rpow_pos_of_pos coeffPos _) (sq_pos_of_ne_zero (sub_ne_zero.mpr diff))
  have termLe : (|v j|+|w j|)^(p-2)*(v j-w j)^2≤
      ∑ i, (|v i|+|w i|)^(p-2)*(v i-w i)^2 :=
    Finset.single_le_sum (f:=fun i : Fin 3 => (|v i|+|w i|)^(p-2)*(v i-w i)^2)
      (fun i _ => by positivity) (Finset.mem_univ j)
  linarith only [termPos,termLe,sumNonpos]

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem signed_power_mul_positive {q r u : ℝ} (hr : 0<r) :
    signedCoordinatePower q (r*u)=r^q*signedCoordinatePower q u := by
  rcases le_or_gt 0 u with h | h
  · rw [signedCoordinatePower_of_nonneg h,signedCoordinatePower_of_nonneg (mul_nonneg hr.le h),
      Real.mul_rpow hr.le h]
  · rw [signedCoordinatePower_of_neg h,
      signedCoordinatePower_of_neg (mul_neg_of_pos_of_neg hr h), ← mul_neg,
      Real.mul_rpow hr.le (neg_nonneg.mpr h.le),mul_neg]

end HlawkaSchatten.MiddlePrimal
end

section
namespace HlawkaSchatten.MiddlePrimal

open Filter HlawkaSchatten.DiagonalConstruction
open scoped Topology

private theorem localReplay510_equal_unit_directions_of_proportional_gradients {p h : ℝ} (hp : 1<p)
    (hpos : 0<h) {U V : Fin 3→ℝ} (Nu : lpNorm p U=1) (Nv : lpNorm p V=1)
    (eqGrad : ∀ j, pairMinimumGradient p U j=h*pairMinimumGradient p V j) : U=V := by
  have hp₀ := zero_lt_one.trans hp
  have nz (v : Fin 3→ℝ) (h : lpNorm p v=1) : v≠0 := by
    intro z
    rw [z,lpNorm_zero hp₀] at h
    exact zero_ne_one h
  let m := h^(1/(p-1))
  have mpos : 0<m := Real.rpow_pos_of_pos hpos _
  have Ueq : U=m•V := by
    funext j
    have h := congrArg (signedCoordinatePower (1/(p-1))) (eqGrad j)
    rw [signed_power_mul_positive hpos,signedCoordinatePower_inverts_gradient hp (nz U Nu),
      signedCoordinatePower_inverts_gradient hp (nz V Nv),Nu,Nv,div_one,div_one] at h
    exact h
  have hm : m=1 := by
    rw [Ueq,lpNorm_smul hp₀,abs_of_pos mpos,Nv,mul_one] at Nu
    exact Nu
  rw [Ueq,hm,one_smul]

/-- Alignment at one-short stationary limits also holds for arbitrary limiting
multiplier parameters at least one. -/
theorem stationary_one_short_band_limit_nonnegative {α : Type*} {l : Filter α} [NeBot l]
    {p K κ a b c : α→ℝ} {u v w : α→Fin 3→ℝ} {p₀ B C K₀ κ₀ : ℝ} {U V W : Fin 3→ℝ}
    (p₀lo : 5/2≤p₀) (p₀hi : p₀≤3) (hp : Tendsto p l (𝓝 p₀)) (hB : 0<B) (hC : 0<C)
    (K₀lo : 1≤K₀) (κ₀lo : 1≤κ₀) (hK : Tendsto K l (𝓝 K₀)) (hκ : Tendsto κ l (𝓝 κ₀))
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 B)) (hc : Tendsto c l (𝓝 C))
    (hu : Tendsto u l (𝓝 U)) (hv : Tendsto v l (𝓝 V)) (hw : Tendsto w l (𝓝 W))
    (event : ∀ᶠ n in l, 2<p n ∧ p n≤3 ∧ 1≤K n ∧ 0<a n ∧ 0<b n ∧ 0<c n)
    (units : ∀ᶠ n in l, lpNorm (p n) (u n)=1 ∧ lpNorm (p n) (v n)=1 ∧ lpNorm (p n) (w n)=1)
    (gap : B+C-lpNorm p₀ (B•V+C•W)=0)
    (stationary : ∀ᶠ n in l, ∀ j,
      let x := a n•u n
      let y := b n•v n
      let z := c n•w n
      pairMinimumGradient (p n) x j =
        κ n/(2*K n-1)*(pairMinimumGradient (p n) (x+y) j+pairMinimumGradient (p n) (x+z) j) -
          1/(2*K n-1)*pairMinimumGradient (p n) (x+(y+z)) j) :
    ∀ᶠ n in l, 0≤hlawkaDeficit (p n) (K n) (a n•u n) (b n•v n) (c n•w n) := by
  have hp₂ : 2<p₀ := by linarith only [p₀lo]
  have hp₁ : 1<p₀ := by linarith only [p₀lo]
  have hp₀ : 0<p₀ := by linarith only [p₀lo]
  have Nu : lpNorm p₀ U=1 := tendsto_nhds_unique_of_eventuallyEq
    (tendsto_variable_lpNorm hp₀ hp hu) tendsto_const_nhds (units.mono fun _ h => h.1)
  have Nv : lpNorm p₀ V=1 := tendsto_nhds_unique_of_eventuallyEq
    (tendsto_variable_lpNorm hp₀ hp hv) tendsto_const_nhds (units.mono fun _ h => h.2.1)
  have Nw : lpNorm p₀ W=1 := tendsto_nhds_unique_of_eventuallyEq
    (tendsto_variable_lpNorm hp₀ hp hw) tendsto_const_nhds (units.mono fun _ h => h.2.2)
  have nz (q : Fin 3→ℝ) (h : lpNorm p₀ q=1) : q≠0 := by
    intro qz
    rw [qz,lpNorm_zero hp₀] at h
    exact zero_ne_one h
  have hW : W=V := (weighted_units_agree p₀lo p₀hi hB hC Nv Nw gap).symm
  subst W
  have nx : U≠0 := nz U Nu
  have nv : V≠0 := nz V Nv
  have scaleNe {m : ℝ} (hm : 0<m) : m•V≠0 := smul_ne_zero hm.ne' nv
  let x n := a n•u n
  let y n := b n•v n
  let z n := c n•w n
  have xlim : Tendsto x l (𝓝 0) := by simpa only [zero_smul] using ha.smul hu
  have ylim : Tendsto y l (𝓝 (B•V)) := hb.smul hv
  have zlim : Tendsto z l (𝓝 (C•V)) := hc.smul hw
  have xyLim : Tendsto (fun n => x n+y n) l (𝓝 (B•V)) := by simpa only [zero_add] using xlim.add ylim
  have xzLim : Tendsto (fun n => x n+z n) l (𝓝 (C•V)) := by simpa only [zero_add] using xlim.add zlim
  have totalLim : Tendsto (fun n => x n+(y n+z n)) l (𝓝 ((B+C)•V)) := by
    simpa only [zero_add,add_smul] using xlim.add (ylim.add zlim)
  have D₀ : 0<2*K₀-1 := by linarith only [K₀lo]
  have Dlim : Tendsto (fun n => 2*K n-1) l (𝓝 (2*K₀-1)) := (hK.const_mul (2:ℝ)).sub_const 1
  have coefA : Tendsto (κ / fun n => 2*K n-1) l (𝓝 (κ₀/(2*K₀-1))) := hκ.div Dlim D₀.ne'
  have coefB : Tendsto ((fun _ => (1:ℝ)) / fun n => 2*K n-1) l (𝓝 (1/(2*K₀-1))) :=
    tendsto_const_nhds.div Dlim D₀.ne'
  let h := (2*κ₀-1)/(2*K₀-1)
  have hpos : 0<h := div_pos (by linarith only [κ₀lo]) D₀
  have proportional (j : Fin 3) : pairMinimumGradient p₀ U j=h*pairMinimumGradient p₀ V j := by
    have lhs := tendsto_variable_gradient hp₂ hp hu nx j
    have gy := tendsto_variable_gradient hp₂ hp xyLim (scaleNe hB) j
    have gz := tendsto_variable_gradient hp₂ hp xzLim (scaleNe hC) j
    have gT := tendsto_variable_gradient hp₂ hp totalLim (scaleNe (add_pos hB hC)) j
    rw [gradient_smul_pos hp₀ hB] at gy
    rw [gradient_smul_pos hp₀ hC] at gz
    rw [gradient_smul_pos hp₀ (add_pos hB hC)] at gT
    have rhs := (coefA.mul (gy.add gz)).sub (coefB.mul gT)
    have combine (g : ℝ) : κ₀/(2*K₀-1)*(g+g)-1/(2*K₀-1)*g=h*g := by
      dsimp only [h]
      ring
    rw [combine] at rhs
    apply tendsto_nhds_unique_of_eventuallyEq lhs rhs
    filter_upwards [stationary,event] with n hs hn
    have eq := hs j
    dsimp only at eq
    rw [gradient_smul_pos (by linarith only [hn.1] : 0<p n) hn.2.2.2.1] at eq
    exact eq
  have eqUV := localReplay510_equal_unit_directions_of_proportional_gradients hp₁ hpos Nu Nv proportional
  subst U
  exact projective_common_limit_nonnegative hp₂ hp hB hC ha hb hc hu hv hw nv event

end HlawkaSchatten.MiddlePrimal
end

section
namespace HlawkaSchatten.MiddlePrimal

open Filter Set HlawkaSchatten.DiagonalConstruction
open scoped Topology

/-- The exponent gate and a negative deficit jointly control the long-pair gap
uniformly even when the multiplier approaches one. -/
theorem one_short_long_pair_gap_sq_le {p K : ℝ} (hp : 1≤p) (hK : 1≤K)
    (x y z : Fin 3→ℝ) (mass : lpNorm p x+lpNorm p y+lpNorm p z=3)
    (gate : 2*pairGapSum (lpNorm p) x y z≤20*lpNorm p x+5*(K-1))
    (negative : hlawkaDeficit p K x y z<0) :
    (lpNorm p y+lpNorm p z-lpNorm p (y+z))^2≤35*lpNorm p x := by
  let N := (lpNorm p : (Fin 3→ℝ)→ℝ)
  let G := N y+N z-N (y+z)
  have G₀ : 0≤G := sub_nonneg.mpr (lpNorm_add hp y z)
  have x₀ : 0≤N x := lpNorm_nonneg p x
  have G₃ : G≤3 := by
    dsimp only [G,N]
    linarith only [mass,x₀,lpNorm_nonneg p (y+z)]
  have xy := lpNorm_add hp x y
  have xz := lpNorm_add hp x z
  have lowerTotal := lpNorm_add hp (-x) (x+y+z)
  rw [lpNorm_neg,show -x+(x+y+z)=y+z by abel] at lowerTotal
  have upXY := mul_le_mul_of_nonneg_left xy (show 0≤K by linarith only [hK])
  have upXZ := mul_le_mul_of_nonneg_left xz (show 0≤K by linarith only [hK])
  unfold hlawkaDeficit at negative
  have weighted : (K-1)*G≤2*N x := by
    dsimp only [G,N]
    nlinarith only [negative,upXY,upXZ,lowerTotal]
  unfold pairGapSum pairGap at gate
  have linear : G≤10*N x+(5/2)*(K-1) := by
    dsimp only [G,N]
    linarith only [gate,xy,xz]
  calc
    G^2 = G*G := by ring
    _ ≤ (10*N x+(5/2)*(K-1))*G := mul_le_mul_of_nonneg_right linear G₀
    _ = 10*N x*G+(5/2)*((K-1)*G) := by ring
    _ ≤ 35*N x := by nlinarith only [mul_le_mul_of_nonneg_left G₃ x₀,weighted]

/-- All stationary negative triples on the bounded activation range keep their
short row uniformly positive when the two other rows have a positive floor. -/
theorem stationary_one_short_activation_band_floor {δ : ℝ} (δpos : 0<δ) :
    ∃ m>0, ∀ {p K κ : ℝ} {x y z : Fin 3→ℝ},
      5/2≤p → p≤3 → 1≤κ → κ≤K → K≤2 →
      0<lpNorm p x → δ≤lpNorm p y → δ≤lpNorm p z → lpNorm p x+lpNorm p y+lpNorm p z=3 →
      2*pairGapSum (lpNorm p) x y z≤20*lpNorm p x+5*(K-1) →
      (∀ j, pairMinimumGradient p x j =
        κ/(2*K-1)*(pairMinimumGradient p (x+y) j+pairMinimumGradient p (x+z) j) -
          1/(2*K-1)*pairMinimumGradient p (x+(y+z)) j) →
      hlawkaDeficit p K x y z<0 → m<lpNorm p x := by
  classical
  by_contra! failure
  let ε (n : ℕ) := (1:ℝ)/(n+1)
  have εpos (n : ℕ) : 0<ε n := by dsimp only [ε]; positivity
  have εlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose p K κ x y z hp hp₃ κL κU KU xpos ylarge zlarge mass gate stationary neg xsmall
    using fun n => failure (ε n) (εpos n)
  let a n := lpNorm (p n) (x n)
  let b n := lpNorm (p n) (y n)
  let c n := lpNorm (p n) (z n)
  let u n := (a n)⁻¹•x n
  let v n := (b n)⁻¹•y n
  let w n := (c n)⁻¹•z n
  have bpos (n : ℕ) : 0<b n := δpos.trans_le (ylarge n)
  have cpos (n : ℕ) : 0<c n := δpos.trans_le (zlarge n)
  have ppos (n : ℕ) : 0<p n := by linarith only [hp n]
  have unit {p m : ℝ} {q : Fin 3→ℝ} (p0 : 0<p) (m0 : 0<m) (hm : lpNorm p q=m) :
      lpNorm p (m⁻¹•q)=1 := by
    rw [lpNorm_smul p0,abs_of_pos (inv_pos.mpr m0),hm,inv_mul_cancel₀ m0.ne']
  have unitU (n : ℕ) : lpNorm (p n) (u n)=1 := unit (ppos n) (xpos n) rfl
  have unitV (n : ℕ) : lpNorm (p n) (v n)=1 := unit (ppos n) (bpos n) rfl
  have unitW (n : ℕ) : lpNorm (p n) (w n)=1 := unit (ppos n) (cpos n) rfl
  have rescale {m : ℝ} (m0 : 0<m) (q : Fin 3→ℝ) : m•(m⁻¹•q)=q := by
    rw [smul_smul,mul_inv_cancel₀ m0.ne',one_smul]
  have xu (n : ℕ) : a n•u n=x n := rescale (xpos n) (x n)
  have yv (n : ℕ) : b n•v n=y n := rescale (bpos n) (y n)
  have zw (n : ℕ) : c n•w n=z n := rescale (cpos n) (z n)
  have coord {n : ℕ} {q : Fin 3→ℝ} (u1 : lpNorm (p n) q=1) (j : Fin 3) :
      -1≤q j ∧ q j≤1 := by
    have h := norm_apply_le_lpNorm (show 1≤p n from by linarith only [hp n]) q j
    rw [Real.norm_eq_abs,u1] at h
    exact abs_le.mp h
  let S := (Fin 5→ℝ)×(Fin 3→Fin 3→ℝ)
  let lo : S := (![5/2,1,1,δ,δ],fun _ _ => -1)
  let hi : S := (fun _ => 3,fun _ _ => 1)
  let data (n : ℕ) : S := (![p n,K n,κ n,b n,c n],![u n,v n,w n])
  have mem (n : ℕ) : data n∈Icc lo hi := by
    have mass' : a n+b n+c n=3 := mass n
    have a0 : 0<a n := xpos n
    have b3 : b n≤3 := by linarith only [mass',a0,cpos n]
    have c3 : c n≤3 := by linarith only [mass',a0,bpos n]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro i
      fin_cases i
      · exact hp n
      · exact (κL n).trans (κU n)
      · exact κL n
      · exact ylarge n
      · exact zlarge n
    · intro i j
      fin_cases i
      · exact (coord (unitU n) j).1
      · exact (coord (unitV n) j).1
      · exact (coord (unitW n) j).1
    · intro i
      fin_cases i
      · exact hp₃ n
      · exact (KU n).trans (by norm_num)
      · exact (κU n).trans ((KU n).trans (by norm_num))
      · exact b3
      · exact c3
    · intro i j
      fin_cases i
      · exact (coord (unitU n) j).2
      · exact (coord (unitV n) j).2
      · exact (coord (unitW n) j).2
  obtain ⟨L,Lmem,φ,hφ,limitData⟩ := isCompact_Icc.tendsto_subseq mem
  have φlim := hφ.tendsto_atTop
  have firstLim : Tendsto (fun q : S => q.1) (𝓝 L) (𝓝 L.1) := continuous_fst.continuousAt
  have secondLim : Tendsto (fun q : S => q.2) (𝓝 L) (𝓝 L.2) := continuous_snd.continuousAt
  have Hscalar := firstLim.comp limitData
  have Hrows := secondLim.comp limitData
  have p₀lo : (5/2:ℝ)≤L.1 0 := Lmem.1.1 0
  have p₀hi : L.1 0≤3 := Lmem.2.1 0
  have K₀lo : 1≤L.1 1 := Lmem.1.1 1
  have κ₀lo : 1≤L.1 2 := Lmem.1.1 2
  have Bpos : 0<L.1 3 := δpos.trans_le (Lmem.1.1 3)
  have Cpos : 0<L.1 4 := δpos.trans_le (Lmem.1.1 4)
  have plim : Tendsto (p∘φ) atTop (𝓝 (L.1 0)) := tendsto_pi_nhds.1 Hscalar 0
  have Klim : Tendsto (K∘φ) atTop (𝓝 (L.1 1)) := tendsto_pi_nhds.1 Hscalar 1
  have κlim : Tendsto (κ∘φ) atTop (𝓝 (L.1 2)) := tendsto_pi_nhds.1 Hscalar 2
  have blim : Tendsto (b∘φ) atTop (𝓝 (L.1 3)) := tendsto_pi_nhds.1 Hscalar 3
  have clim : Tendsto (c∘φ) atTop (𝓝 (L.1 4)) := tendsto_pi_nhds.1 Hscalar 4
  have ulim : Tendsto (u∘φ) atTop (𝓝 (L.2 0)) := tendsto_pi_nhds.1 Hrows 0
  have vlim : Tendsto (v∘φ) atTop (𝓝 (L.2 1)) := tendsto_pi_nhds.1 Hrows 1
  have wlim : Tendsto (w∘φ) atTop (𝓝 (L.2 2)) := tendsto_pi_nhds.1 Hrows 2
  have alim : Tendsto (a∘φ) atTop (𝓝 0) :=
    (squeeze_zero (fun n => (xpos n).le) xsmall εlim).comp φlim
  have hpp : 0<L.1 0 := by linarith only [p₀lo]
  have rawY : Tendsto (y∘φ) atTop (𝓝 (L.1 3•L.2 1)) := by
    have h := blim.smul vlim
    simp only [Function.comp_apply,yv] at h
    exact h
  have rawZ : Tendsto (z∘φ) atTop (𝓝 (L.1 4•L.2 2)) := by
    have h := clim.smul wlim
    simp only [Function.comp_apply,zw] at h
    exact h
  have loss := (blim.add clim).sub (tendsto_variable_lpNorm hpp plim (rawY.add rawZ))
  have lossSq := loss.pow 2
  have limitBound := le_of_tendsto_of_tendsto lossSq (alim.const_mul (35:ℝ))
    (Eventually.of_forall fun n => one_short_long_pair_gap_sq_le
      (by linarith only [hp (φ n)] : 1≤p (φ n)) ((κL (φ n)).trans (κU (φ n)))
      (x (φ n)) (y (φ n)) (z (φ n)) (mass (φ n)) (gate (φ n)) (neg (φ n)))
  rw [mul_zero] at limitBound
  have gapZero : L.1 3+L.1 4-lpNorm (L.1 0) (L.1 3•L.2 1+L.1 4•L.2 2)=0 := by
    nlinarith only [limitBound]
  have eventual (n : ℕ) : 2<(p∘φ) n ∧ (p∘φ) n≤3 ∧ 1≤(K∘φ) n ∧
      0<(a∘φ) n ∧ 0<(b∘φ) n ∧ 0<(c∘φ) n :=
    ⟨by dsimp only [Function.comp_apply]; linarith only [hp (φ n)],
      hp₃ (φ n),(κL (φ n)).trans (κU (φ n)),xpos (φ n),bpos (φ n),cpos (φ n)⟩
  have unitN (n : ℕ) : lpNorm ((p∘φ) n) ((u∘φ) n)=1 ∧ lpNorm ((p∘φ) n) ((v∘φ) n)=1 ∧
      lpNorm ((p∘φ) n) ((w∘φ) n)=1 :=
    ⟨unitU (φ n),unitV (φ n),unitW (φ n)⟩
  have nonnegative := stationary_one_short_band_limit_nonnegative p₀lo p₀hi plim Bpos Cpos K₀lo κ₀lo
    Klim κlim alim blim clim ulim vlim wlim (Eventually.of_forall eventual) (Eventually.of_forall unitN)
    gapZero (Eventually.of_forall fun n j => by
      simpa only [Function.comp_apply,xu,yv,zw] using stationary (φ n) j)
  obtain ⟨n,hn⟩ := nonnegative.exists
  exact (not_lt_of_ge (by simpa only [Function.comp_apply,xu,yv,zw] using hn)) (neg (φ n))

end HlawkaSchatten.MiddlePrimal
end

theorem solution {δ : ℝ} (δpos : 0<δ) :
    ∃ m>0, ∀ {p K κ : ℝ} {x y z : Fin 3→ℝ},
      5/2≤p → p≤3 → 1≤κ → κ≤K → K≤2 →
      0<lpNorm p x → δ≤lpNorm p y → δ≤lpNorm p z → lpNorm p x+lpNorm p y+lpNorm p z=3 →
      2*pairGapSum (lpNorm p) x y z≤20*lpNorm p x+5*(K-1) →
      (∀ j, pairMinimumGradient p x j =
        κ/(2*K-1)*(pairMinimumGradient p (x+y) j+pairMinimumGradient p (x+z) j) -
          1/(2*K-1)*pairMinimumGradient p (x+(y+z)) j) →
      hlawkaDeficit p K x y z<0 → m<lpNorm p x := by
  exact stationary_one_short_activation_band_floor δpos

#print axioms solution
