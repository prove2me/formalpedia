-- Prove2me | solution 1 for Hlawka290.bridge_double_small_310_311_312_313_316_317_318_319_320_321
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T01:57:45.89711+00:00
-- url     : https://prove2.me/submissions/e1e21676-ad2c-4259-849a-d37f362be56a

import Definitions.hex_17.hex_66.Def_Hlawka300BridgeAdverseCommon
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module

set_option Elab.async false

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

end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
theorem le_rpow_of_pow_le {x X : ℝ} (hx : 0 ≤ x) (m k : ℕ) (hk : 0 < k)
    (h : X ^ k ≤ x ^ m) : X ≤ x ^ ((m : ℝ) / k) := by
  rcases le_or_gt X 0 with hX | hX
  · exact hX.trans (Real.rpow_nonneg hx _)
  · have e : x ^ ((m : ℝ) / k) = (x ^ m) ^ ((k : ℝ)⁻¹) := by
      rw [div_eq_mul_inv, Real.rpow_mul hx, Real.rpow_natCast]
    rw [e]
    calc X = (X ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hX.le hk.ne').symm
      _ ≤ (x ^ m) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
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
end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalFailureBundle.Failure
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
section Deficit
variable {ι : Type*} [Fintype ι]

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

theorem rational_nat_power_le (a b c d m n : ℕ) (hb : 0 < b) (hd : 0 < d)
    (h : decide (a^m*d^n ≤ c^n*b^m) = true) :
    ((a:ℝ)/(b:ℝ))^m ≤ ((c:ℝ)/(d:ℝ))^n := by
  have hB : (0:ℝ) < b := by exact_mod_cast hb
  have hD : (0:ℝ) < d := by exact_mod_cast hd
  rw [div_pow,div_pow,(div_le_div_iff₀ (pow_pos hB m) (pow_pos hD n))]
  exact_mod_cast (of_decide_eq_true h)

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4
end

section
open HlawkaSchatten HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalRealBundle
open scoped BigOperators

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

namespace HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup310_311_312_313_316_317_318_319_320_321Cell0

private theorem signed_main_le_norm {p : ℝ} (hp : 1 ≤ p) (X : Matrix3)
    (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool) (i : Fin 3) :
    signedPair X signs i (orders i 0) ≤ lpNorm p (pair X i) := by
  calc
    _ ≤ |signedPair X signs i (orders i 0)| := le_abs_self _
    _ = |pair X i (orders i 0)| := abs_signedPair X signs i (orders i 0)
    _ ≤ lpNorm p (pair X i) := by
      simpa [Real.norm_eq_abs] using norm_apply_le_lpNorm hp (pair X i) (orders i 0)

private theorem full_chart_cap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (3 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (51984209979/200000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (14586281633/80000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (251984209979/200000000000 : ℝ) ^ (3 : ℝ) := by
    simpa using (le_rpow_of_pow_le (x := (251984209979/200000000000 : ℝ)) (X := (2:ℝ)) (by norm_num)
      3 1 (by norm_num) (by norm_num))
  have h2 : (3:ℝ) ≤ (576899828123/400000000000 : ℝ) ^ (3 : ℝ) := by
    simpa using (le_rpow_of_pow_le (x := (576899828123/400000000000 : ℝ)) (X := (3:ℝ)) (by norm_num)
      3 1 (by norm_num) (by norm_num))
  have hpa₀ : 0 < (3 : ℝ) := by norm_num
  have hp₀ := zero_lt_one.trans_le hp
  have powerCap (x y : ℝ) (hX : 1≤x) (hY : 0≤y) (bound : x≤y^(3 : ℝ)) :
      x^(1/p)≤y := by
    calc
      _≤x^(1/(3 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hX (one_div_le_one_div_of_le hpa₀ hpa)
      _≤(y^(3 : ℝ))^(1/(3 : ℝ)) := Real.rpow_le_rpow (zero_le_one.trans hX) bound (by positivity)
      _=y := by rw [←Real.rpow_mul hY,show (3 : ℝ)*(1/(3 : ℝ))=1 by norm_num,Real.rpow_one]
  let e₁ : Fin 3 → ℝ := ![1,0,0]
  let e₂ : Fin 3 → ℝ := ![1,1,0]
  let e₃ : Fin 3 → ℝ := ![1,1,1]
  have oneNorm : lpNorm p e₁=1 := by
    norm_num [lpNorm,e₁,Fin.sum_univ_three,Matrix.cons_val_two,Real.norm_eq_abs,Real.zero_rpow hp₀.ne']
  have twoNorm : lpNorm p e₂≤(251984209979/200000000000 : ℝ) := by
    rw [show lpNorm p e₂=(2:ℝ)^(1/p) by
      norm_num [lpNorm,e₂,Fin.sum_univ_three,Matrix.cons_val_two,Real.norm_eq_abs,Real.zero_rpow hp₀.ne']]
    exact powerCap _ _ (by norm_num) (by norm_num) h1
  have threeNorm : lpNorm p e₃≤(576899828123/400000000000 : ℝ) := by
    rw [show lpNorm p e₃=(3:ℝ)^(1/p) by
      norm_num [lpNorm,e₃,Fin.sum_univ_three,Matrix.cons_val_two,Real.norm_eq_abs]]
    exact powerCap _ _ (by norm_num) (by norm_num) h2
  let x := signedPair X signs i (orders i 0)
  let y := signedPair X signs i (orders i 1)
  let z := signedPair X signs i (orders i 2)
  obtain ⟨hz,hzy,hyx⟩ := hx.ordered i
  have eq : (![x,y,z] : Fin 3 → ℝ)=(x-y) • e₁+(y-z) • e₂+z • e₃ := by
    funext j
    fin_cases j <;> norm_num [e₁,e₂,e₃,Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring
  have signedNorm : lpNorm p (pair X i)=lpNorm p (![x,y,z] : Fin 3 → ℝ) := by
    rw [HlawkaSchatten.DiagonalRealBundle.lpNorm_eq3 p (pair X i)
      (i := orders i 0) (j := orders i 1) (k := orders i 2)
      ((hx.permutation i).1.ne (by decide)) ((hx.permutation i).1.ne (by decide))
      ((hx.permutation i).1.ne (by decide))]
    simp [x,y,z,lpNorm,Fin.sum_univ_three,Real.norm_eq_abs,abs_signedPair]
  rw [signedNorm,eq]
  have triangle := lpNorm_add hp ((x-y) • e₁+(y-z) • e₂) (z • e₃)
  have first := lpNorm_add hp ((x-y) • e₁) ((y-z) • e₂)
  have firstGap : 0≤x-y := sub_nonneg.mpr hyx
  have secondGap : 0≤y-z := sub_nonneg.mpr hzy
  have last : 0≤z := hz
  simp only [lpNorm_smul hp₀,abs_of_nonneg firstGap,abs_of_nonneg secondGap,abs_of_nonneg last,oneNorm,mul_one]
    at triangle first
  change _≤x+(51984209979/200000000000 : ℝ)*y+(14586281633/80000000000 : ℝ)*z
  linarith only [triangle,first,mul_le_mul_of_nonneg_left twoNorm secondGap,mul_le_mul_of_nonneg_left threeNorm last]

theorem exclude300DoubleSmall318WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,true,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,2,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,false],![false,true,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h35 : (1 : ℝ)*(N 0)+(1 : ℝ)*(P 0) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 0]
  have h56 : (-1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 2 0)+(1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.2
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h61 : (1 : ℝ)*(N 1)+(1 : ℝ)*(P 1) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 1]
  have h80 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have h99 : (-1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h111 : (14586281633/80000000000 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(14586281633/80000000000 : ℝ)*(X 1 0)+(-1 : ℝ)*(X 1 1)+(51984209979/200000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h116 : (-87842309/100000000 : ℝ)*(X 0 0)+(20439/100000000 : ℝ)*(X 0 1)+(-30605337/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-87842309/100000000 : ℝ),(20439/100000000 : ℝ),(-30605337/100000000 : ℝ)] ![(1651680331823/2000000000000 : ℝ),(17885689/5000000000000 : ℝ),(1741560931251/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-87842309/100000000 : ℝ)|^31≤(1651680331823/2000000000000 : ℝ)^21
          rw [show |(-87842309/100000000 : ℝ)|=(87842309/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 87842309 100000000 1651680331823 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(20439/100000000 : ℝ)|^31≤(17885689/5000000000000 : ℝ)^21
          rw [show |(20439/100000000 : ℝ)|=(20439/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 20439 100000000 17885689 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-30605337/100000000 : ℝ)|^31≤(1741560931251/10000000000000 : ℝ)^21
          rw [show |(-30605337/100000000 : ℝ)|=(30605337/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 30605337 100000000 1741560931251 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h117 : (65384741/100000000 : ℝ)*(X 1 0)+(59391187/100000000 : ℝ)*(X 1 1)+(-1728113/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(65384741/100000000 : ℝ),(59391187/100000000 : ℝ),(-1728113/100000000 : ℝ)] ![(1068164219351/2000000000000 : ℝ),(2317077625227/5000000000000 : ℝ),(25021928229/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(65384741/100000000 : ℝ)|^31≤(1068164219351/2000000000000 : ℝ)^21
          rw [show |(65384741/100000000 : ℝ)|=(65384741/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 65384741 100000000 1068164219351 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(59391187/100000000 : ℝ)|^31≤(2317077625227/5000000000000 : ℝ)^21
          rw [show |(59391187/100000000 : ℝ)|=(59391187/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 59391187 100000000 2317077625227 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-1728113/100000000 : ℝ)|^31≤(25021928229/10000000000000 : ℝ)^21
          rw [show |(-1728113/100000000 : ℝ)|=(1728113/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1728113 100000000 25021928229 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h119 : (-18990397/25000000 : ℝ)*(X 0 0)+(420947/100000000 : ℝ)*(X 0 1)+(-5938281/12500000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-18990397/25000000 : ℝ),(420947/100000000 : ℝ),(-5938281/12500000 : ℝ)] ![(6663985631327/10000000000000 : ℝ),(1555525541/5000000000000 : ℝ),(3332901728359/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-18990397/25000000 : ℝ)|^31≤(6663985631327/10000000000000 : ℝ)^21
          rw [show |(-18990397/25000000 : ℝ)|=(18990397/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 18990397 25000000 6663985631327 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(420947/100000000 : ℝ)|^31≤(1555525541/5000000000000 : ℝ)^21
          rw [show |(420947/100000000 : ℝ)|=(420947/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 420947 100000000 1555525541 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-5938281/12500000 : ℝ)|^31≤(3332901728359/10000000000000 : ℝ)^21
          rw [show |(-5938281/12500000 : ℝ)|=(5938281/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 5938281 12500000 3332901728359 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h121 : (23208287/50000000 : ℝ)*(X 2 0)+(-24026423/50000000 : ℝ)*(X 2 1)+(-24026423/50000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(23208287/50000000 : ℝ),(-24026423/50000000 : ℝ),(-24026423/50000000 : ℝ)] ![(201291759319/625000000000 : ℝ),(338966507011/1000000000000 : ℝ),(338966507011/1000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(23208287/50000000 : ℝ)|^31≤(201291759319/625000000000 : ℝ)^21
          rw [show |(23208287/50000000 : ℝ)|=(23208287/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 23208287 50000000 201291759319 625000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-24026423/50000000 : ℝ)|^31≤(338966507011/1000000000000 : ℝ)^21
          rw [show |(-24026423/50000000 : ℝ)|=(24026423/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 24026423 50000000 338966507011 1000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-24026423/50000000 : ℝ)|^31≤(338966507011/1000000000000 : ℝ)^21
          rw [show |(-24026423/50000000 : ℝ)|=(24026423/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 24026423 50000000 338966507011 1000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  let M0 := signedPair X signs 0 (orders 0 0)
  let U0 := signedPair X signs 0 (orders 0 1)
  let V0 := signedPair X signs 0 (orders 0 2)
  have hM0 : 0 < M0 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 0)).trans_le (hx.main 0)
  have hL0 : (0:ℝ)*M0 ≤ U0 := by simpa using (hx.ordered 0).1.trans (hx.ordered 0).2.1
  have hH0 : U0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.2
  have hL1 : (0:ℝ)*M0 ≤ V0 := by simpa using (hx.ordered 0).1
  have hH1 : V0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.1.trans (hx.ordered 0).2.2
  let M1 := signedPair X signs 1 (orders 1 0)
  let U1 := signedPair X signs 1 (orders 1 1)
  let V1 := signedPair X signs 1 (orders 1 2)
  have hM1 : 0 < M1 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 1)).trans_le (hx.main 1)
  have hL2 : (0:ℝ)*M1 ≤ U1 := by simpa using (hx.ordered 1).1.trans (hx.ordered 1).2.1
  have hH2 : U1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.2
  have hL3 : (0:ℝ)*M1 ≤ V1 := by simpa using (hx.ordered 1).1
  have hH3 : V1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.1.trans (hx.ordered 1).2.2
  let M2 := signedPair X signs 2 (orders 2 0)
  let U2 := signedPair X signs 2 (orders 2 1)
  let V2 := signedPair X signs 2 (orders 2 2)
  have hM2 : 0 < M2 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 2)).trans_le (hx.main 2)
  have hL4 : (0:ℝ)*M2 ≤ U2 := by simpa using (hx.ordered 2).1.trans (hx.ordered 2).2.1
  have hH4 : U2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.2
  have hL5 : (0:ℝ)*M2 ≤ V2 := by simpa using (hx.ordered 2).1
  have hH5 : V2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.1.trans (hx.ordered 2).2.2
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (71048305721127322929/20000000000000000000 : ℝ) := by
    linear_combination (26818487/100000000 : ℝ)*h34+(8099023/100000000 : ℝ)*h35+(15292647/100000000 : ℝ)*h56+(101224977/100000000 : ℝ)*h59+(11301079/25000000 : ℝ)*h60+(1939661/100000000 : ℝ)*h61+(30807531/50000000 : ℝ)*h80+(107384339/100000000 : ℝ)*h85+(27977197/100000000 : ℝ)*h88+(1897537/3125000 : ℝ)*h99+(81346803/100000000 : ℝ)*h111+(112525133/100000000 : ℝ)*h116+(38879783/25000000 : ℝ)*h117+(30767533/100000000 : ℝ)*h119+(9838387/50000000 : ℝ)*h121+(21675031/20000000 : ℝ)*f.sum+(36517431501/8000000000000000000 : ℝ)*((hB.1 0 0).2)+(53153255987/8000000000000000000 : ℝ)*((hB.1 0 1).1)+(11828771991/10000000000000000000 : ℝ)*((hB.1 0 2).2)+(8405981101/8000000000000000000 : ℝ)*((hB.1 1 0).2)+(41891922517/20000000000000000000 : ℝ)*((hB.1 1 1).1)+(72566706931/40000000000000000000 : ℝ)*((hB.1 1 2).2)+(15886931/2500000000000000 : ℝ)*((hB.1 2 0).2)+(175967620969/40000000000000000000 : ℝ)*((hB.1 2 1).1)+(23210715443/40000000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 0).2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall319WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,2,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,false],![true,false,true]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h35 : (1 : ℝ)*(N 0)+(1 : ℝ)*(P 0) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 0]
  have h54 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h55 : (-1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h81 : (-1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h111 : (-14586281633/80000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(-51984209979/200000000000 : ℝ)*(X 0 2)+(-14586281633/80000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-51984209979/200000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h112 : (-58639557/100000000 : ℝ)*(X 0 0)+(-58639557/100000000 : ℝ)*(X 0 1)+(-49083/250000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-58639557/100000000 : ℝ),(-58639557/100000000 : ℝ),(-49083/250000 : ℝ)] ![(71060018561/156250000000 : ℝ),(71060018561/156250000000 : ℝ),(904315930541/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-58639557/100000000 : ℝ)|^31≤(71060018561/156250000000 : ℝ)^21
          rw [show |(-58639557/100000000 : ℝ)|=(58639557/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 58639557 100000000 71060018561 156250000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-58639557/100000000 : ℝ)|^31≤(71060018561/156250000000 : ℝ)^21
          rw [show |(-58639557/100000000 : ℝ)|=(58639557/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 58639557 100000000 71060018561 156250000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-49083/250000 : ℝ)|^31≤(904315930541/10000000000000 : ℝ)^21
          rw [show |(-49083/250000 : ℝ)|=(49083/250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 49083 250000 904315930541 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h113 : (27028649/50000000 : ℝ)*(X 1 0)+(-16427153/50000000 : ℝ)*(X 1 1)+(27028649/50000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(27028649/50000000 : ℝ),(-16427153/50000000 : ℝ),(27028649/50000000 : ℝ)] ![(4033128991719/10000000000000 : ℝ),(386748065031/2000000000000 : ℝ),(4033128991719/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(27028649/50000000 : ℝ)|^31≤(4033128991719/10000000000000 : ℝ)^21
          rw [show |(27028649/50000000 : ℝ)|=(27028649/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 27028649 50000000 4033128991719 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-16427153/50000000 : ℝ)|^31≤(386748065031/2000000000000 : ℝ)^21
          rw [show |(-16427153/50000000 : ℝ)|=(16427153/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 16427153 50000000 386748065031 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(27028649/50000000 : ℝ)|^31≤(4033128991719/10000000000000 : ℝ)^21
          rw [show |(27028649/50000000 : ℝ)|=(27028649/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 27028649 50000000 4033128991719 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (-16689013/100000000 : ℝ)*(X 2 0)+(59478899/100000000 : ℝ)*(X 2 1)+(-59478899/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-16689013/100000000 : ℝ),(59478899/100000000 : ℝ),(-59478899/100000000 : ℝ)] ![(711474821409/10000000000000 : ℝ),(290266362097/625000000000 : ℝ),(290266362097/625000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-16689013/100000000 : ℝ)|^31≤(711474821409/10000000000000 : ℝ)^21
          rw [show |(-16689013/100000000 : ℝ)|=(16689013/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 16689013 100000000 711474821409 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(59478899/100000000 : ℝ)|^31≤(290266362097/625000000000 : ℝ)^21
          rw [show |(59478899/100000000 : ℝ)|=(59478899/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 59478899 100000000 290266362097 625000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-59478899/100000000 : ℝ)|^31≤(290266362097/625000000000 : ℝ)^21
          rw [show |(-59478899/100000000 : ℝ)|=(59478899/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 59478899 100000000 290266362097 625000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  let M0 := signedPair X signs 0 (orders 0 0)
  let U0 := signedPair X signs 0 (orders 0 1)
  let V0 := signedPair X signs 0 (orders 0 2)
  have hM0 : 0 < M0 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 0)).trans_le (hx.main 0)
  have hL0 : (0:ℝ)*M0 ≤ U0 := by simpa using (hx.ordered 0).1.trans (hx.ordered 0).2.1
  have hH0 : U0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.2
  have hL1 : (0:ℝ)*M0 ≤ V0 := by simpa using (hx.ordered 0).1
  have hH1 : V0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.1.trans (hx.ordered 0).2.2
  let M1 := signedPair X signs 1 (orders 1 0)
  let U1 := signedPair X signs 1 (orders 1 1)
  let V1 := signedPair X signs 1 (orders 1 2)
  have hM1 : 0 < M1 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 1)).trans_le (hx.main 1)
  have hL2 : (0:ℝ)*M1 ≤ U1 := by simpa using (hx.ordered 1).1.trans (hx.ordered 1).2.1
  have hH2 : U1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.2
  have hL3 : (0:ℝ)*M1 ≤ V1 := by simpa using (hx.ordered 1).1
  have hH3 : V1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.1.trans (hx.ordered 1).2.2
  let M2 := signedPair X signs 2 (orders 2 0)
  let U2 := signedPair X signs 2 (orders 2 1)
  let V2 := signedPair X signs 2 (orders 2 2)
  have hM2 : 0 < M2 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 2)).trans_le (hx.main 2)
  have hL4 : (0:ℝ)*M2 ≤ U2 := by simpa using (hx.ordered 2).1.trans (hx.ordered 2).2.1
  have hH4 : U2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.2
  have hL5 : (0:ℝ)*M2 ≤ V2 := by simpa using (hx.ordered 2).1
  have hH5 : V2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.1.trans (hx.ordered 2).2.2
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (17670473748804144429/5000000000000000000 : ℝ) := by
    linear_combination (37780087/100000000 : ℝ)*h34+(4505227/50000000 : ℝ)*h35+(2434173/5000000 : ℝ)*h54+(42750943/100000000 : ℝ)*h55+(50156773/50000000 : ℝ)*h59+(26058069/50000000 : ℝ)*h60+(68392261/100000000 : ℝ)*h68+(5583957/20000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(404151/4000000 : ℝ)*h88+(44698591/100000000 : ℝ)*h98+(3968809/4000000 : ℝ)*h111+(155583241/100000000 : ℝ)*h112+(46258289/50000000 : ℝ)*h113+(10798067/20000000 : ℝ)*h114+(1087927/1000000 : ℝ)*f.sum+(345240681/320000000000000000 : ℝ)*((hB.1 0 0).2)+(6153311/5000000000000000 : ℝ)*((hB.1 0 1).2)+(528873171/800000000000000000 : ℝ)*((hB.1 0 2).2)+(1438774711/320000000000000000 : ℝ)*((hB.1 1 0).1)+(16814094233/10000000000000000000 : ℝ)*((hB.1 1 1).1)+(2034669441/1000000000000000000 : ℝ)*((hB.1 1 2).2)+(537871/2000000000000000 : ℝ)*((hB.1 2 0).2)+(79497742233/10000000000000000000 : ℝ)*((hB.1 2 1).1)+(15408077109/4000000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 1).2)+(1/100000000 : ℝ)*((hB.2.1 2).2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall320WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,2,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,false],![false,false,true]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h35 : (1 : ℝ)*(N 0)+(1 : ℝ)*(P 0) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 0]
  have h54 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h55 : (-1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h64 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(N 2)+(-1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    linarith only [f.reverse 1 0 2 (by decide) (by decide) (by decide)]
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h80 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h81 : (-1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h111 : (14586281633/80000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(-51984209979/200000000000 : ℝ)*(X 0 2)+(14586281633/80000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-51984209979/200000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h112 : (-62422487/100000000 : ℝ)*(X 0 0)+(-62422487/100000000 : ℝ)*(X 0 1)+(-13803/800000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-62422487/100000000 : ℝ),(-62422487/100000000 : ℝ),(-13803/800000 : ℝ)] ![(124687937661/250000000000 : ℝ),(124687937661/250000000000 : ℝ),(4992685519/2000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-62422487/100000000 : ℝ)|^31≤(124687937661/250000000000 : ℝ)^21
          rw [show |(-62422487/100000000 : ℝ)|=(62422487/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 62422487 100000000 124687937661 250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-62422487/100000000 : ℝ)|^31≤(124687937661/250000000000 : ℝ)^21
          rw [show |(-62422487/100000000 : ℝ)|=(62422487/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 62422487 100000000 124687937661 250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-13803/800000 : ℝ)|^31≤(4992685519/2000000000000 : ℝ)^21
          rw [show |(-13803/800000 : ℝ)|=(13803/800000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 13803 800000 4992685519 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h113 : (61438383/100000000 : ℝ)*(X 1 0)+(-417781/5000000 : ℝ)*(X 1 1)+(61438383/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(61438383/100000000 : ℝ),(-417781/5000000 : ℝ),(61438383/100000000 : ℝ)] ![(608985323939/1250000000000 : ℝ),(256233079071/10000000000000 : ℝ),(608985323939/1250000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(61438383/100000000 : ℝ)|^31≤(608985323939/1250000000000 : ℝ)^21
          rw [show |(61438383/100000000 : ℝ)|=(61438383/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 61438383 100000000 608985323939 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-417781/5000000 : ℝ)|^31≤(256233079071/10000000000000 : ℝ)^21
          rw [show |(-417781/5000000 : ℝ)|=(417781/5000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 417781 5000000 256233079071 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(61438383/100000000 : ℝ)|^31≤(608985323939/1250000000000 : ℝ)^21
          rw [show |(61438383/100000000 : ℝ)|=(61438383/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 61438383 100000000 608985323939 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (-365179/5000000 : ℝ)*(X 2 0)+(30817709/50000000 : ℝ)*(X 2 1)+(-30817709/50000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-365179/5000000 : ℝ),(30817709/50000000 : ℝ),(-30817709/50000000 : ℝ)] ![(210069188463/10000000000000 : ℝ),(978992925571/2000000000000 : ℝ),(978992925571/2000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-365179/5000000 : ℝ)|^31≤(210069188463/10000000000000 : ℝ)^21
          rw [show |(-365179/5000000 : ℝ)|=(365179/5000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 365179 5000000 210069188463 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(30817709/50000000 : ℝ)|^31≤(978992925571/2000000000000 : ℝ)^21
          rw [show |(30817709/50000000 : ℝ)|=(30817709/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 30817709 50000000 978992925571 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-30817709/50000000 : ℝ)|^31≤(978992925571/2000000000000 : ℝ)^21
          rw [show |(-30817709/50000000 : ℝ)|=(30817709/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 30817709 50000000 978992925571 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  let M0 := signedPair X signs 0 (orders 0 0)
  let U0 := signedPair X signs 0 (orders 0 1)
  let V0 := signedPair X signs 0 (orders 0 2)
  have hM0 : 0 < M0 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 0)).trans_le (hx.main 0)
  have hL0 : (0:ℝ)*M0 ≤ U0 := by simpa using (hx.ordered 0).1.trans (hx.ordered 0).2.1
  have hH0 : U0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.2
  have hL1 : (0:ℝ)*M0 ≤ V0 := by simpa using (hx.ordered 0).1
  have hH1 : V0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.1.trans (hx.ordered 0).2.2
  let M1 := signedPair X signs 1 (orders 1 0)
  let U1 := signedPair X signs 1 (orders 1 1)
  let V1 := signedPair X signs 1 (orders 1 2)
  have hM1 : 0 < M1 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 1)).trans_le (hx.main 1)
  have hL2 : (0:ℝ)*M1 ≤ U1 := by simpa using (hx.ordered 1).1.trans (hx.ordered 1).2.1
  have hH2 : U1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.2
  have hL3 : (0:ℝ)*M1 ≤ V1 := by simpa using (hx.ordered 1).1
  have hH3 : V1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.1.trans (hx.ordered 1).2.2
  let M2 := signedPair X signs 2 (orders 2 0)
  let U2 := signedPair X signs 2 (orders 2 1)
  let V2 := signedPair X signs 2 (orders 2 2)
  have hM2 : 0 < M2 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 2)).trans_le (hx.main 2)
  have hL4 : (0:ℝ)*M2 ≤ U2 := by simpa using (hx.ordered 2).1.trans (hx.ordered 2).2.1
  have hH4 : U2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.2
  have hL5 : (0:ℝ)*M2 ≤ V2 := by simpa using (hx.ordered 2).1
  have hH5 : V2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.1.trans (hx.ordered 2).2.2
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (12919146841013039469/4000000000000000000 : ℝ) := by
    linear_combination (1 : ℝ)*h34+(68223/2500000 : ℝ)*h35+(29457271/50000000 : ℝ)*h54+(4853703/6250000 : ℝ)*h55+(2664877/2500000 : ℝ)*h59+(196593/20000000 : ℝ)*h64+(57555971/100000000 : ℝ)*h68+(829623/20000000 : ℝ)*h80+(836093/25000000 : ℝ)*h81+(22061393/20000000 : ℝ)*h85+(53124847/100000000 : ℝ)*h98+(27331/25000 : ℝ)*h111+(104321259/50000000 : ℝ)*h112+(23687331/50000000 : ℝ)*h113+(2541141/5000000 : ℝ)*h114+(104930633/100000000 : ℝ)*f.sum+(50944651/10000000000000000 : ℝ)*((hB.1 0 0).2)+(713932209/1600000000000000000 : ℝ)*((hB.1 0 1).1)+(22005298453/4000000000000000000 : ℝ)*((hB.1 0 2).2)+(45009161/10000000000000000 : ℝ)*((hB.1 1 0).1)+(798770417/500000000000000000 : ℝ)*((hB.1 1 1).1)+(412284819/200000000000000000 : ℝ)*((hB.1 1 2).1)+(79239/25000000000000 : ℝ)*((hB.1 2 0).2)+(12703160517/8000000000000000000 : ℝ)*((hB.1 2 1).1)+(24500346073/4000000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 2).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall321WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,2,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,false],![true,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h55 : (-1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h57 : (1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 2 0)+(-1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := signed_main_le_norm hp₁ X orders signs 0
    change _ ≤ P 0 at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h81 : (-1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h103 : (-1 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 2).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h106 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 1 0) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h107 : (1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (-14586281633/80000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(-14586281633/80000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(51984209979/200000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h112 : (-4751041/10000000 : ℝ)*(X 0 0)+(-4751041/10000000 : ℝ)*(X 0 1)+(-4751041/10000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-4751041/10000000 : ℝ),(-4751041/10000000 : ℝ),(-4751041/10000000 : ℝ)] ![(1666666388019/5000000000000 : ℝ),(1666666388019/5000000000000 : ℝ),(1666666388019/5000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-4751041/10000000 : ℝ)|^31≤(1666666388019/5000000000000 : ℝ)^21
          rw [show |(-4751041/10000000 : ℝ)|=(4751041/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4751041 10000000 1666666388019 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-4751041/10000000 : ℝ)|^31≤(1666666388019/5000000000000 : ℝ)^21
          rw [show |(-4751041/10000000 : ℝ)|=(4751041/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4751041 10000000 1666666388019 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-4751041/10000000 : ℝ)|^31≤(1666666388019/5000000000000 : ℝ)^21
          rw [show |(-4751041/10000000 : ℝ)|=(4751041/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4751041 10000000 1666666388019 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h113 : (49971209/50000000 : ℝ)*(X 1 0)+(-47/100000000 : ℝ)*(X 1 1)+(831457/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(49971209/50000000 : ℝ),(-47/100000000 : ℝ),(831457/100000000 : ℝ)] ![(1998300193099/2000000000000 : ℝ),(4559/10000000000000 : ℝ),(2124356127/2500000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(49971209/50000000 : ℝ)|^31≤(1998300193099/2000000000000 : ℝ)^21
          rw [show |(49971209/50000000 : ℝ)|=(49971209/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 49971209 50000000 1998300193099 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-47/100000000 : ℝ)|^31≤(4559/10000000000000 : ℝ)^21
          rw [show |(-47/100000000 : ℝ)|=(47/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 47 100000000 4559 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(831457/100000000 : ℝ)|^31≤(2124356127/2500000000000 : ℝ)^21
          rw [show |(831457/100000000 : ℝ)|=(831457/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 831457 100000000 2124356127 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  let M0 := signedPair X signs 0 (orders 0 0)
  let U0 := signedPair X signs 0 (orders 0 1)
  let V0 := signedPair X signs 0 (orders 0 2)
  have hM0 : 0 < M0 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 0)).trans_le (hx.main 0)
  have hL0 : (0:ℝ)*M0 ≤ U0 := by simpa using (hx.ordered 0).1.trans (hx.ordered 0).2.1
  have hH0 : U0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.2
  have hL1 : (0:ℝ)*M0 ≤ V0 := by simpa using (hx.ordered 0).1
  have hH1 : V0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.1.trans (hx.ordered 0).2.2
  let M1 := signedPair X signs 1 (orders 1 0)
  let U1 := signedPair X signs 1 (orders 1 1)
  let V1 := signedPair X signs 1 (orders 1 2)
  have hM1 : 0 < M1 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 1)).trans_le (hx.main 1)
  have hL2 : (0:ℝ)*M1 ≤ U1 := by simpa using (hx.ordered 1).1.trans (hx.ordered 1).2.1
  have hH2 : U1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.2
  have hL3 : (0:ℝ)*M1 ≤ V1 := by simpa using (hx.ordered 1).1
  have hH3 : V1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.1.trans (hx.ordered 1).2.2
  let M2 := signedPair X signs 2 (orders 2 0)
  let U2 := signedPair X signs 2 (orders 2 1)
  let V2 := signedPair X signs 2 (orders 2 2)
  have hM2 : 0 < M2 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 2)).trans_le (hx.main 2)
  have hL4 : (0:ℝ)*M2 ≤ U2 := by simpa using (hx.ordered 2).1.trans (hx.ordered 2).2.1
  have hH4 : U2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.2
  have hL5 : (0:ℝ)*M2 ≤ V2 := by simpa using (hx.ordered 2).1
  have hH5 : V2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.1.trans (hx.ordered 2).2.2
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (35120443355252383707/10000000000000000000 : ℝ) := by
    linear_combination (96879219/100000000 : ℝ)*h34+(7282743/50000000 : ℝ)*h55+(121617833/50000000 : ℝ)*h57+(176279833/50000000 : ℝ)*h59+(12244417/50000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(3120781/100000000 : ℝ)*h88+(22151823/20000000 : ℝ)*h98+(1594123/50000000 : ℝ)*h103+(9451229/100000000 : ℝ)*h106+(21138373/100000000 : ℝ)*h107+(106203219/100000000 : ℝ)*h111+(213947361/100000000 : ℝ)*h112+(58534071/50000000 : ℝ)*h113+(58534071/50000000 : ℝ)*f.sum+(14287584627/8000000000000000000 : ℝ)*((hB.1 0 0).2)+(4594079/2000000000000000 : ℝ)*((hB.1 0 1).2)+(70370101599/20000000000000000000 : ℝ)*((hB.1 0 2).2)+(3132708173/8000000000000000000 : ℝ)*((hB.1 1 0).1)+(55937727507/10000000000000000000 : ℝ)*((hB.1 1 1).2)+(9361618489/5000000000000000000 : ℝ)*((hB.1 1 2).1)+(37177438507/10000000000000000000 : ℝ)*((hB.1 2 1).2)+(23992631911/4000000000000000000 : ℝ)*((hB.1 2 2).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall310WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,true,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,false],![false,true,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h43 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have ht := (f.coord 0 0).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h56 : (-1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 2 0)+(1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.2
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h61 : (1 : ℝ)*(N 1)+(1 : ℝ)*(P 1) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 1]
  have h80 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h94 : (1 : ℝ)*(X 2 0)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h99 : (-1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h107 : (1 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 1 0)+(-1 : ℝ)*(X 1 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (51984209979/200000000000 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(51984209979/200000000000 : ℝ)*(X 1 0)+(-1 : ℝ)*(X 1 1)+(14586281633/80000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h115 : (-120513/25000000 : ℝ)*(X 2 0)+(-11373921/12500000 : ℝ)*(X 2 1)+(-783341/3125000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-120513/25000000 : ℝ),(-11373921/12500000 : ℝ),(-783341/3125000 : ℝ)] ![(1900094799/5000000000000 : ℝ),(8699143149987/10000000000000 : ℝ),(1297054956223/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-120513/25000000 : ℝ)|^31≤(1900094799/5000000000000 : ℝ)^21
          rw [show |(-120513/25000000 : ℝ)|=(120513/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 120513 25000000 1900094799 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-11373921/12500000 : ℝ)|^31≤(8699143149987/10000000000000 : ℝ)^21
          rw [show |(-11373921/12500000 : ℝ)|=(11373921/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 11373921 12500000 8699143149987 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-783341/3125000 : ℝ)|^31≤(1297054956223/10000000000000 : ℝ)^21
          rw [show |(-783341/3125000 : ℝ)|=(783341/3125000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 783341 3125000 1297054956223 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h116 : (-90695009/100000000 : ℝ)*(X 0 0)+(29719/6250000 : ℝ)*(X 0 1)+(-6403059/25000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-90695009/100000000 : ℝ),(29719/6250000 : ℝ),(-6403059/25000000 : ℝ)] ![(4328675260327/5000000000000 : ℝ),(931058831/2500000000000 : ℝ),(1338923690253/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-90695009/100000000 : ℝ)|^31≤(4328675260327/5000000000000 : ℝ)^21
          rw [show |(-90695009/100000000 : ℝ)|=(90695009/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 90695009 100000000 4328675260327 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(29719/6250000 : ℝ)|^31≤(931058831/2500000000000 : ℝ)^21
          rw [show |(29719/6250000 : ℝ)|=(29719/6250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29719 6250000 931058831 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-6403059/25000000 : ℝ)|^31≤(1338923690253/10000000000000 : ℝ)^21
          rw [show |(-6403059/25000000 : ℝ)|=(6403059/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 6403059 25000000 1338923690253 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h117 : (9922341/20000000 : ℝ)*(X 1 0)+(72585299/100000000 : ℝ)*(X 1 1)+(1485509/20000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(9922341/20000000 : ℝ),(72585299/100000000 : ℝ),(1485509/20000000 : ℝ)] ![(444154675669/1250000000000 : ℝ),(3115703602657/5000000000000 : ℝ),(5383845421/250000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(9922341/20000000 : ℝ)|^31≤(444154675669/1250000000000 : ℝ)^21
          rw [show |(9922341/20000000 : ℝ)|=(9922341/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 9922341 20000000 444154675669 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(72585299/100000000 : ℝ)|^31≤(3115703602657/5000000000000 : ℝ)^21
          rw [show |(72585299/100000000 : ℝ)|=(72585299/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 72585299 100000000 3115703602657 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(1485509/20000000 : ℝ)|^31≤(5383845421/250000000000 : ℝ)^21
          rw [show |(1485509/20000000 : ℝ)|=(1485509/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1485509 20000000 5383845421 250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  let M0 := signedPair X signs 0 (orders 0 0)
  let U0 := signedPair X signs 0 (orders 0 1)
  let V0 := signedPair X signs 0 (orders 0 2)
  have hM0 : 0 < M0 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 0)).trans_le (hx.main 0)
  have hL0 : (0:ℝ)*M0 ≤ U0 := by simpa using (hx.ordered 0).1.trans (hx.ordered 0).2.1
  have hH0 : U0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.2
  have hL1 : (0:ℝ)*M0 ≤ V0 := by simpa using (hx.ordered 0).1
  have hH1 : V0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.1.trans (hx.ordered 0).2.2
  let M1 := signedPair X signs 1 (orders 1 0)
  let U1 := signedPair X signs 1 (orders 1 1)
  let V1 := signedPair X signs 1 (orders 1 2)
  have hM1 : 0 < M1 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 1)).trans_le (hx.main 1)
  have hL2 : (0:ℝ)*M1 ≤ U1 := by simpa using (hx.ordered 1).1.trans (hx.ordered 1).2.1
  have hH2 : U1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.2
  have hL3 : (0:ℝ)*M1 ≤ V1 := by simpa using (hx.ordered 1).1
  have hH3 : V1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.1.trans (hx.ordered 1).2.2
  let M2 := signedPair X signs 2 (orders 2 0)
  let U2 := signedPair X signs 2 (orders 2 1)
  let V2 := signedPair X signs 2 (orders 2 2)
  have hM2 : 0 < M2 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 2)).trans_le (hx.main 2)
  have hL4 : (0:ℝ)*M2 ≤ U2 := by simpa using (hx.ordered 2).1.trans (hx.ordered 2).2.1
  have hH4 : U2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.2
  have hL5 : (0:ℝ)*M2 ≤ V2 := by simpa using (hx.ordered 2).1
  have hH5 : V2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.1.trans (hx.ordered 2).2.2
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (8695012280712293577/2500000000000000000 : ℝ) := by
    linear_combination (2953473/6250000 : ℝ)*h34+(11674557/50000000 : ℝ)*h43+(1913029/12500000 : ℝ)*h56+(27331/25000 : ℝ)*h59+(3296527/6250000 : ℝ)*h60+(245221/25000000 : ℝ)*h61+(1111371/1250000 : ℝ)*h80+(27085779/25000000 : ℝ)*h85+(16443341/100000000 : ℝ)*h94+(32843013/50000000 : ℝ)*h99+(12528629/100000000 : ℝ)*h107+(27331/25000 : ℝ)*h111+(32823243/100000000 : ℝ)*h115+(138859063/100000000 : ℝ)*h116+(6747117/4000000 : ℝ)*h117+(114952609/100000000 : ℝ)*f.sum+(17355531/10000000000000000 : ℝ)*((hB.1 0 0).1)+(8721747507/2000000000000000000 : ℝ)*((hB.1 0 1).1)+(14887837859/5000000000000000000 : ℝ)*((hB.1 0 2).2)+(40984223/10000000000000000 : ℝ)*((hB.1 1 0).1)+(65047523/10000000000000000 : ℝ)*((hB.1 1 1).2)+(172447/80000000000000 : ℝ)*((hB.1 1 2).2)+(2483659/2500000000000000 : ℝ)*((hB.1 2 0).2)+(12984507293/2000000000000000000 : ℝ)*((hB.1 2 1).2)+(7215826859/5000000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 2).2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall311WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,false],![true,false,true]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h54 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h55 : (-1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h81 : (-1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h82 : (1 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.2
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h111 : (-51984209979/200000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(-14586281633/80000000000 : ℝ)*(X 0 2)+(-51984209979/200000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-58304829/100000000 : ℝ)*(X 0 0)+(-58304829/100000000 : ℝ)*(X 0 1)+(-10372033/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-58304829/100000000 : ℝ),(-58304829/100000000 : ℝ),(-10372033/50000000 : ℝ)] ![(4509571245447/10000000000000 : ℝ),(4509571245447/10000000000000 : ℝ),(61303500923/625000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-58304829/100000000 : ℝ)|^31≤(4509571245447/10000000000000 : ℝ)^21
          rw [show |(-58304829/100000000 : ℝ)|=(58304829/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 58304829 100000000 4509571245447 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-58304829/100000000 : ℝ)|^31≤(4509571245447/10000000000000 : ℝ)^21
          rw [show |(-58304829/100000000 : ℝ)|=(58304829/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 58304829 100000000 4509571245447 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-10372033/50000000 : ℝ)|^31≤(61303500923/625000000000 : ℝ)^21
          rw [show |(-10372033/50000000 : ℝ)|=(10372033/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 10372033 50000000 61303500923 625000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (78296659/100000000 : ℝ)*(X 1 0)+(-3482111/12500000 : ℝ)*(X 1 1)+(3482111/12500000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(78296659/100000000 : ℝ),(-3482111/12500000 : ℝ),(3482111/12500000 : ℝ)] ![(3484293842253/5000000000000 : ℝ),(1515705364353/10000000000000 : ℝ),(1515705364353/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(78296659/100000000 : ℝ)|^31≤(3484293842253/5000000000000 : ℝ)^21
          rw [show |(78296659/100000000 : ℝ)|=(78296659/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 78296659 100000000 3484293842253 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-3482111/12500000 : ℝ)|^31≤(1515705364353/10000000000000 : ℝ)^21
          rw [show |(-3482111/12500000 : ℝ)|=(3482111/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3482111 12500000 1515705364353 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(3482111/12500000 : ℝ)|^31≤(1515705364353/10000000000000 : ℝ)^21
          rw [show |(3482111/12500000 : ℝ)|=(3482111/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3482111 12500000 1515705364353 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (-7389859/100000000 : ℝ)*(X 2 0)+(61619749/100000000 : ℝ)*(X 2 1)+(-61619749/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-7389859/100000000 : ℝ),(61619749/100000000 : ℝ),(-61619749/100000000 : ℝ)] ![(213742784379/10000000000000 : ℝ),(4893127765547/10000000000000 : ℝ),(4893127765547/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-7389859/100000000 : ℝ)|^31≤(213742784379/10000000000000 : ℝ)^21
          rw [show |(-7389859/100000000 : ℝ)|=(7389859/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 7389859 100000000 213742784379 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(61619749/100000000 : ℝ)|^31≤(4893127765547/10000000000000 : ℝ)^21
          rw [show |(61619749/100000000 : ℝ)|=(61619749/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 61619749 100000000 4893127765547 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-61619749/100000000 : ℝ)|^31≤(4893127765547/10000000000000 : ℝ)^21
          rw [show |(-61619749/100000000 : ℝ)|=(61619749/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 61619749 100000000 4893127765547 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  let M0 := signedPair X signs 0 (orders 0 0)
  let U0 := signedPair X signs 0 (orders 0 1)
  let V0 := signedPair X signs 0 (orders 0 2)
  have hM0 : 0 < M0 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 0)).trans_le (hx.main 0)
  have hL0 : (0:ℝ)*M0 ≤ U0 := by simpa using (hx.ordered 0).1.trans (hx.ordered 0).2.1
  have hH0 : U0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.2
  have hL1 : (0:ℝ)*M0 ≤ V0 := by simpa using (hx.ordered 0).1
  have hH1 : V0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.1.trans (hx.ordered 0).2.2
  let M1 := signedPair X signs 1 (orders 1 0)
  let U1 := signedPair X signs 1 (orders 1 1)
  let V1 := signedPair X signs 1 (orders 1 2)
  have hM1 : 0 < M1 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 1)).trans_le (hx.main 1)
  have hL2 : (0:ℝ)*M1 ≤ U1 := by simpa using (hx.ordered 1).1.trans (hx.ordered 1).2.1
  have hH2 : U1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.2
  have hL3 : (0:ℝ)*M1 ≤ V1 := by simpa using (hx.ordered 1).1
  have hH3 : V1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.1.trans (hx.ordered 1).2.2
  let M2 := signedPair X signs 2 (orders 2 0)
  let U2 := signedPair X signs 2 (orders 2 1)
  let V2 := signedPair X signs 2 (orders 2 2)
  have hM2 : 0 < M2 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 2)).trans_le (hx.main 2)
  have hL4 : (0:ℝ)*M2 ≤ U2 := by simpa using (hx.ordered 2).1.trans (hx.ordered 2).2.1
  have hH4 : U2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.2
  have hL5 : (0:ℝ)*M2 ≤ V2 := by simpa using (hx.ordered 2).1
  have hH5 : V2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.1.trans (hx.ordered 2).2.2
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (1673560592173353/500000000000000 : ℝ) := by
    linear_combination (41700883/100000000 : ℝ)*h34+(364163/1250000 : ℝ)*h54+(1216837/3125000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(2733367/6250000 : ℝ)*h60+(56929039/100000000 : ℝ)*h68+(3165863/12500000 : ℝ)*h81+(467053/10000000 : ℝ)*h82+(27331/25000 : ℝ)*h85+(3641311/25000000 : ℝ)*h88+(3380357/10000000 : ℝ)*h98+(23689689/25000000 : ℝ)*h111+(4789737/3125000 : ℝ)*h113+(49187767/50000000 : ℝ)*h114+(31600943/50000000 : ℝ)*h115+(111570701/100000000 : ℝ)*f.sum+(15152774531/5000000000000000000 : ℝ)*((hB.1 0 0).2)+(20878479/10000000000000000 : ℝ)*((hB.1 0 1).1)+(10738128663/2000000000000000000 : ℝ)*((hB.1 0 2).1)+(2457246469/5000000000000000000 : ℝ)*((hB.1 1 0).1)+(8154971/1000000000000000 : ℝ)*((hB.1 1 1).1)+(12348066737/2000000000000000000 : ℝ)*((hB.1 1 2).2)+(13037037/5000000000000000 : ℝ)*((hB.1 2 0).2)+(17667869/10000000000000000 : ℝ)*((hB.1 2 1).2)+(17667869/10000000000000000 : ℝ)*((hB.1 2 2).1)+(1/100000000 : ℝ)*((hB.2.1 2).1)+(1/100000000 : ℝ)*(hB.2.2.2.1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall312WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,false],![true,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h54 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h55 : (-1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h81 : (-1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h82 : (1 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.2
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h107 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 1 0)+(-1 : ℝ)*(X 1 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (-51984209979/200000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(-51984209979/200000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(14586281633/80000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-58304829/100000000 : ℝ)*(X 0 0)+(-58304829/100000000 : ℝ)*(X 0 1)+(-10372033/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-58304829/100000000 : ℝ),(-58304829/100000000 : ℝ),(-10372033/50000000 : ℝ)] ![(4509571245447/10000000000000 : ℝ),(4509571245447/10000000000000 : ℝ),(61303500923/625000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-58304829/100000000 : ℝ)|^31≤(4509571245447/10000000000000 : ℝ)^21
          rw [show |(-58304829/100000000 : ℝ)|=(58304829/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 58304829 100000000 4509571245447 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-58304829/100000000 : ℝ)|^31≤(4509571245447/10000000000000 : ℝ)^21
          rw [show |(-58304829/100000000 : ℝ)|=(58304829/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 58304829 100000000 4509571245447 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-10372033/50000000 : ℝ)|^31≤(61303500923/625000000000 : ℝ)^21
          rw [show |(-10372033/50000000 : ℝ)|=(10372033/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 10372033 50000000 61303500923 625000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (-7389859/100000000 : ℝ)*(X 2 0)+(61619749/100000000 : ℝ)*(X 2 1)+(-61619749/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-7389859/100000000 : ℝ),(61619749/100000000 : ℝ),(-61619749/100000000 : ℝ)] ![(213742784379/10000000000000 : ℝ),(4893127765547/10000000000000 : ℝ),(4893127765547/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-7389859/100000000 : ℝ)|^31≤(213742784379/10000000000000 : ℝ)^21
          rw [show |(-7389859/100000000 : ℝ)|=(7389859/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 7389859 100000000 213742784379 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(61619749/100000000 : ℝ)|^31≤(4893127765547/10000000000000 : ℝ)^21
          rw [show |(61619749/100000000 : ℝ)|=(61619749/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 61619749 100000000 4893127765547 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-61619749/100000000 : ℝ)|^31≤(4893127765547/10000000000000 : ℝ)^21
          rw [show |(-61619749/100000000 : ℝ)|=(61619749/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 61619749 100000000 4893127765547 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  let M0 := signedPair X signs 0 (orders 0 0)
  let U0 := signedPair X signs 0 (orders 0 1)
  let V0 := signedPair X signs 0 (orders 0 2)
  have hM0 : 0 < M0 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 0)).trans_le (hx.main 0)
  have hL0 : (0:ℝ)*M0 ≤ U0 := by simpa using (hx.ordered 0).1.trans (hx.ordered 0).2.1
  have hH0 : U0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.2
  have hL1 : (0:ℝ)*M0 ≤ V0 := by simpa using (hx.ordered 0).1
  have hH1 : V0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.1.trans (hx.ordered 0).2.2
  let M1 := signedPair X signs 1 (orders 1 0)
  let U1 := signedPair X signs 1 (orders 1 1)
  let V1 := signedPair X signs 1 (orders 1 2)
  have hM1 : 0 < M1 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 1)).trans_le (hx.main 1)
  have hL2 : (0:ℝ)*M1 ≤ U1 := by simpa using (hx.ordered 1).1.trans (hx.ordered 1).2.1
  have hH2 : U1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.2
  have hL3 : (0:ℝ)*M1 ≤ V1 := by simpa using (hx.ordered 1).1
  have hH3 : V1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.1.trans (hx.ordered 1).2.2
  let M2 := signedPair X signs 2 (orders 2 0)
  let U2 := signedPair X signs 2 (orders 2 1)
  let V2 := signedPair X signs 2 (orders 2 2)
  have hM2 : 0 < M2 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 2)).trans_le (hx.main 2)
  have hL4 : (0:ℝ)*M2 ≤ U2 := by simpa using (hx.ordered 2).1.trans (hx.ordered 2).2.1
  have hH4 : U2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.2
  have hL5 : (0:ℝ)*M2 ≤ V2 := by simpa using (hx.ordered 2).1
  have hH5 : V2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.1.trans (hx.ordered 2).2.2
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (33503025522122432883/10000000000000000000 : ℝ) := by
    linear_combination (31113537/100000000 : ℝ)*h34+(4910147/25000000 : ℝ)*h54+(39202977/100000000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(27181049/100000000 : ℝ)*h60+(138857797/100000000 : ℝ)*h68+(4297837/100000000 : ℝ)*h81+(3463429/100000000 : ℝ)*h82+(27331/25000 : ℝ)*h85+(20852707/50000000 : ℝ)*h88+(1444001/6250000 : ℝ)*h98+(11958303/100000000 : ℝ)*h107+(33809293/50000000 : ℝ)*h111+(71395143/50000000 : ℝ)*h113+(23433659/50000000 : ℝ)*h115+(27919187/25000000 : ℝ)*f.sum+(5355371153/10000000000000000000 : ℝ)*((hB.1 0 0).1)+(8466521/10000000000000000 : ℝ)*((hB.1 0 1).1)+(22917695731/4000000000000000000 : ℝ)*((hB.1 0 2).2)+(13446465153/10000000000000000000 : ℝ)*((hB.1 1 0).1)+(7063951/5000000000000000 : ℝ)*((hB.1 1 1).1)+(17112430531/4000000000000000000 : ℝ)*((hB.1 1 2).2)+(14135919/5000000000000000 : ℝ)*((hB.1 2 0).1)+(2148699/10000000000000000 : ℝ)*((hB.1 2 1).1)+(102148699/10000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 0).2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall313WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,false],![false,false,true]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h43 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have ht := (f.coord 0 0).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h54 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h55 : (-1 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h61 : (1 : ℝ)*(N 1)+(1 : ℝ)*(P 1) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 1]
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h81 : (-1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h106 : (-1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 1 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (51984209979/200000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(-14586281633/80000000000 : ℝ)*(X 0 2)+(51984209979/200000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h112 : (-61007697/100000000 : ℝ)*(X 0 0)+(-61007697/100000000 : ℝ)*(X 0 1)+(-10458339/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-61007697/100000000 : ℝ),(-61007697/100000000 : ℝ),(-10458339/100000000 : ℝ)] ![(4821551791841/10000000000000 : ℝ),(4821551791841/10000000000000 : ℝ),(89223695517/2500000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-61007697/100000000 : ℝ)|^31≤(4821551791841/10000000000000 : ℝ)^21
          rw [show |(-61007697/100000000 : ℝ)|=(61007697/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 61007697 100000000 4821551791841 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-61007697/100000000 : ℝ)|^31≤(4821551791841/10000000000000 : ℝ)^21
          rw [show |(-61007697/100000000 : ℝ)|=(61007697/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 61007697 100000000 4821551791841 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-10458339/100000000 : ℝ)|^31≤(89223695517/2500000000000 : ℝ)^21
          rw [show |(-10458339/100000000 : ℝ)|=(10458339/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 10458339 100000000 89223695517 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h113 : (12388011/20000000 : ℝ)*(X 1 0)+(-2754681/50000000 : ℝ)*(X 1 1)+(12388011/20000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(12388011/20000000 : ℝ),(-2754681/50000000 : ℝ),(12388011/20000000 : ℝ)] ![(2465360547361/5000000000000 : ℝ),(5542245169/400000000000 : ℝ),(2465360547361/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(12388011/20000000 : ℝ)|^31≤(2465360547361/5000000000000 : ℝ)^21
          rw [show |(12388011/20000000 : ℝ)|=(12388011/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 12388011 20000000 2465360547361 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-2754681/50000000 : ℝ)|^31≤(5542245169/400000000000 : ℝ)^21
          rw [show |(-2754681/50000000 : ℝ)|=(2754681/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2754681 50000000 5542245169 400000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(12388011/20000000 : ℝ)|^31≤(2465360547361/5000000000000 : ℝ)^21
          rw [show |(12388011/20000000 : ℝ)|=(12388011/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 12388011 20000000 2465360547361 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (329273/50000000 : ℝ)*(X 2 0)+(31251377/50000000 : ℝ)*(X 2 1)+(-31251377/50000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(329273/50000000 : ℝ),(31251377/50000000 : ℝ),(-31251377/50000000 : ℝ)] ![(1204613139/2000000000000 : ℝ),(624623453923/1250000000000 : ℝ),(624623453923/1250000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(329273/50000000 : ℝ)|^31≤(1204613139/2000000000000 : ℝ)^21
          rw [show |(329273/50000000 : ℝ)|=(329273/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 329273 50000000 1204613139 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(31251377/50000000 : ℝ)|^31≤(624623453923/1250000000000 : ℝ)^21
          rw [show |(31251377/50000000 : ℝ)|=(31251377/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 31251377 50000000 624623453923 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-31251377/50000000 : ℝ)|^31≤(624623453923/1250000000000 : ℝ)^21
          rw [show |(-31251377/50000000 : ℝ)|=(31251377/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 31251377 50000000 624623453923 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  let M0 := signedPair X signs 0 (orders 0 0)
  let U0 := signedPair X signs 0 (orders 0 1)
  let V0 := signedPair X signs 0 (orders 0 2)
  have hM0 : 0 < M0 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 0)).trans_le (hx.main 0)
  have hL0 : (0:ℝ)*M0 ≤ U0 := by simpa using (hx.ordered 0).1.trans (hx.ordered 0).2.1
  have hH0 : U0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.2
  have hL1 : (0:ℝ)*M0 ≤ V0 := by simpa using (hx.ordered 0).1
  have hH1 : V0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.1.trans (hx.ordered 0).2.2
  let M1 := signedPair X signs 1 (orders 1 0)
  let U1 := signedPair X signs 1 (orders 1 1)
  let V1 := signedPair X signs 1 (orders 1 2)
  have hM1 : 0 < M1 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 1)).trans_le (hx.main 1)
  have hL2 : (0:ℝ)*M1 ≤ U1 := by simpa using (hx.ordered 1).1.trans (hx.ordered 1).2.1
  have hH2 : U1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.2
  have hL3 : (0:ℝ)*M1 ≤ V1 := by simpa using (hx.ordered 1).1
  have hH3 : V1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.1.trans (hx.ordered 1).2.2
  let M2 := signedPair X signs 2 (orders 2 0)
  let U2 := signedPair X signs 2 (orders 2 1)
  let V2 := signedPair X signs 2 (orders 2 2)
  have hM2 : 0 < M2 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 2)).trans_le (hx.main 2)
  have hL4 : (0:ℝ)*M2 ≤ U2 := by simpa using (hx.ordered 2).1.trans (hx.ordered 2).2.1
  have hH4 : U2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.2
  have hL5 : (0:ℝ)*M2 ≤ V2 := by simpa using (hx.ordered 2).1
  have hH5 : V2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.1.trans (hx.ordered 2).2.2
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (13304093999318593281/4000000000000000000 : ℝ) := by
    linear_combination (1 : ℝ)*h34+(23133777/100000000 : ℝ)*h43+(20459227/25000000 : ℝ)*h54+(9571459/12500000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(189381/100000000 : ℝ)*h61+(16076001/50000000 : ℝ)*h68+(14805903/100000000 : ℝ)*h81+(109134619/100000000 : ℝ)*h85+(81920661/100000000 : ℝ)*h98+(3625387/100000000 : ℝ)*h106+(27331/25000 : ℝ)*h111+(187544287/100000000 : ℝ)*h112+(19678861/25000000 : ℝ)*h113+(7189351/25000000 : ℝ)*h114+(22135613/20000000 : ℝ)*f.sum+(50495059/10000000000000000 : ℝ)*((hB.1 0 0).1)+(20342521627/8000000000000000000 : ℝ)*((hB.1 0 1).1)+(55040347001/20000000000000000000 : ℝ)*((hB.1 0 2).1)+(8290759/5000000000000000 : ℝ)*((hB.1 1 0).1)+(19070587/5000000000000000 : ℝ)*((hB.1 1 1).1)+(240581/1000000000000000 : ℝ)*((hB.1 1 2).2)+(3328177/1250000000000000 : ℝ)*((hB.1 2 0).2)+(18258967227/8000000000000000000 : ℝ)*((hB.1 2 1).1)+(178822298999/20000000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 0).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall316WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,true,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,2,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,false],![false,true,true]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h35 : (1 : ℝ)*(N 0)+(1 : ℝ)*(P 0) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 0]
  have h56 : (-1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 2 0)+(1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.2
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h80 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have h99 : (-1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h107 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 1 0)+(-1 : ℝ)*(X 1 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (14586281633/80000000000 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 1)+(-51984209979/200000000000 : ℝ)*(X 0 2)+(14586281633/80000000000 : ℝ)*(X 1 0)+(-1 : ℝ)*(X 1 1)+(-51984209979/200000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h114 : (4751041/10000000 : ℝ)*(X 1 0)+(4751041/10000000 : ℝ)*(X 1 1)+(4751041/10000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(4751041/10000000 : ℝ),(4751041/10000000 : ℝ),(4751041/10000000 : ℝ)] ![(1666666388019/5000000000000 : ℝ),(1666666388019/5000000000000 : ℝ),(1666666388019/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(4751041/10000000 : ℝ)|^31≤(1666666388019/5000000000000 : ℝ)^21
          rw [show |(4751041/10000000 : ℝ)|=(4751041/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4751041 10000000 1666666388019 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(4751041/10000000 : ℝ)|^31≤(1666666388019/5000000000000 : ℝ)^21
          rw [show |(4751041/10000000 : ℝ)|=(4751041/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4751041 10000000 1666666388019 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(4751041/10000000 : ℝ)|^31≤(1666666388019/5000000000000 : ℝ)^21
          rw [show |(4751041/10000000 : ℝ)|=(4751041/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4751041 10000000 1666666388019 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (-449969/50000000 : ℝ)*(X 2 0)+(-62487809/100000000 : ℝ)*(X 2 1)+(-62487809/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-449969/50000000 : ℝ),(-62487809/100000000 : ℝ),(-62487809/100000000 : ℝ)] ![(2387635999/2500000000000 : ℝ),(999044787903/2000000000000 : ℝ),(999044787903/2000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-449969/50000000 : ℝ)|^31≤(2387635999/2500000000000 : ℝ)^21
          rw [show |(-449969/50000000 : ℝ)|=(449969/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 449969 50000000 2387635999 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-62487809/100000000 : ℝ)|^31≤(999044787903/2000000000000 : ℝ)^21
          rw [show |(-62487809/100000000 : ℝ)|=(62487809/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 62487809 100000000 999044787903 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-62487809/100000000 : ℝ)|^31≤(999044787903/2000000000000 : ℝ)^21
          rw [show |(-62487809/100000000 : ℝ)|=(62487809/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 62487809 100000000 999044787903 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h117 : (-99791789/100000000 : ℝ)*(X 0 0)+(1565953/100000000 : ℝ)*(X 0 1)+(-173989/20000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-99791789/100000000 : ℝ),(1565953/100000000 : ℝ),(-173989/20000000 : ℝ)] ![(1993855866611/2000000000000 : ℝ),(10817316781/5000000000000 : ℝ),(908442437/1000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-99791789/100000000 : ℝ)|^31≤(1993855866611/2000000000000 : ℝ)^21
          rw [show |(-99791789/100000000 : ℝ)|=(99791789/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 99791789 100000000 1993855866611 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(1565953/100000000 : ℝ)|^31≤(10817316781/5000000000000 : ℝ)^21
          rw [show |(1565953/100000000 : ℝ)|=(1565953/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1565953 100000000 10817316781 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-173989/20000000 : ℝ)|^31≤(908442437/1000000000000 : ℝ)^21
          rw [show |(-173989/20000000 : ℝ)|=(173989/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 173989 20000000 908442437 1000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h118 : (62515053/100000000 : ℝ)*(X 1 0)+(7812809/12500000 : ℝ)*(X 1 1)+(274513/50000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(62515053/100000000 : ℝ),(7812809/12500000 : ℝ),(274513/50000000 : ℝ)] ![(39050306357/78125000000 : ℝ),(4996954350093/10000000000000 : ℝ),(4604776797/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(62515053/100000000 : ℝ)|^31≤(39050306357/78125000000 : ℝ)^21
          rw [show |(62515053/100000000 : ℝ)|=(62515053/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 62515053 100000000 39050306357 78125000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(7812809/12500000 : ℝ)|^31≤(4996954350093/10000000000000 : ℝ)^21
          rw [show |(7812809/12500000 : ℝ)|=(7812809/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 7812809 12500000 4996954350093 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(274513/50000000 : ℝ)|^31≤(4604776797/10000000000000 : ℝ)^21
          rw [show |(274513/50000000 : ℝ)|=(274513/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 274513 50000000 4604776797 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  let M0 := signedPair X signs 0 (orders 0 0)
  let U0 := signedPair X signs 0 (orders 0 1)
  let V0 := signedPair X signs 0 (orders 0 2)
  have hM0 : 0 < M0 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 0)).trans_le (hx.main 0)
  have hL0 : (0:ℝ)*M0 ≤ U0 := by simpa using (hx.ordered 0).1.trans (hx.ordered 0).2.1
  have hH0 : U0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.2
  have hL1 : (0:ℝ)*M0 ≤ V0 := by simpa using (hx.ordered 0).1
  have hH1 : V0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.1.trans (hx.ordered 0).2.2
  let M1 := signedPair X signs 1 (orders 1 0)
  let U1 := signedPair X signs 1 (orders 1 1)
  let V1 := signedPair X signs 1 (orders 1 2)
  have hM1 : 0 < M1 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 1)).trans_le (hx.main 1)
  have hL2 : (0:ℝ)*M1 ≤ U1 := by simpa using (hx.ordered 1).1.trans (hx.ordered 1).2.1
  have hH2 : U1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.2
  have hL3 : (0:ℝ)*M1 ≤ V1 := by simpa using (hx.ordered 1).1
  have hH3 : V1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.1.trans (hx.ordered 1).2.2
  let M2 := signedPair X signs 2 (orders 2 0)
  let U2 := signedPair X signs 2 (orders 2 1)
  let V2 := signedPair X signs 2 (orders 2 2)
  have hM2 : 0 < M2 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 2)).trans_le (hx.main 2)
  have hL4 : (0:ℝ)*M2 ≤ U2 := by simpa using (hx.ordered 2).1.trans (hx.ordered 2).2.1
  have hH4 : U2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.2
  have hL5 : (0:ℝ)*M2 ≤ V2 := by simpa using (hx.ordered 2).1
  have hH5 : V2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.1.trans (hx.ordered 2).2.2
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (70816746659962003449/20000000000000000000 : ℝ) := by
    linear_combination (2839707/100000000 : ℝ)*h34+(2876699/20000000 : ℝ)*h35+(355589/2500000 : ℝ)*h56+(18988101/20000000 : ℝ)*h59+(7524413/10000000 : ℝ)*h60+(65582223/100000000 : ℝ)*h80+(27331/25000 : ℝ)*h85+(5479041/25000000 : ℝ)*h88+(63956383/100000000 : ℝ)*h99+(4644991/100000000 : ℝ)*h107+(21851959/25000000 : ℝ)*h111+(93038877/100000000 : ℝ)*h114+(8885931/50000000 : ℝ)*h115+(120867611/100000000 : ℝ)*h117+(85849661/100000000 : ℝ)*h118+(103644409/100000000 : ℝ)*f.sum+(18562446753/2000000000000000000 : ℝ)*((hB.1 0 0).2)+(7302949/5000000000000000 : ℝ)*((hB.1 0 1).1)+(19098147361/5000000000000000000 : ℝ)*((hB.1 0 2).2)+(31861910353/2000000000000000000 : ℝ)*((hB.1 1 0).2)+(20542164921/4000000000000000000 : ℝ)*((hB.1 1 1).1)+(169655190213/40000000000000000000 : ℝ)*((hB.1 1 2).2)+(18486139/2500000000000000 : ℝ)*((hB.1 2 0).2)+(9844442921/4000000000000000000 : ℝ)*((hB.1 2 1).1)+(2039170533/1600000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 1).1)+(1/100000000 : ℝ)*(hB.2.2.2.2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall317WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,true,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,2,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,false],![true,true,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h54 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h56 : (-1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 2 0)+(1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).2.2
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h61 : (1 : ℝ)*(N 1)+(1 : ℝ)*(P 1) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 1]
  have h80 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(14586281633/80000000000 : ℝ)*(X 2 1)+(51984209979/200000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h94 : (1 : ℝ)*(X 2 0)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h99 : (-1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h103 : (-1 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 2).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h106 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 1 0) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (-14586281633/80000000000 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(-14586281633/80000000000 : ℝ)*(X 1 0)+(-1 : ℝ)*(X 1 1)+(51984209979/200000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-31077319/50000000 : ℝ)*(X 0 0)+(4053489/100000000 : ℝ)*(X 0 1)+(-31077319/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-31077319/50000000 : ℝ),(4053489/100000000 : ℝ),(-31077319/50000000 : ℝ)] ![(4955957902863/10000000000000 : ℝ),(88082661101/10000000000000 : ℝ),(4955957902863/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-31077319/50000000 : ℝ)|^31≤(4955957902863/10000000000000 : ℝ)^21
          rw [show |(-31077319/50000000 : ℝ)|=(31077319/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 31077319 50000000 4955957902863 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(4053489/100000000 : ℝ)|^31≤(88082661101/10000000000000 : ℝ)^21
          rw [show |(4053489/100000000 : ℝ)|=(4053489/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4053489 100000000 88082661101 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-31077319/50000000 : ℝ)|^31≤(4955957902863/10000000000000 : ℝ)^21
          rw [show |(-31077319/50000000 : ℝ)|=(31077319/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 31077319 50000000 4955957902863 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (-17513241/20000000 : ℝ)*(X 0 0)+(-34071/100000000 : ℝ)*(X 0 1)+(-15529543/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-17513241/20000000 : ℝ),(-34071/100000000 : ℝ),(-15529543/50000000 : ℝ)] ![(8220111952359/10000000000000 : ℝ),(7605707/1000000000000 : ℝ),(111238153239/625000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-17513241/20000000 : ℝ)|^31≤(8220111952359/10000000000000 : ℝ)^21
          rw [show |(-17513241/20000000 : ℝ)|=(17513241/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 17513241 20000000 8220111952359 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-34071/100000000 : ℝ)|^31≤(7605707/1000000000000 : ℝ)^21
          rw [show |(-34071/100000000 : ℝ)|=(34071/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 34071 100000000 7605707 1000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-15529543/50000000 : ℝ)|^31≤(111238153239/625000000000 : ℝ)^21
          rw [show |(-15529543/50000000 : ℝ)|=(15529543/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 15529543 50000000 111238153239 625000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h116 : (65716759/100000000 : ℝ)*(X 1 0)+(59139723/100000000 : ℝ)*(X 1 1)+(-1158993/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(65716759/100000000 : ℝ),(59139723/100000000 : ℝ),(-1158993/100000000 : ℝ)] ![(5380904071347/10000000000000 : ℝ),(1151304980209/2500000000000 : ℝ),(6937205149/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(65716759/100000000 : ℝ)|^31≤(5380904071347/10000000000000 : ℝ)^21
          rw [show |(65716759/100000000 : ℝ)|=(65716759/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 65716759 100000000 5380904071347 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(59139723/100000000 : ℝ)|^31≤(1151304980209/2500000000000 : ℝ)^21
          rw [show |(59139723/100000000 : ℝ)|=(59139723/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 59139723 100000000 1151304980209 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-1158993/100000000 : ℝ)|^31≤(6937205149/5000000000000 : ℝ)^21
          rw [show |(-1158993/100000000 : ℝ)|=(1158993/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1158993 100000000 6937205149 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  let M0 := signedPair X signs 0 (orders 0 0)
  let U0 := signedPair X signs 0 (orders 0 1)
  let V0 := signedPair X signs 0 (orders 0 2)
  have hM0 : 0 < M0 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 0)).trans_le (hx.main 0)
  have hL0 : (0:ℝ)*M0 ≤ U0 := by simpa using (hx.ordered 0).1.trans (hx.ordered 0).2.1
  have hH0 : U0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.2
  have hL1 : (0:ℝ)*M0 ≤ V0 := by simpa using (hx.ordered 0).1
  have hH1 : V0 ≤ (1 : ℝ)*M0 := by simpa using (hx.ordered 0).2.1.trans (hx.ordered 0).2.2
  let M1 := signedPair X signs 1 (orders 1 0)
  let U1 := signedPair X signs 1 (orders 1 1)
  let V1 := signedPair X signs 1 (orders 1 2)
  have hM1 : 0 < M1 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 1)).trans_le (hx.main 1)
  have hL2 : (0:ℝ)*M1 ≤ U1 := by simpa using (hx.ordered 1).1.trans (hx.ordered 1).2.1
  have hH2 : U1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.2
  have hL3 : (0:ℝ)*M1 ≤ V1 := by simpa using (hx.ordered 1).1
  have hH3 : V1 ≤ (1 : ℝ)*M1 := by simpa using (hx.ordered 1).2.1.trans (hx.ordered 1).2.2
  let M2 := signedPair X signs 2 (orders 2 0)
  let U2 := signedPair X signs 2 (orders 2 1)
  let V2 := signedPair X signs 2 (orders 2 2)
  have hM2 : 0 < M2 := (mul_pos (by norm_num : 0 < (693361/1000000 : ℝ))
    (raw_pair_positive hp₁ (by norm_num) (by norm_num) X hx.raw 2)).trans_le (hx.main 2)
  have hL4 : (0:ℝ)*M2 ≤ U2 := by simpa using (hx.ordered 2).1.trans (hx.ordered 2).2.1
  have hH4 : U2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.2
  have hL5 : (0:ℝ)*M2 ≤ V2 := by simpa using (hx.ordered 2).1
  have hH5 : V2 ≤ (1 : ℝ)*M2 := by simpa using (hx.ordered 2).2.1.trans (hx.ordered 2).2.2
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (13987231059010055853/4000000000000000000 : ℝ) := by
    linear_combination (5972807/100000000 : ℝ)*h54+(4833237/50000000 : ℝ)*h56+(27331/25000 : ℝ)*h59+(1 : ℝ)*h60+(9509647/100000000 : ℝ)*h61+(44193229/50000000 : ℝ)*h80+(99814353/100000000 : ℝ)*h85+(19176121/100000000 : ℝ)*h94+(87836327/100000000 : ℝ)*h99+(38161/100000000 : ℝ)*h103+(13254/390625 : ℝ)*h106+(27331/25000 : ℝ)*h111+(13577839/20000000 : ℝ)*h113+(39161413/100000000 : ℝ)*h115+(43312051/20000000 : ℝ)*h116+(6690663/6250000 : ℝ)*f.sum+(7474169/1000000000000000 : ℝ)*((hB.1 0 0).2)+(26807095951/8000000000000000000 : ℝ)*((hB.1 0 1).2)+(10155631413/20000000000000000000 : ℝ)*((hB.1 0 2).2)+(2974407/1000000000000000 : ℝ)*((hB.1 1 0).2)+(7637267/10000000000000000 : ℝ)*((hB.1 1 1).1)+(12422817/2500000000000000 : ℝ)*((hB.1 1 2).1)+(44823999951/8000000000000000000 : ℝ)*((hB.1 2 1).2)+(52154798587/20000000000000000000 : ℝ)*((hB.1 2 2).1)+(1/100000000 : ℝ)*((hB.2.1 2).2)
  linarith only [result,f.failure]

end HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup310_311_312_313_316_317_318_319_320_321Cell0
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

private theorem bridgeWideChart {p : ℝ} (ha : 3 ≤ p) {X : Matrix3}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (chart : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000) X orders signs) :
    OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) X orders signs := by
  have inv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3) ha
  have k : (27331/25000:ℝ) ≤ lower300K p := by
    unfold lower300K
    linarith only [inv]
  have cap : 3*lower300Q p ≤ (2525301/1000000:ℝ) := by
    unfold lower300Q
    linarith only [inv]
  exact ⟨rawFrame_weaken_cap (rawFrame_weaken_k (by linarith only [ha]) chart.raw k) cap,
    chart.permutation,chart.main,chart.ordered⟩

theorem solution (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (j : Fin 10) :
    Lower300Adverse p ((![310,311,312,313,316,317,318,319,320,321] : Fin 10 → Fin 409) j) := by
  fin_cases j <;> intro κ P _ state chart
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (310 : Fin 409)).1 (representativePattern (310 : Fin 409)).2 at fixed
    have pattern : representativePattern (310 : Fin 409) = (![![0,1,2],![0,2,1],![1,0,2]], ![![true,true,true],![false,false,false],![false,true,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup310_311_312_313_316_317_318_319_320_321Cell0.exclude300DoubleSmall310WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (311 : Fin 409)).1 (representativePattern (311 : Fin 409)).2 at fixed
    have pattern : representativePattern (311 : Fin 409) = (![![0,1,2],![0,2,1],![1,0,2]], ![![true,true,true],![false,false,false],![true,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup310_311_312_313_316_317_318_319_320_321Cell0.exclude300DoubleSmall311WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (312 : Fin 409)).1 (representativePattern (312 : Fin 409)).2 at fixed
    have pattern : representativePattern (312 : Fin 409) = (![![0,1,2],![0,2,1],![1,0,2]], ![![true,true,true],![false,false,false],![true,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup310_311_312_313_316_317_318_319_320_321Cell0.exclude300DoubleSmall312WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (313 : Fin 409)).1 (representativePattern (313 : Fin 409)).2 at fixed
    have pattern : representativePattern (313 : Fin 409) = (![![0,1,2],![0,2,1],![1,0,2]], ![![true,true,true],![false,false,false],![false,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup310_311_312_313_316_317_318_319_320_321Cell0.exclude300DoubleSmall313WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (316 : Fin 409)).1 (representativePattern (316 : Fin 409)).2 at fixed
    have pattern : representativePattern (316 : Fin 409) = (![![0,1,2],![0,2,1],![1,2,0]], ![![true,true,true],![false,false,false],![false,true,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup310_311_312_313_316_317_318_319_320_321Cell0.exclude300DoubleSmall316WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (317 : Fin 409)).1 (representativePattern (317 : Fin 409)).2 at fixed
    have pattern : representativePattern (317 : Fin 409) = (![![0,1,2],![0,2,1],![1,2,0]], ![![true,true,true],![false,false,false],![true,true,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup310_311_312_313_316_317_318_319_320_321Cell0.exclude300DoubleSmall317WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (318 : Fin 409)).1 (representativePattern (318 : Fin 409)).2 at fixed
    have pattern : representativePattern (318 : Fin 409) = (![![0,1,2],![0,2,1],![1,2,0]], ![![true,true,true],![false,false,false],![false,true,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup310_311_312_313_316_317_318_319_320_321Cell0.exclude300DoubleSmall318WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (319 : Fin 409)).1 (representativePattern (319 : Fin 409)).2 at fixed
    have pattern : representativePattern (319 : Fin 409) = (![![0,1,2],![0,2,1],![1,2,0]], ![![true,true,true],![false,false,false],![true,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup310_311_312_313_316_317_318_319_320_321Cell0.exclude300DoubleSmall319WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (320 : Fin 409)).1 (representativePattern (320 : Fin 409)).2 at fixed
    have pattern : representativePattern (320 : Fin 409) = (![![0,1,2],![0,2,1],![1,2,0]], ![![true,true,true],![false,false,false],![false,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup310_311_312_313_316_317_318_319_320_321Cell0.exclude300DoubleSmall320WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (321 : Fin 409)).1 (representativePattern (321 : Fin 409)).2 at fixed
    have pattern : representativePattern (321 : Fin 409) = (![![0,1,2],![0,2,1],![1,2,0]], ![![true,true,true],![false,false,false],![true,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup310_311_312_313_316_317_318_319_320_321Cell0.exclude300DoubleSmall321WideDirectCell0 p ha hb _ fixed

#print axioms solution
