-- Prove2me | solution 1 for Hlawka290.bridge_double_small_138_139_140_141_143_146_147_155_156_158_159_161
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T01:45:33.640049+00:00
-- url     : https://prove2.me/submissions/2332f39a-9061-433f-9b2b-ae4c26364ca4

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

namespace HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup138_139_140_141_143_146_147_155_156_158_159_161Cell0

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

theorem exclude300DoubleSmall139WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,true,false],![false,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![1,2,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![false,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h43 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have ht := (f.coord 0 0).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h47 : (-1 : ℝ)*(X 0 1)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have ht := (f.coord 0 1).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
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
  have h80 : (1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h81 : (-1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 1)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-51984209979/200000000000 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h111 : (14586281633/80000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(14586281633/80000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(51984209979/200000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-29380179/50000000 : ℝ)*(X 0 0)+(-19224159/100000000 : ℝ)*(X 0 1)+(-29380179/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-29380179/50000000 : ℝ),(-19224159/100000000 : ℝ),(-29380179/50000000 : ℝ)] ![(2280839069833/5000000000000 : ℝ),(876642008799/10000000000000 : ℝ),(2280839069833/5000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(-29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-19224159/100000000 : ℝ)|^31≤(876642008799/10000000000000 : ℝ)^21
          rw [show |(-19224159/100000000 : ℝ)|=(19224159/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19224159 100000000 876642008799 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(-29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (29380179/50000000 : ℝ)*(X 1 0)+(-29380179/50000000 : ℝ)*(X 1 1)+(-19224159/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(29380179/50000000 : ℝ),(-29380179/50000000 : ℝ),(-19224159/100000000 : ℝ)] ![(2280839069833/5000000000000 : ℝ),(2280839069833/5000000000000 : ℝ),(876642008799/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(-29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-19224159/100000000 : ℝ)|^31≤(876642008799/10000000000000 : ℝ)^21
          rw [show |(-19224159/100000000 : ℝ)|=(19224159/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19224159 100000000 876642008799 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (33024914237519661/10000000000000000 : ℝ) := by
    linear_combination (36710133/50000000 : ℝ)*h34+(47230847/50000000 : ℝ)*h43+(14913101/50000000 : ℝ)*h47+(13553303/100000000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(13289867/50000000 : ℝ)*h60+(22036029/100000000 : ℝ)*h68+(26145221/100000000 : ℝ)*h80+(39698523/100000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(27520761/25000000 : ℝ)*h98+(27331/25000 : ℝ)*h111+(29607707/50000000 : ℝ)*h113+(114626749/100000000 : ℝ)*h114+(27520761/25000000 : ℝ)*f.sum+(9200597/10000000000000000 : ℝ)*((hB.1 0 0).2)+(20035269/2500000000000000 : ℝ)*((hB.1 0 1).1)+(76671501/10000000000000000 : ℝ)*((hB.1 0 2).1)+(24173757/10000000000000000 : ℝ)*((hB.1 1 0).1)+(81397/125000000000000 : ℝ)*((hB.1 1 1).1)+(1305337/625000000000000 : ℝ)*((hB.1 1 2).1)+(7063951/2500000000000000 : ℝ)*((hB.1 2 1).1)+(1/100000000 : ℝ)*((hB.1 2 2).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall140WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,false],![true,true,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![2,0,1]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![true,true,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h54 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).1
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
  have h81 : (-1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 1)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h82 : (1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 2 0)+(1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.2
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-51984209979/200000000000 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have h107 : (-1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (-51984209979/200000000000 : ℝ)*(X 0 0)+(-14586281633/80000000000 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(-51984209979/200000000000 : ℝ)*(X 1 0)+(-14586281633/80000000000 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h115 : (-19224159/100000000 : ℝ)*(X 2 0)+(29380179/50000000 : ℝ)*(X 2 1)+(29380179/50000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-19224159/100000000 : ℝ),(29380179/50000000 : ℝ),(29380179/50000000 : ℝ)] ![(876642008799/10000000000000 : ℝ),(2280839069833/5000000000000 : ℝ),(2280839069833/5000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-19224159/100000000 : ℝ)|^31≤(876642008799/10000000000000 : ℝ)^21
          rw [show |(-19224159/100000000 : ℝ)|=(19224159/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19224159 100000000 876642008799 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h116 : (1399991/6250000 : ℝ)*(X 0 0)+(13061793/25000000 : ℝ)*(X 0 1)+(-63086507/100000000 : ℝ)*(X 0 2)+(1399991/6250000 : ℝ)*(X 1 0)+(13061793/25000000 : ℝ)*(X 1 1)+(-63086507/100000000 : ℝ)*(X 1 2)+(1399991/6250000 : ℝ)*(X 2 0)+(13061793/25000000 : ℝ)*(X 2 1)+(-63086507/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(1399991/6250000 : ℝ),(13061793/25000000 : ℝ),(-63086507/100000000 : ℝ)] ![(1098596450227/10000000000000 : ℝ),(3835367405187/10000000000000 : ℝ),(5066034463523/10000000000000 : ℝ)] (total X)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(1399991/6250000 : ℝ)|^31≤(1098596450227/10000000000000 : ℝ)^21
          rw [show |(1399991/6250000 : ℝ)|=(1399991/6250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1399991 6250000 1098596450227 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(13061793/25000000 : ℝ)|^31≤(3835367405187/10000000000000 : ℝ)^21
          rw [show |(13061793/25000000 : ℝ)|=(13061793/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 13061793 25000000 3835367405187 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-63086507/100000000 : ℝ)|^31≤(5066034463523/10000000000000 : ℝ)^21
          rw [show |(-63086507/100000000 : ℝ)|=(63086507/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 63086507 100000000 5066034463523 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ T at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h120 : (156781/5000000 : ℝ)*(X 0 0)+(42970847/100000000 : ℝ)*(X 0 1)+(-79033769/100000000 : ℝ)*(X 0 2)+(156781/5000000 : ℝ)*(X 1 0)+(42970847/100000000 : ℝ)*(X 1 1)+(-79033769/100000000 : ℝ)*(X 1 2)+(156781/5000000 : ℝ)*(X 2 0)+(42970847/100000000 : ℝ)*(X 2 1)+(-79033769/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(156781/5000000 : ℝ),(42970847/100000000 : ℝ),(-79033769/100000000 : ℝ)] ![(7536973269/1250000000000 : ℝ),(114962134039/400000000000 : ℝ),(7065649192341/10000000000000 : ℝ)] (total X)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(156781/5000000 : ℝ)|^31≤(7536973269/1250000000000 : ℝ)^21
          rw [show |(156781/5000000 : ℝ)|=(156781/5000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 156781 5000000 7536973269 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(42970847/100000000 : ℝ)|^31≤(114962134039/400000000000 : ℝ)^21
          rw [show |(42970847/100000000 : ℝ)|=(42970847/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 42970847 100000000 114962134039 400000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-79033769/100000000 : ℝ)|^31≤(7065649192341/10000000000000 : ℝ)^21
          rw [show |(-79033769/100000000 : ℝ)|=(79033769/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 79033769 100000000 7065649192341 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ T at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h121 : (-3189597/6250000 : ℝ)*(X 0 0)+(-252613/100000000 : ℝ)*(X 0 1)+(-36539007/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-3189597/6250000 : ℝ),(-252613/100000000 : ℝ),(-36539007/50000000 : ℝ)] ![(740916907343/2000000000000 : ℝ),(731981057/5000000000000 : ℝ),(6293949838363/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-3189597/6250000 : ℝ)|^31≤(740916907343/2000000000000 : ℝ)^21
          rw [show |(-3189597/6250000 : ℝ)|=(3189597/6250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 3189597 6250000 740916907343 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-252613/100000000 : ℝ)|^31≤(731981057/5000000000000 : ℝ)^21
          rw [show |(-252613/100000000 : ℝ)|=(252613/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 252613 100000000 731981057 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-36539007/50000000 : ℝ)|^31≤(6293949838363/10000000000000 : ℝ)^21
          rw [show |(-36539007/50000000 : ℝ)|=(36539007/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 36539007 50000000 6293949838363 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h123 : (-411/2500000 : ℝ)*(X 2 0)+(45273543/100000000 : ℝ)*(X 2 1)+(38870447/50000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-411/2500000 : ℝ),(45273543/100000000 : ℝ),(38870447/50000000 : ℝ)] ![(1037553/400000000000 : ℝ),(1552140057671/5000000000000 : ℝ),(6895692369329/10000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-411/2500000 : ℝ)|^31≤(1037553/400000000000 : ℝ)^21
          rw [show |(-411/2500000 : ℝ)|=(411/2500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 411 2500000 1037553 400000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(45273543/100000000 : ℝ)|^31≤(1552140057671/5000000000000 : ℝ)^21
          rw [show |(45273543/100000000 : ℝ)|=(45273543/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 45273543 100000000 1552140057671 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(38870447/50000000 : ℝ)|^31≤(6895692369329/10000000000000 : ℝ)^21
          rw [show |(38870447/50000000 : ℝ)|=(38870447/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 38870447 50000000 6895692369329 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (34108289968205206587/10000000000000000000 : ℝ) := by
    linear_combination (44344641/100000000 : ℝ)*h54+(27331/25000 : ℝ)*h59+(188842/390625 : ℝ)*h60+(32407569/20000000 : ℝ)*h68+(8999/800000 : ℝ)*h81+(706041/50000000 : ℝ)*h82+(27331/25000 : ℝ)*h85+(10923447/50000000 : ℝ)*h88+(979573/3125000 : ℝ)*h107+(43738553/50000000 : ℝ)*h111+(14403657/100000000 : ℝ)*h115+(1128821/50000000 : ℝ)*h116+(27551913/100000000 : ℝ)*h120+(56847147/50000000 : ℝ)*h121+(77443743/100000000 : ℝ)*h123+(56847147/50000000 : ℝ)*f.sum+(3141296387/10000000000000000000 : ℝ)*((hB.1 0 0).2)+(29884668951/4000000000000000000 : ℝ)*((hB.1 0 1).1)+(16870273/2500000000000000 : ℝ)*((hB.1 0 2).2)+(38189008387/10000000000000000000 : ℝ)*((hB.1 1 0).2)+(12560757751/4000000000000000000 : ℝ)*((hB.1 1 1).1)+(45972103/5000000000000000 : ℝ)*((hB.1 1 2).2)+(17656229/10000000000000000 : ℝ)*((hB.1 2 0).1)+(23422597/5000000000000000 : ℝ)*((hB.1 2 1).1)+(18031143/10000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 1).1)+(1/100000000 : ℝ)*(hB.2.2.2.2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall141WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,false],![true,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![2,0,1]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![true,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h54 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).1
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
  have h85 : (1 : ℝ)*(X 0 0)+(-51984209979/200000000000 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have h106 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 1 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (-51984209979/200000000000 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(-51984209979/200000000000 : ℝ)*(X 1 0)+(14586281633/80000000000 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-29380179/50000000 : ℝ)*(X 0 0)+(19224159/100000000 : ℝ)*(X 0 1)+(-29380179/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-29380179/50000000 : ℝ),(19224159/100000000 : ℝ),(-29380179/50000000 : ℝ)] ![(2280839069833/5000000000000 : ℝ),(876642008799/10000000000000 : ℝ),(2280839069833/5000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(-29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(19224159/100000000 : ℝ)|^31≤(876642008799/10000000000000 : ℝ)^21
          rw [show |(19224159/100000000 : ℝ)|=(19224159/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19224159 100000000 876642008799 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(-29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (-19224159/100000000 : ℝ)*(X 2 0)+(29380179/50000000 : ℝ)*(X 2 1)+(29380179/50000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-19224159/100000000 : ℝ),(29380179/50000000 : ℝ),(29380179/50000000 : ℝ)] ![(876642008799/10000000000000 : ℝ),(2280839069833/5000000000000 : ℝ),(2280839069833/5000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-19224159/100000000 : ℝ)|^31≤(876642008799/10000000000000 : ℝ)^21
          rw [show |(-19224159/100000000 : ℝ)|=(19224159/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19224159 100000000 876642008799 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h116 : (700591/3125000 : ℝ)*(X 0 0)+(553351/1250000 : ℝ)*(X 0 1)+(-17480737/25000000 : ℝ)*(X 0 2)+(700591/3125000 : ℝ)*(X 1 0)+(553351/1250000 : ℝ)*(X 1 1)+(-17480737/25000000 : ℝ)*(X 1 2)+(700591/3125000 : ℝ)*(X 2 0)+(553351/1250000 : ℝ)*(X 2 1)+(-17480737/25000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(700591/3125000 : ℝ),(553351/1250000 : ℝ),(-17480737/25000000 : ℝ)] ![(1099976373863/10000000000000 : ℝ),(1501524579117/5000000000000 : ℝ),(5896972812277/10000000000000 : ℝ)] (total X)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(700591/3125000 : ℝ)|^31≤(1099976373863/10000000000000 : ℝ)^21
          rw [show |(700591/3125000 : ℝ)|=(700591/3125000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 700591 3125000 1099976373863 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(553351/1250000 : ℝ)|^31≤(1501524579117/5000000000000 : ℝ)^21
          rw [show |(553351/1250000 : ℝ)|=(553351/1250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 553351 1250000 1501524579117 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-17480737/25000000 : ℝ)|^31≤(5896972812277/10000000000000 : ℝ)^21
          rw [show |(-17480737/25000000 : ℝ)|=(17480737/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 17480737 25000000 5896972812277 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ T at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h117 : (-6684261/12500000 : ℝ)*(X 0 0)+(-31095007/100000000 : ℝ)*(X 0 1)+(-27996323/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-6684261/12500000 : ℝ),(-31095007/100000000 : ℝ),(-27996323/50000000 : ℝ)] ![(496132719323/1250000000000 : ℝ),(891424952469/5000000000000 : ℝ),(849617332247/2000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-6684261/12500000 : ℝ)|^31≤(496132719323/1250000000000 : ℝ)^21
          rw [show |(-6684261/12500000 : ℝ)|=(6684261/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 6684261 12500000 496132719323 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-31095007/100000000 : ℝ)|^31≤(891424952469/5000000000000 : ℝ)^21
          rw [show |(-31095007/100000000 : ℝ)|=(31095007/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 31095007 100000000 891424952469 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-27996323/50000000 : ℝ)|^31≤(849617332247/2000000000000 : ℝ)^21
          rw [show |(-27996323/50000000 : ℝ)|=(27996323/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 27996323 50000000 849617332247 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h118 : (2983607/5000000 : ℝ)*(X 1 0)+(28617743/100000000 : ℝ)*(X 1 1)+(-51514453/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(2983607/5000000 : ℝ),(28617743/100000000 : ℝ),(-51514453/100000000 : ℝ)] ![(4666552871707/10000000000000 : ℝ),(1577212904279/10000000000000 : ℝ),(1878116267921/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(2983607/5000000 : ℝ)|^31≤(4666552871707/10000000000000 : ℝ)^21
          rw [show |(2983607/5000000 : ℝ)|=(2983607/5000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2983607 5000000 4666552871707 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(28617743/100000000 : ℝ)|^31≤(1577212904279/10000000000000 : ℝ)^21
          rw [show |(28617743/100000000 : ℝ)|=(28617743/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 28617743 100000000 1577212904279 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-51514453/100000000 : ℝ)|^31≤(1878116267921/5000000000000 : ℝ)^21
          rw [show |(-51514453/100000000 : ℝ)|=(51514453/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 51514453 100000000 1878116267921 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h119 : (2026581/10000000 : ℝ)*(X 2 0)+(12772409/25000000 : ℝ)*(X 2 1)+(65392399/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(2026581/10000000 : ℝ),(12772409/25000000 : ℝ),(65392399/100000000 : ℝ)] ![(118457232709/1250000000000 : ℝ),(3710595979147/10000000000000 : ℝ),(534174452147/1000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(2026581/10000000 : ℝ)|^31≤(118457232709/1250000000000 : ℝ)^21
          rw [show |(2026581/10000000 : ℝ)|=(2026581/10000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2026581 10000000 118457232709 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(12772409/25000000 : ℝ)|^31≤(3710595979147/10000000000000 : ℝ)^21
          rw [show |(12772409/25000000 : ℝ)|=(12772409/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 12772409 25000000 3710595979147 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(65392399/100000000 : ℝ)|^31≤(534174452147/1000000000000 : ℝ)^21
          rw [show |(65392399/100000000 : ℝ)|=(65392399/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 65392399 100000000 534174452147 1000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (7026014452457669697/2000000000000000000 : ℝ) := by
    linear_combination (21353061/50000000 : ℝ)*h34+(45352931/100000000 : ℝ)*h54+(27331/25000 : ℝ)*h59+(8049699/50000000 : ℝ)*h60+(1862411/1562500 : ℝ)*h68+(27331/25000 : ℝ)*h85+(13330797/50000000 : ℝ)*h88+(362807/12500000 : ℝ)*h106+(41331203/50000000 : ℝ)*h111+(106718399/100000000 : ℝ)*h113+(27331293/50000000 : ℝ)*h115+(7266443/50000000 : ℝ)*h116+(1327199/2500000 : ℝ)*h117+(14005331/100000000 : ℝ)*h118+(4472007/12500000 : ℝ)*h119+(117100237/100000000 : ℝ)*f.sum+(18303964737/10000000000000000000 : ℝ)*((hB.1 0 0).2)+(29985695699/4000000000000000000 : ℝ)*((hB.1 0 1).1)+(584137/2000000000000000 : ℝ)*((hB.1 0 2).1)+(29081697263/10000000000000000000 : ℝ)*((hB.1 1 0).1)+(22146580499/4000000000000000000 : ℝ)*((hB.1 1 1).1)+(7087243/5000000000000000 : ℝ)*((hB.1 1 2).2)+(585109/5000000000000000 : ℝ)*((hB.1 2 0).1)+(1317989/1250000000000000 : ℝ)*((hB.1 2 1).2)+(20225949/2500000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 2).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall143WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,false],![false,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![2,0,1]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![false,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h35 : (1 : ℝ)*(N 0)+(1 : ℝ)*(P 0) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 0]
  have h43 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have ht := (f.coord 0 0).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h54 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h77 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 2).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h81 : (-1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 1)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-51984209979/200000000000 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h102 : (1 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 2).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h106 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 1 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (51984209979/200000000000 : ℝ)*(X 0 0)+(14586281633/80000000000 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(51984209979/200000000000 : ℝ)*(X 1 0)+(14586281633/80000000000 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-62315509/100000000 : ℝ)*(X 0 0)+(2769141/100000000 : ℝ)*(X 0 1)+(-62315509/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-62315509/100000000 : ℝ),(2769141/100000000 : ℝ),(-62315509/100000000 : ℝ)] ![(4974904955317/10000000000000 : ℝ),(50188547491/10000000000000 : ℝ),(4974904955317/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-62315509/100000000 : ℝ)|^31≤(4974904955317/10000000000000 : ℝ)^21
          rw [show |(-62315509/100000000 : ℝ)|=(62315509/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 62315509 100000000 4974904955317 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(2769141/100000000 : ℝ)|^31≤(50188547491/10000000000000 : ℝ)^21
          rw [show |(2769141/100000000 : ℝ)|=(2769141/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2769141 100000000 50188547491 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-62315509/100000000 : ℝ)|^31≤(4974904955317/10000000000000 : ℝ)^21
          rw [show |(-62315509/100000000 : ℝ)|=(62315509/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 62315509 100000000 4974904955317 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (80226363/100000000 : ℝ)*(X 1 0)+(-26247021/100000000 : ℝ)*(X 1 1)+(-26247021/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(80226363/100000000 : ℝ),(-26247021/100000000 : ℝ),(-26247021/100000000 : ℝ)] ![(288944087307/400000000000 : ℝ),(347049533437/2500000000000 : ℝ),(347049533437/2500000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(80226363/100000000 : ℝ)|^31≤(288944087307/400000000000 : ℝ)^21
          rw [show |(80226363/100000000 : ℝ)|=(80226363/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 80226363 100000000 288944087307 400000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-26247021/100000000 : ℝ)|^31≤(347049533437/2500000000000 : ℝ)^21
          rw [show |(-26247021/100000000 : ℝ)|=(26247021/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 26247021 100000000 347049533437 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-26247021/100000000 : ℝ)|^31≤(347049533437/2500000000000 : ℝ)^21
          rw [show |(-26247021/100000000 : ℝ)|=(26247021/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 26247021 100000000 347049533437 2500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (-4879987/100000000 : ℝ)*(X 2 0)+(62036677/100000000 : ℝ)*(X 2 1)+(62036677/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-4879987/100000000 : ℝ),(62036677/100000000 : ℝ),(62036677/100000000 : ℝ)] ![(23167870677/2000000000000 : ℝ),(2471039764909/5000000000000 : ℝ),(2471039764909/5000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-4879987/100000000 : ℝ)|^31≤(23167870677/2000000000000 : ℝ)^21
          rw [show |(-4879987/100000000 : ℝ)|=(4879987/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 4879987 100000000 23167870677 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(62036677/100000000 : ℝ)|^31≤(2471039764909/5000000000000 : ℝ)^21
          rw [show |(62036677/100000000 : ℝ)|=(62036677/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 62036677 100000000 2471039764909 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(62036677/100000000 : ℝ)|^31≤(2471039764909/5000000000000 : ℝ)^21
          rw [show |(62036677/100000000 : ℝ)|=(62036677/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 62036677 100000000 2471039764909 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (66512946167782932741/20000000000000000000 : ℝ) := by
    linear_combination (1 : ℝ)*h34+(5024811/100000000 : ℝ)*h35+(16835311/100000000 : ℝ)*h43+(59303709/100000000 : ℝ)*h54+(104299189/100000000 : ℝ)*h59+(1255663/2000000 : ℝ)*h68+(26717611/100000000 : ℝ)*h77+(4176293/50000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(2862379/100000000 : ℝ)*h102+(2292527/20000000 : ℝ)*h106+(27331/25000 : ℝ)*h111+(97009797/50000000 : ℝ)*h113+(8164667/50000000 : ℝ)*h114+(25741929/25000000 : ℝ)*h115+(52915047/50000000 : ℝ)*f.sum+(1861797/625000000000000 : ℝ)*((hB.1 0 0).1)+(56765729/10000000000000000 : ℝ)*((hB.1 0 1).2)+(39525731/10000000000000000 : ℝ)*((hB.1 0 2).2)+(3145217/500000000000000 : ℝ)*((hB.1 1 0).1)+(53328205031/20000000000000000000 : ℝ)*((hB.1 1 1).2)+(42778706837/8000000000000000000 : ℝ)*((hB.1 1 2).2)+(3874923/2500000000000000 : ℝ)*((hB.1 2 0).2)+(35520139031/20000000000000000000 : ℝ)*((hB.1 2 1).2)+(20465618037/8000000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 1).2)+(1/100000000 : ℝ)*((hB.2.1 2).2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall146WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,false],![true,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![2,1,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![true,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h53 : (-1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    have ht := (f.column 2).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h54 : (-1 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 0).1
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
  have h85 : (1 : ℝ)*(X 0 0)+(-51984209979/200000000000 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h88 : (-1 : ℝ)*(N 2)+(1 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ptotal 2]
  have h107 : (1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (-14586281633/80000000000 : ℝ)*(X 0 0)+(51984209979/200000000000 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(-14586281633/80000000000 : ℝ)*(X 1 0)+(51984209979/200000000000 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-29380179/50000000 : ℝ)*(X 0 0)+(19224159/100000000 : ℝ)*(X 0 1)+(-29380179/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-29380179/50000000 : ℝ),(19224159/100000000 : ℝ),(-29380179/50000000 : ℝ)] ![(2280839069833/5000000000000 : ℝ),(876642008799/10000000000000 : ℝ),(2280839069833/5000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(-29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(19224159/100000000 : ℝ)|^31≤(876642008799/10000000000000 : ℝ)^21
          rw [show |(19224159/100000000 : ℝ)|=(19224159/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19224159 100000000 876642008799 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(-29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (-19224159/100000000 : ℝ)*(X 2 0)+(29380179/50000000 : ℝ)*(X 2 1)+(29380179/50000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-19224159/100000000 : ℝ),(29380179/50000000 : ℝ),(29380179/50000000 : ℝ)] ![(876642008799/10000000000000 : ℝ),(2280839069833/5000000000000 : ℝ),(2280839069833/5000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-19224159/100000000 : ℝ)|^31≤(876642008799/10000000000000 : ℝ)^21
          rw [show |(-19224159/100000000 : ℝ)|=(19224159/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19224159 100000000 876642008799 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h117 : (-12639221/25000000 : ℝ)*(X 0 0)+(-20219247/50000000 : ℝ)*(X 0 1)+(-25583101/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-12639221/25000000 : ℝ),(-20219247/50000000 : ℝ),(-25583101/50000000 : ℝ)] ![(365361934857/1000000000000 : ℝ),(2627571147943/10000000000000 : ℝ),(232425492997/625000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-12639221/25000000 : ℝ)|^31≤(365361934857/1000000000000 : ℝ)^21
          rw [show |(-12639221/25000000 : ℝ)|=(12639221/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 12639221 25000000 365361934857 1000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-20219247/50000000 : ℝ)|^31≤(2627571147943/10000000000000 : ℝ)^21
          rw [show |(-20219247/50000000 : ℝ)|=(20219247/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 20219247 50000000 2627571147943 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-25583101/50000000 : ℝ)|^31≤(232425492997/625000000000 : ℝ)^21
          rw [show |(-25583101/50000000 : ℝ)|=(25583101/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 25583101 50000000 232425492997 625000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h118 : (2590731/4000000 : ℝ)*(X 1 0)+(21189721/100000000 : ℝ)*(X 1 1)+(-51188703/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(2590731/4000000 : ℝ),(21189721/100000000 : ℝ),(-51188703/100000000 : ℝ)] ![(658331872867/1250000000000 : ℝ),(506060568761/5000000000000 : ℝ),(744244458731/2000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(2590731/4000000 : ℝ)|^31≤(658331872867/1250000000000 : ℝ)^21
          rw [show |(2590731/4000000 : ℝ)|=(2590731/4000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2590731 4000000 658331872867 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(21189721/100000000 : ℝ)|^31≤(506060568761/5000000000000 : ℝ)^21
          rw [show |(21189721/100000000 : ℝ)|=(21189721/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 21189721 100000000 506060568761 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-51188703/100000000 : ℝ)|^31≤(744244458731/2000000000000 : ℝ)^21
          rw [show |(-51188703/100000000 : ℝ)|=(51188703/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 51188703 100000000 744244458731 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h119 : (21189721/100000000 : ℝ)*(X 2 0)+(2590731/4000000 : ℝ)*(X 2 1)+(51188703/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(21189721/100000000 : ℝ),(2590731/4000000 : ℝ),(51188703/100000000 : ℝ)] ![(506060568761/5000000000000 : ℝ),(658331872867/1250000000000 : ℝ),(744244458731/2000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(21189721/100000000 : ℝ)|^31≤(506060568761/5000000000000 : ℝ)^21
          rw [show |(21189721/100000000 : ℝ)|=(21189721/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 21189721 100000000 506060568761 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(2590731/4000000 : ℝ)|^31≤(658331872867/1250000000000 : ℝ)^21
          rw [show |(2590731/4000000 : ℝ)|=(2590731/4000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2590731 4000000 658331872867 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(51188703/100000000 : ℝ)|^31≤(744244458731/2000000000000 : ℝ)^21
          rw [show |(51188703/100000000 : ℝ)|=(51188703/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 51188703 100000000 744244458731 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (17607576218210516277/5000000000000000000 : ℝ) := by
    linear_combination (50518127/100000000 : ℝ)*h34+(4424357/50000000 : ℝ)*h53+(1680991/4000000 : ℝ)*h54+(27331/25000 : ℝ)*h59+(3870129/25000000 : ℝ)*h60+(21351021/20000000 : ℝ)*h68+(27331/25000 : ℝ)*h85+(12576321/50000000 : ℝ)*h88+(125653/12500000 : ℝ)*h107+(42085679/50000000 : ℝ)*h111+(24614897/20000000 : ℝ)*h113+(48358467/100000000 : ℝ)*h115+(1120687/2500000 : ℝ)*h117+(26109249/100000000 : ℝ)*h118+(5484091/12500000 : ℝ)*h119+(117383837/100000000 : ℝ)*f.sum+(8865213807/4000000000000000000 : ℝ)*((hB.1 0 0).2)+(24159312259/10000000000000000000 : ℝ)*((hB.1 0 1).2)+(818441/400000000000000 : ℝ)*((hB.1 0 2).1)+(1100156193/4000000000000000000 : ℝ)*((hB.1 1 0).1)+(9797778259/10000000000000000000 : ℝ)*((hB.1 1 1).2)+(4585831/5000000000000000 : ℝ)*((hB.1 1 2).2)+(1444927/2000000000000000 : ℝ)*((hB.1 2 0).1)+(2638881/1000000000000000 : ℝ)*((hB.1 2 1).2)+(2335703/1000000000000000 : ℝ)*((hB.1 2 2).2)+(1/100000000 : ℝ)*((hB.2.1 0).2)+(1/100000000 : ℝ)*((hB.2.1 1).2)+(1/100000000 : ℝ)*(hB.2.2.2.1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall147WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,false],![false,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![2,1,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![false,false,false]]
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
  have h59 : (-1 : ℝ)*(X 1 0)+(-51984209979/200000000000 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 0) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 0
    change P 0 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h81 : (-1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 1)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-51984209979/200000000000 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h102 : (1 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 2).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h111 : (14586281633/80000000000 : ℝ)*(X 0 0)+(51984209979/200000000000 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(14586281633/80000000000 : ℝ)*(X 1 0)+(51984209979/200000000000 : ℝ)*(X 1 1)+(1 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-29380179/50000000 : ℝ)*(X 0 0)+(19224159/100000000 : ℝ)*(X 0 1)+(-29380179/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-29380179/50000000 : ℝ),(19224159/100000000 : ℝ),(-29380179/50000000 : ℝ)] ![(2280839069833/5000000000000 : ℝ),(876642008799/10000000000000 : ℝ),(2280839069833/5000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(-29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(19224159/100000000 : ℝ)|^31≤(876642008799/10000000000000 : ℝ)^21
          rw [show |(19224159/100000000 : ℝ)|=(19224159/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19224159 100000000 876642008799 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(-29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (29380179/50000000 : ℝ)*(X 1 0)+(-19224159/100000000 : ℝ)*(X 1 1)+(-29380179/50000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(29380179/50000000 : ℝ),(-19224159/100000000 : ℝ),(-29380179/50000000 : ℝ)] ![(2280839069833/5000000000000 : ℝ),(876642008799/10000000000000 : ℝ),(2280839069833/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-19224159/100000000 : ℝ)|^31≤(876642008799/10000000000000 : ℝ)^21
          rw [show |(-19224159/100000000 : ℝ)|=(19224159/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19224159 100000000 876642008799 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(-29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (-19224159/100000000 : ℝ)*(X 2 0)+(29380179/50000000 : ℝ)*(X 2 1)+(29380179/50000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-19224159/100000000 : ℝ),(29380179/50000000 : ℝ),(29380179/50000000 : ℝ)] ![(876642008799/10000000000000 : ℝ),(2280839069833/5000000000000 : ℝ),(2280839069833/5000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-19224159/100000000 : ℝ)|^31≤(876642008799/10000000000000 : ℝ)^21
          rw [show |(-19224159/100000000 : ℝ)|=(19224159/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19224159 100000000 876642008799 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 2 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h117 : (-6371949/12500000 : ℝ)*(X 0 0)+(-813891/2000000 : ℝ)*(X 0 1)+(-12629459/25000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-6371949/12500000 : ℝ),(-813891/2000000 : ℝ),(-12629459/25000000 : ℝ)] ![(3698375317229/10000000000000 : ℝ),(1326084307913/5000000000000 : ℝ),(3649454451137/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-6371949/12500000 : ℝ)|^31≤(3698375317229/10000000000000 : ℝ)^21
          rw [show |(-6371949/12500000 : ℝ)|=(6371949/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 6371949 12500000 3698375317229 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-813891/2000000 : ℝ)|^31≤(1326084307913/5000000000000 : ℝ)^21
          rw [show |(-813891/2000000 : ℝ)|=(813891/2000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 813891 2000000 1326084307913 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-12629459/25000000 : ℝ)|^31≤(3649454451137/10000000000000 : ℝ)^21
          rw [show |(-12629459/25000000 : ℝ)|=(12629459/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 12629459 25000000 3649454451137 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h118 : (2590731/4000000 : ℝ)*(X 1 0)+(21189721/100000000 : ℝ)*(X 1 1)+(-51188703/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(2590731/4000000 : ℝ),(21189721/100000000 : ℝ),(-51188703/100000000 : ℝ)] ![(658331872867/1250000000000 : ℝ),(506060568761/5000000000000 : ℝ),(744244458731/2000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(2590731/4000000 : ℝ)|^31≤(658331872867/1250000000000 : ℝ)^21
          rw [show |(2590731/4000000 : ℝ)|=(2590731/4000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2590731 4000000 658331872867 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(21189721/100000000 : ℝ)|^31≤(506060568761/5000000000000 : ℝ)^21
          rw [show |(21189721/100000000 : ℝ)|=(21189721/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 21189721 100000000 506060568761 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-51188703/100000000 : ℝ)|^31≤(744244458731/2000000000000 : ℝ)^21
          rw [show |(-51188703/100000000 : ℝ)|=(51188703/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 51188703 100000000 744244458731 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 1 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h119 : (21189721/100000000 : ℝ)*(X 2 0)+(2590731/4000000 : ℝ)*(X 2 1)+(51188703/100000000 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(21189721/100000000 : ℝ),(2590731/4000000 : ℝ),(51188703/100000000 : ℝ)] ![(506060568761/5000000000000 : ℝ),(658331872867/1250000000000 : ℝ),(744244458731/2000000000000 : ℝ)] (X 2)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(21189721/100000000 : ℝ)|^31≤(506060568761/5000000000000 : ℝ)^21
          rw [show |(21189721/100000000 : ℝ)|=(21189721/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 21189721 100000000 506060568761 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(2590731/4000000 : ℝ)|^31≤(658331872867/1250000000000 : ℝ)^21
          rw [show |(2590731/4000000 : ℝ)|=(2590731/4000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 2590731 4000000 658331872867 1250000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(51188703/100000000 : ℝ)|^31≤(744244458731/2000000000000 : ℝ)^21
          rw [show |(51188703/100000000 : ℝ)|=(51188703/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 51188703 100000000 744244458731 2000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (1741107001933839/500000000000000 : ℝ) := by
    linear_combination (1 : ℝ)*h34+(13507693/100000000 : ℝ)*h43+(510453/1000000 : ℝ)*h54+(27331/25000 : ℝ)*h59+(46554671/100000000 : ℝ)*h68+(548021/4000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(12563/781250 : ℝ)*h102+(27331/25000 : ℝ)*h111+(160440523/100000000 : ℝ)*h113+(36450123/100000000 : ℝ)*h114+(30008217/50000000 : ℝ)*h115+(42125581/100000000 : ℝ)*h117+(33069003/100000000 : ℝ)*h118+(54449299/100000000 : ℝ)*h119+(116073797/100000000 : ℝ)*f.sum+(17551429/10000000000000000 : ℝ)*((hB.1 0 0).1)+(61911607/10000000000000000 : ℝ)*((hB.1 0 1).1)+(11001533/2000000000000000 : ℝ)*((hB.1 0 2).1)+(13269263/5000000000000000 : ℝ)*((hB.1 1 0).2)+(6401697/5000000000000000 : ℝ)*((hB.1 1 1).2)+(16872621/5000000000000000 : ℝ)*((hB.1 1 2).1)+(15373427/10000000000000000 : ℝ)*((hB.1 2 0).2)+(47168401/10000000000000000 : ℝ)*((hB.1 2 1).1)+(42792569/10000000000000000 : ℝ)*((hB.1 2 2).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall155WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![true,false,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![1,0,2]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,true],![true,false,true]]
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
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h81 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(51984209979/200000000000 : ℝ)*(X 0 1)+(-14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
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
  have h102 : (1 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 2).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h107 : (-1 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (-51984209979/200000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(-14586281633/80000000000 : ℝ)*(X 0 2)+(-51984209979/200000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-14586281633/80000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-15620881/25000000 : ℝ)*(X 0 0)+(-15620881/25000000 : ℝ)*(X 0 1)+(963443/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-15620881/25000000 : ℝ),(-15620881/25000000 : ℝ),(963443/100000000 : ℝ)] ![(2497359147209/5000000000000 : ℝ),(2497359147209/5000000000000 : ℝ),(10561927469/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-15620881/25000000 : ℝ)|^31≤(2497359147209/5000000000000 : ℝ)^21
          rw [show |(-15620881/25000000 : ℝ)|=(15620881/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 15620881 25000000 2497359147209 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-15620881/25000000 : ℝ)|^31≤(2497359147209/5000000000000 : ℝ)^21
          rw [show |(-15620881/25000000 : ℝ)|=(15620881/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 15620881 25000000 2497359147209 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(963443/100000000 : ℝ)|^31≤(10561927469/10000000000000 : ℝ)^21
          rw [show |(963443/100000000 : ℝ)|=(963443/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 963443 100000000 10561927469 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (19942901/20000000 : ℝ)*(X 1 0)+(-1537513/100000000 : ℝ)*(X 1 1)+(-1537513/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(19942901/20000000 : ℝ),(-1537513/100000000 : ℝ),(-1537513/100000000 : ℝ)] ![(497894208101/500000000000 : ℝ),(10528564939/5000000000000 : ℝ),(10528564939/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(19942901/20000000 : ℝ)|^31≤(497894208101/500000000000 : ℝ)^21
          rw [show |(19942901/20000000 : ℝ)|=(19942901/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19942901 20000000 497894208101 500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-1537513/100000000 : ℝ)|^31≤(10528564939/5000000000000 : ℝ)^21
          rw [show |(-1537513/100000000 : ℝ)|=(1537513/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1537513 100000000 10528564939 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-1537513/100000000 : ℝ)|^31≤(10528564939/5000000000000 : ℝ)^21
          rw [show |(-1537513/100000000 : ℝ)|=(1537513/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1537513 100000000 10528564939 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (68531362073368742307/20000000000000000000 : ℝ) := by
    linear_combination (159753/25000000 : ℝ)*h34+(7259249/100000000 : ℝ)*h55+(19643233/100000000 : ℝ)*h57+(128967233/100000000 : ℝ)*h59+(33082311/100000000 : ℝ)*h60+(7659/2500000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(66278677/100000000 : ℝ)*h88+(6029289/50000000 : ℝ)*h98+(35881679/100000000 : ℝ)*h102+(13184161/50000000 : ℝ)*h107+(43045323/100000000 : ℝ)*h111+(57428973/50000000 : ℝ)*h113+(29460249/20000000 : ℝ)*h114+(57109467/50000000 : ℝ)*f.sum+(39590713783/20000000000000000000 : ℝ)*((hB.1 0 0).1)+(19804803/5000000000000000 : ℝ)*((hB.1 0 1).2)+(30253082059/8000000000000000000 : ℝ)*((hB.1 0 2).2)+(47328428217/20000000000000000000 : ℝ)*((hB.1 1 0).2)+(78889988107/20000000000000000000 : ℝ)*((hB.1 1 1).2)+(7622217013/2000000000000000000 : ℝ)*((hB.1 1 2).1)+(148938422107/20000000000000000000 : ℝ)*((hB.1 2 1).2)+(4787176511/8000000000000000000 : ℝ)*((hB.1 2 2).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall156WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![true,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![1,0,2]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,true],![true,false,false]]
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
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h81 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(51984209979/200000000000 : ℝ)*(X 0 1)+(-14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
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
  have h102 : (1 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 2).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h106 : (1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 1 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (-51984209979/200000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(-51984209979/200000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(14586281633/80000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-15620881/25000000 : ℝ)*(X 0 0)+(-15620881/25000000 : ℝ)*(X 0 1)+(963443/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-15620881/25000000 : ℝ),(-15620881/25000000 : ℝ),(963443/100000000 : ℝ)] ![(2497359147209/5000000000000 : ℝ),(2497359147209/5000000000000 : ℝ),(10561927469/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-15620881/25000000 : ℝ)|^31≤(2497359147209/5000000000000 : ℝ)^21
          rw [show |(-15620881/25000000 : ℝ)|=(15620881/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 15620881 25000000 2497359147209 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-15620881/25000000 : ℝ)|^31≤(2497359147209/5000000000000 : ℝ)^21
          rw [show |(-15620881/25000000 : ℝ)|=(15620881/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 15620881 25000000 2497359147209 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(963443/100000000 : ℝ)|^31≤(10561927469/10000000000000 : ℝ)^21
          rw [show |(963443/100000000 : ℝ)|=(963443/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 963443 100000000 10561927469 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (19942901/20000000 : ℝ)*(X 1 0)+(-1537513/100000000 : ℝ)*(X 1 1)+(-1537513/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(19942901/20000000 : ℝ),(-1537513/100000000 : ℝ),(-1537513/100000000 : ℝ)] ![(497894208101/500000000000 : ℝ),(10528564939/5000000000000 : ℝ),(10528564939/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(19942901/20000000 : ℝ)|^31≤(497894208101/500000000000 : ℝ)^21
          rw [show |(19942901/20000000 : ℝ)|=(19942901/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19942901 20000000 497894208101 500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-1537513/100000000 : ℝ)|^31≤(10528564939/5000000000000 : ℝ)^21
          rw [show |(-1537513/100000000 : ℝ)|=(1537513/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1537513 100000000 10528564939 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-1537513/100000000 : ℝ)|^31≤(10528564939/5000000000000 : ℝ)^21
          rw [show |(-1537513/100000000 : ℝ)|=(1537513/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1537513 100000000 10528564939 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (16591394441867175117/5000000000000000000 : ℝ) := by
    linear_combination (38176399/100000000 : ℝ)*h34+(4091039/25000000 : ℝ)*h55+(12476663/20000000 : ℝ)*h57+(34341463/20000000 : ℝ)*h59+(3858001/25000000 : ℝ)*h60+(404633/25000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(46391597/100000000 : ℝ)*h88+(30960361/100000000 : ℝ)*h98+(4157167/12500000 : ℝ)*h102+(2703257/50000000 : ℝ)*h106+(62932403/100000000 : ℝ)*h111+(37196423/25000000 : ℝ)*h113+(63020649/50000000 : ℝ)*h114+(55304647/50000000 : ℝ)*f.sum+(34087734463/20000000000000000000 : ℝ)*((hB.1 0 0).1)+(2893349/1000000000000000 : ℝ)*((hB.1 0 1).1)+(7519406899/8000000000000000000 : ℝ)*((hB.1 0 2).1)+(27219930463/20000000000000000000 : ℝ)*((hB.1 1 0).1)+(2737191123/4000000000000000000 : ℝ)*((hB.1 1 1).1)+(131348289/125000000000000000 : ℝ)*((hB.1 1 2).2)+(10770779923/4000000000000000000 : ℝ)*((hB.1 2 1).1)+(2343532521/1600000000000000000 : ℝ)*((hB.1 2 2).1)+(1/100000000 : ℝ)*((hB.2.1 0).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall158WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![false,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![1,0,2]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,true],![false,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h0 : (1 : ℝ)*(T) ≤ (2525301/1000000 : ℝ) := by
    linarith only [f.Tcap]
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
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h73 : (-1 : ℝ)*(X 1 1)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 1).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h80 : (-1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(51984209979/200000000000 : ℝ)*(X 0 1)+(-14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h102 : (1 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 2).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h111 : (51984209979/200000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(51984209979/200000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(14586281633/80000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h112 : (-15632051/25000000 : ℝ)*(X 0 0)+(-15632051/25000000 : ℝ)*(X 0 1)+(11567/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-15632051/25000000 : ℝ),(-15632051/25000000 : ℝ),(11567/100000000 : ℝ)] ![(2499995751633/5000000000000 : ℝ),(2499995751633/5000000000000 : ℝ),(15437037/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-15632051/25000000 : ℝ)|^31≤(2499995751633/5000000000000 : ℝ)^21
          rw [show |(-15632051/25000000 : ℝ)|=(15632051/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 15632051 25000000 2499995751633 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-15632051/25000000 : ℝ)|^31≤(2499995751633/5000000000000 : ℝ)^21
          rw [show |(-15632051/25000000 : ℝ)|=(15632051/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 15632051 25000000 2499995751633 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(11567/100000000 : ℝ)|^31≤(15437037/10000000000000 : ℝ)^21
          rw [show |(11567/100000000 : ℝ)|=(11567/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 11567 100000000 15437037 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (3516285330106700619/1000000000000000000 : ℝ) := by
    linear_combination (9714977/50000000 : ℝ)*h0+(59714977/50000000 : ℝ)*h34+(6283359/25000000 : ℝ)*h55+(6892349/5000000 : ℝ)*h57+(12358549/5000000 : ℝ)*h59+(80908391/100000000 : ℝ)*h68+(19945623/100000000 : ℝ)*h73+(637/2500000 : ℝ)*h80+(27331/25000 : ℝ)*h85+(3810173/6250000 : ℝ)*h98+(39891247/100000000 : ℝ)*h102+(27331/25000 : ℝ)*h111+(3441937/1562500 : ℝ)*h112+(50427007/50000000 : ℝ)*f.sum+(1580687/5000000000000000 : ℝ)*((hB.1 0 0).2)+(1580687/5000000000000000 : ℝ)*((hB.1 0 1).2)+(385279/156250000000000 : ℝ)*((hB.1 0 2).1)+(7063951/5000000000000000 : ℝ)*((hB.1 1 0).2)+(3748239529/1000000000000000000 : ℝ)*((hB.1 1 1).1)+(373074083/400000000000000000 : ℝ)*((hB.1 1 2).1)+(2335449329/1000000000000000000 : ℝ)*((hB.1 2 1).1)+(3048464883/400000000000000000 : ℝ)*((hB.1 2 2).1)+(1/100000000 : ℝ)*((hB.2.1 2).2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall159WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![true,false,true]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![1,2,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,true],![true,false,true]]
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
  have h61 : (1 : ℝ)*(N 1)+(1 : ℝ)*(P 1) ≤ (3 : ℝ) := by
    linarith only [f.Ptriangle 1]
  have h68 : (1 : ℝ)*(X 1 0)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have ht := (f.coord 1 0).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h82 : (1 : ℝ)*(X 0 0)+(-1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 2 0)+(-1 : ℝ)*(X 2 1) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.2
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(51984209979/200000000000 : ℝ)*(X 0 1)+(-14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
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
  have h111 : (-14586281633/80000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(-51984209979/200000000000 : ℝ)*(X 0 2)+(-14586281633/80000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(-51984209979/200000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-132607/250000 : ℝ)*(X 0 0)+(-132607/250000 : ℝ)*(X 0 1)+(35369481/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-132607/250000 : ℝ),(-132607/250000 : ℝ),(35369481/100000000 : ℝ)] ![(156875876977/400000000000 : ℝ),(156875876977/400000000000 : ℝ),(2156204592819/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-132607/250000 : ℝ)|^31≤(156875876977/400000000000 : ℝ)^21
          rw [show |(-132607/250000 : ℝ)|=(132607/250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 132607 250000 156875876977 400000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-132607/250000 : ℝ)|^31≤(156875876977/400000000000 : ℝ)^21
          rw [show |(-132607/250000 : ℝ)|=(132607/250000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 132607 250000 156875876977 400000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(35369481/100000000 : ℝ)|^31≤(2156204592819/10000000000000 : ℝ)^21
          rw [show |(35369481/100000000 : ℝ)|=(35369481/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 35369481 100000000 2156204592819 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h115 : (-6795143/12500000 : ℝ)*(X 0 0)+(-35107469/50000000 : ℝ)*(X 0 1)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-6795143/12500000 : ℝ),(-35107469/50000000 : ℝ),(0 : ℝ)] ![(254164886479/625000000000 : ℝ),(2966680106963/5000000000000 : ℝ),(1/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-6795143/12500000 : ℝ)|^31≤(254164886479/625000000000 : ℝ)^21
          rw [show |(-6795143/12500000 : ℝ)|=(6795143/12500000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 6795143 12500000 254164886479 625000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-35107469/50000000 : ℝ)|^31≤(2966680106963/5000000000000 : ℝ)^21
          rw [show |(-35107469/50000000 : ℝ)|=(35107469/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 35107469 50000000 2966680106963 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(0 : ℝ)|^31≤(1/10000000000000 : ℝ)^21
          rw [show |(0 : ℝ)|=(0 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 0 1 1 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (869050758085888827/250000000000000000 : ℝ) := by
    linear_combination (70776841/100000000 : ℝ)*h34+(3644659/20000000 : ℝ)*h54+(61536669/100000000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(9851437/100000000 : ℝ)*h60+(6452541/50000000 : ℝ)*h61+(62862433/50000000 : ℝ)*h68+(6452541/50000000 : ℝ)*h82+(48209459/50000000 : ℝ)*h85+(19371723/100000000 : ℝ)*h88+(77796053/100000000 : ℝ)*h98+(1450143/25000000 : ℝ)*h103+(89952277/100000000 : ℝ)*h111+(11580721/10000000 : ℝ)*h113+(28968989/50000000 : ℝ)*h115+(102968347/100000000 : ℝ)*f.sum+(823493941/8000000000000000000 : ℝ)*((hB.1 0 0).2)+(72073372639/10000000000000000000 : ℝ)*((hB.1 0 1).2)+(20058007541/10000000000000000000 : ℝ)*((hB.1 0 2).1)+(34148371659/8000000000000000000 : ℝ)*((hB.1 1 0).1)+(42936049/5000000000000000 : ℝ)*((hB.1 1 1).2)+(111227597817/20000000000000000000 : ℝ)*((hB.1 1 2).1)+(46242106639/10000000000000000000 : ℝ)*((hB.1 2 1).2)+(7028387453/4000000000000000000 : ℝ)*((hB.1 2 2).1)+(1/100000000 : ℝ)*((hB.2.1 2).2)+(1/100000000 : ℝ)*(hB.2.2.2.2)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall161WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![true,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![1,2,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,false,true],![true,false,false]]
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
  have h60 : (1 : ℝ)*(N 1)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 1]
  have h81 : (1 : ℝ)*(X 0 1)+(1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 1)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(51984209979/200000000000 : ℝ)*(X 0 1)+(-14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(51984209979/200000000000 : ℝ)*(X 2 1)+(-14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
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
  have h102 : (1 : ℝ)*(X 2 2)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 2).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h108 : (1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 1 1)+(-1 : ℝ)*(X 1 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 2).2.2
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h111 : (-14586281633/80000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(-14586281633/80000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(51984209979/200000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-15620881/25000000 : ℝ)*(X 0 0)+(-15620881/25000000 : ℝ)*(X 0 1)+(963443/100000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-15620881/25000000 : ℝ),(-15620881/25000000 : ℝ),(963443/100000000 : ℝ)] ![(2497359147209/5000000000000 : ℝ),(2497359147209/5000000000000 : ℝ),(10561927469/10000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-15620881/25000000 : ℝ)|^31≤(2497359147209/5000000000000 : ℝ)^21
          rw [show |(-15620881/25000000 : ℝ)|=(15620881/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 15620881 25000000 2497359147209 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-15620881/25000000 : ℝ)|^31≤(2497359147209/5000000000000 : ℝ)^21
          rw [show |(-15620881/25000000 : ℝ)|=(15620881/25000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 15620881 25000000 2497359147209 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(963443/100000000 : ℝ)|^31≤(10561927469/10000000000000 : ℝ)^21
          rw [show |(963443/100000000 : ℝ)|=(963443/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 963443 100000000 10561927469 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (19942901/20000000 : ℝ)*(X 1 0)+(-1537513/100000000 : ℝ)*(X 1 1)+(-1537513/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(19942901/20000000 : ℝ),(-1537513/100000000 : ℝ),(-1537513/100000000 : ℝ)] ![(497894208101/500000000000 : ℝ),(10528564939/5000000000000 : ℝ),(10528564939/5000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(19942901/20000000 : ℝ)|^31≤(497894208101/500000000000 : ℝ)^21
          rw [show |(19942901/20000000 : ℝ)|=(19942901/20000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19942901 20000000 497894208101 500000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-1537513/100000000 : ℝ)|^31≤(10528564939/5000000000000 : ℝ)^21
          rw [show |(-1537513/100000000 : ℝ)|=(1537513/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1537513 100000000 10528564939 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-1537513/100000000 : ℝ)|^31≤(10528564939/5000000000000 : ℝ)^21
          rw [show |(-1537513/100000000 : ℝ)|=(1537513/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 1537513 100000000 10528564939 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (2647239547050074919/800000000000000000 : ℝ) := by
    linear_combination (45369333/100000000 : ℝ)*h34+(18230539/100000000 : ℝ)*h55+(35288299/50000000 : ℝ)*h57+(89950299/50000000 : ℝ)*h59+(1142517/10000000 : ℝ)*h60+(995523/50000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(43205497/100000000 : ℝ)*h88+(34583837/100000000 : ℝ)*h98+(32512309/100000000 : ℝ)*h102+(371777/50000000 : ℝ)*h108+(66118503/100000000 : ℝ)*h111+(6226839/4000000 : ℝ)*h113+(121726813/100000000 : ℝ)*h114+(110301643/100000000 : ℝ)*f.sum+(12076924601/8000000000000000000 : ℝ)*((hB.1 0 0).1)+(41678099/5000000000000000 : ℝ)*((hB.1 0 1).1)+(132667761437/20000000000000000000 : ℝ)*((hB.1 0 2).1)+(16907696601/8000000000000000000 : ℝ)*((hB.1 1 0).1)+(11674097279/10000000000000000000 : ℝ)*((hB.1 1 1).1)+(28822106051/10000000000000000000 : ℝ)*((hB.1 1 2).1)+(54982264279/10000000000000000000 : ℝ)*((hB.1 2 1).1)+(39190395733/4000000000000000000 : ℝ)*((hB.1 2 2).1)+(1/100000000 : ℝ)*((hB.2.1 0).1)
  linarith only [result,f.failure]

theorem exclude300DoubleSmall138WideDirectCell0 (p : ℝ) (hpa : (3 : ℝ) ≤ p) (hpb : p ≤ (31/10 : ℝ))
    (X : Matrix3) (ht : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,true,false],![true,false,false]]) : False := by
  have hp : 1 < p := by linarith only [hpa]
  have hp₁ := hp.le
  let N (i : Fin 3) := lpNorm p (X i)
  let P (i : Fin 3) := lpNorm p (pair X i)
  let T := lpNorm p (total X)
  let orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![0,1,2],![1,2,0]]
  let signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![false,true,false],![true,false,false]]
  have hx : OrderedChart p (27331/25000 : ℝ) (2525301/1000000 : ℝ) (693361/1000000 : ℝ) X orders signs := ht
  have f : RawLinearData (27331/25000 : ℝ) (2525301/1000000 : ℝ) X N P T := raw_linear_data hp₁ X hx.raw
  have hB := raw_linear_data_bounds f (by norm_num)
  have h34 : (1 : ℝ)*(N 0)+(-1 : ℝ)*(T) ≤ (0 : ℝ) := by
    linarith only [f.Ntotal 0]
  have h43 : (-1 : ℝ)*(X 0 0)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have ht := (f.coord 0 0).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h47 : (-1 : ℝ)*(X 0 1)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have ht := (f.coord 0 1).1
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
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
  have h80 : (1 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h81 : (-1 : ℝ)*(X 0 1)+(-1 : ℝ)*(X 0 2)+(-1 : ℝ)*(X 2 1)+(-1 : ℝ)*(X 2 2) ≤ (0 : ℝ) := by
    have hq := (hx.ordered 1).2.1
    simp only [orders, signs, signedPair, signValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0, pair1, pair2, Pi.add_apply] at hq
    linarith only [hq]
  have h85 : (1 : ℝ)*(X 0 0)+(-51984209979/200000000000 : ℝ)*(X 0 1)+(14586281633/80000000000 : ℝ)*(X 0 2)+(1 : ℝ)*(X 2 0)+(-51984209979/200000000000 : ℝ)*(X 2 1)+(14586281633/80000000000 : ℝ)*(X 2 2)+(1 : ℝ)*(P 1) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 1
    change P 1 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h98 : (1 : ℝ)*(X 2 1)+(-1 : ℝ)*(N 2) ≤ (0 : ℝ) := by
    have ht := (f.coord 2 1).2
    try simp only [pair0,pair1,pair2,total_eq,Pi.add_apply] at ht
    linarith only [ht]
  have h111 : (-14586281633/80000000000 : ℝ)*(X 0 0)+(1 : ℝ)*(X 0 1)+(51984209979/200000000000 : ℝ)*(X 0 2)+(-14586281633/80000000000 : ℝ)*(X 1 0)+(1 : ℝ)*(X 1 1)+(51984209979/200000000000 : ℝ)*(X 1 2)+(1 : ℝ)*(P 2) ≤ (0 : ℝ) := by
    have hq := full_chart_cap hp₁ hpa X orders signs hx 2
    change P 2 ≤ _ at hq
    simp only [orders,signs,signedPair,signValue,Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, if_true, if_false, pair0,pair1,pair2,Pi.add_apply] at hq
    linarith only [hq]
  have h113 : (-29380179/50000000 : ℝ)*(X 0 0)+(-19224159/100000000 : ℝ)*(X 0 1)+(-29380179/50000000 : ℝ)*(X 0 2)+(-1 : ℝ)*(N 0) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(-29380179/50000000 : ℝ),(-19224159/100000000 : ℝ),(-29380179/50000000 : ℝ)] ![(2280839069833/5000000000000 : ℝ),(876642008799/10000000000000 : ℝ),(2280839069833/5000000000000 : ℝ)] (X 0)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(-29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(-29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-19224159/100000000 : ℝ)|^31≤(876642008799/10000000000000 : ℝ)^21
          rw [show |(-19224159/100000000 : ℝ)|=(19224159/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19224159 100000000 876642008799 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(-29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
      (by norm_num [Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail])
    change _ ≤ N 0 at hh
    norm_num [Fin.sum_univ_three, total_eq, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hh
    linarith only [hh]
  have h114 : (29380179/50000000 : ℝ)*(X 1 0)+(-29380179/50000000 : ℝ)*(X 1 1)+(-19224159/100000000 : ℝ)*(X 1 2)+(-1 : ℝ)*(N 1) ≤ (0 : ℝ) := by
    have hh := HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert
      (b := (31/10 : ℝ)) 31 21 (by norm_num) hp (by norm_num) hpb (by norm_num)
      ![(29380179/50000000 : ℝ),(-29380179/50000000 : ℝ),(-19224159/100000000 : ℝ)] ![(2280839069833/5000000000000 : ℝ),(2280839069833/5000000000000 : ℝ),(876642008799/10000000000000 : ℝ)] (X 1)
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by intro j; fin_cases j <;> norm_num [Matrix.vecHead, Matrix.vecTail])
      (by
        intro j
        fin_cases j
        · change |(29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-29380179/50000000 : ℝ)|^31≤(2280839069833/5000000000000 : ℝ)^21
          rw [show |(-29380179/50000000 : ℝ)|=(29380179/50000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 29380179 50000000 2280839069833 5000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num)
        · change |(-19224159/100000000 : ℝ)|^31≤(876642008799/10000000000000 : ℝ)^21
          rw [show |(-19224159/100000000 : ℝ)|=(19224159/100000000 : ℝ) by norm_num]
          exact (by convert rational_nat_power_le 19224159 100000000 876642008799 10000000000000 31 21 (by decide) (by decide) rfl using 1 <;> norm_num))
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
  have result : (27331/25000 : ℝ)*(P 0)+(27331/25000 : ℝ)*(P 1)+(27331/25000 : ℝ)*(P 2)+(-1 : ℝ)*(T) ≤ (33024914291168499/10000000000000000 : ℝ) := by
    linear_combination (67109/200000 : ℝ)*h34+(6824491/12500000 : ℝ)*h43+(14913101/50000000 : ℝ)*h47+(13553303/100000000 : ℝ)*h55+(27331/25000 : ℝ)*h59+(132891/200000 : ℝ)*h60+(12380359/20000000 : ℝ)*h68+(26145221/100000000 : ℝ)*h80+(39698523/100000000 : ℝ)*h81+(27331/25000 : ℝ)*h85+(27520761/25000000 : ℝ)*h98+(27331/25000 : ℝ)*h111+(29607707/50000000 : ℝ)*h113+(114626749/100000000 : ℝ)*h114+(27520761/25000000 : ℝ)*f.sum+(42315827/10000000000000000 : ℝ)*((hB.1 0 0).2)+(20035269/2500000000000000 : ℝ)*((hB.1 0 1).1)+(76671501/10000000000000000 : ℝ)*((hB.1 0 2).1)+(8941473/10000000000000000 : ℝ)*((hB.1 1 0).2)+(81397/125000000000000 : ℝ)*((hB.1 1 1).1)+(1305337/625000000000000 : ℝ)*((hB.1 1 2).1)+(7063951/2500000000000000 : ℝ)*((hB.1 2 1).1)+(1/100000000 : ℝ)*((hB.1 2 2).1)
  linarith only [result,f.failure]

end HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup138_139_140_141_143_146_147_155_156_158_159_161Cell0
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

theorem solution (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (j : Fin 12) :
    Lower300Adverse p ((![138,139,140,141,143,146,147,155,156,158,159,161] : Fin 12 → Fin 409) j) := by
  fin_cases j <;> intro κ P _ state chart
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (138 : Fin 409)).1 (representativePattern (138 : Fin 409)).2 at fixed
    have pattern : representativePattern (138 : Fin 409) = (![![0,1,2],![0,1,2],![1,2,0]], ![![true,true,true],![false,true,false],![true,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup138_139_140_141_143_146_147_155_156_158_159_161Cell0.exclude300DoubleSmall138WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (139 : Fin 409)).1 (representativePattern (139 : Fin 409)).2 at fixed
    have pattern : representativePattern (139 : Fin 409) = (![![0,1,2],![0,1,2],![1,2,0]], ![![true,true,true],![false,true,false],![false,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup138_139_140_141_143_146_147_155_156_158_159_161Cell0.exclude300DoubleSmall139WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (140 : Fin 409)).1 (representativePattern (140 : Fin 409)).2 at fixed
    have pattern : representativePattern (140 : Fin 409) = (![![0,1,2],![0,1,2],![2,0,1]], ![![true,true,true],![false,true,false],![true,true,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup138_139_140_141_143_146_147_155_156_158_159_161Cell0.exclude300DoubleSmall140WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (141 : Fin 409)).1 (representativePattern (141 : Fin 409)).2 at fixed
    have pattern : representativePattern (141 : Fin 409) = (![![0,1,2],![0,1,2],![2,0,1]], ![![true,true,true],![false,true,false],![true,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup138_139_140_141_143_146_147_155_156_158_159_161Cell0.exclude300DoubleSmall141WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (143 : Fin 409)).1 (representativePattern (143 : Fin 409)).2 at fixed
    have pattern : representativePattern (143 : Fin 409) = (![![0,1,2],![0,1,2],![2,0,1]], ![![true,true,true],![false,true,false],![false,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup138_139_140_141_143_146_147_155_156_158_159_161Cell0.exclude300DoubleSmall143WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (146 : Fin 409)).1 (representativePattern (146 : Fin 409)).2 at fixed
    have pattern : representativePattern (146 : Fin 409) = (![![0,1,2],![0,1,2],![2,1,0]], ![![true,true,true],![false,true,false],![true,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup138_139_140_141_143_146_147_155_156_158_159_161Cell0.exclude300DoubleSmall146WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (147 : Fin 409)).1 (representativePattern (147 : Fin 409)).2 at fixed
    have pattern : representativePattern (147 : Fin 409) = (![![0,1,2],![0,1,2],![2,1,0]], ![![true,true,true],![false,true,false],![false,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup138_139_140_141_143_146_147_155_156_158_159_161Cell0.exclude300DoubleSmall147WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (155 : Fin 409)).1 (representativePattern (155 : Fin 409)).2 at fixed
    have pattern : representativePattern (155 : Fin 409) = (![![0,1,2],![0,1,2],![1,0,2]], ![![true,true,true],![false,false,true],![true,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup138_139_140_141_143_146_147_155_156_158_159_161Cell0.exclude300DoubleSmall155WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (156 : Fin 409)).1 (representativePattern (156 : Fin 409)).2 at fixed
    have pattern : representativePattern (156 : Fin 409) = (![![0,1,2],![0,1,2],![1,0,2]], ![![true,true,true],![false,false,true],![true,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup138_139_140_141_143_146_147_155_156_158_159_161Cell0.exclude300DoubleSmall156WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (158 : Fin 409)).1 (representativePattern (158 : Fin 409)).2 at fixed
    have pattern : representativePattern (158 : Fin 409) = (![![0,1,2],![0,1,2],![1,0,2]], ![![true,true,true],![false,false,true],![false,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup138_139_140_141_143_146_147_155_156_158_159_161Cell0.exclude300DoubleSmall158WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (159 : Fin 409)).1 (representativePattern (159 : Fin 409)).2 at fixed
    have pattern : representativePattern (159 : Fin 409) = (![![0,1,2],![0,1,2],![1,2,0]], ![![true,true,true],![false,false,true],![true,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup138_139_140_141_143_146_147_155_156_158_159_161Cell0.exclude300DoubleSmall159WideDirectCell0 p ha hb _ fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (161 : Fin 409)).1 (representativePattern (161 : Fin 409)).2 at fixed
    have pattern : representativePattern (161 : Fin 409) = (![![0,1,2],![0,1,2],![1,2,0]], ![![true,true,true],![false,false,true],![true,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    exact HlawkaSchatten.DiagonalCutoff4.Wide300DoubleSmallGroup138_139_140_141_143_146_147_155_156_158_159_161Cell0.exclude300DoubleSmall161WideDirectCell0 p ha hb _ fixed

#print axioms solution
