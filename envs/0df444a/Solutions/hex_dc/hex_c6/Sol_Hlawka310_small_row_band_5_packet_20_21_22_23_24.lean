-- Prove2me | solution 1 for Hlawka310.small_row_band_5_packet_20_21_22_23_24
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T14:10:44.046556+00:00
-- url     : https://prove2.me/submissions/e02d6525-2a53-40a4-a39f-d621f18ff0c8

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
import Theorems.hex_d2.hex_15.Thm_HlawkaSchatten_DiagonalConstruction_antitoneOn_scalarEnvelope
import Theorems.hex_5c.hex_ab.Thm_HlawkaSchatten_DiagonalConstruction_exists_normalized_failure
import Theorems.hex_6c.hex_a4.Thm_HlawkaSchatten_DiagonalConstruction_normalized_pair_sum_le
import Theorems.hex_6f.hex_78.Thm_HlawkaSchatten_DiagonalCutoff21_complex_least_of_real_three
import Theorems.hex_0e.hex_e0.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff4
import Theorems.hex_42.hex_3b.Thm_HlawkaSchatten_DiagonalCutoff4_distinct_chart_positive
import Theorems.hex_86.hex_23.Thm_HlawkaSchatten_DiagonalCutoff4_nonnegative_of_split_curvature_margins
import Theorems.hex_04.hex_dc.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_main_injective
import Theorems.hex_52.hex_67.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_majorant
import Theorems.hex_cc.hex_9e.Thm_HlawkaSchatten_DiagonalCutoff4_positive_chart_ratio
import Theorems.hex_40.hex_f0.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_box
import Theorems.hex_58.hex_a9.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s0
import Theorems.hex_86.hex_d1.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s1
import Theorems.hex_0c.hex_64.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s2
import Theorems.hex_f9.hex_4b.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s3
import Theorems.hex_6f.hex_c6.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s4
import Theorems.hex_5c.hex_50.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s5
import Theorems.hex_da.hex_bb.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s6
import Theorems.hex_01.hex_24.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s7
import Theorems.hex_4b.hex_41.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s8
import Theorems.hex_ed.hex_fc.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1000_s9
import Theorems.hex_bc.hex_c2.Thm_HlawkaSchatten_DiagonalCutoff6_signed_majorant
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
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.Cast.Order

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



/-- Minkowski's inequality for the coordinate `p`-norm. -/
theorem lpNorm_add {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [lpNorm_eq_piLp hp0, ← WithLp.toLp_add] using
    norm_add_le (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) y)


/-- Raising the `p`-norm to the `p`-th power recovers the sum of `p`-th powers. -/
theorem lpNorm_rpow {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x ^ p = ∑ i, ‖x i‖ ^ p := by
  unfold lpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [one_div_mul_cancel hp.ne', Real.rpow_one]




/-- The `p`-norm scales homogeneously. -/
theorem lpNorm_smul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    (c : ℝ) (x : ι → E) : lpNorm p (c • x) = |c| * lpNorm p x := by
  unfold lpNorm
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The coordinate `p`-norm is convex for `p ≥ 1`. -/
theorem convexOn_lpNorm [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpNorm p : (ι → E) → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  have hp0 := zero_lt_one.trans_le hp
  simpa only [lpNorm_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]
    using lpNorm_add hp (a • x) (b • y)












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


end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4


end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4
















































































































































end HlawkaSchatten.DiagonalCutoff4
end

section

open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι]

noncomputable def signedNormPower (p x : ℝ) : ℝ := |x|^(p-2)*x






end HlawkaSchatten.DiagonalConstruction
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1800000

private noncomputable def pairLength (q x y : ℝ) : ℝ := lpNorm q ![x,y]

private theorem pairLength_nonneg (q x y : ℝ) : 0≤pairLength q x y := lpNorm_nonneg q _

private theorem pairLength_power {q : ℝ} (hq : 0<q) (x y : ℝ) :
    (pairLength q x y)^q=|x|^q+|y|^q := by
  simpa [pairLength,Fin.sum_univ_two,Real.norm_eq_abs] using lpNorm_rpow hq (![x,y] : Fin 2 → ℝ)

private theorem root_power {q m : ℝ} (hq : 0<q) (hm : 0≤m) : (m^(1/q))^q=m := by
  rw [←Real.rpow_mul hm,one_div_mul_cancel hq.ne',Real.rpow_one]

private theorem pairLength_blend {q t : ℝ} (hq : 1≤q) (ht₀ : 0≤t) (ht₁ : t≤1)
    (x₀ x₁ y₀ y₁ : ℝ) :
    pairLength q ((1-t)*x₀+t*x₁) ((1-t)*y₀+t*y₁)≤
      (1-t)*pairLength q x₀ y₀+t*pairLength q x₁ y₁ := by
  have V : (1-t) • (![x₀,y₀] : Fin 2 → ℝ)+t • ![x₁,y₁]=
      ![(1-t)*x₀+t*x₁,(1-t)*y₀+t*y₁] := by
    ext i
    fin_cases i <;> simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have H := (convexOn_lpNorm (ι := Fin 2) (E := ℝ) hq).2
    (Set.mem_univ ![x₀,y₀]) (Set.mem_univ ![x₁,y₁]) (sub_nonneg.mpr ht₁) ht₀ (by ring : 1-t+t=1)
  rw [V] at H
  exact H

private theorem pairLength_left_shift {q A c x y : ℝ} (hq : 1≤q) (hA₀ : 0≤A) (hA₁ : A≤1) :
    pairLength q (A*x) c≤pairLength q (A*y) c+|x-y| := by
  have hq₀ : 0<q := zero_lt_one.trans_le hq
  have V : (![A*y,c] : Fin 2 → ℝ)+![A*(x-y),0]=![A*x,c] := by
    ext i
    fin_cases i <;> simp [Pi.add_apply] <;> ring
  have H := lpNorm_add hq (![A*y,c] : Fin 2 → ℝ) ![A*(x-y),0]
  rw [V] at H
  have oneCoord : pairLength q (A*(x-y)) 0=|A*(x-y)| := by
    apply (Real.rpow_left_inj (pairLength_nonneg _ _ _) (abs_nonneg _) hq₀.ne').mp
    rw [pairLength_power hq₀,abs_zero,Real.zero_rpow hq₀.ne',add_zero]
  change pairLength q (A*x) c≤pairLength q (A*y) c+pairLength q (A*(x-y)) 0 at H
  rw [oneCoord,abs_mul,abs_of_nonneg hA₀] at H
  exact H.trans (add_le_add (le_refl _) (mul_le_of_le_one_left (abs_nonneg _) hA₁))

private theorem endpoint_same_sign_blend {l u z c t : ℝ}
    (hlz : l≤z) (hzu : z≤u) (hz : (1-t)*l+t*u=z)
    (hl : |l-c| < |l|) (hu : |u-c| < |u|) :
    (1-t)*|l|+t*|u|=|z| := by
  rcases le_or_gt 0 l with h | h
  · rw [abs_of_nonneg h,abs_of_nonneg (h.trans (hlz.trans hzu)),abs_of_nonneg (h.trans hlz)]
    exact hz
  · have hc : c<0 := by
      have H := (abs_lt.mp hl).1
      rw [abs_of_neg h] at H
      linarith only [H]
    have hu' : u<0 := by
      by_contra! ht
      have H := (abs_lt.mp hu).2
      rw [abs_of_nonneg ht] at H
      linarith only [hc,H]
    rw [abs_of_neg h,abs_of_neg hu',abs_of_neg (hzu.trans_lt hu')]
    linarith only [hz]

/-- The scalar directional error reaches its largest value at an endpoint. -/
theorem abs_power_minus_scaled_power_le_of_endpoints {q c n M l z u : ℝ}
    (hq : 1≤q) (hn : n≤1) (hlz : l≤z) (hzu : z≤u)
    (hl : |l-c|^q-n*|l|^q≤M) (hu : |u-c|^q-n*|u|^q≤M) :
    |z-c|^q-n*|z|^q≤M := by
  have hq₀ : 0<q := zero_lt_one.trans_le hq
  rcases eq_or_lt_of_le (hlz.trans hzu) with he | he
  · have hz : z=l := le_antisymm (by simpa only [←he] using hzu) hlz
    simpa only [hz] using hl
  let t := (z-l)/(u-l)
  have ht₀ : 0≤t := div_nonneg (sub_nonneg.mpr hlz) (sub_nonneg.mpr he.le)
  have ht₁ : t≤1 := (div_le_one (sub_pos.mpr he)).mpr (sub_le_sub_right hzu _)
  have hz : (1-t)*l+t*u=z := by dsimp [t]; field_simp [sub_ne_zero.mpr he.ne'] <;> ring
  have hzc : (1-t)*(l-c)+t*(u-c)=z-c := by linarith only [hz]
  rcases lt_or_ge n 0 with hn' | hn'
  · let A := (-n)^(1/q)
    let f (x : ℝ) := pairLength q (x-c) (A*x)
    have hA : 0≤A := Real.rpow_nonneg (neg_nonneg.mpr hn'.le) _
    have hPower (x : ℝ) : (f x)^q=|x-c|^q-n*|x|^q := by
      dsimp [f]
      rw [pairLength_power hq₀,abs_mul,abs_of_nonneg hA,Real.mul_rpow hA (abs_nonneg x),
        root_power hq₀ (neg_nonneg.mpr hn'.le)]
      ring
    have hM : 0≤M := by
      have H : 0≤(f l)^q := Real.rpow_nonneg (pairLength_nonneg q _ _) q
      rw [hPower] at H
      exact H.trans hl
    have bound (x : ℝ) (hx : |x-c|^q-n*|x|^q≤M) : f x≤M^(1/q) := by
      apply (Real.rpow_le_rpow_iff (pairLength_nonneg q _ _) (Real.rpow_nonneg hM _) hq₀).mp
      rw [hPower,root_power hq₀ hM]
      exact hx
    have blend := pairLength_blend hq ht₀ ht₁ (l-c) (u-c) (A*l) (A*u)
    rw [hzc,show (1-t)*(A*l)+t*(A*u)=A*z by rw [←hz]; ring] at blend
    have hz' : f z≤M^(1/q) := by
      have H := add_le_add (mul_le_mul_of_nonneg_left (bound l hl) (sub_nonneg.mpr ht₁))
        (mul_le_mul_of_nonneg_left (bound u hu) ht₀)
      change f z≤(1-t)*f l+t*f u at blend
      linarith only [H,blend]
    have H := Real.rpow_le_rpow (pairLength_nonneg q _ _) hz' hq₀.le
    rwa [hPower,root_power hq₀ hM] at H
  let A := n^(1/q)
  have hA : 0≤A := Real.rpow_nonneg hn' _
  have hA₁ : A≤1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hn' hn (one_div_nonneg.mpr hq₀.le)
  have scale (x : ℝ) : (A*|x|)^q=n*|x|^q := by
    rw [Real.mul_rpow hA (abs_nonneg x),root_power hq₀ hn']
  rcases le_or_gt 0 M with hM | hM
  · let B := M^(1/q)
    let R (x : ℝ) := pairLength q (A*x) B
    have hB : 0≤B := Real.rpow_nonneg hM _
    have hPow (x : ℝ) : (R x)^q=n*|x|^q+M := by
      dsimp [R]
      rw [pairLength_power hq₀,abs_mul,abs_of_nonneg hA,abs_of_nonneg hB,scale,root_power hq₀ hM]
    have hBound (x : ℝ) (hx : |x-c|^q-n*|x|^q≤M) : |x-c|≤R x := by
      apply (Real.rpow_le_rpow_iff (abs_nonneg _) (pairLength_nonneg q _ _) hq₀).mp
      rw [hPow]
      linarith only [hx]
    have hlo := hBound l hl
    have hhi := hBound u hu
    have hZ : |z-c|≤R z := by
      rcases le_or_gt z c with h | h
      · have H := pairLength_left_shift (c:=B) (x:=l) (y:=z) hq hA hA₁
        change R l≤R z+|l-z| at H
        rw [abs_of_nonpos (sub_nonpos.mpr hlz)] at H
        rw [abs_of_nonpos (sub_nonpos.mpr (hlz.trans h))] at hlo
        rw [abs_of_nonpos (sub_nonpos.mpr h)]
        linarith only [H,hlo]
      · have H := pairLength_left_shift (c:=B) (x:=u) (y:=z) hq hA hA₁
        change R u≤R z+|u-z| at H
        rw [abs_of_nonneg (sub_nonneg.mpr hzu)] at H
        rw [abs_of_nonneg (sub_nonneg.mpr (h.le.trans hzu))] at hhi
        rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
        linarith only [H,hhi]
    have H := Real.rpow_le_rpow (abs_nonneg _) hZ hq₀.le
    rw [hPow] at H
    linarith only [H]
  · let B := (-M)^(1/q)
    let f (x : ℝ) := pairLength q (x-c) B
    have hB : 0≤B := Real.rpow_nonneg (neg_nonneg.mpr hM.le) _
    have hPow (x : ℝ) : (f x)^q=|x-c|^q-M := by
      dsimp [f]
      rw [pairLength_power hq₀,abs_of_nonneg hB,root_power hq₀ (neg_nonneg.mpr hM.le)]
      ring
    have hStrict (x : ℝ) (hx : |x-c|^q-n*|x|^q≤M) : |x-c| < |x| := by
      apply (Real.rpow_lt_rpow_iff (abs_nonneg _) (abs_nonneg _) hq₀).mp
      have H := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg (abs_nonneg x) q)
      linarith only [hx,hM,H]
    have hSign := endpoint_same_sign_blend hlz hzu hz (hStrict l hl) (hStrict u hu)
    have hBound (x : ℝ) (hx : |x-c|^q-n*|x|^q≤M) : f x≤A*|x| := by
      apply (Real.rpow_le_rpow_iff (pairLength_nonneg _ _ _) (mul_nonneg hA (abs_nonneg _)) hq₀).mp
      rw [hPow,scale]
      linarith only [hx]
    have blend := pairLength_blend hq ht₀ ht₁ (l-c) (u-c) B B
    rw [hzc,show (1-t)*B+t*B=B by ring] at blend
    change f z≤(1-t)*f l+t*f u at blend
    have hz' : f z≤A*|z| := by
      have H := add_le_add (mul_le_mul_of_nonneg_left (hBound l hl) (sub_nonneg.mpr ht₁))
        (mul_le_mul_of_nonneg_left (hBound u hu) ht₀)
      have eq : (1-t)*(A*|l|)+t*(A*|u|)=A*|z| := by rw [←hSign]; ring
      rw [eq] at H
      exact blend.trans H
    have H := Real.rpow_le_rpow (pairLength_nonneg _ _ _) hz' hq₀.le
    rw [hPow,scale] at H
    linarith only [H]


end HlawkaSchatten.DiagonalConstruction
end

section

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem signedNormPower_mul (p a b : ℝ) :
    signedNormPower p (a*b)=signedNormPower p a*signedNormPower p b := by
  simp only [signedNormPower,abs_mul,Real.mul_rpow (abs_nonneg a) (abs_nonneg b)]
  ring

theorem abs_signedNormPower {p : ℝ} (hp : 2<p) (x : ℝ) :
    |signedNormPower p x|=|x|^(p-1) := by
  by_cases hx : x=0
  · simp [signedNormPower,hx,Real.zero_rpow (by linarith only [hp] : p-1≠0)]
  unfold signedNormPower
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  calc
    _ = |x|^(p-2)*|x|^(1:ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [←Real.rpow_add (abs_pos.mpr hx)]; congr 1 <;> ring

theorem signedNormPower_of_nonneg {p x : ℝ} (hp : 2<p) (hx : 0≤x) :
    signedNormPower p x=x^(p-1) := by
  have H := abs_signedNormPower hp x
  have nonneg : 0≤signedNormPower p x := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hx
  rwa [abs_of_nonneg nonneg,abs_of_nonneg hx] at H

theorem signedNormPower_of_nonpos {p x : ℝ} (hp : 2<p) (hx : x≤0) :
    signedNormPower p x= -(-x)^(p-1) := by
  have H := abs_signedNormPower hp x
  have nonpos : signedNormPower p x≤0 := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg _) _) hx
  rw [abs_of_nonpos nonpos,abs_of_nonpos hx] at H
  linarith only [H]

private theorem signedNormPower_abs_power {p q : ℝ} (hp : 2<p) (_hq : 0<q)
    (hConj : (p-1)*q=p) (x : ℝ) : |signedNormPower p x|^q=|x|^p := by
  rw [abs_signedNormPower hp,←Real.rpow_mul (abs_nonneg x),hConj]

theorem signedNormPower_mono {p : ℝ} (hp : 2≤p) : Monotone (signedNormPower p) := by
  intro x y hxy
  have ep : 0≤p-2 := sub_nonneg.mpr hp
  by_cases hx : 0≤x
  · have hy := hx.trans hxy
    simp only [signedNormPower,abs_of_nonneg hx,abs_of_nonneg hy]
    exact mul_le_mul (Real.rpow_le_rpow hx hxy ep) hxy hx (Real.rpow_nonneg hy _)
  by_cases hy : y≤0
  · have hx' : x≤0 := hxy.trans hy
    have H := mul_le_mul (Real.rpow_le_rpow (neg_nonneg.mpr hy) (neg_le_neg hxy) ep)
      (neg_le_neg hxy) (neg_nonneg.mpr hy) (Real.rpow_nonneg (neg_nonneg.mpr hx') (p-2))
    simp only [signedNormPower,abs_of_nonpos hx',abs_of_nonpos hy]
    linarith only [H]
  · have hx' := le_of_not_ge hx
    have hy' := le_of_not_ge hy
    unfold signedNormPower
    exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg x) _) hx').trans
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg y) _) hy')

def SmallRowMomentBound (p q k wy wz ww u v w : ℝ) : Prop :=
  |signedNormPower p w-k*(signedNormPower p u+signedNormPower p v)|^q≤
    wy*|u|^p+wz*|v|^p+ww*|w|^p

private theorem SmallRowMomentBound.scale {p q k wy wz ww u v w : ℝ}
    (hp : 2<p) (hq : 0<q) (hConj : (p-1)*q=p)
    (h : SmallRowMomentBound p q k wy wz ww u v w) (t : ℝ) :
    SmallRowMomentBound p q k wy wz ww (t*u) (t*v) (t*w) := by
  unfold SmallRowMomentBound at h ⊢
  have factor : signedNormPower p (t*w)-k*(signedNormPower p (t*u)+signedNormPower p (t*v))=
      signedNormPower p t*(signedNormPower p w-k*(signedNormPower p u+signedNormPower p v)) := by
    simp only [signedNormPower_mul]
    ring
  rw [factor,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),signedNormPower_abs_power hp hq hConj]
  simp only [abs_mul,Real.mul_rpow (abs_nonneg t) (abs_nonneg _)]
  have H := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (abs_nonneg t) p)
  nlinarith only [H]

/-- Homogeneous scalar inequality recovered from the two signed unit-coordinate charts. -/
theorem small_row_moment_of_unit_rays {p q k wy wz ww a b : ℝ}
    (hp : 2<p) (hq : 0<q) (hConj : (p-1)*q=p)
    (first : ∀ t, |t|≤1 → SmallRowMomentBound p q k wy wz ww 1 t (a+b*t))
    (second : ∀ t, |t|≤1 → SmallRowMomentBound p q k wy wz ww t 1 (a*t+b))
    (u v : ℝ) : SmallRowMomentBound p q k wy wz ww u v (a*u+b*v) := by
  by_cases firstDom : |v|≤|u|
  · by_cases h0 : u=0
    · have h' : v=0 := abs_eq_zero.mp
        (le_antisymm (by simpa only [h0,abs_zero] using firstDom) (abs_nonneg _))
      subst u
      subst v
      simp [SmallRowMomentBound,signedNormPower,Real.zero_rpow hq.ne',
        Real.zero_rpow (by linarith only [hp] : p≠0)]
    let t := v/u
    have ht : |t|≤1 := by
      dsimp [t]
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr h0)).mpr firstDom
    have hm : u*t=v := by dsimp [t]; field_simp [h0]
    have wEq : u*(a+b*t)=a*u+b*v := by rw [←hm]; ring
    simpa only [mul_one,hm,wEq] using (first t ht).scale hp hq hConj u
  · have hdom := le_of_not_ge firstDom
    have h0 : v≠0 := by
      intro hv
      rw [hv,abs_zero] at firstDom
      exact firstDom (abs_nonneg u)
    let t := u/v
    have ht : |t|≤1 := by
      dsimp [t]
      rw [abs_div]
      exact (div_le_one (abs_pos.mpr h0)).mpr hdom
    have hm : v*t=u := by dsimp [t]; field_simp [h0]
    have wEq : v*(a*t+b)=a*u+b*v := by rw [←hm]; ring
    simpa only [mul_one,hm,wEq] using (second t ht).scale hp hq hConj v

/-- Transfer the two extreme third-coordinate bounds to any intermediate value. -/
theorem small_row_moment_of_bracket {p q k wy wz ww u v w l r : ℝ}
    (hp : 2<p) (hq : 1≤q) (hConj : (p-1)*q=p) (hw : ww≤1)
    (hLo : l≤w) (hHi : w≤r)
    (hl : SmallRowMomentBound p q k wy wz ww u v l)
    (hr : SmallRowMomentBound p q k wy wz ww u v r) :
    SmallRowMomentBound p q k wy wz ww u v w := by
  let c := k*(signedNormPower p u+signedNormPower p v)
  let M := wy*|u|^p+wz*|v|^p
  have hq₀ := zero_lt_one.trans_le hq
  have endpoint (x : ℝ) (hx : SmallRowMomentBound p q k wy wz ww u v x) :
      |signedNormPower p x-c|^q-ww*|signedNormPower p x|^q≤M := by
    rw [signedNormPower_abs_power hp hq₀ hConj]
    unfold SmallRowMomentBound at hx
    dsimp only [c,M]
    linarith only [hx]
  have hm := signedNormPower_mono hp.le
  have H := abs_power_minus_scaled_power_le_of_endpoints hq hw (hm hLo) (hm hHi)
    (endpoint l hl) (endpoint r hr)
  rw [signedNormPower_abs_power hp hq₀ hConj] at H
  unfold SmallRowMomentBound
  dsimp only [c,M] at H
  linarith only [H]


end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def logScale : ℕ := 10^32

private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos

def ceilDiv (a b : ℕ) : ℕ := (a+b-1)/b

private theorem le_ceilDiv_mul (a b : ℕ) (hb : 0<b) : a≤ceilDiv a b*b := by
  have h₁ := Nat.mod_lt (a+b-1) hb
  have h₂ := Nat.mod_add_div' (a+b-1) b
  unfold ceilDiv
  omega

private theorem floorDiv_real (a b : ℕ) (hb : 0<b) :
    ((a/b:ℕ):ℝ)≤(a:ℝ)/b := by
  rw [le_div_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem ceilDiv_real (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤(ceilDiv a b:ℝ) := by
  rw [div_le_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast le_ceilDiv_mul a b hb

private noncomputable abbrev logScaled (a : ℕ) : ℝ := (a:ℝ)/logScale

private theorem scaledFloor (a b : ℕ) (hb : 0<b) :
    logScaled (a*logScale/b)≤(a:ℝ)/b := by
  calc
    _ ≤ (((a*logScale:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*logScale) b hb) logScale_real_pos.le
    _ = _ := by push_cast; field_simp [logScale_real_pos.ne']

private theorem scaledCeil (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤logScaled (ceilDiv (a*logScale) b) := by
  calc
    _ = (((a*logScale:ℕ):ℝ)/b)/logScale := by
      push_cast
      field_simp [logScale_real_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*logScale) b hb) logScale_real_pos.le

private theorem scaledFloorMul (a b : ℕ) :
    logScaled (a*b/logScale)≤logScaled a*logScaled b := by
  calc
    _ ≤ (((a*b:ℕ):ℝ)/logScale)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem scaledCeilMul (a b : ℕ) :
    logScaled a*logScaled b≤logScaled (ceilDiv (a*b) logScale) := by
  calc
    _ = (((a*b:ℕ):ℝ)/logScale)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le

def lowerLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => lowerLogPower a b n*b/logScale

def upperLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => ceilDiv (upperLogPower a b n*b) logScale

private theorem lowerLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : logScaled a≤r) (hb : logScaled b≤r^2) (j : ℕ) :
    logScaled (lowerLogPower a b j)≤r^(2*j+1) := by
  induction j with
  | zero => simpa [lowerLogPower] using ha
  | succ j ih =>
    rw [lowerLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (scaledFloorMul _ _).trans (mul_le_mul ih hb (by positivity) (by positivity))

private theorem upperLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : r≤logScaled a) (hb : r^2≤logScaled b) (j : ℕ) :
    r^(2*j+1)≤logScaled (upperLogPower a b j) := by
  induction j with
  | zero => simpa [upperLogPower] using ha
  | succ j ih =>
    rw [upperLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (mul_le_mul ih hb (by positivity) (by positivity)).trans (scaledCeilMul _ _)

private theorem logTerm_floor (a b : ℕ) (hb : 0<b) :
    logScaled (2*a/b)≤2*logScaled a/b := by
  calc
    _ ≤ (((2*a:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (2*a) b hb) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem logTerm_ceil (m a b : ℕ) (hb : 0<b) :
    (m:ℝ)*logScaled a/b≤logScaled (ceilDiv (m*a) b) := by
  calc
    _ = (((m*a:ℕ):ℝ)/b)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (m*a) b hb) logScale_real_pos.le

def normalizedLogBoundsWithTerms (n a b : ℕ) : ℕ × ℕ :=
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let loSq := lo*lo/logScale
  let hiSq := ceilDiv (hi*hi) logScale
  (∑ j ∈ Finset.range n, 2*lowerLogPower lo loSq j/(2*j+1),
   (∑ j ∈ Finset.range n, ceilDiv (2*upperLogPower hi hiSq j) (2*j+1))+
           ceilDiv (9*upperLogPower hi hiSq n) 4)

theorem normalizedLogBoundsWithTerms_sound (n a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBoundsWithTerms n a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBoundsWithTerms n a b).2 := by
  let r := ((a-b:ℕ):ℝ)/((a+b:ℕ):ℝ)
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let ls := lo*lo/logScale
  let us := ceilDiv (hi*hi) logScale
  have hab_pos : 0<a+b := by omega
  have hr : 0≤r := by dsimp [r]; positivity
  have hA : (a:ℝ)≤2*(b:ℝ) := by exact_mod_cast hab
  have hB : (0:ℝ)<b := by exact_mod_cast hb
  have hA₀ : 0<(a:ℝ) := by exact_mod_cast (hb.trans_le hba)
  have hr₃ : r≤1/3 := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add,div_le_iff₀ (add_pos hA₀ hB)]
    linarith only [hA]
  have hr₁ : r<1 := hr₃.trans_lt (by norm_num)
  have hratio : (1+r)/(1-r)=(a:ℝ)/b := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add]
    field_simp [hB.ne']
    <;> ring
  have hlo : logScaled lo≤r := scaledFloor _ _ hab_pos
  have hhi : r≤logScaled hi := scaledCeil _ _ hab_pos
  have hls : logScaled ls≤r^2 := by
    rw [pow_two]
    exact (scaledFloorMul lo lo).trans (mul_le_mul hlo hlo (by positivity) hr)
  have hus : r^2≤logScaled us := by
    rw [pow_two]
    exact (mul_le_mul hhi hhi hr (by positivity)).trans (scaledCeilMul hi hi)
  have hLo (j : ℕ) : logScaled (2*lowerLogPower lo ls j/(2*j+1))≤
      2*(r^(2*j+1))/((2*j+1:ℕ):ℝ) := by
    exact (logTerm_floor _ _ (by omega)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lowerLogPower_sound hr hlo hls j)
        (by norm_num)) (by positivity))
  have hHi (j : ℕ) : 2*(r^(2*j+1))/((2*j+1:ℕ):ℝ)≤
      logScaled (ceilDiv (2*upperLogPower hi us j) (2*j+1)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus j) (by norm_num)) (by positivity)).trans ?_
    exact logTerm_ceil 2 _ _ (by omega)
  have hmainder : 2*(r^(2*n+1)/(1-r^2))≤logScaled (ceilDiv (9*upperLogPower hi us n) 4) := by
    have hrsq : r^2≤(1/3:ℝ)^2 := by gcongr
    have hn : 0<1-r^2 := by linarith only [hrsq]
    have hp : 0≤r^(2*n+1) := pow_nonneg hr _
    have hf : (2:ℝ)/(1-r^2)≤9/4 := by
      rw [div_le_iff₀ hn]
      linarith only [hrsq]
    have hrat : 2*(r^(2*n+1)/(1-r^2)) ≤ 9*r^(2*n+1)/4 := by
      calc
        _ = (2/(1-r^2))*r^(2*n+1) := by ring
        _ ≤ (9/4)*r^(2*n+1) := mul_le_mul_of_nonneg_right hf hp
        _ = _ := by ring
    refine hrat.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus n) (by norm_num)) (by norm_num)).trans ?_)
    exact logTerm_ceil 9 _ 4 (by decide)
  have C₁ := Real.sum_range_le_log_div hr hr₁ n
  have C₂ := Real.log_div_le_sum_range_add hr hr₁ n
  rw [hratio] at C₁ C₂
  have H₁ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hLo j
  have H₂ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hHi j
  simp only [logScaled,← Finset.sum_div,← Nat.cast_sum] at H₁ H₂
  push_cast at H₁ H₂
  have C (j : ℕ) : 2*r^(2*j+1)/(2*(j:ℝ)+1)=2*(r^(2*j+1)/(2*(j:ℝ)+1)) := by ring
  simp_rw [C,← Finset.mul_sum] at H₁ H₂
  constructor
  · change logScaled (∑ j ∈ Finset.range n,2*lowerLogPower lo ls j/(2*j+1))≤_
    simp only [logScaled,Nat.cast_sum]
    linarith only [H₁,C₁]
  · change _≤logScaled ((∑ j ∈ Finset.range n,ceilDiv (2*upperLogPower hi us j) (2*j+1))+
        ceilDiv (9*upperLogPower hi us n) 4)
    simp only [logScaled,Nat.cast_add,add_div,Nat.cast_sum] at hmainder ⊢
    linarith only [H₂,C₂,hmainder]

def normalizedLogBounds : ℕ → ℕ → ℕ × ℕ := normalizedLogBoundsWithTerms 22

theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 :=
  normalizedLogBoundsWithTerms_sound 22 a b hb hba hab


end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure LogWitness where
  num : ℕ
  den : ℕ
  shift : ℤ

def LogWitness.rational (a : LogWitness) : ℚ := (a.num:ℚ)/a.den*(2:ℚ)^a.shift

def LogWitness.Valid (a : LogWitness) (x : ℚ) : Prop :=
  0<a.den ∧ a.den≤a.num ∧ a.num≤2*a.den ∧ x=a.rational

instance (a : LogWitness) (x : ℚ) : Decidable (a.Valid x) := by
  unfold LogWitness.Valid
  infer_instance

private def logTwoIntegerBounds : ℕ × ℕ :=
  (69314718055994530941721528616600,69314718055994530941797688462369)

private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel

def LogWitness.bounds (a : LogWitness) : ℤ × ℤ :=
  let l := normalizedLogBounds a.num a.den
  let base := logTwoIntegerBounds
  if 0≤a.shift then
    (l.1+a.shift*base.1,l.2+a.shift*base.2)
  else (l.1+a.shift*base.2,l.2+a.shift*base.1)

private theorem LogWitness.real_eq {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (x:ℝ)=(a.num:ℝ)/a.den*(2:ℝ)^a.shift := by
  rw [ha.2.2.2]
  simp [LogWitness.rational]

theorem LogWitness.real_pos {a : LogWitness} {x : ℚ} (ha : a.Valid x) : 0<(x:ℝ) := by
  rw [LogWitness.real_eq ha]
  have hn : 0<a.num := ha.1.trans_le ha.2.1
  have hn' : 0<(a.num:ℝ) := by exact_mod_cast hn
  have hd' : 0<(a.den:ℝ) := by exact_mod_cast ha.1
  exact mul_pos (div_pos hn' hd') (zpow_pos (by norm_num) _)

theorem LogWitness.sound {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (a.bounds.1:ℝ)/logScale≤Real.log (x:ℝ) ∧
      Real.log (x:ℝ)≤(a.bounds.2:ℝ)/logScale := by
  have hb := normalizedLogBounds_sound a.num a.den ha.1 ha.2.1 ha.2.2.1
  have ht := normalizedLogBounds_sound 2 1 (by decide) (by decide) (by decide)
  rw [exact_log_two_bounds] at ht
  norm_num at ht
  have hn : (0:ℝ)<a.num := by exact_mod_cast (ha.1.trans_le ha.2.1)
  have hd : (0:ℝ)<a.den := by exact_mod_cast ha.1
  rw [LogWitness.real_eq ha,Real.log_mul (div_pos hn hd).ne' (zpow_pos (by norm_num : (0:ℝ)<2) _).ne',
    Real.log_zpow]
  by_cases h : 0≤a.shift
  · rw [LogWitness.bounds,if_pos h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (0:ℝ)≤a.shift := by exact_mod_cast h
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonneg_left ht.1 hE),
      add_le_add hb.2 (mul_le_mul_of_nonneg_left ht.2 hE)⟩
  · rw [LogWitness.bounds,if_neg h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (a.shift:ℝ)≤0 := by exact_mod_cast (le_of_not_ge h)
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonpos_left ht.2 hE),
      add_le_add hb.2 (mul_le_mul_of_nonpos_left ht.1 hE)⟩

private theorem scale_pos : (0:ℝ)<logScale := by norm_num [logScale]

theorem rational_rpow_upper {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (p:ℚ)*(a.bounds.2:ℚ)≤(b.bounds.1:ℚ)) :
    (x:ℝ)^(p:ℝ)≤(y:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (p:ℝ)*(a.bounds.2:ℝ)≤(b.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _) (LogWitness.real_pos hb)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((mul_le_mul_of_nonneg_left (LogWitness.sound ha).2 hp').trans hs).trans (LogWitness.sound hb).1

theorem rational_rpow_lower {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (b.bounds.2:ℚ)≤(p:ℚ)*(a.bounds.1:ℚ)) :
    (y:ℝ)≤(x:ℝ)^(p:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (b.bounds.2:ℝ)≤(p:ℝ)*(a.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (LogWitness.real_pos hb) (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((LogWitness.sound hb).2.trans hs).trans (mul_le_mul_of_nonneg_left (LogWitness.sound ha).1 hp')


end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure RatInterval where
  lo : ℚ
  hi : ℚ

def RatInterval.Contains (I : RatInterval) (x : ℝ) : Prop := (I.lo:ℝ)≤x ∧ x≤(I.hi:ℝ)

def RatInterval.scale (b : ℚ) (I : RatInterval) : RatInterval :=
  if 0≤b then ⟨b*I.lo,b*I.hi⟩ else ⟨b*I.hi,b*I.lo⟩


def RatInterval.absUpper (I : RatInterval) : ℚ := max (-I.lo) I.hi

theorem RatInterval.contains_scale {x : ℝ} {I : RatInterval} (h : I.Contains x) (b : ℚ) :
    (I.scale b).Contains ((b:ℝ)*x) := by
  unfold RatInterval.Contains RatInterval.scale
  by_cases H : 0≤b
  · rw [if_pos H]
    have H' : (0:ℝ)≤b := by exact_mod_cast H
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left h.1 H',mul_le_mul_of_nonneg_left h.2 H'⟩
  · rw [if_neg H]
    have H' : (b:ℝ)≤0 := by exact_mod_cast (le_of_not_ge H)
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_left h.2 H',mul_le_mul_of_nonpos_left h.1 H'⟩


theorem RatInterval.abs_le_upper {x : ℝ} {I : RatInterval} (h : I.Contains x) :
    |x|≤(I.absUpper:ℝ) := by
  have h₁ : -I.lo≤I.absUpper := le_max_left _ _
  have h₂ : I.hi≤I.absUpper := le_max_right _ _
  have hL : -(I.lo:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₁
  have hR : (I.hi:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₂
  exact abs_le.mpr ⟨(neg_le_neg hL).trans_eq (neg_neg _)|>.trans h.1,h.2.trans hR⟩






end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure PowerIntervalCertificate where
  values : RatInterval
  argumentLog : LogWitness
  lowerLog : LogWitness
  upperLog : LogWitness

def lowerPowerExponent (x lo hi : ℚ) : ℚ := if x≤1 then hi else lo
def upperPowerExponent (x lo hi : ℚ) : ℚ := if x≤1 then lo else hi

def PowerIntervalCertificate.Valid (c : PowerIntervalCertificate) (x lo hi : ℚ) : Prop :=
  if x=0 then c.values.lo≤0 ∧ 0≤c.values.hi
  else c.argumentLog.Valid x ∧ c.upperLog.Valid c.values.hi ∧
    upperPowerExponent x lo hi*(c.argumentLog.bounds.2:ℚ)≤(c.upperLog.bounds.1:ℚ) ∧
    (c.values.lo≤0 ∨ c.lowerLog.Valid c.values.lo ∧
      (c.lowerLog.bounds.2:ℚ)≤lowerPowerExponent x lo hi*(c.argumentLog.bounds.1:ℚ))

instance (c : PowerIntervalCertificate) (x lo hi : ℚ) : Decidable (c.Valid x lo hi) := by
  unfold PowerIntervalCertificate.Valid
  split <;> infer_instance

theorem PowerIntervalCertificate.sound {c : PowerIntervalCertificate} {x lo hi : ℚ}
    (hc : c.Valid x lo hi) (hlo : 0<lo) {q : ℝ} (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) :
    c.values.Contains ((x:ℝ)^q) := by
  have hLo : (0:ℝ)<lo := by exact_mod_cast hlo
  have hq := hLo.trans_le hl
  have hHi : (0:ℝ)<hi := hq.trans_le hh
  by_cases hzero : x=0
  · rw [PowerIntervalCertificate.Valid,if_pos hzero] at hc
    rw [hzero,Rat.cast_zero,Real.zero_rpow hq.ne']
    exact ⟨by exact_mod_cast hc.1,by exact_mod_cast hc.2⟩
  rw [PowerIntervalCertificate.Valid,if_neg hzero] at hc
  obtain ⟨ha,hb,hhigh,hlow⟩ := hc
  have hpos := LogWitness.real_pos ha
  have hplo : 0≤lowerPowerExponent x lo hi := by
    unfold lowerPowerExponent
    split
    · exact_mod_cast hHi.le
    · exact hlo.le
  have hphi : 0≤upperPowerExponent x lo hi := by
    unfold upperPowerExponent
    split
    · exact hlo.le
    · exact_mod_cast hHi.le
  have hleft : (x:ℝ)^((lowerPowerExponent x lo hi):ℝ)≤(x:ℝ)^q := by
    unfold lowerPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hq.le hh
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hl
  have hright : (x:ℝ)^q≤(x:ℝ)^((upperPowerExponent x lo hi):ℝ) := by
    unfold upperPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hLo.le hl
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hh
  refine ⟨?_,hright.trans (rational_rpow_upper _ _ ha hb hphi hhigh)⟩
  rcases hlow with h | ⟨h,test⟩
  · exact (show (c.values.lo:ℝ)≤0 by exact_mod_cast h).trans (Real.rpow_nonneg hpos.le _)
  · exact (rational_rpow_lower _ _ ha h hplo test).trans hleft










end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def RatInterval.point (a : ℚ) : RatInterval := ⟨a,a⟩
def RatInterval.add (a b : RatInterval) : RatInterval := ⟨a.lo+b.lo,a.hi+b.hi⟩
def RatInterval.sub (a b : RatInterval) : RatInterval := ⟨a.lo-b.hi,a.hi-b.lo⟩
def RatInterval.reciprocal (a : RatInterval) : RatInterval := ⟨1/a.hi,1/a.lo⟩

theorem RatInterval.point_contains (a : ℚ) : (RatInterval.point a).Contains (a:ℝ) :=
  ⟨le_rfl,le_rfl⟩

theorem RatInterval.contains_add {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [RatInterval.add,RatInterval.Contains,Rat.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem RatInterval.contains_sub {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.sub b).Contains (x-y) := by
  simp only [RatInterval.sub,RatInterval.Contains,Rat.cast_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩



def RatInterval.absolute (a : RatInterval) : RatInterval :=
  ⟨max 0 (max a.lo (-a.hi)),a.absUpper⟩

theorem RatInterval.contains_absolute {a : RatInterval} {x : ℝ} (ha : a.Contains x) :
    a.absolute.Contains |x| := by
  refine ⟨?_,RatInterval.abs_le_upper ha⟩
  simp only [RatInterval.absolute,Rat.cast_max,Rat.cast_zero,Rat.cast_neg]
  exact max_le (abs_nonneg _) (max_le (ha.1.trans (le_abs_self _))
    ((neg_le_neg ha.2).trans (neg_le_abs _)))


def RatInterval.mul (a b : RatInterval) : RatInterval :=
  let lower := b.scale a.lo
  let upper := b.scale a.hi
  ⟨min lower.lo upper.lo,max lower.hi upper.hi⟩

theorem RatInterval.contains_mul {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.mul b).Contains (x*y) := by
  have lo := RatInterval.contains_scale hb a.lo
  have hi := RatInterval.contains_scale hb a.hi
  simp only [RatInterval.mul,RatInterval.Contains,Rat.cast_min,Rat.cast_max] at ⊢
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (lo.1.trans (mul_le_mul_of_nonneg_right ha.1 hy)),
      (mul_le_mul_of_nonneg_right ha.2 hy).trans (hi.2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans (hi.1.trans (mul_le_mul_of_nonpos_right ha.2 hy)),
      (mul_le_mul_of_nonpos_right ha.1 hy).trans (lo.2.trans (le_max_left _ _))⟩

theorem RatInterval.contains_reciprocal {a : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : 0<a.lo) : a.reciprocal.Contains (1/x) := by
  have h₁' : (0:ℝ)<a.lo := by exact_mod_cast h₁
  simp only [RatInterval.reciprocal,RatInterval.Contains,Rat.cast_div,Rat.cast_one]
  exact ⟨one_div_le_one_div_of_le (h₁'.trans_le ha.1) ha.2,one_div_le_one_div_of_le h₁' ha.1⟩





theorem RatInterval.contains_rpow_of_certificates {a exponent : RatInterval} {x q : ℝ}
    (ha : a.Contains x) (he : exponent.Contains q) (hX : 0≤a.lo) (hE : 0<exponent.lo)
    {left right : PowerIntervalCertificate}
    (hl : left.Valid a.lo exponent.lo exponent.hi) (hr : right.Valid a.hi exponent.lo exponent.hi) :
    (⟨left.values.lo,right.values.hi⟩ : RatInterval).Contains (x^q) := by
  have h0 : (0:ℝ)≤a.lo := by exact_mod_cast hX
  have h1 : (0:ℝ)<exponent.lo := by exact_mod_cast hE
  have hq : 0≤q := h1.le.trans he.1
  have hl' := PowerIntervalCertificate.sound hl hE he.1 he.2
  have hr' := PowerIntervalCertificate.sound hr hE he.1 he.2
  exact ⟨hl'.1.trans (Real.rpow_le_rpow h0 ha.1 hq),
    (Real.rpow_le_rpow (h0.trans ha.1) ha.2 hq).trans hr'.2⟩


end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2000000


structure PowerRangeWitness where
  lower : PowerIntervalCertificate
  upper : PowerIntervalCertificate

def PowerRangeWitness.result (data : PowerRangeWitness) : RatInterval :=
  ⟨data.lower.values.lo,data.upper.values.hi⟩

def PowerRangeWitness.Valid (data : PowerRangeWitness) (base exponent : RatInterval) : Prop :=
  0≤base.lo ∧ data.lower.Valid base.lo exponent.lo exponent.hi ∧
    data.upper.Valid base.hi exponent.lo exponent.hi

instance (data : PowerRangeWitness) (base exponent : RatInterval) : Decidable (data.Valid base exponent) := by
  unfold PowerRangeWitness.Valid
  infer_instance

theorem PowerRangeWitness.sound {data : PowerRangeWitness} {base exponent : RatInterval} {x q : ℝ}
    (H : data.Valid base exponent) (hE : 0<exponent.lo) (hx : base.Contains x) (hq : exponent.Contains q) :
    data.result.Contains (x^q) :=
  RatInterval.contains_rpow_of_certificates hx hq H.1 hE H.2.1 H.2.2




















end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def logWitnessFor (x : ℚ) : LogWitness :=
  if x.num≤0 then ⟨1,1,0⟩ else
    let a := x.num.natAbs
    let b := x.den
    let k := (a.log2:ℤ)-(b.log2:ℤ)
    let numerator := a <<< (-k).toNat
    let denominator := b <<< k.toNat
    if numerator<denominator then ⟨2*numerator,denominator,k-1⟩
    else ⟨numerator,denominator,k⟩

def packedPowerScale : ℕ := 10^13

def powerIntervalFromScaled (x : ℚ) (data : ℕ × ℕ) : PowerIntervalCertificate :=
  let lower := (data.1:ℚ)/packedPowerScale
  let upper := (data.2:ℚ)/packedPowerScale
  ⟨⟨lower,upper⟩,logWitnessFor x,logWitnessFor lower,logWitnessFor upper⟩



end HlawkaSchatten.Threshold
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2000000

def signedPowerInterval (w : PowerRangeWitness) (I : RatInterval) : RatInterval :=
  ⟨if 0≤I.lo then w.lower.values.lo else -w.lower.values.hi,
    if 0≤I.hi then w.upper.values.hi else -w.upper.values.lo⟩

def SignedPowerValid (w : PowerRangeWitness) (I E : RatInterval) : Prop :=
  w.lower.Valid |I.lo| E.lo E.hi ∧ w.upper.Valid |I.hi| E.lo E.hi

instance (w : PowerRangeWitness) (I E : RatInterval) : Decidable (SignedPowerValid w I E) := by
  unfold SignedPowerValid
  infer_instance

theorem signedPowerInterval_sound {w : PowerRangeWitness} {I E : RatInterval} {p x : ℝ}
    (hp : 2<p) (hE : 0<E.lo) (he : E.Contains (p-1)) (hx : I.Contains x)
    (hv : SignedPowerValid w I E) : (signedPowerInterval w I).Contains (signedNormPower p x) := by
  have hMon := signedNormPower_mono hp.le
  obtain ⟨hLo,hHi⟩ := hv
  have a := PowerIntervalCertificate.sound hLo hE he.1 he.2
  have b := PowerIntervalCertificate.sound hHi hE he.1 he.2
  constructor
  · refine le_trans ?_ (hMon hx.1)
    by_cases sign : 0≤I.lo
    · have h : 0≤(I.lo:ℝ) := by exact_mod_cast sign
      simpa only [signedPowerInterval,if_pos sign,signedNormPower_of_nonneg hp h,abs_of_nonneg sign] using a.1
    · have h : (I.lo:ℝ)≤0 := by exact_mod_cast le_of_not_ge sign
      have A := neg_le_neg a.2
      simpa only [signedPowerInterval,if_neg sign,Rat.cast_neg,signedNormPower_of_nonpos hp h,
        abs_of_nonpos (le_of_not_ge sign)] using A
  · refine le_trans (hMon hx.2) ?_
    by_cases sign : 0≤I.hi
    · have h : 0≤(I.hi:ℝ) := by exact_mod_cast sign
      simpa only [signedPowerInterval,if_pos sign,signedNormPower_of_nonneg hp h,abs_of_nonneg sign] using b.2
    · have h : (I.hi:ℝ)≤0 := by exact_mod_cast le_of_not_ge sign
      have B := neg_le_neg b.1
      simpa only [signedPowerInterval,if_neg sign,Rat.cast_neg,signedNormPower_of_nonpos hp h,
        abs_of_nonpos (le_of_not_ge sign)] using B

structure SmallRowRayCell where
  p : RatInterval
  t : RatInterval
  a : ℚ
  b : ℚ
  wy : ℚ
  wz : ℚ
  ww : ℚ
  second : Bool


def SmallRowRayCell.slope (c : SmallRowRayCell) : RatInterval := c.p.sub (RatInterval.point 1)
def SmallRowRayCell.dual (c : SmallRowRayCell) : RatInterval := (RatInterval.point 1).add c.slope.reciprocal
def SmallRowRayCell.total (c : SmallRowRayCell) : RatInterval :=
  if c.second then (c.t.scale c.a).add (RatInterval.point c.b)
  else (RatInterval.point c.a).add (c.t.scale c.b)







end HlawkaSchatten.DiagonalConstruction
end

section

open scoped BigOperators
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2500000

structure NormRatioTriangle where
  a : Fin 3 → ℚ
  b : Fin 3 → ℚ

def NormRatioTriangle.Contains (P : NormRatioTriangle) (a b : ℝ) : Prop :=
  ∃ weight : Fin 3 → ℝ, (∀ i,0≤weight i) ∧ (∑ i,weight i)=1 ∧
    a=∑ i,weight i*(P.a i:ℝ) ∧ b=∑ i,weight i*(P.b i:ℝ)

theorem NormRatioTriangle.projected_endpoints {P : NormRatioTriangle} {a b : ℝ}
    (h : P.Contains a b) (u v : ℝ) :
    ∃ lo hi : Fin 3, (P.a lo:ℝ)*u+P.b lo*v≤a*u+b*v ∧ a*u+b*v≤(P.a hi:ℝ)*u+P.b hi*v := by
  obtain ⟨w,hw,hs,ha,hb⟩ := h
  let f (i : Fin 3) : ℝ := (P.a i:ℝ)*u+P.b i*v
  obtain ⟨lo,_,hlo⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  obtain ⟨hi,_,hhi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hSum : a*u+b*v=∑ i,w i*f i := by
    rw [ha,hb,Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [f]
    ring
  refine ⟨lo,hi,?_,?_⟩
  · change f lo≤a*u+b*v
    rw [hSum]
    have H := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hlo i hi) (hw i)
    rwa [←Finset.sum_mul,hs,one_mul] at H
  · change a*u+b*v≤f hi
    rw [hSum]
    have H := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hhi i hi) (hw i)
    rwa [←Finset.sum_mul,hs,one_mul] at H

structure SmallRowTriangleParameters where
  exponents : RatInterval
  triangle : NormRatioTriangle
  wy : ℚ
  wz : ℚ
  ww : ℚ

def SmallRowTriangleParameters.cell (D : SmallRowTriangleParameters) (I : RatInterval) (second : Bool)
    (i : Fin 3) : SmallRowRayCell :=
  ⟨D.exponents,I,D.triangle.a i,D.triangle.b i,D.wy,D.wz,D.ww,second⟩

def smallRowRayHalf (I : RatInterval) (right : Bool) : RatInterval :=
  let mid := (I.lo+I.hi)/2
  if right then ⟨mid,I.hi⟩ else ⟨I.lo,mid⟩






def smallRowRayRoot : RatInterval := ⟨-1,1⟩



end HlawkaSchatten.DiagonalConstruction
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 2700000

structure SmallRowFastWitness where
  totalSigned : PowerRangeWitness
  errorPower : PowerRangeWitness

def unsignedPowerFromSigned (w : PowerRangeWitness) (I : RatInterval) : RatInterval :=
  (signedPowerInterval w I).absolute.mul I.absolute

private theorem unsignedPowerFromSigned_sound {I : RatInterval} {w : PowerRangeWitness}
    {p x : ℝ} (hp : 2<p) (hx : I.Contains x)
    (hSigned : (signedPowerInterval w I).Contains (signedNormPower p x)) :
    (unsignedPowerFromSigned w I).Contains (|x|^p) := by
  have H := RatInterval.contains_mul (RatInterval.contains_absolute hSigned) (RatInterval.contains_absolute hx)
  rw [abs_signedNormPower hp] at H
  have power : |x|^(p-1)*|x|=|x|^p := by
    by_cases h : x=0
    · simp [h,Real.zero_rpow (show p≠0 by linarith only [hp])]
    · rw [←Real.rpow_add_one (abs_ne_zero.mpr h)]
      congr 1
      ring
  rwa [power] at H

def SmallRowRayCell.fastError (c : SmallRowRayCell) (line : PowerRangeWitness)
    (w : SmallRowFastWitness) : RatInterval :=
  (signedPowerInterval w.totalSigned c.total).sub
    (((RatInterval.point 1).add (signedPowerInterval line c.t)).scale (112769/100000))

def SmallRowRayCell.fastBudget (c : SmallRowRayCell) (line : PowerRangeWitness)
    (w : SmallRowFastWitness) : RatInterval :=
  let fixed := if c.second then c.wz else c.wy
  let varying := if c.second then c.wy else c.wz
  ((RatInterval.point fixed).add ((unsignedPowerFromSigned line c.t).scale varying)).add
    ((unsignedPowerFromSigned w.totalSigned c.total).scale c.ww)

def SmallRowRayCell.FastValid (c : SmallRowRayCell) (line : PowerRangeWitness)
    (w : SmallRowFastWitness) : Prop :=
  2<c.p.lo ∧ 0<c.slope.lo ∧ 0<c.dual.lo ∧ SignedPowerValid w.totalSigned c.total c.slope ∧
  w.errorPower.Valid (c.fastError line w).absolute c.dual ∧ w.errorPower.result.hi≤(c.fastBudget line w).lo

instance (c : SmallRowRayCell) (line : PowerRangeWitness) (w : SmallRowFastWitness) :
    Decidable (c.FastValid line w) := by
  unfold SmallRowRayCell.FastValid
  infer_instance

theorem SmallRowRayCell.fastSound {c : SmallRowRayCell} {line : PowerRangeWitness}
    {w : SmallRowFastWitness} {p t : ℝ}
    (valid : c.FastValid line w) (lineValid : SignedPowerValid line c.t c.slope)
    (hp : c.p.Contains p) (ht : c.t.Contains t) :
    if c.second then
      SmallRowMomentBound p (1+1/(p-1)) (112769/100000) c.wy c.wz c.ww t 1 (c.a*t+c.b)
    else
      SmallRowMomentBound p (1+1/(p-1)) (112769/100000) c.wy c.wz c.ww 1 t (c.a+c.b*t) := by
  obtain ⟨hP,hS,hQ,hTotalSigned,hErrorPower,check⟩ := valid
  let z := if c.second then (c.a:ℝ)*t+c.b else (c.a:ℝ)+c.b*t
  have hz : c.total.Contains z := by
    by_cases h : c.second
    · simpa only [SmallRowRayCell.total,z,if_pos h] using
        (RatInterval.contains_add (RatInterval.contains_scale ht c.a) (RatInterval.point_contains c.b))
    · simpa only [SmallRowRayCell.total,z,if_neg h] using
        (RatInterval.contains_add (RatInterval.point_contains c.a) (RatInterval.contains_scale ht c.b))
  have hp' : 2<p := (show (2:ℝ)<c.p.lo by exact_mod_cast hP).trans_le hp.1
  have hS' : c.slope.Contains (p-1) := by
    simpa only [SmallRowRayCell.slope,Rat.cast_one] using
      (RatInterval.contains_sub hp (RatInterval.point_contains (1:ℚ)))
  have hQ' : c.dual.Contains (1+1/(p-1)) := by
    simpa only [SmallRowRayCell.dual,Rat.cast_one] using
      (RatInterval.contains_add (RatInterval.point_contains (1:ℚ)) (RatInterval.contains_reciprocal hS' hS))
  have hT := signedPowerInterval_sound hp' hS hS' ht lineValid
  have hZ := signedPowerInterval_sound hp' hS hS' hz hTotalSigned
  have hError := RatInterval.contains_sub hZ
    (RatInterval.contains_scale (RatInterval.contains_add (RatInterval.point_contains (1:ℚ)) hT) (112769/100000))
  change (c.fastError line w).Contains _ at hError
  have hF := PowerRangeWitness.sound hErrorPower hQ (RatInterval.contains_absolute hError) hQ'
  have htPow := unsignedPowerFromSigned_sound hp' ht hT
  have hzPow := unsignedPowerFromSigned_sound hp' hz hZ
  let fixed := if c.second then c.wz else c.wy
  let varying := if c.second then c.wy else c.wz
  have hBudget := RatInterval.contains_add
    (RatInterval.contains_add (RatInterval.point_contains fixed) (RatInterval.contains_scale htPow varying))
    (RatInterval.contains_scale hzPow c.ww)
  change (c.fastBudget line w).Contains _ at hBudget
  have hCheck : (w.errorPower.result.hi:ℝ)≤(c.fastBudget line w).lo := by exact_mod_cast check
  have H := hF.2.trans (hCheck.trans hBudget.1)
  have hOne : signedNormPower p 1=1 := by rw [signedNormPower_of_nonneg hp' (by norm_num),Real.one_rpow]
  by_cases h : c.second <;>
    simp [SmallRowMomentBound,z,h,fixed,varying,hOne,add_comm] at H ⊢ <;> exact H

inductive SmallRowFastTree where
  | leaf (line : PowerRangeWitness) (witnesses : Fin 3 → SmallRowFastWitness)
  | split (left right : SmallRowFastTree)

def SmallRowFastTree.check (D : SmallRowTriangleParameters) (second : Bool) :
    SmallRowFastTree → RatInterval → Bool
  | .leaf line data,I => decide
      (SignedPowerValid line I ((D.cell I second 0).slope) ∧
        ∀ i : Fin 3,(D.cell I second i).FastValid line (data i))
  | .split left right,I =>
      left.check D second (smallRowRayHalf I false) && right.check D second (smallRowRayHalf I true)

theorem SmallRowFastTree.check_split {D : SmallRowTriangleParameters} {second : Bool} {I : RatInterval}
    {left right : SmallRowFastTree}
    (hL : left.check D second (smallRowRayHalf I false)=true)
    (hR : right.check D second (smallRowRayHalf I true)=true) :
    (SmallRowFastTree.split left right).check D second I=true :=
  Bool.and_eq_true_iff.mpr ⟨hL,hR⟩

private theorem small_row_ray_half_covers {I : RatInterval} {t : ℝ} (h : I.Contains t) :
    (smallRowRayHalf I false).Contains t ∨ (smallRowRayHalf I true).Contains t := by
  rcases le_or_gt t (((I.lo+I.hi)/2:ℚ):ℝ) with hM | hM
  · exact Or.inl ⟨h.1,hM⟩
  · exact Or.inr ⟨hM.le,h.2⟩

theorem SmallRowFastTree.sound (D : SmallRowTriangleParameters) (second : Bool) (tree : SmallRowFastTree)
    {I : RatInterval} {p t : ℝ} (checked : tree.check D second I=true)
    (hp : D.exponents.Contains p) (ht : I.Contains t) (i : Fin 3) :
    if second then
      SmallRowMomentBound p (1+1/(p-1)) (112769/100000) D.wy D.wz D.ww t 1 (D.triangle.a i*t+D.triangle.b i)
    else
      SmallRowMomentBound p (1+1/(p-1)) (112769/100000) D.wy D.wz D.ww 1 t (D.triangle.a i+D.triangle.b i*t) := by
  induction tree generalizing I with
  | leaf line data =>
    have H : SignedPowerValid line I ((D.cell I second 0).slope) ∧
        ∀ j : Fin 3,(D.cell I second j).FastValid line (data j) := of_decide_eq_true checked
    exact SmallRowRayCell.fastSound (H.2 i) H.1 hp ht
  | split left right ihL ihR =>
    have h := Bool.and_eq_true_iff.mp checked
    rcases small_row_ray_half_covers ht with L | R
    · exact ihL h.1 L
    · exact ihR h.2 R

theorem small_row_triangle_of_fast_trees {D : SmallRowTriangleParameters} (first second : SmallRowFastTree)
    (firstChecked : first.check D false smallRowRayRoot=true)
    (secondChecked : second.check D true smallRowRayRoot=true) (hw : D.ww≤1)
    {p a b : ℝ} (hp : D.exponents.Contains p) (hp' : 2<p) (hAB : D.triangle.Contains a b) (u v : ℝ) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000) D.wy D.wz D.ww u v (a*u+b*v) := by
  have hp₁ : 0<p-1 := by linarith only [hp']
  have qOne : (1:ℝ)≤1+1/(p-1) := le_add_of_nonneg_right (one_div_nonneg.mpr hp₁.le)
  have hConj : (p-1)*(1+1/(p-1))=p := by
    field_simp [show p-1≠0 by linarith only [hp']]
    ring
  have bound (i : Fin 3) : SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      D.wy D.wz D.ww u v ((D.triangle.a i:ℝ)*u+D.triangle.b i*v) := by
    apply small_row_moment_of_unit_rays hp' (zero_lt_one.trans_le qOne) hConj
    · intro t ht
      have ht' : smallRowRayRoot.Contains t := by simpa [smallRowRayRoot,RatInterval.Contains,abs_le] using ht
      exact first.sound D false firstChecked hp ht' i
    · intro t ht
      have ht' : smallRowRayRoot.Contains t := by simpa [smallRowRayRoot,RatInterval.Contains,abs_le] using ht
      exact second.sound D true secondChecked hp ht' i
  obtain ⟨lo,hi,low,high⟩ := NormRatioTriangle.projected_endpoints hAB u v
  exact small_row_moment_of_bracket hp' qOne hConj (by exact_mod_cast hw) low high (bound lo) (bound hi)


end HlawkaSchatten.DiagonalConstruction
end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB5T20Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)]⟩,(8100818273129/8000000000000:ℚ),(3789914273129/8000000000000:ℚ),(-86179/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1851535555624,1866049292571), powerIntervalFromScaled (31885837/160609200:ℚ) (304303669934,309263677616)⟩,⟨powerIntervalFromScaled (15215183496587231/500000000000000000:ℚ) (59960973292,60413582896), powerIntervalFromScaled (177126246893024853/250000000000000000:ℚ) (6035801711360,6040282112224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (994636483669,1005321169876), powerIntervalFromScaled (723704047/6424368000:ℚ) (89482493312,91457804305)⟩,⟨powerIntervalFromScaled (4474124665487231/500000000000000000:ℚ) (9978335733,10080188830), powerIntervalFromScaled (155608043825649853/250000000000000000:ℚ) (4992532351128,4997631987670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (3978399/2141456000:ℚ) (12619385,13438422)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (140986125754924853/250000000000000000:ℚ) (4320483518888,4325815769846)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (304303669934,309263677616), powerIntervalFromScaled (12240313/200761500:ℚ) (23759763731,24433798994)⟩,⟨powerIntervalFromScaled (517711420162394543/1000000000000000000:ℚ) (3811582295789,3816989458216), powerIntervalFromScaled (453144331101563229/500000000000000000:ℚ) (8657460570255,8659295113687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (723704047/6424368000:ℚ) (89482493312,91457804305), powerIntervalFromScaled (379754819/3212184000:ℚ) (99320344878,101463815596)⟩,⟨powerIntervalFromScaled (510008418502194543/1000000000000000000:ℚ) (3728780404415,3734190640028), powerIntervalFromScaled (442254037436013229/500000000000000000:ℚ) (8354336086654,8356544118493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/2141456000:ℚ) (12619385,13438422), powerIntervalFromScaled (747574441/3212184000:ℚ) (428948057345,435247379465)⟩,⟨powerIntervalFromScaled (476630062115294543/1000000000000000000:ℚ) (3376745854301,3382138221862), powerIntervalFromScaled (437680516251513229/500000000000000000:ℚ) (8228061701686,8230420589001)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB5T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (23759763731,24433798994), powerIntervalFromScaled (306312941/1606092000:ℚ) (279031375955,283693308014)⟩,⟨powerIntervalFromScaled (845237885652981199/1000000000000000000:ℚ) (7816560221860,7819390739211), powerIntervalFromScaled (49488236362301061/50000000000000000:ℚ) (9850398952600,9850617174305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (99320344878,101463815596), powerIntervalFromScaled (3002232961/12848736000:ℚ) (432654677110,438990945889)⟩,⟨powerIntervalFromScaled (829708121865481199/1000000000000000000:ℚ) (7607048720738,7610107246179), powerIntervalFromScaled (49110433456566061/50000000000000000:ℚ) (9740418260755,9740794786361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (428948057345,435247379465), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1023911446719,1034771638126)⟩,⟨powerIntervalFromScaled (770130052641781199/1000000000000000000:ℚ) (6820295223678,6824132291018), powerIntervalFromScaled (47462294894231061/50000000000000000:ℚ) (9265251396832,9266290651644)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (279031375955,283693308014), powerIntervalFromScaled (821016319/3212184000:ℚ) (525183375173,532396824168)⟩,⟨powerIntervalFromScaled (937564972583906601/1000000000000000000:ℚ) (9098687661303,9099950852540), powerIntervalFromScaled (40334467700099221/40000000000000000:ℚ) (10122564887261,10122746391607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (432654677110,438990945889), powerIntervalFromScaled (7487679607/25697472000:ℚ) (696990404314,705638439001)⟩,⟨powerIntervalFromScaled (920240811100606601/1000000000000000000:ℚ) (8853428508767,8855013267344), powerIntervalFromScaled (39719974495479221/40000000000000000:ℚ) (9897599713208,9897749441264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1023911446719,1034771638126), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1426107017662,1439024140029)⟩,⟨powerIntervalFromScaled (846902240997806601/1000000000000000000:ℚ) (7839120977060,7841926446230), powerIntervalFromScaled (37354947417043221/40000000000000000:ℚ) (9046251703567,9047584469871)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (525183375173,532396824168), powerIntervalFromScaled (74016923/256974720:ℚ) (679816577345,688331024284)⟩,⟨powerIntervalFromScaled (120795263308820243/125000000000000000:ℚ) (9511044498767,9511745291619), powerIntervalFromScaled (501177598327187381/500000000000000000:ℚ) (10034474431530,10034525261494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7487679607/25697472000:ℚ) (696990404314,705638439001), powerIntervalFromScaled (968151347/3023232000:ℚ) (854710503389,864498657492)⟩,⟨powerIntervalFromScaled (118593167893720243/125000000000000000:ℚ) (9258094102462,9259143070828), powerIntervalFromScaled (492587246870137381/500000000000000000:ℚ) (9783539983304,9783854656475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1426107017662,1439024140029), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1654193797020,1668030715468)⟩,⟨powerIntervalFromScaled (108549017169020243/125000000000000000:ℚ) (8132267241467,8134738675596), powerIntervalFromScaled (456131416202737381/500000000000000000:ℚ) (8741201570796,8742930164419)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/256974720:ℚ) (679816577345,688331024284), powerIntervalFromScaled (257351689/803046000:ℚ) (856049849557,865847065292)⟩,⟨powerIntervalFromScaled (7738874073203087/8000000000000000:ℚ) (9525426729821,9526107426970), powerIntervalFromScaled (250812109156120163/250000000000000000:ℚ) (10047559139313,10047629307436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (968151347/3023232000:ℚ) (854710503389,864498657492), powerIntervalFromScaled (747574441/2141456000:ℚ) (1029821192526,1040716336682)⟩,⟨powerIntervalFromScaled (7598978656091087/8000000000000000:ℚ) (9274211079342,9275238163043), powerIntervalFromScaled (246439761005020163/250000000000000000:ℚ) (9792046205994,9792348645131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1654193797020,1668030715468), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1900543674528,1915209920298)⟩,⟨powerIntervalFromScaled (6899383789198287/8000000000000000:ℚ) (8050498806299,8053064998636), powerIntervalFromScaled (226452678664245163/250000000000000000:ℚ) (8650772158004,8652615112548)⟩⟩])))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB5T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (856049849557,865847065292), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1054255770904,1065293765056)⟩,⟨powerIntervalFromScaled (240978141735328061/250000000000000000:ℚ) (9475743364138,9476493346399), powerIntervalFromScaled (499885826082000999/500000000000000000:ℚ) (9996654616351,9996659532322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (1029821192526,1040716336682), powerIntervalFromScaled (19425000269/51394944000:ℚ) (1222564481753,1234517833596)⟩,⟨powerIntervalFromScaled (236747540021828061/250000000000000000:ℚ) (9233011101386,9234094047118), powerIntervalFromScaled (491197258933550999/500000000000000000:ℚ) (9743118639356,9743491299834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1900543674528,1915209920298), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2165345536360,2180737902593)⟩,⟨powerIntervalFromScaled (213092038296903061/250000000000000000:ℚ) (7913357810614,7916080186596), powerIntervalFromScaled (447661134833450999/500000000000000000:ℚ) (8504410561318,8506435664234)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1054255770904,1065293765056), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1274776387649,1286991029322)⟩,⟨powerIntervalFromScaled (478014766514892959/500000000000000000:ℚ) (9362421644712,9363328224115), powerIntervalFromScaled (123991802282233599/125000000000000000:ℚ) (9882051822356,9882224148727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19425000269/51394944000:ℚ) (1222564481753,1234517833596), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1433166087125,1446114089805)⟩,⟨powerIntervalFromScaled (470058613490742959/500000000000000000:ℚ) (9134999493092,9136214243603), powerIntervalFromScaled (121887943396621099/125000000000000000:ℚ) (9637359407523,9637882620178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2165345536360,2180737902593), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2448778625851,2464781713557)⟩,⟨powerIntervalFromScaled (419125232303142959/500000000000000000:ℚ) (7722069590022,7725003974150), powerIntervalFromScaled (110103180214033599/125000000000000000:ℚ) (8303424143767,8305693337773)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1274776387649,1286991029322), powerIntervalFromScaled (144618763/321218400:ℚ) (1784006089005,1798299775478)⟩,⟨powerIntervalFromScaled (458509013662879441/500000000000000000:ℚ) (8808038613196,8809681798475), powerIntervalFromScaled (790063282777973/800000000000000:ℚ) (9818546258241,9818810514328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1433166087125,1446114089805), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1908778570145,1923469862076)⟩,⟨powerIntervalFromScaled (452250509332979441/500000000000000000:ℚ) (8632452645282,8634318598915), powerIntervalFromScaled (777392106819893/800000000000000:ℚ) (9588695053039,9589286970113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2448778625851,2464781713557), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3072213194696,3089045181307)⟩,⟨powerIntervalFromScaled (393971743371429441/500000000000000000:ℚ) (7052664781548,7056285120228), powerIntervalFromScaled (696143103721813/800000000000000:ℚ) (8156793847459,8159236622809)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1784006089005,1798299775478), powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364)⟩,⟨powerIntervalFromScaled (804820364500483307/1000000000000000000:ℚ) (7275083906537,7278486260672), powerIntervalFromScaled (474644695549862769/500000000000000000:ℚ) (9265873377251,9266911787556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1908778570145,1923469862076), powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364)⟩,⟨powerIntervalFromScaled (804820364500483307/1000000000000000000:ℚ) (7275083906537,7278486260672), powerIntervalFromScaled (468406071492862769/500000000000000000:ℚ) (9087985658878,9089263086260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3072213194696,3089045181307), powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918)⟩,⟨powerIntervalFromScaled (658161222245083307/1000000000000000000:ℚ) (5417958596619,5422840987078), powerIntervalFromScaled (410234340265312769/500000000000000000:ℚ) (7483260233256,7486449508925)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB5T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB5T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T20Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364), powerIntervalFromScaled (674132563/803046000:ℚ) (6852523696021,6864525097303)⟩,⟨powerIntervalFromScaled (4412374902697/10000000000000:ℚ) (3015808473883,3021126357067), powerIntervalFromScaled (219162799575971939/250000000000000000:ℚ) (8245835356594,8248173181393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364), powerIntervalFromScaled (306420629/377904000:ℚ) (6357741465668,6371086455143)⟩,⟨powerIntervalFromScaled (4905813544857/10000000000000:ℚ) (3522538161803,3527944169339), powerIntervalFromScaled (219162799575971939/250000000000000000:ℚ) (8245835356594,8248173181393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8457094479210,8463658298202)⟩,⟨powerIntervalFromScaled (1406620850899/5000000000000:ℚ) (1559639685616,1563904786238), powerIntervalFromScaled (182492453109071939/250000000000000000:ℚ) (6305590807196,6309865937833)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6852523696021,6864525097303), powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (696520413943518801/1000000000000000000:ℚ) (5886807383800,5891393605251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6357741465668,6371086455143), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10918443037618,10922906204930)⟩,⟨powerIntervalFromScaled (22964821287004837/250000000000000000:ℚ) (302590102081,304149734492), powerIntervalFromScaled (745998636978818801/1000000000000000000:ℚ) (6509481871617,6513590582220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8457094479210,8463658298202), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (536063335624618801/1000000000000000000:ℚ) (4011161114641,4016550112244)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB5T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181), powerIntervalFromScaled (1090913437/803046000:ℚ) (19322228600814,19381514685692)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (279066881505363229/500000000000000000:ℚ) (4255417282714,4260764254126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10918443037618,10922906204930), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16791106951134,16831631268863)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (643380896176405457/1000000000000000000:ℚ) (5240631044203,5245610183445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20208274944144,20274507266056)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (323716510523563229/500000000000000000:ℚ) (5289060018218,5294013597441)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19322228600814,19381514685692), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23508990603830,23602643789841)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (156696109324774853/250000000000000000:ℚ) (5043761925308,5048838135407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16791106951134,16831631268863), powerIntervalFromScaled (5944789937/4282912000:ℚ) (20237381945579,20303845588595)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (74226154293624853/250000000000000000:ℚ) (1687805936762,1692225100461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20208274944144,20274507266056), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23997807552675,24095714350581)⟩,⟨powerIntervalFromScaled (9374240243477127/200000000000000000:ℚ) (112907519649,113654026473), powerIntervalFromScaled (169022873343274853/250000000000000000:ℚ) (5635575198223,5640327234077)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23508990603830,23602643789841), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (47759530191387231/500000000000000000:ℚ) (320415352503,322039768226), powerIntervalFromScaled (854498872757472417/1000000000000000000:ℚ) (7942356893562,7945046532680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (20237381945579,20303845588595), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24029716287685,24127902385276)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (439963222360072417/1000000000000000000:ℚ) (3003056651210,3008370783661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23997807552675,24095714350581), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (72200377633637231/500000000000000000:ℚ) (587045200010,589496531325), powerIntervalFromScaled (854498872757472417/1000000000000000000:ℚ) (7942356893562,7945046532680)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB5T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T20Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T20Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1851535555624,1866049292571), powerIntervalFromScaled (322836769/535364000:ℚ) (3353675734376,3370681599604)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (168534079980312769/500000000000000000:ℚ) (2032598301239,2037363546561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (994636483669,1005321169876), powerIntervalFromScaled (49037531/100380750:ℚ) (2128025483747,2143325065214)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (105609102487024853/250000000000000000:ℚ) (2829416302897,2834671293753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1401547611763,1414356026348)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (120117697441299853/250000000000000000:ℚ) (3416686444854,3422083452823)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3353675734376,3370681599604), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4285655930988,4302500454455)⟩,⟨powerIntervalFromScaled (89904754616294543/1000000000000000000:ℚ) (293204035734,294728938813), powerIntervalFromScaled (383729760851180397/1000000000000000000:ℚ) (2457813715713,2462888143853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2128025483747,2143325065214), powerIntervalFromScaled (120138137/214145600:ℚ) (2869319785527,2885952878221)⟩,⟨powerIntervalFromScaled (231559512239694543/1000000000000000000:ℚ) (1172618848757,1176318569743), powerIntervalFromScaled (506294785914080397/1000000000000000000:ℚ) (3689068246670,3694479001012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1401547611763,1414356026348), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2136775328574,2152096934480)⟩,⟨powerIntervalFromScaled (304945106613794543/1000000000000000000:ℚ) (1755192564563,1759686913384), powerIntervalFromScaled (578942573112480397/1000000000000000000:ℚ) (4489866085470,4495153315942)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4285655930988,4302500454455), powerIntervalFromScaled (120138137/160609200:ℚ) (5341295730234,5356825747006)⟩,⟨powerIntervalFromScaled (18148983917581787/100000000000000000:ℚ) (820601795126,823622852016), powerIntervalFromScaled (223398350671363229/500000000000000000:ℚ) (3071640631143,3076974007488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/214145600:ℚ) (2869319785527,2885952878221), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3730645791026,3747714491036)⟩,⟨powerIntervalFromScaled (34240096477281787/100000000000000000:ℚ) (2079886430044,2084692071791), powerIntervalFromScaled (294215157944413229/500000000000000000:ℚ) (4598079259428,4603332789307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2136775328574,2152096934480), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3040365870688,3057170854360)⟩,⟨powerIntervalFromScaled (41145532844041787/100000000000000000:ℚ) (2722311990217,2727522746622), powerIntervalFromScaled (330842380792063229/500000000000000000:ℚ) (5460508097171,5465365993946)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB5T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5341295730234,5356825747006), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5916130971350,5930525266141)⟩,⟨powerIntervalFromScaled (280554689840281199/1000000000000000000:ℚ) (1553393564843,1557650771130), powerIntervalFromScaled (101113930629236877/250000000000000000:ℚ) (2654729523042,2659909194224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3730645791026,3747714491036), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4207067789443,4223965336603)⟩,⟨powerIntervalFromScaled (451210682794081199/1000000000000000000:ℚ) (3116201939716,3121546609687), powerIntervalFromScaled (141380179109436877/250000000000000000:ℚ) (4338187264332,4343515259933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3040365870688,3057170854360), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3556717884004,3573780654388)⟩,⟨powerIntervalFromScaled (516229151015581199/1000000000000000000:ℚ) (3795604116014,3801012079114), powerIntervalFromScaled (158637177117886877/250000000000000000:ℚ) (5135564685766,5140597008800)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5916130971350,5930525266141), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6215408562940,6229107712301)⟩,⟨powerIntervalFromScaled (78526189177699551/250000000000000000:ℚ) (1832971372818,1837547777238), powerIntervalFromScaled (74988860406507413/200000000000000000:ℚ) (2375810305575,2380834165241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4207067789443,4223965336603), powerIntervalFromScaled (8838385661/12848736000:ℚ) (4456840489900,4473546599049)⟩,⟨powerIntervalFromScaled (122415217008999551/250000000000000000:ℚ) (3512858848401,3518264229366), powerIntervalFromScaled (109170124044647413/200000000000000000:ℚ) (4118912404547,4124285480721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3556717884004,3573780654388), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3831259529104,3848314403476)⟩,⟨powerIntervalFromScaled (138046021898324551/250000000000000000:ℚ) (4189120998414,4194481464764), powerIntervalFromScaled (122177122153427413/200000000000000000:ℚ) (4857427851341,4862585543995)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6215408562940,6229107712301), powerIntervalFromScaled (878544601/1070728000:ℚ) (6522631649479,6535547973503)⟩,⟨powerIntervalFromScaled (155772292036737971/500000000000000000:ℚ) (1811124095522,1815677950858), powerIntervalFromScaled (18529992366256061/50000000000000000:ℚ) (2335586969137,2340584511609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8838385661/12848736000:ℚ) (4456840489900,4473546599049), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4714365312547,4730806252386)⟩,⟨powerIntervalFromScaled (246009378092587971/500000000000000000:ℚ) (3537669961629,3543076870404), powerIntervalFromScaled (27322832731456061/50000000000000000:ℚ) (4125614185369,4130986133321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3831259529104,3848314403476), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4116792711685,4133742777040)⟩,⟨powerIntervalFromScaled (275862551859887971/500000000000000000:ℚ) (4184020359666,4189381800714), powerIntervalFromScaled (30450737535436061/50000000000000000:ℚ) (4835648232834,4840814771719)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB5T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6522631649479,6535547973503), powerIntervalFromScaled (431016251/513949440:ℚ) (6837828679464,6849872422974)⟩,⟨powerIntervalFromScaled (305817412703306601/1000000000000000000:ℚ) (1762553495908,1767055824225), powerIntervalFromScaled (363102469031519341/1000000000000000000:ℚ) (2266687353645,2271637439550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4714365312547,4730806252386), powerIntervalFromScaled (3101375929/4282912000:ℚ) (4979674584637,4995774311289)⟩,⟨powerIntervalFromScaled (491227223871806601/1000000000000000000:ℚ) (3529334803563,3534741227697), powerIntervalFromScaled (543929102724719341/1000000000000000000:ℚ) (4097686349897,4103062893538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4116792711685,4133742777040), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4413376121427,4430120302545)⟩,⟨powerIntervalFromScaled (547792624746206601/1000000000000000000:ℚ) (4140400109491,4145769511735), powerIntervalFromScaled (603686362810919341/1000000000000000000:ℚ) (4773788381378,4778979257743)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6837828679464,6849872422974), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7161027578273,7172106943261)⟩,⟨powerIntervalFromScaled (296949067497431053/1000000000000000000:ℚ) (1688176163426,1692595750870), powerIntervalFromScaled (14099278486063221/40000000000000000:ℚ) (2170215676007,2175094116161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/4282912000:ℚ) (4979674584637,4995774311289), powerIntervalFromScaled (190739977/256974720:ℚ) (5252799943536,5268480142357)⟩,⟨powerIntervalFromScaled (487311747587831053/1000000000000000000:ℚ) (3488195192153,3493598799111), powerIntervalFromScaled (21531894865371221/40000000000000000:ℚ) (4035676383463,4041062128400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4413376121427,4430120302545), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4721066855484,4737500010495)⟩,⟨powerIntervalFromScaled (540409760774031053/1000000000000000000:ℚ) (4058900327497,4064282789222), powerIntervalFromScaled (23797088718211221/40000000000000000:ℚ) (4672650497321,4677878620470)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7161027578273,7172106943261), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7492255768786,7502276945683)⟩,⟨powerIntervalFromScaled (35620939291332743/125000000000000000:ℚ) (1589321644779,1593623759182), powerIntervalFromScaled (169385388172187381/500000000000000000:ℚ) (2047658549901,2052436834465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5252799943536,5268480142357), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5533772368183,5548952493819)⟩,⟨powerIntervalFromScaled (60037494939632743/125000000000000000:ℚ) (3414906776463,3420303592334), powerIntervalFromScaled (264796769909037381/500000000000000000:ℚ) (3940432793247,3945829936249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4721066855484,4737500010495), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5039920510201,5055933521105)⟩,⟨powerIntervalFromScaled (66200232098557743/125000000000000000:ℚ) (3940523458333,3945920592081), powerIntervalFromScaled (291383424311637381/500000000000000000:ℚ) (4533385699206,4538659832003)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7492255768786,7502276945683), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7831540190780,7840407388607)⟩,⟨powerIntervalFromScaled (2159225814551087/8000000000000000:ℚ) (1467755423750,1471900601239), powerIntervalFromScaled (80501129370095163/250000000000000000:ℚ) (1900905611505,1905549704782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5533772368183,5548952493819), powerIntervalFromScaled (1557/2000:ℚ) (5822622208384,5837219523193)⟩,⟨powerIntervalFromScaled (3761776106882287/8000000000000000:ℚ) (3310440048077,3315823174675), powerIntervalFromScaled (129463214385170163/250000000000000000:ℚ) (3813108038970,3818515119786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5039920510201,5055933521105), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5369991264922,5385471123467)⟩,⟨powerIntervalFromScaled (4123174826663087/8000000000000000:ℚ) (3786641676265,3792050045227), powerIntervalFromScaled (141809510834720163/250000000000000000:ℚ) (4357502111394,4362825343314)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB5T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7831540190780,7840407388607), powerIntervalFromScaled (397992053/428291200:ℚ) (8534383181327,8540647266983)⟩,⟨powerIntervalFromScaled (54094304187153061/250000000000000000:ℚ) (1061714113995,1065219456779), powerIntervalFromScaled (39275747033783599/125000000000000000:ℚ) (1833836839292,1838414129061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5822622208384,5837219523193), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6424072551192,6437247445293)⟩,⟨powerIntervalFromScaled (106679299729403061/250000000000000000:ℚ) (2871523066006,2876793801869), powerIntervalFromScaled (64387221813733599/125000000000000000:ℚ) (3783422745867,3788831252992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5369991264922,5385471123467), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6063994161309,6078053533449)⟩,⟨powerIntervalFromScaled (115659147525503061/250000000000000000:ℚ) (3232493368818,3237863132581), powerIntervalFromScaled (70045108607008599/125000000000000000:ℚ) (4280318429554,4285659938850)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8534383181327,8540647266983), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9269763074522,9273017816369)⟩,⟨powerIntervalFromScaled (84773111618329441/500000000000000000:ℚ) (742706933285,745550497676), powerIntervalFromScaled (209294739283733/800000000000000:ℚ) (1402220730898,1406275231766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6424072551192,6437247445293), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7057382182755,7068778293676)⟩,⟨powerIntervalFromScaled (194985087752979441/500000000000000000:ℚ) (2516595627029,2521703819828), powerIntervalFromScaled (378119589694533/800000000000000:ℚ) (3335508644151,3340895491951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6063994161309,6078053533449), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6803483406951,6815625543848)⟩,⟨powerIntervalFromScaled (207642725244379441/500000000000000000:ℚ) (2759520091879,2764746905535), powerIntervalFromScaled (406925860885173/800000000000000:ℚ) (3714316723381,3719727220242)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9269763074522,9273017816369), powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723)⟩,⟨powerIntervalFromScaled (30898609964583307/1000000000000000000:ℚ) (61317573723,61778392094), powerIntervalFromScaled (100356846274012769/500000000000000000:ℚ) (951029985896,954324300383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7057382182755,7068778293676), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (272074580149683307/1000000000000000000:ℚ) (1485087828382,1489256259562), powerIntervalFromScaled (210975890862362769/500000000000000000:ℚ) (2824661851657,2829915007042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6803483406951,6815625543848), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (272074580149683307/1000000000000000000:ℚ) (1485087828382,1489256259562), powerIntervalFromScaled (223670829652562769/500000000000000000:ℚ) (3077131216985,3082466035923)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T20Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14351958422744,14376096752234)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1549598376117/5000000000000:ℚ) (1797301120759,1801840509104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (429021187/401523000:ℚ) (11530599083563,11538239654277)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12205041333516,12216358322753)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB5T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14351958422744,14376096752234), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15314122813592,15344509812862)⟩,⟨powerIntervalFromScaled (26876381396670243/125000000000000000:ℚ) (1051907194375,1055394552902), powerIntervalFromScaled (87575268911295163/250000000000000000:ℚ) (2150570988991,2155434075732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11530599083563,11538239654277), powerIntervalFromScaled (473147337/428291200:ℚ) (12388053871248,12400398953118)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (8390610343092257/125000000000000000:ℚ) (191094407490,192209154310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12205041333516,12216358322753), powerIntervalFromScaled (1172335571/1027898880:ℚ) (13266865670399,13284320573993)⟩,⟨powerIntervalFromScaled (39917781320243/125000000000000000:ℚ) (75566465,76887646), powerIntervalFromScaled (36070537939570163/250000000000000000:ℚ) (586338900779,588788324566)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15314122813592,15344509812862), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16309754132956,16346905110848)⟩,⟨powerIntervalFromScaled (266836936359906601/1000000000000000000:ℚ) (1443389676929,1447501654372), powerIntervalFromScaled (16623013647311221/40000000000000000:ℚ) (2762342785231,2767570786797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (473147337/428291200:ℚ) (12388053871248,12400398953118), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13278484064803,13296008388385)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4419426757459221/40000000000000000:ℚ) (396581062951,398466703738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1172335571/1027898880:ℚ) (13266865670399,13284320573993), powerIntervalFromScaled (894817157/755808000:ℚ) (14376198439807,14400490567843)⟩,⟨powerIntervalFromScaled (62111222040606601/1000000000000000000:ℚ) (170550826936,171574410657), powerIntervalFromScaled (8837355475291221/40000000000000000:ℚ) (1094631822385,1098196562515)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB5T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16309754132956,16346905110848), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16820166098999,16860896151956)⟩,⟨powerIntervalFromScaled (170347397359687971/500000000000000000:ℚ) (2064719592402,2069512451726), powerIntervalFromScaled (21142515940736061/50000000000000000:ℚ) (2833478970244,2838735520196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13278484064803,13296008388385), powerIntervalFromScaled (4964344433/4282912000:ℚ) (13736115140221,13756411232821)⟩,⟨powerIntervalFromScaled (18783893952037971/500000000000000000:ℚ) (81646800201,82225787507), powerIntervalFromScaled (5620091345061061/50000000000000000:ℚ) (406698538627,408617156108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14376198439807,14400490567843), powerIntervalFromScaled (61962960739/51394944000:ℚ) (14948764242131,14976744135016)⟩,⟨powerIntervalFromScaled (73669612702237971/500000000000000000:ℚ) (604630043361,607128466814), powerIntervalFromScaled (11721755856036061/50000000000000000:ℚ) (1194015471638,1197750868954)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16820166098999,16860896151956), powerIntervalFromScaled (331943657/256974720:ℚ) (17338999792955,17383442330076)⟩,⟨powerIntervalFromScaled (90913034460199551/250000000000000000:ℚ) (2271716432347,2276670085266), powerIntervalFromScaled (89904326435027413/200000000000000000:ℚ) (3099126083647,3104466537353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/4282912000:ℚ) (13736115140221,13756411232821), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14202049766016,14225241221575)⟩,⟨powerIntervalFromScaled (13811760490749551/250000000000000000:ℚ) (143660206310,144558852453), powerIntervalFromScaled (26740304265007413/200000000000000000:ℚ) (524430738511,526707913916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61962960739/51394944000:ℚ) (14948764242131,14976744135016), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15533306613768,15565157319557)⟩,⟨powerIntervalFromScaled (44127988038499551/250000000000000000:ℚ) (787837227562,790785016809), powerIntervalFromScaled (53538626224647413/200000000000000000:ℚ) (1450180244532,1454301535012)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB5T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17338999792955,17383442330076), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17866273084266,17914563009248)⟩,⟨powerIntervalFromScaled (385046464709239571/1000000000000000000:ℚ) (2470179734236,2475261435563), powerIntervalFromScaled (118665399116286877/250000000000000000:ℚ) (3356333210859,3361722939197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14202049766016,14225241221575), powerIntervalFromScaled (614351017/513949440:ℚ) (14676307290106,14702519301227)⟩,⟨powerIntervalFromScaled (71351462015339571/1000000000000000000:ℚ) (208978635244,210170072821), powerIntervalFromScaled (38364306415761877/250000000000000000:ℚ) (641766146258,644361569254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15533306613768,15565157319557), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16129857649973,16165764882733)⟩,⟨powerIntervalFromScaled (204477146790539571/1000000000000000000:ℚ) (977269713992,980615694449), powerIntervalFromScaled (74945445953411877/250000000000000000:ℚ) (1711822929059,1716269335176)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (31/64:ℚ) (2089260121866,2104460107868)⟩ ![
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17866273084266,17914563009248), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18133080105046,18183344775788)⟩,⟨powerIntervalFromScaled (105404861630608377/250000000000000000:ℚ) (2821402940561,2826654831039), powerIntervalFromScaled (471150354961741439/1000000000000000000:ℚ) (3320019969773,3325404551251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (614351017/513949440:ℚ) (14676307290106,14702519301227), powerIntervalFromScaled (30950421913/25697472000:ℚ) (14916563116254,14944332847137)⟩,⟨powerIntervalFromScaled (25655716776608377/250000000000000000:ℚ) (355924348898,357673531839), powerIntervalFromScaled (147249162096641439/1000000000000000000:ℚ) (604088629238,606585614146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16129857649973,16165764882733), powerIntervalFromScaled (129502891793/102789888000:ℚ) (16432646315691,16470652278591)⟩,⟨powerIntervalFromScaled (61994475773283377/250000000000000000:ℚ) (1296416659924,1300315153387), powerIntervalFromScaled (299881105242041439/1000000000000000000:ℚ) (1712653931136,1717101270943)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2089260121866,2104460107868), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18133080105046,18183344775788), powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606)⟩,⟨powerIntervalFromScaled (431535226958981199/1000000000000000000:ℚ) (2919149731097,2924437182590), powerIntervalFromScaled (241066978988946523/500000000000000000:ℚ) (3434028304206,3439427112845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30950421913/25697472000:ℚ) (14916563116254,14944332847137), powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181)⟩,⟨powerIntervalFromScaled (109883528079781199/1000000000000000000:ℚ) (393418458413,395293713441), powerIntervalFromScaled (77766420117696523/500000000000000000:ℚ) (654523744828,657151750361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129502891793/102789888000:ℚ) (16432646315691,16470652278591), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214)⟩,⟨powerIntervalFromScaled (261491848023481199/1000000000000000000:ℚ) (1401226876129,1405279967678), powerIntervalFromScaled (157283166319346523/500000000000000000:ℚ) (1836919078506,1841499516443)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB5T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB5T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB5T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB5T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (33/64:ℚ) (2391340209053,2407232436253)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18673045835602,18727363019334)⟩,⟨powerIntervalFromScaled (441049168446185443/1000000000000000000:ℚ) (3013922824323,3019240157877), powerIntervalFromScaled (246359298187463229/500000000000000000:ℚ) (3545044761291,3550452074798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181), powerIntervalFromScaled (31416164039/25697472000:ℚ) (15403340716749,15434321751202)⟩,⟨powerIntervalFromScaled (116739486280185443/1000000000000000000:ℚ) (429898155225,431891002397), powerIntervalFromScaled (81707234780863229/500000000000000000:ℚ) (703686334583,706436534582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214), powerIntervalFromScaled (131733679919/102789888000:ℚ) (17047269484017,17089615470262)⟩,⟨powerIntervalFromScaled (274693702108985443/1000000000000000000:ℚ) (1506080199898,1510276396778), powerIntervalFromScaled (164471920733863229/500000000000000000:ℚ) (1961224137388,1965925333207)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2391340209053,2407232436253), powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209)⟩ ![
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18673045835602,18727363019334), powerIntervalFromScaled (1017399767/755808000:ℚ) (18946208882749,19002604198124)⟩,⟨powerIntervalFromScaled (450158649841120279/1000000000000000000:ℚ) (3105562665335,3110904724523), powerIntervalFromScaled (502901375777702243/1000000000000000000:ℚ) (3652898671877,3658309352117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31416164039/25697472000:ℚ) (15403340716749,15434321751202), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15649867174003,15682502181131)⟩,⟨powerIntervalFromScaled (123188137955820279/1000000000000000000:ℚ) (465133561640,467235647620), powerIntervalFromScaled (170891174078402243/1000000000000000000:ℚ) (751354764105,754218605541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131733679919/102789888000:ℚ) (17047269484017,17089615470262), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17359111718027,17403699643349)⟩,⟨powerIntervalFromScaled (287581014682620279/1000000000000000000:ℚ) (1610722685321,1615050980085), powerIntervalFromScaled (343010920300202243/1000000000000000000:ℚ) (2085317116538,2090127295583)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209), powerIntervalFromScaled (35/64:ℚ) (2715427625452,2731865737151)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (18946208882749,19002604198124), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19221494921917,19280003193824)⟩,⟨powerIntervalFromScaled (458861120962118881/1000000000000000000:ℚ) (3193917610905,3199279743436), powerIntervalFromScaled (128169870396346557/250000000000000000:ℚ) (3757427054759,3762836529874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15649867174003,15682502181131), powerIntervalFromScaled (125027083/100774400:ℚ) (15898488499965,15932809951211)⟩,⟨powerIntervalFromScaled (129226950087518881/1000000000000000000:ℚ) (498917747010,501120870210), powerIntervalFromScaled (44490039331021557/250000000000000000:ℚ) (797325589084,800294798918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17359111718027,17403699643349), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17673979493208,17720857736510)⟩,⟨powerIntervalFromScaled (300151404489918881/1000000000000000000:ℚ) (1714916117893,1719365996420), powerIntervalFromScaled (89191233963496557/250000000000000000:ℚ) (2208959845536,2213867802018)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2715427625452,2731865737151), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19221494921917,19280003193824), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19498906090811,19559562324136)⟩,⟨powerIntervalFromScaled (233577049360079061/500000000000000000:ℚ) (3278843625711,3284221664342), powerIntervalFromScaled (130512543629750853/250000000000000000:ℚ) (3858474329079,3863878574899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125027083/100774400:ℚ) (15898488499965,15932809951211), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16149206999537,16185247558203)⟩,⟨powerIntervalFromScaled (67426728262479061/500000000000000000:ℚ) (531063889911,533360014885), powerIntervalFromScaled (46154674481425853/250000000000000000:ℚ) (841411725390,844478311468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17673979493208,17720857736510), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17991876606415,18041093864653)⟩,⟨powerIntervalFromScaled (156201277924629061/500000000000000000:ℚ) (1818436345265,1822997790683), powerIntervalFromScaled (92550832142675853/250000000000000000:ℚ) (2331926653491,2336921750793)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB5T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (37/64:ℚ) (3061730638561,3078553906815)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19498906090811,19559562324136), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19778444515024,19841283893779)⟩,⟨powerIntervalFromScaled (95007032712695853/200000000000000000:ℚ) (3360204014644,3365594257439), powerIntervalFromScaled (531010786537795433/1000000000000000000:ℚ) (3955892059264,3961287580080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16149206999537,16185247558203), powerIntervalFromScaled (32347648291/25697472000:ℚ) (16402024963353,16439817483596)⟩,⟨powerIntervalFromScaled (28013050887215853/200000000000000000:ℚ) (561403083131,563784346957), powerIntervalFromScaled (190864145519495433/1000000000000000000:ℚ) (883440977106,886597224365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17991876606415,18041093864653), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18312806827725,18364412114010)⟩,⟨powerIntervalFromScaled (64866443024775853/200000000000000000:ℚ) (1921071891648,1925735384983), powerIntervalFromScaled (383323608560895433/1000000000000000000:ℚ) (2454003254484,2459075423047)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3061730638561,3078553906815), powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358)⟩ ![
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19778444515024,19841283893779), powerIntervalFromScaled (3552307633/2569747200:ℚ) (20060112308176,20125170194649)⟩,⟨powerIntervalFromScaled (241250978101162349/500000000000000000:ℚ) (3437869186856,3443268376872), powerIntervalFromScaled (539558717085014591/1000000000000000000:ℚ) (4049538728727,4054922537474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32347648291/25697472000:ℚ) (16402024963353,16439817483596), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16656944667974,16696522193811)⟩,⟨powerIntervalFromScaled (72430000517612349/500000000000000000:ℚ) (589782612502,592241325030), powerIntervalFromScaled (196693917001214591/1000000000000000000:ℚ) (923254841425,926493304361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18312806827725,18364412114010), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18636773900847,18690816542564)⟩,⟨powerIntervalFromScaled (167969093736212349/500000000000000000:ℚ) (2022622796642,2027379314823), powerIntervalFromScaled (396123351876514591/1000000000000000000:ℚ) (2574985799890,2580125533114)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358), powerIntervalFromScaled (39/64:ℚ) (3430447738199,3447481632681)⟩ ![
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (20060112308176,20125170194649), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20343911572070,20411223505973)⟩,⟨powerIntervalFromScaled (489552174581796311/1000000000000000000:ℚ) (3511716447952,3517121752382), powerIntervalFromScaled (547691429627219423/1000000000000000000:ℚ) (4139279539130,4144649137025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16656944667974,16696522193811), powerIntervalFromScaled (32813390417/25697472000:ℚ) (16913968376071,16955364140397)⟩,⟨powerIntervalFromScaled (149235410561596311/1000000000000000000:ℚ) (616064593469,618593232816), powerIntervalFromScaled (202105493069619423/1000000000000000000:ℚ) (960707531428,964021023536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18636773900847,18690816542564), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18963781543517,19020311180478)⟩,⟨powerIntervalFromScaled (347218333848896311/1000000000000000000:ℚ) (2122899633844,2127740645570), powerIntervalFromScaled (408600197077719423/1000000000000000000:ℚ) (2694680066831,2699878415311)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3430447738199,3447481632681), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20343911572070,20411223505973), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20629844396824,20699446094460)⟩,⟨powerIntervalFromScaled (49618357108341787/100000000000000000:ℚ) (3581629817330,3587038806151), powerIntervalFromScaled (555406448457036969/1000000000000000000:ℚ) (4224986232480,4230339588160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (16913968376071,16955364140397), powerIntervalFromScaled (826156537/642436800:ℚ) (17173098336609,17216345760228)⟩,⟨powerIntervalFromScaled (15318925148351787/100000000000000000:ℚ) (640124883761,642716088046), powerIntervalFromScaled (207096415033836969/1000000000000000000:ℚ) (995665173133,999046753872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18963781543517,19020311180478), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19293833447891,19352900030508)⟩,⟨powerIntervalFromScaled (35817056822811787/100000000000000000:ℚ) (2221722675122,2226640134941), powerIntervalFromScaled (420751842061836969/1000000000000000000:ℚ) (2812900758694,2818149323079)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB5T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20629844396824,20699446094460), powerIntervalFromScaled (36221689519/25697472000:ℚ) (20917912861023,20989840214454)⟩,⟨powerIntervalFromScaled (125598487481735821/250000000000000000:ℚ) (3647499868058,3652910492216), powerIntervalFromScaled (562701355734180397/1000000000000000000:ℚ) (4306536933802,4311872461987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17173098336609,17216345760228), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17434336785030,17479469475695)⟩,⟨powerIntervalFromScaled (39179835976360821/250000000000000000:ℚ) (661852213579,664498769654), powerIntervalFromScaled (211664281858280397/1000000000000000000:ℚ) (1028005144111,1031448103794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19293833447891,19352900030508), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19626933280922,19688587068409)⟩,⟨powerIntervalFromScaled (92198213758410821/250000000000000000:ℚ) (2318921174076,2323907514993), powerIntervalFromScaled (432576041129680397/1000000000000000000:ℚ) (2929470898759,2934761821432)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (20917912861023,20989840214454), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21208119031845,21282408108077)⟩,⟨powerIntervalFromScaled (508181164758316649/1000000000000000000:ℚ) (3709223587180,3714634156344), powerIntervalFromScaled (142393447184819163/250000000000000000:ℚ) (4383816012380,4389132552091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17434336785030,17479469475695), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17697685943422,17744737694892)⟩,⟨powerIntervalFromScaled (159823557159016649/1000000000000000000:ℚ) (681147490644,683842320397), powerIntervalFromScaled (53951686855194163/250000000000000000:ℚ) (1057615528796,1061113371752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19626933280922,19688587068409), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19963084684730,20027376243327)⟩,⟨powerIntervalFromScaled (379083206748216649/1000000000000000000:ℚ) (2414332747966,2419380872816), powerIntervalFromScaled (111017650566069163/250000000000000000:ℚ) (3044221301786,3049547257533)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442)⟩ ![
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21208119031845,21282408108077), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21500464965208,21577152005377)⟩,⟨powerIntervalFromScaled (256771558201529051/500000000000000000:ℚ) (3766704254589,3772113414492), powerIntervalFromScaled (576021437322607861/1000000000000000000:ℚ) (4456713959930,4462010752289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17697685943422,17744737694892), powerIntervalFromScaled (33744874669/25697472000:ℚ) (17963148020698,18012152811797)⟩,⟨powerIntervalFromScaled (81249903780379051/500000000000000000:ℚ) (697923248641,700659393297), powerIntervalFromScaled (219521517964607861/1000000000000000000:ℚ) (1084394671471,1087941097728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19963084684730,20027376243327), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20302291276970,20369271478193)⟩,⟨powerIntervalFromScaled (194519840845779051/500000000000000000:ℚ) (2507802841724,2512906113484), powerIntervalFromScaled (455233384604207861/1000000000000000000:ℚ) (3156990111375,3162344297204)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21500464965208,21577152005377), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21794952705891,21874074124464)⟩,⟨powerIntervalFromScaled (129619437693130457/250000000000000000:ℚ) (3819851338953,3825258048335), powerIntervalFromScaled (291021020764011727/500000000000000000:ℚ) (4525127284263,4530403949884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33744874669/25697472000:ℚ) (17963148020698,18012152811797), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18230725212761,18281717206457)⟩,⟨powerIntervalFromScaled (41186514080380457/250000000000000000:ℚ) (712103215694,714873818477), powerIntervalFromScaled (111403174863661727/500000000000000000:ℚ) (1108250812228,1111839697929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20302291276970,20369271478193), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20644556651184,20714276670093)⟩,⟨powerIntervalFromScaled (99665095487180457/250000000000000000:ℚ) (2599184260893,2604336492106), powerIntervalFromScaled (233031148045461727/500000000000000000:ℚ) (3267622393221,3272998517419)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB5T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21794952705891,21874074124464), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22390361733463,22474461841612)⟩,⟨powerIntervalFromScaled (248696953483102347/500000000000000000:ℚ) (3594437262572,3599846707788), powerIntervalFromScaled (30888095318651021/50000000000000000:ℚ) (4937744617363,4942868452644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18230725212761,18281717206457), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18772233660806,18827303280617)⟩,⟨powerIntervalFromScaled (70485578826602347/500000000000000000:ℚ) (566730911982,569126873692), powerIntervalFromScaled (12652302513676021/50000000000000000:ℚ) (1335420270853,1339377701232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20644556651184,20714276670093), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21338278001210,21413632386355)⟩,⟨powerIntervalFromScaled (191177150747752347/500000000000000000:ℚ) (2444916946492,2449983691801), powerIntervalFromScaled (25583948042366021/50000000000000000:ℚ) (3746688506020,3752098303958)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22390361733463,22474461841612), powerIntervalFromScaled (157715779/107072800:ℚ) (22994362255048,23083588770954)⟩,⟨powerIntervalFromScaled (503810973408094543/1000000000000000000:ℚ) (3662582761388,3667993512852), powerIntervalFromScaled (628085391044263229/1000000000000000000:ℚ) (5059107382382,5064176426121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18772233660806,18827303280617), powerIntervalFromScaled (1090913437/803046000:ℚ) (19322228600814,19381514685692)⟩,⟨powerIntervalFromScaled (141998166142394543/1000000000000000000:ℚ) (572790275230,575202863230), powerIntervalFromScaled (257877982518063229/1000000000000000000:ℚ) (1372946000870,1376958551517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21338278001210,21413632386355), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22044277013885,22125474065856)⟩,⟨powerIntervalFromScaled (398602600182794543/1000000000000000000:ℚ) (2598632333111,2603784282969), powerIntervalFromScaled (532273920534463229/1000000000000000000:ℚ) (3969686455250,3975080453615)⟩⟩])

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB5T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22994362255048,23083588770954), powerIntervalFromScaled (19158764543/12848736000:ℚ) (23606970241110,23701472241611)⟩,⟨powerIntervalFromScaled (31779960714401289/62500000000000000:ℚ) (3712413017772,3717823542860), powerIntervalFromScaled (159166820619024853/250000000000000000:ℚ) (5160705297821,5165725179849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19322228600814,19381514685692), powerIntervalFromScaled (1179165737/856582400:ℚ) (19880727148172,19944369978008)⟩,⟨powerIntervalFromScaled (8829125375438789/62500000000000000:ℚ) (568468426935,570869165932), powerIntervalFromScaled (65239264028949853/250000000000000000:ℚ) (1397030247467,1401077376606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22044277013885,22125474065856), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22762581603920,22849831991741)⟩,⟨powerIntervalFromScaled (25841927957132539/62500000000000000:ℚ) (2741871960891,2747091251031), powerIntervalFromScaled (137875814372274853/250000000000000000:ℚ) (4181555713516,4186917622268)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (19158764543/12848736000:ℚ) (23606970241110,23701472241611), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24228201495938,24328129404510)⟩,⟨powerIntervalFromScaled (255692338422099/500000000000000:ℚ) (3743531825143,3748941709381), powerIntervalFromScaled (128698281628208707/200000000000000000:ℚ) (5241949951177,5246928403003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/856582400:ℚ) (19880727148172,19944369978008), powerIntervalFromScaled (527069327/377904000:ℚ) (20447746225250,20515887507077)⟩,⟨powerIntervalFromScaled (69380183775199/500000000000000:ℚ) (553756880302,556116920150), powerIntervalFromScaled (52453443679548707/200000000000000000:ℚ) (1407318468297,1411380181647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22762581603920,22849831991741), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23493219331728,23586736067285)⟩,⟨powerIntervalFromScaled (213472906562599/500000000000000:ℚ) (2873777313388,2879048866463), powerIntervalFromScaled (113870414883708707/200000000000000000:ℚ) (4381316076653,4386633262153)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24228201495938,24328129404510), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25496596220362,25607832543381)⟩,⟨powerIntervalFromScaled (89772771279357127/200000000000000000:ℚ) (3092484207587,3097822984001), powerIntervalFromScaled (356483862300319913/500000000000000000:ℚ) (6091584527654,6096023912735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20447746225250,20515887507077), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21607412720850,21684981669142)⟩,⟨powerIntervalFromScaled (14163665865597127/200000000000000000:ℚ) (206694877171,207876651636), powerIntervalFromScaled (160341318588369913/500000000000000000:ℚ) (1889483465814,1894116431528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23493219331728,23586736067285), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24991602728281,25098300442414)⟩,⟨powerIntervalFromScaled (75073127995157127/200000000000000000:ℚ) (2379722866622,2384749232463), powerIntervalFromScaled (331007257251969913/500000000000000000:ℚ) (5464495526433,5469351102821)⟩⟩])

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB5T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25496596220362,25607832543381), powerIntervalFromScaled (3387186643/2141456000:ℚ) (26799669677322,26922831978333)⟩,⟨powerIntervalFromScaled (440384485556292653/1000000000000000000:ℚ) (3007270407772,3012585788418), powerIntervalFromScaled (719456181665772417/1000000000000000000:ℚ) (6172978197760,6177356391931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21607412720850,21684981669142), powerIntervalFromScaled (1885184137/1284873600:ℚ) (22801359779698,22888940016479)⟩,⟨powerIntervalFromScaled (51466135605092653/1000000000000000000:ℚ) (129487922247,130317807193), powerIntervalFromScaled (316066985480372417/1000000000000000000:ℚ) (1849772278280,1854365762471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24991602728281,25098300442414), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26539640957533,26660399200541)⟩,⟨powerIntervalFromScaled (389885136348192653/1000000000000000000:ℚ) (2515791636261,2520899380971), powerIntervalFromScaled (693212903886572417/1000000000000000000:ℚ) (5845896490073,5850510804449)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3387186643/2141456000:ℚ) (26799669677322,26922831978333), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (212293483865987231/500000000000000000:ℚ) (2850544970842,2855807976665), powerIntervalFromScaled (718684048594223361/1000000000000000000:ℚ) (6163274299939,6167659872562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1885184137/1284873600:ℚ) (22801359779698,22888940016479), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24029716287685,24127902385276)⟩,⟨powerIntervalFromScaled (12377988984787231/500000000000000000:ℚ) (44315387057,44669743780), powerIntervalFromScaled (304148398196823361/1000000000000000000:ℚ) (1748478113306,1752965143828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26539640957533,26660399200541), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (199292047876537231/500000000000000000:ℚ) (2598455587833,2603607447555), powerIntervalFromScaled (718684048594223361/1000000000000000000:ℚ) (6163274299939,6167659872562)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB5T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T20Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T20Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T20Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T20Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T20Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T20Pack4Fast.wy smallRowParametersB5T20Pack4Fast.wz smallRowParametersB5T20Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB5T21Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(8554899273129/8000000000000:ℚ),(3216803273129/8000000000000:ℚ),(-65737/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1851535555624,1866049292571), powerIntervalFromScaled (3978399/1070728000:ℚ) (56397910,59643448)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (530983611849313229/500000000000000000:ℚ) (10919420512801,10920834275656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (994636483669,1005321169876), powerIntervalFromScaled (379754819/3212184000:ℚ) (99320344878,101463815596)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (487947205714563229/500000000000000000:ℚ) (9648813567826,9649320556977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1851535555624,1866049292571), powerIntervalFromScaled (12240313/200761500:ℚ) (23759763731,24433798994)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (530983611849313229/500000000000000000:ℚ) (10919420512801,10920834275656)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB5T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (56397910,59643448), powerIntervalFromScaled (1530954473/12848736000:ℚ) (101013644279,103185582644)⟩,⟨powerIntervalFromScaled (863288658189981199/1000000000000000000:ℚ) (8062341093224,8064893637214), powerIntervalFromScaled (49606753191406061/50000000000000000:ℚ) (9884980599090,9885148671328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (99320344878,101463815596), powerIntervalFromScaled (3002232961/12848736000:ℚ) (432654677110,438990945889)⟩,⟨powerIntervalFromScaled (829708121865481199/1000000000000000000:ℚ) (7607048720738,7610107246179), powerIntervalFromScaled (49110433456566061/50000000000000000:ℚ) (9740418260755,9740794786361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (23759763731,24433798994), powerIntervalFromScaled (306312941/1606092000:ℚ) (279031375955,283693308014)⟩,⟨powerIntervalFromScaled (845237885652981199/1000000000000000000:ℚ) (7816560221860,7819390739211), powerIntervalFromScaled (49488236362301061/50000000000000000:ℚ) (9850398952600,9850617174305)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (1530954473/12848736000:ℚ) (101013644279,103185582644), powerIntervalFromScaled (1515040877/8565824000:ℚ) (237102012479,241245203960)⟩,⟨powerIntervalFromScaled (966680134604706601/1000000000000000000:ℚ) (9515630764263,9516325152379), powerIntervalFromScaled (41046538626803221/40000000000000000:ℚ) (10385069205579,10385646774997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (432654677110,438990945889), powerIntervalFromScaled (7487679607/25697472000:ℚ) (696990404314,705638439001)⟩,⟨powerIntervalFromScaled (920240811100606601/1000000000000000000:ℚ) (8853428508767,8855013267344), powerIntervalFromScaled (39719974495479221/40000000000000000:ℚ) (9897599713208,9897749441264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (279031375955,283693308014), powerIntervalFromScaled (821016319/3212184000:ℚ) (525183375173,532396824168)⟩,⟨powerIntervalFromScaled (937564972583906601/1000000000000000000:ℚ) (9098687661303,9099950852540), powerIntervalFromScaled (40334467700099221/40000000000000000:ℚ) (10122564887261,10122746391607)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (1515040877/8565824000:ℚ) (237102012479,241245203960), powerIntervalFromScaled (1507084079/6424368000:ℚ) (436378429482,442751666187)⟩,⟨powerIntervalFromScaled (123865005285032743/125000000000000000:ℚ) (9867249430323,9867443238092), powerIntervalFromScaled (261879973277770163/250000000000000000:ℚ) (10702781710088,10703851704428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7487679607/25697472000:ℚ) (696990404314,705638439001), powerIntervalFromScaled (747574441/2141456000:ℚ) (1029821192526,1040716336682)⟩,⟨powerIntervalFromScaled (116390446903845243/125000000000000000:ℚ) (9007248072866,9008632302254), powerIntervalFromScaled (250382763481895163/250000000000000000:ℚ) (10022406688083,10022439705174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (525183375173,532396824168), powerIntervalFromScaled (257351689/803046000:ℚ) (856049849557,865847065292)⟩,⟨powerIntervalFromScaled (118576312796220243/125000000000000000:ℚ) (9256166351500,9257217934735), powerIntervalFromScaled (254677939210420163/250000000000000000:ℚ) (10274927839537,10275338022793)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB5T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (436378429482,442751666187), powerIntervalFromScaled (265487967/1007744000:ℚ) (560661043335,568189802028)⟩,⟨powerIntervalFromScaled (253405740811028061/250000000000000000:ℚ) (10199925863891,10200223058678), powerIntervalFromScaled (520869397085750999/500000000000000000:ℚ) (10616479403778,10617414244569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (1029821192526,1040716336682), powerIntervalFromScaled (19425000269/51394944000:ℚ) (1222564481753,1234517833596)⟩,⟨powerIntervalFromScaled (236747540021828061/250000000000000000:ℚ) (9233011101386,9234094047118), powerIntervalFromScaled (491197258933550999/500000000000000000:ℚ) (9743118639356,9743491299834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (856049849557,865847065292), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1054255770904,1065293765056)⟩,⟨powerIntervalFromScaled (240978141735328061/250000000000000000:ℚ) (9475743364138,9476493346399), powerIntervalFromScaled (499885826082000999/500000000000000000:ℚ) (9996654616351,9996659532322)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (265487967/1007744000:ℚ) (560661043335,568189802028), powerIntervalFromScaled (7511550001/25697472000:ℚ) (701798745720,710483826528)⟩,⟨powerIntervalFromScaled (506840126654592959/500000000000000000:ℚ) (10200769274197,10201067735050), powerIntervalFromScaled (130161736376846099/125000000000000000:ℚ) (10609846899134,10610771395794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19425000269/51394944000:ℚ) (1222564481753,1234517833596), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1433166087125,1446114089805)⟩,⟨powerIntervalFromScaled (470058613490742959/500000000000000000:ℚ) (9134999493092,9136214243603), powerIntervalFromScaled (121887943396621099/125000000000000000:ℚ) (9637359407523,9637882620178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1054255770904,1065293765056), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1274776387649,1286991029322)⟩,⟨powerIntervalFromScaled (478014766514892959/500000000000000000:ℚ) (9362421644712,9363328224115), powerIntervalFromScaled (123991802282233599/125000000000000000:ℚ) (9882051822356,9882224148727)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (701798745720,710483826528), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1035749207608,1046679253897)⟩,⟨powerIntervalFromScaled (496090039741929441/500000000000000000:ℚ) (9885637719989,9885804837566), powerIntervalFromScaled (835901494132293/800000000000000:ℚ) (10663298248351,10664306281886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1433166087125,1446114089805), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1908778570145,1923469862076)⟩,⟨powerIntervalFromScaled (452250509332979441/500000000000000000:ℚ) (8632452645282,8634318598915), powerIntervalFromScaled (777392106819893/800000000000000:ℚ) (9588695053039,9589286970113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1274776387649,1286991029322), powerIntervalFromScaled (144618763/321218400:ℚ) (1784006089005,1798299775478)⟩,⟨powerIntervalFromScaled (458509013662879441/500000000000000000:ℚ) (8808038613196,8809681798475), powerIntervalFromScaled (790063282777973/800000000000000:ℚ) (9818546258241,9818810514328)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1035749207608,1046679253897), powerIntervalFromScaled (747574441/1606092000:ℚ) (1917032589497,1931748820202)⟩,⟨powerIntervalFromScaled (921616408616683307/1000000000000000000:ℚ) (8872825053876,8874384740594), powerIntervalFromScaled (512057539619712769/500000000000000000:ℚ) (10354755622457,10355286950606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1908778570145,1923469862076), powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364)⟩,⟨powerIntervalFromScaled (804820364500483307/1000000000000000000:ℚ) (7275083906537,7278486260672), powerIntervalFromScaled (468406071492862769/500000000000000000:ℚ) (9087985658878,9089263086260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1784006089005,1798299775478), powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364)⟩,⟨powerIntervalFromScaled (804820364500483307/1000000000000000000:ℚ) (7275083906537,7278486260672), powerIntervalFromScaled (474644695549862769/500000000000000000:ℚ) (9265873377251,9266911787556)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB5T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB5T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T21Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1917032589497,1931748820202), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4576012359780,4592604080902)⟩,⟨powerIntervalFromScaled (3342147959549/5000000000000:ℚ) (5542251269820,5547060747728), powerIntervalFromScaled (248308699400846939/250000000000000000:ℚ) (9901038049725,9901182775438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364), powerIntervalFromScaled (306420629/377904000:ℚ) (6357741465668,6371086455143)⟩,⟨powerIntervalFromScaled (4905813544857/10000000000000:ℚ) (3522538161803,3527944169339), powerIntervalFromScaled (219162799575971939/250000000000000000:ℚ) (8245835356594,8248173181393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364), powerIntervalFromScaled (674132563/803046000:ℚ) (6852523696021,6864525097303)⟩,⟨powerIntervalFromScaled (4412374902697/10000000000000:ℚ) (3015808473883,3021126357067), powerIntervalFromScaled (219162799575971939/250000000000000000:ℚ) (8245835356594,8248173181393)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4576012359780,4592604080902), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8493812011586,8500233840652)⟩,⟨powerIntervalFromScaled (83531630393954837/250000000000000000:ℚ) (2006661793342,2011404197241), powerIntervalFromScaled (924171547567618801/1000000000000000000:ℚ) (8908889404975,8910402309788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6357741465668,6371086455143), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10918443037618,10922906204930)⟩,⟨powerIntervalFromScaled (22964821287004837/250000000000000000:ℚ) (302590102081,304149734492), powerIntervalFromScaled (745998636978818801/1000000000000000000:ℚ) (6509481871617,6513590582220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6852523696021,6864525097303), powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (696520413943518801/1000000000000000000:ℚ) (5886807383800,5891393605251)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB5T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8493812011586,8500233840652), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13710040924058,13730177151404)⟩,⟨powerIntervalFromScaled (3499995209036771/500000000000000000:ℚ) (6963333370,7038131455), powerIntervalFromScaled (885843998779605457/1000000000000000000:ℚ) (8372829472580,8375015174803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10918443037618,10922906204930), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16791106951134,16831631268863)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (643380896176405457/1000000000000000000:ℚ) (5240631044203,5245610183445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181), powerIntervalFromScaled (1090913437/803046000:ℚ) (19322228600814,19381514685692)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (279066881505363229/500000000000000000:ℚ) (4255417282714,4260764254126)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13710040924058,13730177151404), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16817469121373,16858180070151)⟩,⟨powerIntervalFromScaled (11915483667475147/250000000000000000:ℚ) (115709173437,116470008049), powerIntervalFromScaled (120590440158242873/200000000000000000:ℚ) (4765284975022,4770479105148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16791106951134,16831631268863), powerIntervalFromScaled (5944789937/4282912000:ℚ) (20237381945579,20303845588595)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (74226154293624853/250000000000000000:ℚ) (1687805936762,1692225100461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19322228600814,19381514685692), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23508990603830,23602643789841)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (156696109324774853/250000000000000000:ℚ) (5043761925308,5048838135407)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16817469121373,16858180070151), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (286816543931462769/500000000000000000:ℚ) (4429666480511,4434970805743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (20237381945579,20303845588595), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24029716287685,24127902385276)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (439963222360072417/1000000000000000000:ℚ) (3003056651210,3008370783661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23508990603830,23602643789841), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (47759530191387231/500000000000000000:ℚ) (320415352503,322039768226), powerIntervalFromScaled (854498872757472417/1000000000000000000:ℚ) (7942356893562,7945046532680)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB5T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T21Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T21Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1851535555624,1866049292571), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3019233303201,3036019516670)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (84186625688149853/250000000000000000:ℚ) (2029757094724,2034519861747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (994636483669,1005321169876), powerIntervalFromScaled (49037531/100380750:ℚ) (2128025483747,2143325065214)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (105609102487024853/250000000000000000:ℚ) (2829416302897,2834671293753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1851535555624,1866049292571), powerIntervalFromScaled (322836769/535364000:ℚ) (3353675734376,3370681599604)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (168534079980312769/500000000000000000:ℚ) (2032598301239,2037363546561)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3019233303201,3036019516670), powerIntervalFromScaled (19124323/30232320:ℚ) (3718840257385,3735909762676)⟩,⟨powerIntervalFromScaled (146563823794194543/1000000000000000000:ℚ) (599973777369,602459805636), powerIntervalFromScaled (417174003968680397/1000000000000000000:ℚ) (2777925561970,2783160045228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2128025483747,2143325065214), powerIntervalFromScaled (120138137/214145600:ℚ) (2869319785527,2885952878221)⟩,⟨powerIntervalFromScaled (231559512239694543/1000000000000000000:ℚ) (1172618848757,1176318569743), powerIntervalFromScaled (506294785914080397/1000000000000000000:ℚ) (3689068246670,3694479001012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3353675734376,3370681599604), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4285655930988,4302500454455)⟩,⟨powerIntervalFromScaled (89904754616294543/1000000000000000000:ℚ) (293204035734,294728938813), powerIntervalFromScaled (383729760851180397/1000000000000000000:ℚ) (2457813715713,2462888143853)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (19124323/30232320:ℚ) (3718840257385,3735909762676), powerIntervalFromScaled (739617643/1070728000:ℚ) (4497267304274,4513936241841)⟩,⟨powerIntervalFromScaled (26577878969231787/100000000000000000:ℚ) (1435011401550,1439111823651), powerIntervalFromScaled (251739134351513229/500000000000000000:ℚ) (3659039655344,3664450385120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/214145600:ℚ) (2869319785527,2885952878221), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3730645791026,3747714491036)⟩,⟨powerIntervalFromScaled (34240096477281787/100000000000000000:ℚ) (2079886430044,2084692071791), powerIntervalFromScaled (294215157944413229/500000000000000000:ℚ) (4598079259428,4603332789307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4285655930988,4302500454455), powerIntervalFromScaled (120138137/160609200:ℚ) (5341295730234,5356825747006)⟩,⟨powerIntervalFromScaled (18148983917581787/100000000000000000:ℚ) (820601795126,823622852016), powerIntervalFromScaled (223398350671363229/500000000000000000:ℚ) (3071640631143,3076974007488)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4497267304274,4513936241841), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4916391099689,4932578284606)⟩,⟨powerIntervalFromScaled (380349387993781199/1000000000000000000:ℚ) (2426156833581,2431212224408), powerIntervalFromScaled (122214641278236877/250000000000000000:ℚ) (3504429185556,3509833988912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3730645791026,3747714491036), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4207067789443,4223965336603)⟩,⟨powerIntervalFromScaled (451210682794081199/1000000000000000000:ℚ) (3116201939716,3121546609687), powerIntervalFromScaled (141380179109436877/250000000000000000:ℚ) (4338187264332,4343515259933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5341295730234,5356825747006), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5916130971350,5930525266141)⟩,⟨powerIntervalFromScaled (280554689840281199/1000000000000000000:ℚ) (1553393564843,1557650771130), powerIntervalFromScaled (101113930629236877/250000000000000000:ℚ) (2654729523042,2659909194224)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4916391099689,4932578284606), powerIntervalFromScaled (12581456729/17131648000:ℚ) (5133489255552,5149361000801)⟩,⟨powerIntervalFromScaled (105519856965199551/250000000000000000:ℚ) (2825913879414,2831167519289), powerIntervalFromScaled (94983657839727413/200000000000000000:ℚ) (3358992841048,3364382923574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4207067789443,4223965336603), powerIntervalFromScaled (8838385661/12848736000:ℚ) (4456840489900,4473546599049)⟩,⟨powerIntervalFromScaled (122415217008999551/250000000000000000:ℚ) (3512858848401,3518264229366), powerIntervalFromScaled (109170124044647413/200000000000000000:ℚ) (4118912404547,4124285480721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5916130971350,5930525266141), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6215408562940,6229107712301)⟩,⟨powerIntervalFromScaled (78526189177699551/250000000000000000:ℚ) (1832971372818,1837547777238), powerIntervalFromScaled (74988860406507413/200000000000000000:ℚ) (2375810305575,2380834165241)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (12581456729/17131648000:ℚ) (5133489255552,5149361000801), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5355633176335,5371138220854)⟩,⟨powerIntervalFromScaled (213992779669187971/500000000000000000:ℚ) (2884036798871,2889312038413), powerIntervalFromScaled (23939588903196061/50000000000000000:ℚ) (3399207683762,3404602745929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8838385661/12848736000:ℚ) (4456840489900,4473546599049), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4714365312547,4730806252386)⟩,⟨powerIntervalFromScaled (246009378092587971/500000000000000000:ℚ) (3537669961629,3543076870404), powerIntervalFromScaled (27322832731456061/50000000000000000:ℚ) (4125614185369,4130986133321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6215408562940,6229107712301), powerIntervalFromScaled (878544601/1070728000:ℚ) (6522631649479,6535547973503)⟩,⟨powerIntervalFromScaled (155772292036737971/500000000000000000:ℚ) (1811124095522,1815677950858), powerIntervalFromScaled (18529992366256061/50000000000000000:ℚ) (2335586969137,2340584511609)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5355633176335,5371138220854), powerIntervalFromScaled (39239519069/51394944000:ℚ) (5582838721500,5597924660529)⟩,⟨powerIntervalFromScaled (431012188947806601/1000000000000000000:ℚ) (2913967425667,2919253114043), powerIntervalFromScaled (479802316345919341/1000000000000000000:ℚ) (3409724127814,3415120376499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4714365312547,4730806252386), powerIntervalFromScaled (3101375929/4282912000:ℚ) (4979674584637,4995774311289)⟩,⟨powerIntervalFromScaled (491227223871806601/1000000000000000000:ℚ) (3529334803563,3534741227697), powerIntervalFromScaled (543929102724719341/1000000000000000000:ℚ) (4097686349897,4103062893538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6522631649479,6535547973503), powerIntervalFromScaled (431016251/513949440:ℚ) (6837828679464,6849872422974)⟩,⟨powerIntervalFromScaled (305817412703306601/1000000000000000000:ℚ) (1762553495908,1767055824225), powerIntervalFromScaled (363102469031519341/1000000000000000000:ℚ) (2266687353645,2271637439550)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658)⟩ ![
    ⟨⟨powerIntervalFromScaled (39239519069/51394944000:ℚ) (5582838721500,5597924660529), powerIntervalFromScaled (79226612579/102789888000:ℚ) (5698344488873,5713200870271)⟩,⟨powerIntervalFromScaled (442839674796431053/1000000000000000000:ℚ) (3031866136356,3037188629912), powerIntervalFromScaled (116954985064203721/250000000000000000:ℚ) (3285692945027,3291072124450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/4282912000:ℚ) (4979674584637,4995774311289), powerIntervalFromScaled (18841126637/25697472000:ℚ) (5115258301973,5131158194379)⟩,⟨powerIntervalFromScaled (501043942385631053/1000000000000000000:ℚ) (3633148689804,3638559107734), powerIntervalFromScaled (132034088485778721/250000000000000000:ℚ) (3924557923617,3929956639656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6837828679464,6849872422974), powerIntervalFromScaled (7261227871/8565824000:ℚ) (6998426169792,7009999325233)⟩,⟨powerIntervalFromScaled (313159829300231053/1000000000000000000:ℚ) (1824898137637,1829466254355), powerIntervalFromScaled (85580236115103721/250000000000000000:ℚ) (2079174309733,2083979354963)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (79226612579/102789888000:ℚ) (5698344488873,5713200870271), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5815121493824,5829734794599)⟩,⟨powerIntervalFromScaled (220995982735605499/500000000000000000:ℚ) (3023366719947,3028686788824), powerIntervalFromScaled (18657215248427221/40000000000000000:ℚ) (3271404101253,3276780876960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18841126637/25697472000:ℚ) (5115258301973,5131158194379), powerIntervalFromScaled (190739977/256974720:ℚ) (5252799943536,5268480142357)⟩,⟨powerIntervalFromScaled (249058715347705499/500000000000000000:ℚ) (3602100321631,3607510007835), powerIntervalFromScaled (20989559996027221/40000000000000000:ℚ) (3887625598442,3893027608284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7261227871/8565824000:ℚ) (6998426169792,7009999325233), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7161027578273,7172106943261)⟩,⟨powerIntervalFromScaled (153877375302505499/500000000000000000:ℚ) (1778936600260,1783456526327), powerIntervalFromScaled (13456888524751221/40000000000000000:ℚ) (2026893913457,2031654177094)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (19/64:ℚ) (725703193546,734570186553)⟩ ![
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5815121493824,5829734794599), powerIntervalFromScaled (80721761461/102789888000:ℚ) (5933171648058,5947528206588)⟩,⟨powerIntervalFromScaled (55055298530020243/125000000000000000:ℚ) (3007849735796,3013165287371), powerIntervalFromScaled (232170513592305563/500000000000000000:ℚ) (3249956512488,3255329507883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5252799943536,5268480142357), powerIntervalFromScaled (6435622921/8565824000:ℚ) (5392303361363,5407743729660)⟩,⟨powerIntervalFromScaled (61802604491620243/125000000000000000:ℚ) (3563003015575,3568411220422), powerIntervalFromScaled (260286591106705563/500000000000000000:ℚ) (3842490982707,3847896317262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7161027578273,7172106943261), powerIntervalFromScaled (22249425739/25697472000:ℚ) (7325636317227,7336198438898)⟩,⟨powerIntervalFromScaled (37696920626145243/125000000000000000:ℚ) (1726849156020,1731312353770), powerIntervalFromScaled (164875209369855563/500000000000000000:ℚ) (1968273843557,1972981533458)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (725703193546,734570186553), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (80721761461/102789888000:ℚ) (5933171648058,5947528206588), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6052496848327,6066582865279)⟩,⟨powerIntervalFromScaled (438194968104704743/1000000000000000000:ℚ) (2985389865077,2990698669527), powerIntervalFromScaled (230778184682937381/500000000000000000:ℚ) (3221441231265,3226808878168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6435622921/8565824000:ℚ) (5392303361363,5407743729660), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5533772368183,5548952493819)⟩,⟨powerIntervalFromScaled (489958005250704743/1000000000000000000:ℚ) (3515982450606,3521388038050), powerIntervalFromScaled (257821599017687381/500000000000000000:ℚ) (3789293691635,3794701943745)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22249425739/25697472000:ℚ) (7325636317227,7336198438898), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7492255768786,7502276945683)⟩,⟨powerIntervalFromScaled (294625560064304743/1000000000000000000:ℚ) (1668858265993,1673255582887), powerIntervalFromScaled (161154951224487381/500000000000000000:ℚ) (1903547497654,1908194150282)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6052496848327,6066582865279), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6294979900730,6308482890206)⟩,⟨powerIntervalFromScaled (3384765413271887/8000000000000000:ℚ) (2835888120940,2841145591386), powerIntervalFromScaled (116495102381570163/250000000000000000:ℚ) (3266781279161,3272157257579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5533772368183,5548952493819), powerIntervalFromScaled (1557/2000:ℚ) (5822622208384,5837219523193)⟩,⟨powerIntervalFromScaled (3761776106882287/8000000000000000:ℚ) (3310440048077,3315823174675), powerIntervalFromScaled (129463214385170163/250000000000000000:ℚ) (3813108038970,3818515119786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7492255768786,7502276945683), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7831540190780,7840407388607)⟩,⟨powerIntervalFromScaled (2159225814551087/8000000000000000:ℚ) (1467755423750,1471900601239), powerIntervalFromScaled (80501129370095163/250000000000000000:ℚ) (1900905611505,1905549704782)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6294979900730,6308482890206), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6542585535474,6555448670005)⟩,⟨powerIntervalFromScaled (103724269111603061/250000000000000000:ℚ) (2755739892956,2760965109091), powerIntervalFromScaled (227939323523350999/500000000000000000:ℚ) (3163548402612,3168904045928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5822622208384,5837219523193), powerIntervalFromScaled (10235612039/12848736000:ℚ) (6119379212140,6133308823086)⟩,⟨powerIntervalFromScaled (114277765284578061/250000000000000000:ℚ) (3176086360394,3181444734499), powerIntervalFromScaled (251557208140650999/500000000000000000:ℚ) (3655166091264,3660576791560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7831540190780,7840407388607), powerIntervalFromScaled (11706890527/12848736000:ℚ) (8178907319190,8186522794666)⟩,⟨powerIntervalFromScaled (62947415995078061/250000000000000000:ℚ) (1325717148980,1329660075949), powerIntervalFromScaled (151111309020850999/500000000000000000:ℚ) (1732281926515,1736751147882)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6542585535474,6555448670005), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6795328413339,6807493795475)⟩,⟨powerIntervalFromScaled (201989628207242959/500000000000000000:ℚ) (2650148796401,2655326269802), powerIntervalFromScaled (55387680225108599/125000000000000000:ℚ) (3034492229870,3039815465500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10235612039/12848736000:ℚ) (6119379212140,6133308823086), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6424072551192,6437247445293)⟩,⟨powerIntervalFromScaled (220501945716342959/500000000000000000:ℚ) (3013469525472,3018786726641), powerIntervalFromScaled (60677759266783599/125000000000000000:ℚ) (3468395398777,3473797396178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11706890527/12848736000:ℚ) (8178907319190,8186522794666), powerIntervalFromScaled (397992053/428291200:ℚ) (8534383181327,8540647266983)⟩,⟨powerIntervalFromScaled (115331954631842959/500000000000000000:ℚ) (1165980030373,1169668565567), powerIntervalFromScaled (34933657928658599/125000000000000000:ℚ) (1544596348920,1548842373877)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6795328413339,6807493795475), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7316283466264,7326875438072)⟩,⟨powerIntervalFromScaled (182080230533179441/500000000000000000:ℚ) (2276370376231,2281327315500), powerIntervalFromScaled (348419120722773/800000000000000:ℚ) (2958765833552,2964066318002)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6424072551192,6437247445293), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7057382182755,7068778293676)⟩,⟨powerIntervalFromScaled (194985087752979441/500000000000000000:ℚ) (2516595627029,2521703819828), powerIntervalFromScaled (378119589694533/800000000000000:ℚ) (3335508644151,3340895491951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8534383181327,8540647266983), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9269763074522,9273017816369)⟩,⟨powerIntervalFromScaled (84773111618329441/500000000000000000:ℚ) (742706933285,745550497676), powerIntervalFromScaled (209294739283733/800000000000000:ℚ) (1402220730898,1406275231766)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7316283466264,7326875438072), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (272074580149683307/1000000000000000000:ℚ) (1485087828382,1489256259562), powerIntervalFromScaled (198030826686912769/500000000000000000:ℚ) (2574398208559,2579537634158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7057382182755,7068778293676), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (272074580149683307/1000000000000000000:ℚ) (1485087828382,1489256259562), powerIntervalFromScaled (210975890862362769/500000000000000000:ℚ) (2824661851657,2829915007042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9269763074522,9273017816369), powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723)⟩,⟨powerIntervalFromScaled (30898609964583307/1000000000000000000:ℚ) (61317573723,61778392094), powerIntervalFromScaled (100356846274012769/500000000000000000:ℚ) (951029985896,954324300383)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10876621148520,10880872995141)⟩,⟨powerIntervalFromScaled (396027004859/10000000000000:ℚ) (88207147649,88822567013), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (429021187/401523000:ℚ) (11530599083563,11538239654277)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14351958422744,14376096752234)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1549598376117/5000000000000:ℚ) (1797301120759,1801840509104)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10876621148520,10880872995141), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11541377867010,11549075770763)⟩,⟨powerIntervalFromScaled (7310582141179837/250000000000000000:ℚ) (56562570740,56994415072), powerIntervalFromScaled (16565334531129757/125000000000000000:ℚ) (517670098812,519927833175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11530599083563,11538239654277), powerIntervalFromScaled (473147337/428291200:ℚ) (12388053871248,12400398953118)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (8390610343092257/125000000000000000:ℚ) (191094407490,192209154310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14351958422744,14376096752234), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15314122813592,15344509812862)⟩,⟨powerIntervalFromScaled (26876381396670243/125000000000000000:ℚ) (1051907194375,1055394552902), powerIntervalFromScaled (87575268911295163/250000000000000000:ℚ) (2150570988991,2155434075732)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11541377867010,11549075770763), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12227269696173,12238710874626)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (110437558298293399/1000000000000000000:ℚ) (396328077672,398212889047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (473147337/428291200:ℚ) (12388053871248,12400398953118), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13278484064803,13296008388385)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4419426757459221/40000000000000000:ℚ) (396581062951,398466703738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15314122813592,15344509812862), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16309754132956,16346905110848)⟩,⟨powerIntervalFromScaled (266836936359906601/1000000000000000000:ℚ) (1443389676929,1447501654372), powerIntervalFromScaled (16623013647311221/40000000000000000:ℚ) (2762342785231,2767570786797)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12227269696173,12238710874626), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12578168010627,12591594469148)⟩,⟨powerIntervalFromScaled (203992473303939/50000000000000000:ℚ) (3157299870,3194926493), powerIntervalFromScaled (33776824479462029/500000000000000000:ℚ) (192885429882,194007964594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13278484064803,13296008388385), powerIntervalFromScaled (4964344433/4282912000:ℚ) (13736115140221,13756411232821)⟩,⟨powerIntervalFromScaled (18783893952037971/500000000000000000:ℚ) (81646800201,82225787507), powerIntervalFromScaled (5620091345061061/50000000000000000:ℚ) (406698538627,408617156108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16309754132956,16346905110848), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16820166098999,16860896151956)⟩,⟨powerIntervalFromScaled (170347397359687971/500000000000000000:ℚ) (2064719592402,2069512451726), powerIntervalFromScaled (21142515940736061/50000000000000000:ℚ) (2833478970244,2838735520196)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12578168010627,12591594469148), powerIntervalFromScaled (567930197/503872000:ℚ) (12934381941783,12949870591453)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (15136917749100449/250000000000000000:ℚ) (164297568624,165292696936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/4282912000:ℚ) (13736115140221,13756411232821), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14202049766016,14225241221575)⟩,⟨powerIntervalFromScaled (13811760490749551/250000000000000000:ℚ) (143660206310,144558852453), powerIntervalFromScaled (26740304265007413/200000000000000000:ℚ) (524430738511,526707913916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16820166098999,16860896151956), powerIntervalFromScaled (331943657/256974720:ℚ) (17338999792955,17383442330076)⟩,⟨powerIntervalFromScaled (90913034460199551/250000000000000000:ℚ) (2271716432347,2276670085266), powerIntervalFromScaled (89904326435027413/200000000000000000:ℚ) (3099126083647,3104466537353)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (29/64:ℚ) (1808968196782,1823344584204)⟩ ![
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12934381941783,12949870591453), powerIntervalFromScaled (116605334629/102789888000:ℚ) (13114485507777,13131034361194)⟩,⟨powerIntervalFromScaled (922817085063123/250000000000000000:ℚ) (2726649993,2759739144), powerIntervalFromScaled (9967137809450219/250000000000000000:ℚ) (89076039304,89696228662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14202049766016,14225241221575), powerIntervalFromScaled (10161559929/8565824000:ℚ) (14438136966440,14462822951481)⟩,⟨powerIntervalFromScaled (21724557796374781/250000000000000000:ℚ) (278950825594,280422137876), powerIntervalFromScaled (32371897672111877/250000000000000000:ℚ) (500392752394,502600208295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17338999792955,17383442330076), powerIntervalFromScaled (33427236763/25697472000:ℚ) (17601580380442,17647929655710)⟩,⟨powerIntervalFromScaled (100148308469849781/250000000000000000:ℚ) (2617668162597,2622829717017), powerIntervalFromScaled (111999565277836877/250000000000000000:ℚ) (3083750775403,3089087314413)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1808968196782,1823344584204), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (116605334629/102789888000:ℚ) (13114485507777,13131034361194), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13295921856691,13313550460455)⟩,⟨powerIntervalFromScaled (165244268704679/500000000000000000:ℚ) (79461978,80845294), powerIntervalFromScaled (37404963808560429/1000000000000000000:ℚ) (81128864305,81704942925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10161559929/8565824000:ℚ) (14438136966440,14462822951481), powerIntervalFromScaled (614351017/513949440:ℚ) (14676307290106,14702519301227)⟩,⟨powerIntervalFromScaled (94960182057739571/1000000000000000000:ℚ) (317672384919,319286929044), powerIntervalFromScaled (69283197769895321/500000000000000000:ℚ) (552623113825,554979993421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33427236763/25697472000:ℚ) (17601580380442,17647929655710), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17866273084266,17914563009248)⟩,⟨powerIntervalFromScaled (411304523457939571/1000000000000000000:ℚ) (2720850264231,2726060374626), powerIntervalFromScaled (229885383170945321/500000000000000000:ℚ) (3203198439716,3208562470481)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (31/64:ℚ) (2089260121866,2104460107868)⟩ ![
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13295921856691,13313550460455), powerIntervalFromScaled (39366827837/34263296000:ℚ) (13478692266754,13497420272723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (8853919058766623/250000000000000000:ℚ) (74886367705,75426995146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (614351017/513949440:ℚ) (14676307290106,14702519301227), powerIntervalFromScaled (30950421913/25697472000:ℚ) (14916563116254,14944332847137)⟩,⟨powerIntervalFromScaled (25655716776608377/250000000000000000:ℚ) (355924348898,357673531839), powerIntervalFromScaled (147249162096641439/1000000000000000000:ℚ) (604088629238,606585614146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17866273084266,17914563009248), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18133080105046,18183344775788)⟩,⟨powerIntervalFromScaled (105404861630608377/250000000000000000:ℚ) (2821402940561,2826654831039), powerIntervalFromScaled (471150354961741439/1000000000000000000:ℚ) (3320019969773,3325404551251)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2089260121866,2104460107868), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (39366827837/34263296000:ℚ) (13478692266754,13497420272723), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (33903556870218801/1000000000000000000:ℚ) (70248718909,70762514226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30950421913/25697472000:ℚ) (14916563116254,14944332847137), powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181)⟩,⟨powerIntervalFromScaled (109883528079781199/1000000000000000000:ℚ) (393418458413,395293713441), powerIntervalFromScaled (77766420117696523/500000000000000000:ℚ) (654523744828,657151750361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18133080105046,18183344775788), powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606)⟩,⟨powerIntervalFromScaled (431535226958981199/1000000000000000000:ℚ) (2919149731097,2924437182590), powerIntervalFromScaled (241066978988946523/500000000000000000:ℚ) (3434028304206,3439427112845)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (33/64:ℚ) (2391340209053,2407232436253)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099), powerIntervalFromScaled (119595632393/102789888000:ℚ) (13848240348816,13869226533387)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (32871393674414557/1000000000000000000:ℚ) (67137641276,67633184829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181), powerIntervalFromScaled (31416164039/25697472000:ℚ) (15403340716749,15434321751202)⟩,⟨powerIntervalFromScaled (116739486280185443/1000000000000000000:ℚ) (429898155225,431891002397), powerIntervalFromScaled (81707234780863229/500000000000000000:ℚ) (703686334583,706436534582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18673045835602,18727363019334)⟩,⟨powerIntervalFromScaled (441049168446185443/1000000000000000000:ℚ) (3013922824323,3019240157877), powerIntervalFromScaled (246359298187463229/500000000000000000:ℚ) (3545044761291,3550452074798)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2391340209053,2407232436253), powerIntervalFromScaled (67/128:ℚ) (2470290563613,2486333554500)⟩ ![
    ⟨⟨powerIntervalFromScaled (119595632393/102789888000:ℚ) (13848240348816,13869226533387), powerIntervalFromScaled (239938839227/205579776000:ℚ) (13941463135757,13963026310525)⟩,⟨powerIntervalFromScaled (1056412982197757/1000000000000000000:ℚ) (436084195,442566948), powerIntervalFromScaled (46494627451621/2000000000000000:ℚ) (40415332947,40744020040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31416164039/25697472000:ℚ) (15403340716749,15434321751202), powerIntervalFromScaled (21021733047/17131648000:ℚ) (15526342231406,15558146205297)⟩,⟨powerIntervalFromScaled (264525446134979/2000000000000000:ℚ) (516183027202,518436467908), powerIntervalFromScaled (158455576495002243/1000000000000000000:ℚ) (672622660131,675296262808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18673045835602,18727363019334), powerIntervalFromScaled (68950313093/51394944000:ℚ) (18809362119257,18864714026983)⟩,⟨powerIntervalFromScaled (918466469905579/2000000000000000:ℚ) (3197713140879,3203076054505), powerIntervalFromScaled (489112358663602243/1000000000000000000:ℚ) (3507095056747,3512500045990)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (67/128:ℚ) (2470290563613,2486333554500), powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209)⟩ ![
    ⟨⟨powerIntervalFromScaled (239938839227/205579776000:ℚ) (13941463135757,13963026310525), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14035020543081,14057165712178)⟩,⟨powerIntervalFromScaled (545625350274397/1000000000000000000:ℚ) (165642229,168343973), powerIntervalFromScaled (22999620143379721/1000000000000000000:ℚ) (39785999626,40110493700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21021733047/17131648000:ℚ) (15526342231406,15558146205297), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15649867174003,15682502181131)⟩,⟨powerIntervalFromScaled (135488289421520279/1000000000000000000:ℚ) (534730721872,537037269732), powerIntervalFromScaled (161988021545025603/1000000000000000000:ℚ) (694705167898,697433433644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68950313093/51394944000:ℚ) (18809362119257,18864714026983), powerIntervalFromScaled (1017399767/755808000:ℚ) (18946208882749,19002604198124)⟩,⟨powerIntervalFromScaled (463790278206620279/1000000000000000000:ℚ) (3244310439987,3249682405676), powerIntervalFromScaled (493998223244325603/1000000000000000000:ℚ) (3558541856600,3563949852467)⟩⟩]))

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209), powerIntervalFromScaled (69/128:ℚ) (2632331019539,2648647177127)⟩ ![
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14035020543081,14057165712178), powerIntervalFromScaled (241433988109/205579776000:ℚ) (14128912726968,14151644907433)⟩,⟨powerIntervalFromScaled (39086763428443/250000000000000000:ℚ) (26539873,27045450), powerIntervalFromScaled (22873239209334663/1000000000000000000:ℚ) (39466104675,39788461774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15649867174003,15682502181131), powerIntervalFromScaled (63530941267/51394944000:ℚ) (15773915834003,15807389992244)⟩,⟨powerIntervalFromScaled (138611423882865337/1000000000000000000:ℚ) (552886238758,555243852092), powerIntervalFromScaled (41354540356846557/250000000000000000:ℚ) (716363599768,719144473876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (18946208882749,19002604198124), powerIntervalFromScaled (23138685073/17131648000:ℚ) (19083586394438,19141033823698)⟩,⟨powerIntervalFromScaled (468245594757465337/1000000000000000000:ℚ) (3290073906568,3295453804656), powerIntervalFromScaled (124695636143196557/250000000000000000:ℚ) (3609149312923,3614559199645)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (69/128:ℚ) (2632331019539,2648647177127), powerIntervalFromScaled (35/64:ℚ) (2715427625452,2731865737151)⟩ ![
    ⟨⟨powerIntervalFromScaled (241433988109/205579776000:ℚ) (14128912726968,14151644907433), powerIntervalFromScaled (4843631251/4111595520:ℚ) (14223139843186,14246464064933)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22868494615981119/1000000000000000000:ℚ) (39454111153,39776388058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63530941267/51394944000:ℚ) (15773915834003,15807389992244), powerIntervalFromScaled (125027083/100774400:ℚ) (15898488499965,15932809951211)⟩,⟨powerIntervalFromScaled (141631816087518881/1000000000000000000:ℚ) (570626458452,573033120051), powerIntervalFromScaled (168745658378706509/1000000000000000000:ℚ) (737574534271,740405994410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23138685073/17131648000:ℚ) (19083586394438,19141033823698), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19221494921917,19280003193824)⟩,⟨powerIntervalFromScaled (472598872131018881/1000000000000000000:ℚ) (3334985329025,3340372101981), powerIntervalFromScaled (503464982640006509/1000000000000000000:ℚ) (3658898189328,3664308918133)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2715427625452,2731865737151), powerIntervalFromScaled (71/128:ℚ) (2799912753794,2816462771337)⟩ ![
    ⟨⟨powerIntervalFromScaled (4843631251/4111595520:ℚ) (14223139843186,14246464064933), powerIntervalFromScaled (80976378997/68526592000:ℚ) (14317702047093,14341623352886)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22985705942302153/1000000000000000000:ℚ) (39750739906,40074998624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125027083/100774400:ℚ) (15898488499965,15932809951211), powerIntervalFromScaled (63996683393/51394944000:ℚ) (16023585459553,16058762369644)⟩,⟨powerIntervalFromScaled (144549159735597847/1000000000000000000:ℚ) (587929347902,590383065303), powerIntervalFromScaled (42992544767450853/250000000000000000:ℚ) (758315537255,761195593406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19221494921917,19280003193824), powerIntervalFromScaled (13976359469/10278988800:ℚ) (19359934732016,19419512597806)⟩,⟨powerIntervalFromScaled (476849801930797847/1000000000000000000:ℚ) (3379026954439,3384419605645), powerIntervalFromScaled (127011300471500853/250000000000000000:ℚ) (3707769702872,3713180290792)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2799912753794,2816462771337), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (80976378997/68526592000:ℚ) (14317702047093,14341623352886), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14412599493640,14437122939062)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (11612594381120939/500000000000000000:ℚ) (40358990995,40687303296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63996683393/51394944000:ℚ) (16023585459553,16058762369644), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16149206999537,16185247558203)⟩,⟨powerIntervalFromScaled (73681576241879061/500000000000000000:ℚ) (604773906497,607272712077), powerIntervalFromScaled (87545697243852207/500000000000000000:ℚ) (778565117520,781491811773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13976359469/10278988800:ℚ) (19359934732016,19419512597806), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19498906090811,19559562324136)⟩,⟨powerIntervalFromScaled (240499039865029061/500000000000000000:ℚ) (3422181480822,3427579073333), powerIntervalFromScaled (256261435540502207/500000000000000000:ℚ) (3755745516518,3761155045165)⟩⟩]))

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (37/64:ℚ) (3061730638561,3078553906815)⟩ ![
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14412599493640,14437122939062), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14603400732436,14629143675005)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6719099230724147/200000000000000000:ℚ) (69315504616,69823846849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16149206999537,16185247558203), powerIntervalFromScaled (32347648291/25697472000:ℚ) (16402024963353,16439817483596)⟩,⟨powerIntervalFromScaled (28013050887215853/200000000000000000:ℚ) (561403083131,563784346957), powerIntervalFromScaled (190864145519495433/1000000000000000000:ℚ) (883440977106,886597224365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19498906090811,19559562324136), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19778444515024,19841283893779)⟩,⟨powerIntervalFromScaled (95007032712695853/200000000000000000:ℚ) (3360204014644,3365594257439), powerIntervalFromScaled (531010786537795433/1000000000000000000:ℚ) (3955892059264,3961287580080)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3061730638561,3078553906815), powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358)⟩ ![
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14603400732436,14629143675005), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14795544791128,14822527606313)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (17501211028237651/500000000000000000:ℚ) (73609593848,74142877741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32347648291/25697472000:ℚ) (16402024963353,16439817483596), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16656944667974,16696522193811)⟩,⟨powerIntervalFromScaled (72430000517612349/500000000000000000:ℚ) (589782612502,592241325030), powerIntervalFromScaled (196693917001214591/1000000000000000000:ℚ) (923254841425,926493304361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19778444515024,19841283893779), powerIntervalFromScaled (3552307633/2569747200:ℚ) (20060112308176,20125170194649)⟩,⟨powerIntervalFromScaled (241250978101162349/500000000000000000:ℚ) (3437869186856,3443268376872), powerIntervalFromScaled (539558717085014591/1000000000000000000:ℚ) (4049538728727,4054922537474)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358), powerIntervalFromScaled (39/64:ℚ) (3430447738199,3447481632681)⟩ ![
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14795544791128,14822527606313), powerIntervalFromScaled (124081079039/102789888000:ℚ) (14989032894904,15017276059722)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36904577123003689/1000000000000000000:ℚ) (79543724667,80110870773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16656944667974,16696522193811), powerIntervalFromScaled (32813390417/25697472000:ℚ) (16913968376071,16955364140397)⟩,⟨powerIntervalFromScaled (149235410561596311/1000000000000000000:ℚ) (616064593469,618593232816), powerIntervalFromScaled (202105493069619423/1000000000000000000:ℚ) (960707531428,964021023536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (20060112308176,20125170194649), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20343911572070,20411223505973)⟩,⟨powerIntervalFromScaled (489552174581796311/1000000000000000000:ℚ) (3511716447952,3517121752382), powerIntervalFromScaled (547691429627219423/1000000000000000000:ℚ) (4139279539130,4144649137025)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3430447738199,3447481632681), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (14989032894904,15017276059722), powerIntervalFromScaled (1040238779/856582400:ℚ) (15183866262653,15213390355230)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3930429663318213/100000000000000000:ℚ) (87235088296,87845156304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (16913968376071,16955364140397), powerIntervalFromScaled (826156537/642436800:ℚ) (17173098336609,17216345760228)⟩,⟨powerIntervalFromScaled (15318925148351787/100000000000000000:ℚ) (640124883761,642716088046), powerIntervalFromScaled (207096415033836969/1000000000000000000:ℚ) (995665173133,999046753872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20343911572070,20411223505973), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20629844396824,20699446094460)⟩,⟨powerIntervalFromScaled (49618357108341787/100000000000000000:ℚ) (3581629817330,3587038806151), powerIntervalFromScaled (555406448457036969/1000000000000000000:ℚ) (4224986232480,4230339588160)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564)⟩ ![
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15183866262653,15213390355230), powerIntervalFromScaled (125576227921/102789888000:ℚ) (15380046107040,15410871806171)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10550965872539179/250000000000000000:ℚ) (96823581766,97485763091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17173098336609,17216345760228), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17434336785030,17479469475695)⟩,⟨powerIntervalFromScaled (39179835976360821/250000000000000000:ℚ) (661852213579,664498769654), powerIntervalFromScaled (211664281858280397/1000000000000000000:ℚ) (1028005144111,1031448103794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20629844396824,20699446094460), powerIntervalFromScaled (36221689519/25697472000:ℚ) (20917912861023,20989840214454)⟩,⟨powerIntervalFromScaled (125598487481735821/250000000000000000:ℚ) (3647499868058,3652910492216), powerIntervalFromScaled (562701355734180397/1000000000000000000:ℚ) (4306536933802,4311872461987)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (125576227921/102789888000:ℚ) (15380046107040,15410871806171), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15577573634572,15609721719288)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (45605510639983351/1000000000000000000:ℚ) (108468703641,109192298839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17434336785030,17479469475695), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17697685943422,17744737694892)⟩,⟨powerIntervalFromScaled (159823557159016649/1000000000000000000:ℚ) (681147490644,683842320397), powerIntervalFromScaled (53951686855194163/250000000000000000:ℚ) (1057615528796,1061113371752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (20917912861023,20989840214454), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21208119031845,21282408108077)⟩,⟨powerIntervalFromScaled (508181164758316649/1000000000000000000:ℚ) (3709223587180,3714634156344), powerIntervalFromScaled (142393447184819163/250000000000000000:ℚ) (4383816012380,4389132552091)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442)⟩ ![
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15577573634572,15609721719288), powerIntervalFromScaled (42357125601/34263296000:ℚ) (15776450045665,15809941394807)⟩,⟨powerIntervalFromScaled (699623734392139/1000000000000000000:ℚ) (238429322,242188587), powerIntervalFromScaled (24755711662120949/500000000000000000:ℚ) (122346527971,123140910675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17697685943422,17744737694892), powerIntervalFromScaled (33744874669/25697472000:ℚ) (17963148020698,18012152811797)⟩,⟨powerIntervalFromScaled (81249903780379051/500000000000000000:ℚ) (697923248641,700659393297), powerIntervalFromScaled (219521517964607861/1000000000000000000:ℚ) (1084394671471,1087941097728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21208119031845,21282408108077), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21500464965208,21577152005377)⟩,⟨powerIntervalFromScaled (256771558201529051/500000000000000000:ℚ) (3766704254589,3772113414492), powerIntervalFromScaled (576021437322607861/1000000000000000000:ℚ) (4456713959930,4462010752289)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (42357125601/34263296000:ℚ) (15776450045665,15809941394807), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15976676534712,16011532126507)⟩,⟨powerIntervalFromScaled (2106079133838273/500000000000000000:ℚ) (3308439041,3347636773), powerIntervalFromScaled (13480935295444543/250000000000000000:ℚ) (138646929266,139521499077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33744874669/25697472000:ℚ) (17963148020698,18012152811797), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18230725212761,18281717206457)⟩,⟨powerIntervalFromScaled (41186514080380457/250000000000000000:ℚ) (712103215694,714873818477), powerIntervalFromScaled (111403174863661727/500000000000000000:ℚ) (1108250812228,1111839697929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21500464965208,21577152005377), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21794952705891,21874074124464)⟩,⟨powerIntervalFromScaled (129619437693130457/250000000000000000:ℚ) (3819851338953,3825258048335), powerIntervalFromScaled (291021020764011727/500000000000000000:ℚ) (4525127284263,4530403949884)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15976676534712,16011532126507), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16381184494520,16418831901735)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (42216855075847653/500000000000000000:ℚ) (267436654385,268863892135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18230725212761,18281717206457), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18772233660806,18827303280617)⟩,⟨powerIntervalFromScaled (70485578826602347/500000000000000000:ℚ) (566730911982,569126873692), powerIntervalFromScaled (12652302513676021/50000000000000000:ℚ) (1335420270853,1339377701232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21794952705891,21874074124464), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22390361733463,22474461841612)⟩,⟨powerIntervalFromScaled (248696953483102347/500000000000000000:ℚ) (3594437262572,3599846707788), powerIntervalFromScaled (30888095318651021/50000000000000000:ℚ) (4937744617363,4942868452644)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16381184494520,16418831901735), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16791106951134,16831631268863)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (97106750486205457/1000000000000000000:ℚ) (328248417264,329900833530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18772233660806,18827303280617), powerIntervalFromScaled (1090913437/803046000:ℚ) (19322228600814,19381514685692)⟩,⟨powerIntervalFromScaled (141998166142394543/1000000000000000000:ℚ) (572790275230,575202863230), powerIntervalFromScaled (257877982518063229/1000000000000000000:ℚ) (1372946000870,1376958551517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22390361733463,22474461841612), powerIntervalFromScaled (157715779/107072800:ℚ) (22994362255048,23083588770954)⟩,⟨powerIntervalFromScaled (503810973408094543/1000000000000000000:ℚ) (3662582761388,3667993512852), powerIntervalFromScaled (628085391044263229/1000000000000000000:ℚ) (5059107382382,5064176426121)⟩⟩])

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16791106951134,16831631268863), powerIntervalFromScaled (13230439789/10278988800:ℚ) (17206453249396,17249940352954)⟩,⟨powerIntervalFromScaled (2121476597400147/250000000000000000:ℚ) (9232133322,9327435083), powerIntervalFromScaled (6990384935061211/62500000000000000:ℚ) (403756240659,405665306760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19322228600814,19381514685692), powerIntervalFromScaled (1179165737/856582400:ℚ) (19880727148172,19944369978008)⟩,⟨powerIntervalFromScaled (8829125375438789/62500000000000000:ℚ) (568468426935,570869165932), powerIntervalFromScaled (65239264028949853/250000000000000000:ℚ) (1397030247467,1401077376606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22994362255048,23083588770954), powerIntervalFromScaled (19158764543/12848736000:ℚ) (23606970241110,23701472241611)⟩,⟨powerIntervalFromScaled (31779960714401289/62500000000000000:ℚ) (3712413017772,3717823542860), powerIntervalFromScaled (159166820619024853/250000000000000000:ℚ) (5160705297821,5165725179849)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (13230439789/10278988800:ℚ) (17206453249396,17249940352954), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17627232643787,17673769182320)⟩,⟨powerIntervalFromScaled (4388922815591293/200000000000000000:ℚ) (37140912922,37447619881), powerIntervalFromScaled (64333511163601/500000000000000:ℚ) (495753708401,497947515802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/856582400:ℚ) (19880727148172,19944369978008), powerIntervalFromScaled (527069327/377904000:ℚ) (20447746225250,20515887507077)⟩,⟨powerIntervalFromScaled (69380183775199/500000000000000:ℚ) (553756880302,556116920150), powerIntervalFromScaled (52453443679548707/200000000000000000:ℚ) (1407318468297,1411380181647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19158764543/12848736000:ℚ) (23606970241110,23701472241611), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24228201495938,24328129404510)⟩,⟨powerIntervalFromScaled (255692338422099/500000000000000:ℚ) (3743531825143,3748941709381), powerIntervalFromScaled (128698281628208707/200000000000000000:ℚ) (5241949951177,5246928403003)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17627232643787,17673769182320), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18485127298335,18538025718301)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (42246605763662873/200000000000000000:ℚ) (1024937916031,1028375119390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20447746225250,20515887507077), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21607412720850,21684981669142)⟩,⟨powerIntervalFromScaled (14163665865597127/200000000000000000:ℚ) (206694877171,207876651636), powerIntervalFromScaled (160341318588369913/500000000000000000:ℚ) (1889483465814,1894116431528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24228201495938,24328129404510), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25496596220362,25607832543381)⟩,⟨powerIntervalFromScaled (89772771279357127/200000000000000000:ℚ) (3092484207587,3097822984001), powerIntervalFromScaled (356483862300319913/500000000000000000:ℚ) (6091584527654,6096023912735)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18485127298335,18538025718301), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (203433635083362769/500000000000000000:ℚ) (2677952526217,2683143161132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21607412720850,21684981669142), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24029716287685,24127902385276)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (439963222360072417/1000000000000000000:ℚ) (3003056651210,3008370783661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25496596220362,25607832543381), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (147139811017987231/500000000000000000:ℚ) (1665988141050,1670382121151), powerIntervalFromScaled (854498872757472417/1000000000000000000:ℚ) (7942356893562,7945046532680)⟩⟩])

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T21Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T21Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T21Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T21Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T21Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T21Pack4Fast.wy smallRowParametersB5T21Pack4Fast.wz smallRowParametersB5T21Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB5T22Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(8669610273129/8000000000000:ℚ),(5324242273129/8000000000000:ℚ),(-350933/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1851535555624,1866049292571), powerIntervalFromScaled (3978399/1070728000:ℚ) (56397910,59643448)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (530983611849313229/500000000000000000:ℚ) (10919420512801,10920834275656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (18788821/107072800:ℚ) (233085897133,237177667451)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (458703369573113229/500000000000000000:ℚ) (8813509326859,8815145488298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (994636483669,1005321169876), powerIntervalFromScaled (379754819/3212184000:ℚ) (99320344878,101463815596)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (487947205714563229/500000000000000000:ℚ) (9648813567826,9649320556977)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB5T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (56397910,59643448), powerIntervalFromScaled (1530954473/12848736000:ℚ) (101013644279,103185582644)⟩,⟨powerIntervalFromScaled (863288658189981199/1000000000000000000:ℚ) (8062341093224,8064893637214), powerIntervalFromScaled (49606753191406061/50000000000000000:ℚ) (9884980599090,9885148671328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (233085897133,237177667451), powerIntervalFromScaled (1776981197/6424368000:ℚ) (622875475765,630932222132)⟩,⟨powerIntervalFromScaled (810513994241181199/1000000000000000000:ℚ) (7350612846053,7353938890717), powerIntervalFromScaled (48441605695291061/50000000000000000:ℚ) (9546682770371,9547333708978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (99320344878,101463815596), powerIntervalFromScaled (3002232961/12848736000:ℚ) (432654677110,438990945889)⟩,⟨powerIntervalFromScaled (829708121865481199/1000000000000000000:ℚ) (7607048720738,7610107246179), powerIntervalFromScaled (49110433456566061/50000000000000000:ℚ) (9740418260755,9740794786361)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (1530954473/12848736000:ℚ) (101013644279,103185582644), powerIntervalFromScaled (1515040877/8565824000:ℚ) (237102012479,241245203960)⟩,⟨powerIntervalFromScaled (966680134604706601/1000000000000000000:ℚ) (9515630764263,9516325152379), powerIntervalFromScaled (41046538626803221/40000000000000000:ℚ) (10385069205579,10385646774997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (622875475765,630932222132), powerIntervalFromScaled (1401204777/4282912000:ℚ) (895131642500,905189035922)⟩,⟨powerIntervalFromScaled (900285751408506601/1000000000000000000:ℚ) (8573574920505,8575514404669), powerIntervalFromScaled (38959091300859221/40000000000000000:ℚ) (9621055069466,9621601340878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (432654677110,438990945889), powerIntervalFromScaled (7487679607/25697472000:ℚ) (696990404314,705638439001)⟩,⟨powerIntervalFromScaled (920240811100606601/1000000000000000000:ℚ) (8853428508767,8855013267344), powerIntervalFromScaled (39719974495479221/40000000000000000:ℚ) (9897599713208,9897749441264)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (1515040877/8565824000:ℚ) (237102012479,241245203960), powerIntervalFromScaled (1507084079/6424368000:ℚ) (436378429482,442751666187)⟩,⟨powerIntervalFromScaled (123865005285032743/125000000000000000:ℚ) (9867249430323,9867443238092), powerIntervalFromScaled (261879973277770163/250000000000000000:ℚ) (10702781710088,10703851704428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (895131642500,905189035922), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1220942524913,1232887595904)⟩,⟨powerIntervalFromScaled (113988306163570243/125000000000000000:ℚ) (8736198911979,8737933868194), powerIntervalFromScaled (245429232527245163/250000000000000000:ℚ) (9733274448401,9733661193846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7487679607/25697472000:ℚ) (696990404314,705638439001), powerIntervalFromScaled (747574441/2141456000:ℚ) (1029821192526,1040716336682)⟩,⟨powerIntervalFromScaled (116390446903845243/125000000000000000:ℚ) (9007248072866,9008632302254), powerIntervalFromScaled (250382763481895163/250000000000000000:ℚ) (10022406688083,10022439705174)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB5T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (436378429482,442751666187), powerIntervalFromScaled (7511550001/25697472000:ℚ) (701798745720,710483826528)⟩,⟨powerIntervalFromScaled (249848390198528061/250000000000000000:ℚ) (9991116213684,9991129264605), powerIntervalFromScaled (131715269050008599/125000000000000000:ℚ) (10795616730392,10796833253927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1220942524913,1232887595904), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1601557470718,1615195890984)⟩,⟨powerIntervalFromScaled (227230588587128061/250000000000000000:ℚ) (8694345956114,8696133977688), powerIntervalFromScaled (121908217857121099/125000000000000000:ℚ) (9639708150560,9640228038118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (1029821192526,1040716336682), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1433166087125,1446114089805)⟩,⟨powerIntervalFromScaled (231457633616603061/250000000000000000:ℚ) (8932329924438,8933812307751), powerIntervalFromScaled (124297234511958599/125000000000000000:ℚ) (9917737152848,9917857558574)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (701798745720,710483826528), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1035749207608,1046679253897)⟩,⟨powerIntervalFromScaled (496090039741929441/500000000000000000:ℚ) (9885637719989,9885804837566), powerIntervalFromScaled (835901494132293/800000000000000:ℚ) (10663298248351,10664306281886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1601557470718,1615195890984), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2038091708731,2053155111035)⟩,⟨powerIntervalFromScaled (445766246885029441/500000000000000000:ℚ) (8451721264009,8453811037407), powerIntervalFromScaled (763920796132453/800000000000000:ℚ) (9346233918450,9347162703604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1433166087125,1446114089805), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1908778570145,1923469862076)⟩,⟨powerIntervalFromScaled (452250509332979441/500000000000000000:ℚ) (8632452645282,8634318598915), powerIntervalFromScaled (777392106819893/800000000000000:ℚ) (9588695053039,9589286970113)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1035749207608,1046679253897), powerIntervalFromScaled (747574441/1606092000:ℚ) (1917032589497,1931748820202)⟩,⟨powerIntervalFromScaled (921616408616683307/1000000000000000000:ℚ) (8872825053876,8874384740594), powerIntervalFromScaled (512057539619712769/500000000000000000:ℚ) (10354755622457,10355286950606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2038091708731,2053155111035), powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364)⟩,⟨powerIntervalFromScaled (804820364500483307/1000000000000000000:ℚ) (7275083906537,7278486260672), powerIntervalFromScaled (461940414563562769/500000000000000000:ℚ) (8904783736541,8906301977964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1908778570145,1923469862076), powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364)⟩,⟨powerIntervalFromScaled (804820364500483307/1000000000000000000:ℚ) (7275083906537,7278486260672), powerIntervalFromScaled (468406071492862769/500000000000000000:ℚ) (9087985658878,9089263086260)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB5T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB5T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T22Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1917032589497,1931748820202), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3093543785327,3110393001507)⟩,⟨powerIntervalFromScaled (8166506998493/10000000000000:ℚ) (7432296172270,7435538407304), powerIntervalFromScaled (948885450413416693/1000000000000000000:ℚ) (9260097280698,9261143531260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364), powerIntervalFromScaled (51477517/75580800:ℚ) (4362397034202,4379183345083)⟩,⟨powerIntervalFromScaled (6897716654917/10000000000000:ℚ) (5803427764818,5808070796992), powerIntervalFromScaled (832301851113916693/1000000000000000000:ℚ) (7641914793238,7644935955868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364), powerIntervalFromScaled (2978362567/4282912000:ℚ) (4562837200989,4579442281036)⟩,⟨powerIntervalFromScaled (1674364429741/2500000000000:ℚ) (5558247464373,5563047259263), powerIntervalFromScaled (832301851113916693/1000000000000000000:ℚ) (7641914793238,7644935955868)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3093543785327,3110393001507), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4576012359780,4592604080902)⟩,⟨powerIntervalFromScaled (544850279737947/800000000000000:ℚ) (5696391612422,5701104991004), powerIntervalFromScaled (218895919505096939/250000000000000000:ℚ) (8231128054099,8233483311679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4362397034202,4379183345083), powerIntervalFromScaled (837540147/1070728000:ℚ) (5882814902910,5897282319924)⟩,⟨powerIntervalFromScaled (440476020616187/800000000000000:ℚ) (4171470336077,4176834136430), powerIntervalFromScaled (187174588283221939/250000000000000000:ℚ) (6544025162133,6548104740575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/4282912000:ℚ) (4562837200989,4579442281036), powerIntervalFromScaled (306420629/377904000:ℚ) (6357741465668,6371086455143)⟩,⟨powerIntervalFromScaled (402571689798667/800000000000000:ℚ) (3656232645150,3661643354165), powerIntervalFromScaled (182163584113546939/250000000000000000:ℚ) (6288949256404,6293237547014)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4576012359780,4592604080902), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6373484113397,6386789021373)⟩,⟨powerIntervalFromScaled (136367750875929837/250000000000000000:ℚ) (4114716207065,4120089981499), powerIntervalFromScaled (806974109021293399/1000000000000000000:ℚ) (7303625314587,7306998967048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5882814902910,5897282319924), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7649532023751,7659026894699)⟩,⟨powerIntervalFromScaled (104561804042779837/250000000000000000:ℚ) (2788402169925,2793640938655), powerIntervalFromScaled (676293854708293399/1000000000000000000:ℚ) (5638046709719,5642797193307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6357741465668,6371086455143), powerIntervalFromScaled (11901515071/12848736000:ℚ) (8475442567179,8481935524200)⟩,⟨powerIntervalFromScaled (83989088305254837/250000000000000000:ℚ) (2022783042339,2027539701284), powerIntervalFromScaled (628801198432493399/1000000000000000000:ℚ) (5067557028923,5072622097456)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6373484113397,6386789021373), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8493812011586,8500233840652)⟩,⟨powerIntervalFromScaled (20660795615783939/50000000000000000:ℚ) (2739395442560,2744613663605), powerIntervalFromScaled (744424372205918801/1000000000000000000:ℚ) (6489365715790,6493491267466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7649532023751,7659026894699), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9667396644739,9668910697279)⟩,⟨powerIntervalFromScaled (14817411332648939/50000000000000000:ℚ) (1683173942611,1687587794626), powerIntervalFromScaled (616819581170518801/1000000000000000000:ℚ) (4926713328201,4931841928107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11901515071/12848736000:ℚ) (8475442567179,8481935524200), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10918443037618,10922906204930)⟩,⟨powerIntervalFromScaled (8547433794393939/50000000000000000:ℚ) (751725199944,754589906674), powerIntervalFromScaled (534228526827718801/1000000000000000000:ℚ) (3991062280444,3996453780547)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB5T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8493812011586,8500233840652), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10939386178687,10943955450608)⟩,⟨powerIntervalFromScaled (142811080248836771/500000000000000000:ℚ) (1594673779431,1598982480760), powerIntervalFromScaled (68882638496498213/100000000000000000:ℚ) (5791779169150,5796429998599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9667396644739,9668910697279), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11931007810882,11940809446182)⟩,⟨powerIntervalFromScaled (92968380470136771/500000000000000000:ℚ) (850227504505,853313148562), powerIntervalFromScaled (57146792164968213/100000000000000000:ℚ) (4405191715674,4410502648168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10918443037618,10922906204930), powerIntervalFromScaled (14867942441/12848736000:ℚ) (13686408563495,13706400097467)⟩,⟨powerIntervalFromScaled (4688847905886771/500000000000000000:ℚ) (10687719424,10795723733), powerIntervalFromScaled (44636328236178213/100000000000000000:ℚ) (3067276051090,3072608270395)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10939386178687,10943955450608), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13710040924058,13730177151404)⟩,⟨powerIntervalFromScaled (163264950570819603/1000000000000000000:ℚ) (702743219644,705491124294), powerIntervalFromScaled (641286582069505457/1000000000000000000:ℚ) (5215656345813,5220648409743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11931007810882,11940809446182), powerIntervalFromScaled (762384863/642436800:ℚ) (14449049789081,14473805296006)⟩,⟨powerIntervalFromScaled (88902136110619603/1000000000000000000:ℚ) (288425827886,289932881757), powerIntervalFromScaled (542124418850005457/1000000000000000000:ℚ) (4077782631417,4083162279738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14867942441/12848736000:ℚ) (13686408563495,13706400097467), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16791106951134,16831631268863)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (366584343588705457/1000000000000000000:ℚ) (2298603717677,2303576164245)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB5T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13710040924058,13730177151404), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16817469121373,16858180070151)⟩,⟨powerIntervalFromScaled (11915483667475147/250000000000000000:ℚ) (115709173437,116470008049), powerIntervalFromScaled (120590440158242873/200000000000000000:ℚ) (4765284975022,4770479105148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14449049789081,14473805296006), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17226482814797,17270113991325)⟩,⟨powerIntervalFromScaled (1617135638125147/250000000000000000:ℚ) (6202644296,6270337283), powerIntervalFromScaled (105810262857782873/200000000000000000:ℚ) (3934523305151,3939921044725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16791106951134,16831631268863), powerIntervalFromScaled (5944789937/4282912000:ℚ) (20237381945579,20303845588595)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (74226154293624853/250000000000000000:ℚ) (1687805936762,1692225100461)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16817469121373,16858180070151), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18499000726176,18552003583998)⟩,⟨powerIntervalFromScaled (117626657767727583/1000000000000000000:ℚ) (434693207088,436701162976), powerIntervalFromScaled (427528224342607347/1000000000000000000:ℚ) (2879522708470,2884796332619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17226482814797,17270113991325), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18713480823144,18768104448191)⟩,⟨powerIntervalFromScaled (96016571348427583/1000000000000000000:ℚ) (322863419353,324496616105), powerIntervalFromScaled (386626855000207347/1000000000000000000:ℚ) (2485048191236,2490138517087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (20237381945579,20303845588595), powerIntervalFromScaled (37151953307/25697472000:ℚ) (22090024066479,22171603404601)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (244333324292572417/1000000000000000000:ℚ) (1268596463417,1272451866321)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18499000726176,18552003583998), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (75321170797876639/1000000000000000000:ℚ) (226231411384,227494686526), powerIntervalFromScaled (202739963691312769/500000000000000000:ℚ) (2664584685608,2669769045812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18713480823144,18768104448191), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (75321170797876639/1000000000000000000:ℚ) (226231411384,227494686526), powerIntervalFromScaled (192015958842912769/500000000000000000:ℚ) (2460649724072,2465725828306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37151953307/25697472000:ℚ) (22090024066479,22171603404601), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24029716287685,24127902385276)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (304148398196823361/1000000000000000000:ℚ) (1748478113306,1752965143828)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB5T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB5T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T22Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T22Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1851535555624,1866049292571), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3019233303201,3036019516670)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (84186625688149853/250000000000000000:ℚ) (2029757094724,2034519861747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (120138137/321218400:ℚ) (1195148397449,1206960420655)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (120117697441299853/250000000000000000:ℚ) (3416686444854,3422083452823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (994636483669,1005321169876), powerIntervalFromScaled (49037531/100380750:ℚ) (2128025483747,2143325065214)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (105609102487024853/250000000000000000:ℚ) (2829416302897,2834671293753)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3019233303201,3036019516670), powerIntervalFromScaled (739617643/1070728000:ℚ) (4497267304274,4513936241841)⟩,⟨powerIntervalFromScaled (68761175877694543/1000000000000000000:ℚ) (197957852759,199102311390), powerIntervalFromScaled (286719482060713229/500000000000000000:ℚ) (4427470374002,4432775300231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1195148397449,1206960420655), powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650)⟩,⟨powerIntervalFromScaled (276031169896794543/1000000000000000000:ℚ) (1516836078072,1521046334066), powerIntervalFromScaled (377923727348313229/500000000000000000:ℚ) (6635778812033,6639779713393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2128025483747,2143325065214), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3730645791026,3747714491036)⟩,⟨powerIntervalFromScaled (145383350958194543/1000000000000000000:ℚ) (592907052865,595374167320), powerIntervalFromScaled (331279873033413229/500000000000000000:ℚ) (5471090587296,5475942316472)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB5T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4497267304274,4513936241841), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4916391099689,4932578284606)⟩,⟨powerIntervalFromScaled (380349387993781199/1000000000000000000:ℚ) (2426156833581,2431212224408), powerIntervalFromScaled (122214641278236877/250000000000000000:ℚ) (3504429185556,3509833988912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650), powerIntervalFromScaled (713423611/1284873600:ℚ) (2806028492873,2822586148063)⟩,⟨powerIntervalFromScaled (591348601648081199/1000000000000000000:ℚ) (4631528132497,4636770484257), powerIntervalFromScaled (174014378672811877/250000000000000000:ℚ) (5881076291354,5885666473482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3730645791026,3747714491036), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4207067789443,4223965336603)⟩,⟨powerIntervalFromScaled (451210682794081199/1000000000000000000:ℚ) (3116201939716,3121546609687), powerIntervalFromScaled (141380179109436877/250000000000000000:ℚ) (4338187264332,4343515259933)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4916391099689,4932578284606), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5355633176335,5371138220854)⟩,⟨powerIntervalFromScaled (99975426463874551/250000000000000000:ℚ) (2611050289716,2616208528234), powerIntervalFromScaled (25025079682511061/50000000000000000:ℚ) (3627388341791,3632798653529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2806028492873,2822586148063), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3216741753832,3233677291969)⟩,⟨powerIntervalFromScaled (153411949685999551/250000000000000000:ℚ) (4889640605448,4894784951415), powerIntervalFromScaled (35576892716591061/50000000000000000:ℚ) (6073693863629,6078146485343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4207067789443,4223965336603), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4714365312547,4730806252386)⟩,⟨powerIntervalFromScaled (115983725675574551/250000000000000000:ℚ) (3245792774452,3251165011880), powerIntervalFromScaled (28571696233741061/50000000000000000:ℚ) (4404807761568,4410118796126)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB5T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5355633176335,5371138220854), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5815121493824,5829734794599)⟩,⟨powerIntervalFromScaled (407831175540806601/1000000000000000000:ℚ) (2687252799761,2692447742211), powerIntervalFromScaled (20028060498579221/40000000000000000:ℚ) (3629511364732,3634921717171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3216741753832,3233677291969), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3657722476571,3674793364351)⟩,⟨powerIntervalFromScaled (623325318565606601/1000000000000000000:ℚ) (5003031810518,5008126708490), powerIntervalFromScaled (28583626188591221/40000000000000000:ℚ) (6111911002507,6116335255161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4714365312547,4730806252386), powerIntervalFromScaled (190739977/256974720:ℚ) (5252799943536,5268480142357)⟩,⟨powerIntervalFromScaled (463956640765006601/1000000000000000000:ℚ) (3246015598165,3251387876354), powerIntervalFromScaled (22593131953731221/40000000000000000:ℚ) (4330407324137,4335737202862)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5815121493824,5829734794599), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6052496848327,6066582865279)⟩,⟨powerIntervalFromScaled (53567115296382743/125000000000000000:ℚ) (2889481969395,2894759143702), powerIntervalFromScaled (236680692394637381/500000000000000000:ℚ) (3342871810309,3348259698391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3657722476571,3674793364351), powerIntervalFromScaled (331943657/513949440:ℚ) (3889654176110,3906695396154)⟩,⟨powerIntervalFromScaled (80565708660445243/125000000000000000:ℚ) (5254298464501,5259270456627), powerIntervalFromScaled (344550643257287381/500000000000000000:ℚ) (5795165986726,5799814552669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5252799943536,5268480142357), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5533772368183,5548952493819)⟩,⟨powerIntervalFromScaled (60037494939632743/125000000000000000:ℚ) (3414906776463,3420303592334), powerIntervalFromScaled (264796769909037381/500000000000000000:ℚ) (3940432793247,3945829936249)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6052496848327,6066582865279), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6294979900730,6308482890206)⟩,⟨powerIntervalFromScaled (3384765413271887/8000000000000000:ℚ) (2835888120940,2841145591386), powerIntervalFromScaled (116495102381570163/250000000000000000:ℚ) (3266781279161,3272157257579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3889654176110,3906695396154), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4129260218291,4146203571240)⟩,⟨powerIntervalFromScaled (5114588868444687/8000000000000000:ℚ) (5192282298781,5197286299915), powerIntervalFromScaled (170566169186995163/250000000000000000:ℚ) (5711125076144,5715828945670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5533772368183,5548952493819), powerIntervalFromScaled (1557/2000:ℚ) (5822622208384,5837219523193)⟩,⟨powerIntervalFromScaled (3761776106882287/8000000000000000:ℚ) (3310440048077,3315823174675), powerIntervalFromScaled (129463214385170163/250000000000000000:ℚ) (3813108038970,3818515119786)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB5T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6294979900730,6308482890206), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6542585535474,6555448670005)⟩,⟨powerIntervalFromScaled (103724269111603061/250000000000000000:ℚ) (2755739892956,2760965109091), powerIntervalFromScaled (227939323523350999/500000000000000000:ℚ) (3163548402612,3168904045928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4129260218291,4146203571240), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4376574664118,4393349533689)⟩,⟨powerIntervalFromScaled (157776747519503061/250000000000000000:ℚ) (5094805830004,5099857938292), powerIntervalFromScaled (336225307645300999/500000000000000000:ℚ) (5591166683690,5595946338955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5822622208384,5837219523193), powerIntervalFromScaled (10235612039/12848736000:ℚ) (6119379212140,6133308823086)⟩,⟨powerIntervalFromScaled (114277765284578061/250000000000000000:ℚ) (3176086360394,3181444734499), powerIntervalFromScaled (251557208140650999/500000000000000000:ℚ) (3655166091264,3660576791560)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6542585535474,6555448670005), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6795328413339,6807493795475)⟩,⟨powerIntervalFromScaled (201989628207242959/500000000000000000:ℚ) (2650148796401,2655326269802), powerIntervalFromScaled (55387680225108599/125000000000000000:ℚ) (3034492229870,3039815465500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4376574664118,4393349533689), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4631630802214,4648164201559)⟩,⟨powerIntervalFromScaled (309956107903042959/500000000000000000:ℚ) (4962946428392,4968059242818), powerIntervalFromScaled (82462816117058599/125000000000000000:ℚ) (5436558081155,5441429824951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10235612039/12848736000:ℚ) (6119379212140,6133308823086), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6424072551192,6437247445293)⟩,⟨powerIntervalFromScaled (220501945716342959/500000000000000000:ℚ) (3013469525472,3018786726641), powerIntervalFromScaled (60677759266783599/125000000000000000:ℚ) (3468395398777,3473797396178)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (5/32:ℚ) (181405836657,184804718649)⟩ ![
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6795328413339,6807493795475), powerIntervalFromScaled (8744993143/10278988800:ℚ) (7053222978671,7064631654407)⟩,⟨powerIntervalFromScaled (195192419716429441/500000000000000000:ℚ) (2520517177008,2525627549995), powerIntervalFromScaled (427700203872126767/1000000000000000000:ℚ) (2881219956021,2886494188759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4631630802214,4648164201559), powerIntervalFromScaled (9230075677/12848736000:ℚ) (4894461186181,4910677802193)⟩,⟨powerIntervalFromScaled (302890112327129441/500000000000000000:ℚ) (4798066882266,4803248346318), powerIntervalFromScaled (644069964984626767/1000000000000000000:ℚ) (5248856467291,5253831311470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6424072551192,6437247445293), powerIntervalFromScaled (713423611/856582400:ℚ) (6736730844920,6749061923351)⟩,⟨powerIntervalFromScaled (210970906269229441/500000000000000000:ℚ) (2824564075479,2829817192994), powerIntervalFromScaled (464825790086826767/1000000000000000000:ℚ) (3254928698541,3260302588800)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (181405836657,184804718649), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (8744993143/10278988800:ℚ) (7053222978671,7064631654407), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7316283466264,7326875438072)⟩,⟨powerIntervalFromScaled (374162212875470919/1000000000000000000:ℚ) (2368553214697,2373572400762), powerIntervalFromScaled (327787555496213/800000000000000:ℚ) (2705646581402,2710849903946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/12848736000:ℚ) (4894461186181,4910677802193), powerIntervalFromScaled (157715779/214145600:ℚ) (5165097669247,5180919904953)⟩,⟨powerIntervalFromScaled (588757766187370919/1000000000000000000:ℚ) (4601828601740,4607080896387), powerIntervalFromScaled (500488498895413/800000000000000:ℚ) (5029928861367,5035011472761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/856582400:ℚ) (6736730844920,6749061923351), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7057382182755,7068778293676)⟩,⟨powerIntervalFromScaled (399971927315070919/1000000000000000000:ℚ) (2611722061348,2616880637583), powerIntervalFromScaled (353106926196293/800000000000000:ℚ) (3017272293781,3022590602445)⟩⟩]))

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB5T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (1/16:ℚ) (25066912060,25771638884)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7316283466264,7326875438072), powerIntervalFromScaled (22983844519/25697472000:ℚ) (7857958138618,7866732598829)⟩,⟨powerIntervalFromScaled (328118030753983307/1000000000000000000:ℚ) (1954014650897,1958709166892), powerIntervalFromScaled (19661744138375293/50000000000000000:ℚ) (2547522914743,2552648058686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5165097669247,5180919904953), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5729913034611,5744704784653)⟩,⟨powerIntervalFromScaled (540320812171583307/1000000000000000000:ℚ) (4057921559411,4063304163455), powerIntervalFromScaled (30417673123460293/50000000000000000:ℚ) (4827957281215,4833126909537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7057382182755,7068778293676), powerIntervalFromScaled (1899994559/2141456000:ℚ) (7722773823652,7732018489006)⟩,⟨powerIntervalFromScaled (341589441736283307/1000000000000000000:ℚ) (2072668078247,2077467656818), powerIntervalFromScaled (20956250555920293/50000000000000000:ℚ) (2796980433049,2802222667625)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (25066912060,25771638884), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (22983844519/25697472000:ℚ) (7857958138618,7866732598829), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (70516761891872551/250000000000000000:ℚ) (1565677405475,1569950102049), powerIntervalFromScaled (170947093069212769/500000000000000000:ℚ) (2075377790854,2080179649822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5729913034611,5744704784653), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (122702356018872551/250000000000000000:ℚ) (3524937718918,3530343875733), powerIntervalFromScaled (277349348269562769/500000000000000000:ℚ) (4217100559214,4222455516816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/2141456000:ℚ) (7722773823652,7732018489006), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (70516761891872551/250000000000000000:ℚ) (1565677405475,1569950102049), powerIntervalFromScaled (177706308817512769/500000000000000000:ℚ) (2196703150328,2201601878261)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB5T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T22Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9608384504233,9610161729944)⟩,⟨powerIntervalFromScaled (208342283757/1250000000000:ℚ) (724344674211,727144689534), powerIntervalFromScaled (298542473476416693/1000000000000000000:ℚ) (1701464647220,1705899365177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7614823949609,7624436260785)⟩,⟨powerIntervalFromScaled (730492747843/2000000000000:ℚ) (2286322553737,2291286473744), powerIntervalFromScaled (507956820795416693/1000000000000000000:ℚ) (3706824719261,3712235318922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (1066432811/1070728000:ℚ) (9913553889389,9913952376024)⟩,⟨powerIntervalFromScaled (170368452997/1250000000000:ℚ) (539400491084,541720259039), powerIntervalFromScaled (298542473476416693/1000000000000000000:ℚ) (1701464647220,1705899365177)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9608384504233,9610161729944), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10876621148520,10880872995141)⟩,⟨powerIntervalFromScaled (41788766598827/800000000000000:ℚ) (132335493417,133179370503), powerIntervalFromScaled (56024901532446939/250000000000000000:ℚ) (1117688214393,1121293687265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7614823949609,7624436260785), powerIntervalFromScaled (510724979/535364000:ℚ) (9032374579271,9036631243571)⟩,⟨powerIntervalFromScaled (189328106724427/800000000000000:ℚ) (1210655286177,1214418037696), powerIntervalFromScaled (105863915398046939/250000000000000000:ℚ) (2839423962822,2844682778803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1070728000:ℚ) (9913553889389,9913952376024), powerIntervalFromScaled (429021187/401523000:ℚ) (11530599083563,11538239654277)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (48395666903546939/250000000000000000:ℚ) (901937525687,905132289952)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB5T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10876621148520,10880872995141), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12227269696173,12238710874626)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (176913230147293399/1000000000000000000:ℚ) (790462710932,793416444136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9032374579271,9036631243571), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10577850236714,10580614473082)⟩,⟨powerIntervalFromScaled (31522114583204837/250000000000000000:ℚ) (481265569519,483416336699), powerIntervalFromScaled (361337887072193399/1000000000000000000:ℚ) (2250566619456,2255505160487)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11530599083563,11538239654277), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13278484064803,13296008388385)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36362733299370163/250000000000000000:ℚ) (593310906091,595779104774)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12227269696173,12238710874626), powerIntervalFromScaled (567930197/503872000:ℚ) (12934381941783,12949870591453)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (23909375610450449/250000000000000000:ℚ) (320997625310,322624132094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10577850236714,10580614473082), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11397292885121,11404228299950)⟩,⟨powerIntervalFromScaled (6140823319293939/50000000000000000:ℚ) (463078924059,465174751178), powerIntervalFromScaled (65144862096925449/250000000000000000:ℚ) (1394069485290,1398112396731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13278484064803,13296008388385), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14202049766016,14225241221575)⟩,⟨powerIntervalFromScaled (2370983605299551/250000000000000000:ℚ) (10865581671,10975117128), powerIntervalFromScaled (7964241288831061/50000000000000000:ℚ) (677786216354,680472695318)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12934381941783,12949870591453), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (88334589367318801/1000000000000000000:ℚ) (285732124979,287229065053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11397292885121,11404228299950), powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181)⟩,⟨powerIntervalFromScaled (22671541810388123/250000000000000000:ℚ) (296945274268,298484072630), powerIntervalFromScaled (242043495033518801/1000000000000000000:ℚ) (1251215780807,1255043808285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14202049766016,14225241221575), powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181)⟩,⟨powerIntervalFromScaled (38432193055981199/1000000000000000000:ℚ) (84413877500,85008322953), powerIntervalFromScaled (50507977614611877/250000000000000000:ℚ) (960195114355,963507594638)⟩⟩]))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB5T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB5T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14035020543081,14057165712178)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (50866132789679721/1000000000000000000:ℚ) (127282196278,128101179459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12687979022121,12702036227343)⟩,⟨powerIntervalFromScaled (54907041412086771/500000000000000000:ℚ) (393054230714,394928287244), powerIntervalFromScaled (192193964283679721/1000000000000000000:ℚ) (892473727139,895648854620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15649867174003,15682502181131)⟩,⟨powerIntervalFromScaled (98744747164920279/1000000000000000000:ℚ) (336392338647,338073574396), powerIntervalFromScaled (94116256277313229/500000000000000000:ℚ) (865651944159,868770609789)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14035020543081,14057165712178), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14412599493640,14437122939062)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (25746669581720939/500000000000000000:ℚ) (129588212538,130418591841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12687979022121,12702036227343), powerIntervalFromScaled (429003239/377904000:ℚ) (13134696043251,13151364593790)⟩,⟨powerIntervalFromScaled (25046094604503443/250000000000000000:ℚ) (343602112833,345308619411), powerIntervalFromScaled (93098745629720939/500000000000000000:ℚ) (851974835120,855064240530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15649867174003,15682502181131), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16149206999537,16185247558203)⟩,⟨powerIntervalFromScaled (54995661964379061/500000000000000000:ℚ) (393984040075,395861155175), powerIntervalFromScaled (50800979505821557/250000000000000000:ℚ) (968367087580,971695656488)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB5T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (37/64:ℚ) (3061730638561,3078553906815)⟩ ![
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14412599493640,14437122939062), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14603400732436,14629143675005)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6719099230724147/200000000000000000:ℚ) (69315504616,69823846849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13134696043251,13151364593790), powerIntervalFromScaled (1960339421/1713164800:ℚ) (13361157436871,13379177105435)⟩,⟨powerIntervalFromScaled (115199892296604567/1000000000000000000:ℚ) (421617038655,423583606680), powerIntervalFromScaled (32277168238504147/200000000000000000:ℚ) (690924744559,693643726536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16149206999537,16185247558203), powerIntervalFromScaled (32347648291/25697472000:ℚ) (16402024963353,16439817483596)⟩,⟨powerIntervalFromScaled (28013050887215853/200000000000000000:ℚ) (561403083131,563784346957), powerIntervalFromScaled (190864145519495433/1000000000000000000:ℚ) (883440977106,886597224365)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3061730638561,3078553906815), powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358)⟩ ![
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14603400732436,14629143675005), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14795544791128,14822527606313)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (17501211028237651/500000000000000000:ℚ) (73609593848,74142877741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1960339421/1713164800:ℚ) (13361157436871,13379177105435), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13589690717556,13609092072638)⟩,⟨powerIntervalFromScaled (112049095116085409/1000000000000000000:ℚ) (404830014581,406742570051), powerIntervalFromScaled (79613375806487651/500000000000000000:ℚ) (677424193025,680109771110)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32347648291/25697472000:ℚ) (16402024963353,16439817483596), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16656944667974,16696522193811)⟩,⟨powerIntervalFromScaled (72430000517612349/500000000000000000:ℚ) (589782612502,592241325030), powerIntervalFromScaled (196693917001214591/1000000000000000000:ℚ) (923254841425,926493304361)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358), powerIntervalFromScaled (39/64:ℚ) (3430447738199,3447481632681)⟩ ![
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14795544791128,14822527606313), powerIntervalFromScaled (124081079039/102789888000:ℚ) (14989032894904,15017276059722)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36904577123003689/1000000000000000000:ℚ) (79543724667,80110870773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13589690717556,13609092072638), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13820298338300,13841112150639)⟩,⟨powerIntervalFromScaled (109319705906180577/1000000000000000000:ℚ) (390464411662,392329931965), powerIntervalFromScaled (157489984480203689/1000000000000000000:ℚ) (666625948637,669284524069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16656944667974,16696522193811), powerIntervalFromScaled (32813390417/25697472000:ℚ) (16913968376071,16955364140397)⟩,⟨powerIntervalFromScaled (149235410561596311/1000000000000000000:ℚ) (616064593469,618593232816), powerIntervalFromScaled (202105493069619423/1000000000000000000:ℚ) (960707531428,964021023536)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3430447738199,3447481632681), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (14989032894904,15017276059722), powerIntervalFromScaled (1040238779/856582400:ℚ) (15183866262653,15213390355230)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3930429663318213/100000000000000000:ℚ) (87235088296,87845156304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13820298338300,13841112150639), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14052982735775,14075239977209)⟩,⟨powerIntervalFromScaled (107014163268063031/1000000000000000000:ℚ) (378458784693,380284400017), powerIntervalFromScaled (15617775229358213/100000000000000000:ℚ) (658503846554,661141941827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (16913968376071,16955364140397), powerIntervalFromScaled (826156537/642436800:ℚ) (17173098336609,17216345760228)⟩,⟨powerIntervalFromScaled (15318925148351787/100000000000000000:ℚ) (640124883761,642716088046), powerIntervalFromScaled (207096415033836969/1000000000000000000:ℚ) (995665173133,999046753872)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB5T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564)⟩ ![
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15183866262653,15213390355230), powerIntervalFromScaled (125576227921/102789888000:ℚ) (15380046107040,15410871806171)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10550965872539179/250000000000000000:ℚ) (96823581766,97485763091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14052982735775,14075239977209), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14287746330553,14311478172901)⟩,⟨powerIntervalFromScaled (105134848421119603/1000000000000000000:ℚ) (368761144928,370554117425), powerIntervalFromScaled (38823054044489179/250000000000000000:ℚ) (653040686892,655664923696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17173098336609,17216345760228), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17434336785030,17479469475695)⟩,⟨powerIntervalFromScaled (39179835976360821/250000000000000000:ℚ) (661852213579,664498769654), powerIntervalFromScaled (211664281858280397/1000000000000000000:ℚ) (1028005144111,1031448103794)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (125576227921/102789888000:ℚ) (15380046107040,15410871806171), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15577573634572,15609721719288)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (45605510639983351/1000000000000000000:ℚ) (108468703641,109192298839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14287746330553,14311478172901), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14524591527348,14549829341298)⟩,⟨powerIntervalFromScaled (25921021984655837/250000000000000000:ℚ) (361329809100,363097513259), powerIntervalFromScaled (154835488288683351/1000000000000000000:ℚ) (650228637953,652845715180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17434336785030,17479469475695), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17697685943422,17744737694892)⟩,⟨powerIntervalFromScaled (159823557159016649/1000000000000000000:ℚ) (681147490644,683842320397), powerIntervalFromScaled (53951686855194163/250000000000000000:ℚ) (1057615528796,1061113371752)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442)⟩ ![
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15577573634572,15609721719288), powerIntervalFromScaled (42357125601/34263296000:ℚ) (15776450045665,15809941394807)⟩,⟨powerIntervalFromScaled (699623734392139/1000000000000000000:ℚ) (238429322,242188587), powerIntervalFromScaled (24755711662120949/500000000000000000:ℚ) (122346527971,123140910675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14524591527348,14549829341298), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14763520715228,14790296069243)⟩,⟨powerIntervalFromScaled (102664156290792139/1000000000000000000:ℚ) (356134176484,357884080623), powerIntervalFromScaled (77404817023320949/500000000000000000:ℚ) (650069570025,652686241724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17697685943422,17744737694892), powerIntervalFromScaled (33744874669/25697472000:ℚ) (17963148020698,18012152811797)⟩,⟨powerIntervalFromScaled (81249903780379051/500000000000000000:ℚ) (697923248641,700659393297), powerIntervalFromScaled (219521517964607861/1000000000000000000:ℚ) (1084394671471,1087941097728)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (42357125601/34263296000:ℚ) (15776450045665,15809941394807), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15976676534712,16011532126507)⟩,⟨powerIntervalFromScaled (2106079133838273/500000000000000000:ℚ) (3308439041,3347636773), powerIntervalFromScaled (13480935295444543/250000000000000000:ℚ) (138646929266,139521499077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14763520715228,14790296069243), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15004536267846,15032880927083)⟩,⟨powerIntervalFromScaled (51038639105038273/500000000000000000:ℚ) (353155409981,354895058678), powerIntervalFromScaled (38804168556369543/250000000000000000:ℚ) (652575313323,655198366503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33744874669/25697472000:ℚ) (17963148020698,18012152811797), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18230725212761,18281717206457)⟩,⟨powerIntervalFromScaled (41186514080380457/250000000000000000:ℚ) (712103215694,714873818477), powerIntervalFromScaled (111403174863661727/500000000000000000:ℚ) (1108250812228,1111839697929)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB5T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724)⟩ ![
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15976676534712,16011532126507), powerIntervalFromScaled (1512547361/1209292800:ℚ) (16178254290150,16214495201786)⟩,⟨powerIntervalFromScaled (411737880478979/50000000000000000:ℚ) (8834583613,8926358977), powerIntervalFromScaled (14711140052825439/250000000000000000:ℚ) (157571149565,158535276584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15004536267846,15032880927083), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15247640543647,15277586468889)⟩,⟨powerIntervalFromScaled (5096281544963979/50000000000000000:ℚ) (352386999149,354123996324), powerIntervalFromScaled (39014646724475439/250000000000000000:ℚ) (657767835527,660404067657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18230725212761,18281717206457), powerIntervalFromScaled (6842123359/5139494400:ℚ) (18500419702671,18553433245162)⟩,⟨powerIntervalFromScaled (41640076898399561/250000000000000000:ℚ) (723621985472,726420272907), powerIntervalFromScaled (11282952336401021/50000000000000000:ℚ) (1129101794502,1132727171219)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (1512547361/1209292800:ℚ) (16178254290150,16214495201786), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16381184494520,16418831901735)⟩,⟨powerIntervalFromScaled (12769679187627813/1000000000000000000:ℚ) (16800935663,16959438211), powerIntervalFromScaled (32137967303947653/500000000000000000:ℚ) (179329735254,180392698782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15247640543647,15277586468889), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15492835886083,15524415232689)⟩,⟨powerIntervalFromScaled (102211346092227813/1000000000000000000:ℚ) (353835186604,355577178920), powerIntervalFromScaled (78668654629097653/500000000000000000:ℚ) (665679336672,668335532730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6842123359/5139494400:ℚ) (18500419702671,18553433245162), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18772233660806,18827303280617)⟩,⟨powerIntervalFromScaled (83970303322102347/500000000000000000:ℚ) (732424778101,735244040171), powerIntervalFromScaled (228077458700572187/1000000000000000000:ℚ) (1146874835354,1150530868441)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594)⟩ ![
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16381184494520,16418831901735), powerIntervalFromScaled (130061674567/102789888000:ℚ) (16585468324534,16624543501204)⟩,⟨powerIntervalFromScaled (17819135930736771/1000000000000000000:ℚ) (27374458904,27612894747), powerIntervalFromScaled (35109939242035893/500000000000000000:ℚ) (204140829549,205311753111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15492835886083,15524415232689), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15740124623816,15773369740677)⟩,⟨powerIntervalFromScaled (102936511983436771/1000000000000000000:ℚ) (357519244465,359273904650), powerIntervalFromScaled (79527369663885893/500000000000000000:ℚ) (676352261401,679035170363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18772233660806,18827303280617), powerIntervalFromScaled (11558786307/8565824000:ℚ) (19046169245023,19103329652113)⟩,⟨powerIntervalFromScaled (84442519072264107/500000000000000000:ℚ) (738467281545,741300850909), powerIntervalFromScaled (230059479160163229/1000000000000000000:ℚ) (1161506351739,1165187317835)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (130061674567/102789888000:ℚ) (16585468324534,16624543501204), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16791106951134,16831631268863)⟩,⟨powerIntervalFromScaled (1461581130749911/62500000000000000:ℚ) (40767277132,41098302764), powerIntervalFromScaled (76678367484805457/1000000000000000000:ℚ) (232228783800,233516568251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15740124623816,15773369740677), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15989509070922,16024452499437)⟩,⟨powerIntervalFromScaled (6506448439662411/62500000000000000:ℚ) (363471593793,365246603454), powerIntervalFromScaled (161212737556605457/1000000000000000000:ℚ) (689839231046,692555541650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11558786307/8565824000:ℚ) (19046169245023,19103329652113), powerIntervalFromScaled (1090913437/803046000:ℚ) (19322228600814,19381514685692)⟩,⟨powerIntervalFromScaled (169391724564094543/1000000000000000000:ℚ) (741715567001,744556797435), powerIntervalFromScaled (14475190224431339/62500000000000000:ℚ) (1172941837564,1176642101342)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB5T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045)⟩ ![
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16791106951134,16831631268863), powerIntervalFromScaled (43852274483/34263296000:ℚ) (16998101539559,17040096467274)⟩,⟨powerIntervalFromScaled (7367573739400147/250000000000000000:ℚ) (57209781411,57645603134), powerIntervalFromScaled (16730668061073321/200000000000000000:ℚ) (263823041641,265236297681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15989509070922,16024452499437), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16240991527088,16277666000148)⟩,⟨powerIntervalFromScaled (26428335417550147/250000000000000000:ℚ) (371737766925,373540798457), powerIntervalFromScaled (32762625665313321/200000000000000000:ℚ) (706202900060,708959215757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19322228600814,19381514685692), powerIntervalFromScaled (35142101047/25697472000:ℚ) (19600413861458,19661860694312)⟩,⟨powerIntervalFromScaled (33891764932526679/200000000000000000:ℚ) (742146074241,744988318451), powerIntervalFromScaled (58176531936549853/250000000000000000:ℚ) (1181135787776,1184849778027)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (43852274483/34263296000:ℚ) (16998101539559,17040096467274), powerIntervalFromScaled (13230439789/10278988800:ℚ) (17206453249396,17249940352954)⟩,⟨powerIntervalFromScaled (9019054113816179/250000000000000000:ℚ) (76941558072,77493938878), powerIntervalFromScaled (5696668757404961/62500000000000000:ℚ) (299157249408,300704230471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16240991527088,16277666000148), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16494574277803,16533012718789)⟩,⟨powerIntervalFromScaled (26942244967941179/250000000000000000:ℚ) (382376219524,384214916715), powerIntervalFromScaled (10428606335348711/62500000000000000:ℚ) (725515743299,728318556293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35142101047/25697472000:ℚ) (19600413861458,19661860694312), powerIntervalFromScaled (1179165737/856582400:ℚ) (19880727148172,19944369978008)⟩,⟨powerIntervalFromScaled (10567783254463789/62500000000000000:ℚ) (739745664929,742582251863), powerIntervalFromScaled (58341686512533821/250000000000000000:ℚ) (1186051666799,1189773851910)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (13230439789/10278988800:ℚ) (17206453249396,17249940352954), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17627232643787,17673769182320)⟩,⟨powerIntervalFromScaled (4388922815591293/200000000000000000:ℚ) (37140912922,37447619881), powerIntervalFromScaled (64333511163601/500000000000000:ℚ) (495753708401,497947515802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16494574277803,16533012718789), powerIntervalFromScaled (548302621/428291200:ℚ) (17008049734990,17050115639002)⟩,⟨powerIntervalFromScaled (16861993681951293/200000000000000000:ℚ) (266862610237,268287631746), powerIntervalFromScaled (99927459743251/500000000000000:ℚ) (945074255391,948356695640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/856582400:ℚ) (19880727148172,19944369978008), powerIntervalFromScaled (527069327/377904000:ℚ) (20447746225250,20515887507077)⟩,⟨powerIntervalFromScaled (69380183775199/500000000000000:ℚ) (553756880302,556116920150), powerIntervalFromScaled (52453443679548707/200000000000000000:ℚ) (1407318468297,1411380181647)⟩⟩])

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB5T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17627232643787,17673769182320), powerIntervalFromScaled (67647347827/51394944000:ℚ) (18053454300317,18103127690520)⟩,⟨powerIntervalFromScaled (18751380342730087/500000000000000000:ℚ) (81439826147,82017651687), powerIntervalFromScaled (147583900345353493/1000000000000000000:ℚ) (606101679910,608604009916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17008049734990,17050115639002), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17529953449578,17575780771523)⟩,⟨powerIntervalFromScaled (45118726292580087/500000000000000000:ℚ) (294795082233,296325903150), powerIntervalFromScaled (209502191225053493/1000000000000000000:ℚ) (1012656892570,1016070912094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20447746225250,20515887507077), powerIntervalFromScaled (18153228181/12848736000:ℚ) (21023302566078,21096085420575)⟩,⟨powerIntervalFromScaled (134467457800946507/1000000000000000000:ℚ) (528838258131,531128038614), powerIntervalFromScaled (130896506160019913/500000000000000000:ℚ) (1403591936140,1407648379722)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (67647347827/51394944000:ℚ) (18053454300317,18103127690520), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18485127298335,18538025718301)⟩,⟨powerIntervalFromScaled (2207042510738783/40000000000000000:ℚ) (143389872225,144287226757), powerIntervalFromScaled (33722172633062873/200000000000000000:ℚ) (736711477880,739540897428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17529953449578,17575780771523), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18060303213246,18110027397116)⟩,⟨powerIntervalFromScaled (3919035795478783/40000000000000000:ℚ) (332561808531,334229525564), powerIntervalFromScaled (44192189647842873/200000000000000000:ℚ) (1094828266838,1098393357017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18153228181/12848736000:ℚ) (21023302566078,21096085420575), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21607412720850,21684981669142)⟩,⟨powerIntervalFromScaled (25674792682157127/200000000000000000:ℚ) (494100241294,496289168603), powerIntervalFromScaled (10380781292625217/40000000000000000:ℚ) (1385769515279,1389800553754)⟩⟩])

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB5T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB5T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18485127298335,18538025718301), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19364863213493,19424479242744)⟩,⟨powerIntervalFromScaled (30379091893127583/1000000000000000000:ℚ) (59813004603,60264716124), powerIntervalFromScaled (260762406646407347/1000000000000000000:ℚ) (1395503782889,1399548738686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18060303213246,18110027397116), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19146411010444,19204341132303)⟩,⟨powerIntervalFromScaled (52392902937227583/1000000000000000000:ℚ) (132918439888,133765170180), powerIntervalFromScaled (303244815155307347/1000000000000000000:ℚ) (1740872845424,1745351540890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21607412720850,21684981669142), powerIntervalFromScaled (1885184137/1284873600:ℚ) (22801359779698,22888940016479)⟩,⟨powerIntervalFromScaled (51466135605092653/1000000000000000000:ℚ) (129487922247,130317807193), powerIntervalFromScaled (316066985480372417/1000000000000000000:ℚ) (1849772278280,1854365762471)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19364863213493,19424479242744), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (75321170797876639/1000000000000000000:ℚ) (226231411384,227494686526), powerIntervalFromScaled (159446839325462769/500000000000000000:ℚ) (1874060224398,1878678003338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19146411010444,19204341132303), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (75321170797876639/1000000000000000000:ℚ) (226231411384,227494686526), powerIntervalFromScaled (170369449477912769/500000000000000000:ℚ) (2065111208969,2069904400399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1885184137/1284873600:ℚ) (22801359779698,22888940016479), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24029716287685,24127902385276)⟩,⟨powerIntervalFromScaled (12377988984787231/500000000000000000:ℚ) (44315387057,44669743780), powerIntervalFromScaled (304148398196823361/1000000000000000000:ℚ) (1748478113306,1752965143828)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB5T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T22Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T22Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T22Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T22Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T22Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T22Pack4Fast.wy smallRowParametersB5T22Pack4Fast.wz smallRowParametersB5T22Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB5T23Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(747574441/1606092000:ℚ)],![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(9266026273129/8000000000000:ℚ),(5792690273129/8000000000000:ℚ),(-494649/1000000:ℚ)⟩

private def firstL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1851535555624,1866049292571), powerIntervalFromScaled (85987307/1606092000:ℚ) (17943786208,18476829318)⟩,⟨powerIntervalFromScaled (897189310287231/500000000000000000:ℚ) (947686782,960678377), powerIntervalFromScaled (530983611849313229/500000000000000000:ℚ) (10919420512801,10920834275656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (18788821/107072800:ℚ) (233085897133,237177667451)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (458703369573113229/500000000000000000:ℚ) (8813509326859,8815145488298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1851535555624,1866049292571), powerIntervalFromScaled (3978399/1070728000:ℚ) (56397910,59643448)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (530983611849313229/500000000000000000:ℚ) (10919420512801,10920834275656)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (17943786208,18476829318), powerIntervalFromScaled (477677323/3212184000:ℚ) (163020376985,166156965070)⟩,⟨powerIntervalFromScaled (856991519947381199/1000000000000000000:ℚ) (7976324518381,7978975614053), powerIntervalFromScaled (268269444322695163/250000000000000000:ℚ) (11086955709560,11088639673534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (233085897133,237177667451), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1220942524913,1232887595904)⟩,⟨powerIntervalFromScaled (750318456863981199/1000000000000000000:ℚ) (6564782488324,6568844432143), powerIntervalFromScaled (261980376161420163/250000000000000000:ℚ) (10708785319588,10709864754130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (56397910,59643448), powerIntervalFromScaled (1507084079/6424368000:ℚ) (436378429482,442751666187)⟩,⟨powerIntervalFromScaled (829332049835681199/1000000000000000000:ℚ) (7601997594764,7605061513608), powerIntervalFromScaled (267806113641995163/250000000000000000:ℚ) (11058953533825,11060592074514)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (163020376985,166156965070), powerIntervalFromScaled (1605006583/6424368000:ℚ) (499938106389,506920409263)⟩,⟨powerIntervalFromScaled (254937475630153061/250000000000000000:ℚ) (10290250053142,10290683418372), powerIntervalFromScaled (879003763631093/800000000000000:ℚ) (11477208701025,11479536444084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1220942524913,1232887595904), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2038091708731,2053155111035)⟩,⟨powerIntervalFromScaled (216281608085853061/250000000000000000:ℚ) (8087499563898,8090023027808), powerIntervalFromScaled (794369991796853/800000000000000:ℚ) (9897061253138,9897211764426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (436378429482,442751666187), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1035749207608,1046679253897)⟩,⟨powerIntervalFromScaled (241443504514303061/250000000000000000:ℚ) (9502565558732,9503278183907), powerIntervalFromScaled (857135119431333/800000000000000:ℚ) (11061890380615,11063533680362)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (499938106389,506920409263), powerIntervalFromScaled (18788821/53536400:ℚ) (1041695499735,1052660397036)⟩,⟨powerIntervalFromScaled (1009525250933283307/1000000000000000000:ℚ) (10139657628734,10139864619859), powerIntervalFromScaled (538848094680662769/500000000000000000:ℚ) (11156833513837,11158631283160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2038091708731,2053155111035), powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364)⟩,⟨powerIntervalFromScaled (804820364500483307/1000000000000000000:ℚ) (7275083906537,7278486260672), powerIntervalFromScaled (461940414563562769/500000000000000000:ℚ) (8904783736541,8906301977964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1035749207608,1046679253897), powerIntervalFromScaled (747574441/1606092000:ℚ) (1917032589497,1931748820202)⟩,⟨powerIntervalFromScaled (921616408616683307/1000000000000000000:ℚ) (8872825053876,8874384740594), powerIntervalFromScaled (512057539619712769/500000000000000000:ℚ) (10354755622457,10355286950606)⟩⟩])))

private theorem firstLChecked : firstL.check smallRowParametersB5T23Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1041695499735,1052660397036), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1799945175750,1814291855175)⟩,⟨powerIntervalFromScaled (378504325793/400000000000:ℚ) (9222594511847,9223691538488), powerIntervalFromScaled (1036419159389616693/1000000000000000000:ℚ) (10537261618546,10538073310659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364), powerIntervalFromScaled (51477517/75580800:ℚ) (4362397034202,4379183345083)⟩,⟨powerIntervalFromScaled (6897716654917/10000000000000:ℚ) (5803427764818,5808070796992), powerIntervalFromScaled (832301851113916693/1000000000000000000:ℚ) (7641914793238,7644935955868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1917032589497,1931748820202), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3093543785327,3110393001507)⟩,⟨powerIntervalFromScaled (8166506998493/10000000000000:ℚ) (7432296172270,7435538407304), powerIntervalFromScaled (948885450413416693/1000000000000000000:ℚ) (9260097280698,9261143531260)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1799945175750,1814291855175), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2783723030779,2800252530480)⟩,⟨powerIntervalFromScaled (688238403771707/800000000000000:ℚ) (8021453355886,8024052915022), powerIntervalFromScaled (251235884744521939/250000000000000000:ℚ) (10072404832165,10072511789352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4362397034202,4379183345083), powerIntervalFromScaled (837540147/1070728000:ℚ) (5882814902910,5897282319924)⟩,⟨powerIntervalFromScaled (440476020616187/800000000000000:ℚ) (4171470336077,4176834136430), powerIntervalFromScaled (187174588283221939/250000000000000000:ℚ) (6544025162133,6548104740575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3093543785327,3110393001507), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4576012359780,4592604080902)⟩,⟨powerIntervalFromScaled (544850279737947/800000000000000:ℚ) (5696391612422,5701104991004), powerIntervalFromScaled (218895919505096939/250000000000000000:ℚ) (8231128054099,8233483311679)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2783723030779,2800252530480), powerIntervalFromScaled (1401204777/2141456000:ℚ) (4000476284193,4017480482834)⟩,⟨powerIntervalFromScaled (195600464339404837/250000000000000000:ℚ) (6980111687055,6983800920003), powerIntervalFromScaled (986203041921393399/1000000000000000000:ℚ) (9798508715279,9798801852493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5882814902910,5897282319924), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7649532023751,7659026894699)⟩,⟨powerIntervalFromScaled (104561804042779837/250000000000000000:ℚ) (2788402169925,2793640938655), powerIntervalFromScaled (676293854708293399/1000000000000000000:ℚ) (5638046709719,5642797193307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4576012359780,4592604080902), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6373484113397,6386789021373)⟩,⟨powerIntervalFromScaled (136367750875929837/250000000000000000:ℚ) (4114716207065,4120089981499), powerIntervalFromScaled (806974109021293399/1000000000000000000:ℚ) (7303625314587,7306998967048)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (4000476284193,4017480482834), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5456573517650,5471897755619)⟩,⟨powerIntervalFromScaled (35802476040948939/50000000000000000:ℚ) (6130200984853,6134611536317), powerIntervalFromScaled (981725155126318801/1000000000000000000:ℚ) (9733393924890,9733780499477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7649532023751,7659026894699), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9667396644739,9668910697279)⟩,⟨powerIntervalFromScaled (14817411332648939/50000000000000000:ℚ) (1683173942611,1687587794626), powerIntervalFromScaled (616819581170518801/1000000000000000000:ℚ) (4926713328201,4931841928107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6373484113397,6386789021373), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8493812011586,8500233840652)⟩,⟨powerIntervalFromScaled (20660795615783939/50000000000000000:ℚ) (2739395442560,2744613663605), powerIntervalFromScaled (744424372205918801/1000000000000000000:ℚ) (6489365715790,6493491267466)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB5T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5456573517650,5471897755619), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6276146081007,6289695921571)⟩,⟨powerIntervalFromScaled (375524056700686771/500000000000000000:ℚ) (6574137912271,6578191876556), powerIntervalFromScaled (454669020853270939/500000000000000000:ℚ) (8700172288107,8701952940162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9667396644739,9668910697279), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10768192088088,10771899564549)⟩,⟨powerIntervalFromScaled (151413874551786771/500000000000000000:ℚ) (1737366040261,1741840875960), powerIntervalFromScaled (244127864498820939/500000000000000000:ℚ) (3498099519113,3503503869166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8493812011586,8500233840652), powerIntervalFromScaled (25310114221/25697472000:ℚ) (9677250869032,9678720813190)⟩,⟨powerIntervalFromScaled (206072812119736771/500000000000000000:ℚ) (2729006085512,2734219785639), powerIntervalFromScaled (302807096156470939/500000000000000000:ℚ) (4796140296676,4801322514233)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6276146081007,6289695921571), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7157598251674,7168688208178)⟩,⟨powerIntervalFromScaled (736248782022304567/1000000000000000000:ℚ) (6385215528116,6389426802670), powerIntervalFromScaled (91059297802288213/100000000000000000:ℚ) (8717769165232,8719527524870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10768192088088,10771899564549), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11931007810882,11940809446182)⟩,⟨powerIntervalFromScaled (259036658221904567/1000000000000000000:ℚ) (1381993454923,1386019067618), powerIntervalFromScaled (46138837731478213/100000000000000000:ℚ) (3219723522520,3225090835424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/25697472000:ℚ) (9677250869032,9678720813190), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10939386178687,10943955450608)⟩,⟨powerIntervalFromScaled (358722057779304567/1000000000000000000:ℚ) (2226736449369,2231657612959), powerIntervalFromScaled (57048249922038213/100000000000000000:ℚ) (4394066889189,4399380758984)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7157598251674,7168688208178), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8101535666188,8109435942267)⟩,⟨powerIntervalFromScaled (725339071484519603/1000000000000000000:ℚ) (6247071179550,6251392300404), powerIntervalFromScaled (228952230145219543/250000000000000000:ℚ) (8791028592047,8792693584589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11931007810882,11940809446182), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13157814183046,13174619829418)⟩,⟨powerIntervalFromScaled (218820682769419603/1000000000000000000:ℚ) (1079326217262,1082863523666), powerIntervalFromScaled (109616991165019543/250000000000000000:ℚ) (2988115237393,2993424873772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10939386178687,10943955450608), powerIntervalFromScaled (28276541591/25697472000:ℚ) (12282935264237,12294688273157)⟩,⟨powerIntervalFromScaled (306813838395519603/1000000000000000000:ℚ) (1770973763062,1775485163781), powerIntervalFromScaled (134407531969894543/250000000000000000:ℚ) (4028349396019,4033736136085)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8101535666188,8109435942267), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9108534609514,9112472930495)⟩,⟨powerIntervalFromScaled (35921849236933979/50000000000000000:ℚ) (6160170311641,6164558239677), powerIntervalFromScaled (925071633319405457/1000000000000000000:ℚ) (8921604666379,8923101026086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13157814183046,13174619829418), powerIntervalFromScaled (762384863/642436800:ℚ) (14449049789081,14473805296006)⟩,⟨powerIntervalFromScaled (9115187409378979/50000000000000000:ℚ) (825999143359,829032082759), powerIntervalFromScaled (419443781633605457/1000000000000000000:ℚ) (2800097692045,2805341176488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28276541591/25697472000:ℚ) (12282935264237,12294688273157), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13710040924058,13730177151404)⟩,⟨powerIntervalFromScaled (12833328132388979/50000000000000000:ℚ) (1363506894830,1367505724447), powerIntervalFromScaled (506931673514505457/1000000000000000000:ℚ) (3695869283480,3701279993386)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB5T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9108534609514,9112472930495), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10178308237940,10179144963329)⟩,⟨powerIntervalFromScaled (178891361338025147/250000000000000000:ℚ) (6124130148452,6128545256531), powerIntervalFromScaled (469229443157701/500000000000000:ℚ) (9111400465410,9112646721662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14449049789081,14473805296006), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15805136915593,15838822995833)⟩,⟨powerIntervalFromScaled (37399410525425147/250000000000000000:ℚ) (618256680008,620791076057), powerIntervalFromScaled (202203684179351/500000000000000:ℚ) (2654264533547,2659443982163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13710040924058,13730177151404), powerIntervalFromScaled (10414322987/8565824000:ℚ) (15221346628349,15251118481841)⟩,⟨powerIntervalFromScaled (52092023375225147/250000000000000000:ℚ) (1004635519490,1008034278212), powerIntervalFromScaled (239154127430501/500000000000000:ℚ) (3394179415935,3399573893896)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10178308237940,10179144963329), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11307428556595,11313892720560)⟩,⟨powerIntervalFromScaled (358213128840730087/500000000000000000:ℚ) (6134926998769,6139333996894), powerIntervalFromScaled (191225093880602873/200000000000000000:ℚ) (9363798164354,9364702853599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15805136915593,15838822995833), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17226482814797,17270113991325)⟩,⟨powerIntervalFromScaled (60402065302480087/500000000000000000:ℚ) (452004833715,454066693863), powerIntervalFromScaled (78688520327542873/200000000000000000:ℚ) (2549494735578,2554620941475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10414322987/8565824000:ℚ) (15221346628349,15251118481841), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16817469121373,16858180070151)⟩,⟨powerIntervalFromScaled (80998761361180087/500000000000000000:ℚ) (694764867724,697493279835), powerIntervalFromScaled (90364326072422873/200000000000000000:ℚ) (3122385789824,3127731952706)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB5T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11307428556595,11313892720560), powerIntervalFromScaled (27858540253/25697472000:ℚ) (11895867075622,11905476504588)⟩,⟨powerIntervalFromScaled (782279365708727583/1000000000000000000:ℚ) (6978510672572,6982201413351), powerIntervalFromScaled (454765699489215527/500000000000000000:ℚ) (8702882832793,8704660054424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17226482814797,17270113991325), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17961751237408,18010745703844)⟩,⟨powerIntervalFromScaled (171752445783127583/1000000000000000000:ℚ) (756909276653,759786064617), powerIntervalFromScaled (158812986579115527/500000000000000000:ℚ) (1863155212968,1867762141488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16817469121373,16858180070151), powerIntervalFromScaled (22311859659/17131648000:ℚ) (17647522661774,17694207442708)⟩,⟨powerIntervalFromScaled (203406271896727583/1000000000000000000:ℚ) (969780250085,973111590842), powerIntervalFromScaled (179263671250315527/500000000000000000:ℚ) (2224965818509,2229885675999)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (27858540253/25697472000:ℚ) (11895867075622,11905476504588), powerIntervalFromScaled (950273073/856582400:ℚ) (12500300241521,12513282148283)⟩,⟨powerIntervalFromScaled (3078313020418383/3906250000000000:ℚ) (7054037142400,7057656167331), powerIntervalFromScaled (919688428917707347/1000000000000000000:ℚ) (8845643463988,8847238267934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17961751237408,18010745703844), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18713480823144,18768104448191)⟩,⟨powerIntervalFromScaled (1270046119033641/7812500000000000:ℚ) (698339198547,701076359985), powerIntervalFromScaled (313100012739107347/1000000000000000000:ℚ) (1824387460020,1828955050730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22311859659/17131648000:ℚ) (17647522661774,17694207442708), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18499000726176,18552003583998)⟩,⟨powerIntervalFromScaled (5755499676737689/31250000000000000:ℚ) (838457250911,841517419631), powerIntervalFromScaled (344522870302507347/1000000000000000000:ℚ) (2098797998254,2103619350675)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12500300241521,12513282148283), powerIntervalFromScaled (29157844127/25697472000:ℚ) (13120783460298,13137369597790)⟩,⟨powerIntervalFromScaled (794904880551776639/1000000000000000000:ℚ) (7144142740843,7147674654135), powerIntervalFromScaled (930942594828242117/1000000000000000000:ℚ) (9004683182461,9006070787401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18713480823144,18768104448191), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19481718727966,19542241341309)⟩,⟨powerIntervalFromScaled (154417706199876639/1000000000000000000:ℚ) (647659752372,650270273463), powerIntervalFromScaled (309624536665942117/1000000000000000000:ℚ) (1794794009933,1799330757638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18499000726176,18552003583998), powerIntervalFromScaled (69902006347/51394944000:ℚ) (19371973869117,19431644969749)⟩,⟨powerIntervalFromScaled (165477343355876639/1000000000000000000:ℚ) (716739132380,719520910063), powerIntervalFromScaled (331072546362742117/1000000000000000000:ℚ) (1979846954414,1984565224808)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (29157844127/25697472000:ℚ) (13120783460298,13137369597790), powerIntervalFromScaled (232871063/200761500:ℚ) (13757371074772,13777797662351)⟩,⟨powerIntervalFromScaled (401429251151277731/500000000000000000:ℚ) (7249116219572,7252544544390), powerIntervalFromScaled (471650826985212769/500000000000000000:ℚ) (9180369795632,9181523723604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19481718727966,19542241341309), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (73658799502377731/500000000000000000:ℚ) (604500022560,606998100612), powerIntervalFromScaled (153604063601812769/500000000000000000:ℚ) (1774309205668,1778824183850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69902006347/51394944000:ℚ) (19371973869117,19431644969749), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (73658799502377731/500000000000000000:ℚ) (604500022560,606998100612), powerIntervalFromScaled (159091306544262769/500000000000000000:ℚ) (1867941033265,1872552735177)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB5T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB5T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB5T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T23Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T23Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1851535555624,1866049292571), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3730645791026,3747714491036)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (345104369439563229/500000000000000000:ℚ) (5808816287017,5813455700631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (416966512945863229/500000000000000000:ℚ) (7663867685628,7666865203448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1851535555624,1866049292571), powerIntervalFromScaled (739617643/1070728000:ℚ) (4497267304274,4513936241841)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (345104369439563229/500000000000000000:ℚ) (5808816287017,5813455700631)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB5T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3730645791026,3747714491036), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4311155033195,4327980913774)⟩,⟨powerIntervalFromScaled (440809125076981199/1000000000000000000:ℚ) (3011519834400,3016836465017), powerIntervalFromScaled (30953806225826061/50000000000000000:ℚ) (4953142527508,4958259651615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3216741753832,3233677291969)⟩,⟨powerIntervalFromScaled (550239487257481199/1000000000000000000:ℚ) (4167524396865,4172888927567), powerIntervalFromScaled (37480646138501061/50000000000000000:ℚ) (6555740377744,6559810015257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4497267304274,4513936241841), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5355633176335,5371138220854)⟩,⟨powerIntervalFromScaled (336493394368981199/1000000000000000000:ℚ) (2027522268968,2032283082509), powerIntervalFromScaled (27120698659586061/50000000000000000:ℚ) (4080974031216,4086353191319)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4311155033195,4327980913774), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4618369828027,4634917414728)⟩,⟨powerIntervalFromScaled (527312913527906601/1000000000000000000:ℚ) (3915596202823,3920995765227), powerIntervalFromScaled (24205973071139221/40000000000000000:ℚ) (4790747454219,4795931774920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3216741753832,3233677291969), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3657722476571,3674793364351)⟩,⟨powerIntervalFromScaled (623325318565606601/1000000000000000000:ℚ) (5003031810518,5008126708490), powerIntervalFromScaled (28583626188591221/40000000000000000:ℚ) (6111911002507,6116335255161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5355633176335,5371138220854), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5815121493824,5829734794599)⟩,⟨powerIntervalFromScaled (407831175540806601/1000000000000000000:ℚ) (2687252799761,2692447742211), powerIntervalFromScaled (20028060498579221/40000000000000000:ℚ) (3629511364732,3634921717171)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4618369828027,4634917414728), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4936969150870,4953128307627)⟩,⟨powerIntervalFromScaled (67485297267032743/125000000000000000:ℚ) (4053098236555,4058481536874), powerIntervalFromScaled (152348277889070163/250000000000000000:ℚ) (4840050413969,4845215176419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3657722476571,3674793364351), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4129260218291,4146203571240)⟩,⟨powerIntervalFromScaled (77571856471870243/125000000000000000:ℚ) (4970720784297,4975830160977), powerIntervalFromScaled (176364461675470163/250000000000000000:ℚ) (5997807122345,6002315026665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5815121493824,5829734794599), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6294979900730,6308482890206)⟩,⟨powerIntervalFromScaled (50543364984795243/125000000000000000:ℚ) (2653683277442,2658862447671), powerIntervalFromScaled (122429486244145163/250000000000000000:ℚ) (3513458791212,3518864212152)⟩⟩]))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4936969150870,4953128307627), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5100555692779,5116478066121)⟩,⟨powerIntervalFromScaled (139698534208703061/250000000000000000:ℚ) (4262796074584,4268141449710), powerIntervalFromScaled (295839861016350999/500000000000000000:ℚ) (4635328234795,4640569294118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4129260218291,4146203571240), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4376574664118,4393349533689)⟩,⟨powerIntervalFromScaled (157776747519503061/250000000000000000:ℚ) (5094805830004,5099857938292), powerIntervalFromScaled (336225307645300999/500000000000000000:ℚ) (5591166683690,5595946338955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6294979900730,6308482890206), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6542585535474,6555448670005)⟩,⟨powerIntervalFromScaled (103724269111603061/250000000000000000:ℚ) (2755739892956,2760965109091), powerIntervalFromScaled (227939323523350999/500000000000000000:ℚ) (3163548402612,3168904045928)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5100555692779,5116478066121), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5267009404784,5282665950779)⟩,⟨powerIntervalFromScaled (278231020442042959/500000000000000000:ℚ) (4236756181683,4242107106160), powerIntervalFromScaled (73413053258796099/125000000000000000:ℚ) (4585195101440,4590452841782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4376574664118,4393349533689), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4631630802214,4648164201559)⟩,⟨powerIntervalFromScaled (309956107903042959/500000000000000000:ℚ) (4962946428392,4968059242818), powerIntervalFromScaled (82462816117058599/125000000000000000:ℚ) (5436558081155,5441429824951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6542585535474,6555448670005), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6795328413339,6807493795475)⟩,⟨powerIntervalFromScaled (201989628207242959/500000000000000000:ℚ) (2650148796401,2655326269802), powerIntervalFromScaled (55387680225108599/125000000000000000:ℚ) (3034492229870,3039815465500)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5267009404784,5282665950779), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5608545569487,5623581365690)⟩,⟨powerIntervalFromScaled (267244934152279441/500000000000000000:ℚ) (3993923105269,3999314258234), powerIntervalFromScaled (470684641407173/800000000000000:ℚ) (4597226199873,4602480010168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4631630802214,4648164201559), powerIntervalFromScaled (157715779/214145600:ℚ) (5165097669247,5180919904953)⟩,⟨powerIntervalFromScaled (289378007189129441/500000000000000000:ℚ) (4487746489758,4493034342364), powerIntervalFromScaled (521514929612773/800000000000000:ℚ) (5342534607574,5347459207301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6795328413339,6807493795475), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7316283466264,7326875438072)⟩,⟨powerIntervalFromScaled (182080230533179441/500000000000000000:ℚ) (2276370376231,2281327315500), powerIntervalFromScaled (348419120722773/800000000000000:ℚ) (2958765833552,2964066318002)⟩⟩])

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB5T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (1/16:ℚ) (25066912060,25771638884)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5608545569487,5623581365690), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5961631277756,5975924309201)⟩,⟨powerIntervalFromScaled (517198859716783307/1000000000000000000:ℚ) (3806054719881,3811462170454), powerIntervalFromScaled (28200433622260293/50000000000000000:ℚ) (4321203809447,4326535889349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5165097669247,5180919904953), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5729913034611,5744704784653)⟩,⟨powerIntervalFromScaled (540320812171583307/1000000000000000000:ℚ) (4057921559411,4063304163455), powerIntervalFromScaled (30417673123460293/50000000000000000:ℚ) (4827957281215,4833126909537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7316283466264,7326875438072), powerIntervalFromScaled (22983844519/25697472000:ℚ) (7857958138618,7866732598829)⟩,⟨powerIntervalFromScaled (328118030753983307/1000000000000000000:ℚ) (1954014650897,1958709166892), powerIntervalFromScaled (19661744138375293/50000000000000000:ℚ) (2547522914743,2552648058686)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (25066912060,25771638884), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5961631277756,5975924309201), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (122702356018872551/250000000000000000:ℚ) (3524937718918,3530343875733), powerIntervalFromScaled (265763436112312769/500000000000000000:ℚ) (3961526270560,3966921178068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5729913034611,5744704784653), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (122702356018872551/250000000000000000:ℚ) (3524937718918,3530343875733), powerIntervalFromScaled (277349348269562769/500000000000000000:ℚ) (4217100559214,4222455516816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/25697472000:ℚ) (7857958138618,7866732598829), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (70516761891872551/250000000000000000:ℚ) (1565677405475,1569950102049), powerIntervalFromScaled (170947093069212769/500000000000000000:ℚ) (2075377790854,2080179649822)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB5T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T23Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7090703224917,7101998266261)⟩,⟨powerIntervalFromScaled (4174901733739/10000000000000:ℚ) (2781010680333,2786246431588), powerIntervalFromScaled (507956820795416693/1000000000000000000:ℚ) (3706824719261,3712235318922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7614823949609,7624436260785)⟩,⟨powerIntervalFromScaled (730492747843/2000000000000:ℚ) (2286322553737,2291286473744), powerIntervalFromScaled (507956820795416693/1000000000000000000:ℚ) (3706824719261,3712235318922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9608384504233,9610161729944)⟩,⟨powerIntervalFromScaled (208342283757/1250000000000:ℚ) (724344674211,727144689534), powerIntervalFromScaled (298542473476416693/1000000000000000000:ℚ) (1701464647220,1705899365177)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7090703224917,7101998266261), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7902094243073,7910712854405)⟩,⟨powerIntervalFromScaled (279401577857707/800000000000000:ℚ) (2141141244523,2145996867785), powerIntervalFromScaled (118966933515346939/250000000000000000:ℚ) (3368835984664,3374227351116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7614823949609,7624436260785), powerIntervalFromScaled (510724979/535364000:ℚ) (9032374579271,9036631243571)⟩,⟨powerIntervalFromScaled (189328106724427/800000000000000:ℚ) (1210655286177,1214418037696), powerIntervalFromScaled (105863915398046939/250000000000000000:ℚ) (2839423962822,2844682778803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9608384504233,9610161729944), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10876621148520,10880872995141)⟩,⟨powerIntervalFromScaled (41788766598827/800000000000000:ℚ) (132335493417,133179370503), powerIntervalFromScaled (56024901532446939/250000000000000000:ℚ) (1117688214393,1121293687265)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB5T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7902094243073,7910712854405), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8325536275848,8332602783017)⟩,⟨powerIntervalFromScaled (87722406834829837/250000000000000000:ℚ) (2155866874983,2160734126639), powerIntervalFromScaled (53746920849217257/125000000000000000:ℚ) (2903703148455,2908985304713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9032374579271,9036631243571), powerIntervalFromScaled (6361570811/6424368000:ℚ) (9790059784239,9791021502241)⟩,⟨powerIntervalFromScaled (51261938854229837/250000000000000000:ℚ) (981267888109,984621649175), powerIntervalFromScaled (39618416646742257/125000000000000000:ℚ) (1857325748826,1861926838584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10876621148520,10880872995141), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11541377867010,11549075770763)⟩,⟨powerIntervalFromScaled (7310582141179837/250000000000000000:ℚ) (56562570740,56994415072), powerIntervalFromScaled (16565334531129757/125000000000000000:ℚ) (517670098812,519927833175)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8325536275848,8332602783017), powerIntervalFromScaled (355453673/377904000:ℚ) (8760870840934,8766238103315)⟩,⟨powerIntervalFromScaled (13699654382820779/40000000000000000:ℚ) (2080690968550,2085497283798), powerIntervalFromScaled (432021717414493399/1000000000000000000:ℚ) (2923972543388,2929261623539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6361570811/6424368000:ℚ) (9790059784239,9791021502241), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10577850236714,10580614473082)⟩,⟨powerIntervalFromScaled (6442148903752779/40000000000000000:ℚ) (688842543639,691556399249), powerIntervalFromScaled (285569366575393399/1000000000000000000:ℚ) (1594241944960,1598550115808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11541377867010,11549075770763), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12227269696173,12238710874626)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (110437558298293399/1000000000000000000:ℚ) (396328077672,398212889047)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB5T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8760870840934,8766238103315), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9208142925738,9211660464296)⟩,⟨powerIntervalFromScaled (17103662497563939/50000000000000000:ℚ) (2076970506549,2081773703460), powerIntervalFromScaled (110569346991425449/250000000000000000:ℚ) (3026227615177,3031548504116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10577850236714,10580614473082), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11397292885121,11404228299950)⟩,⟨powerIntervalFromScaled (6140823319293939/50000000000000000:ℚ) (463078924059,465174751178), powerIntervalFromScaled (65144862096925449/250000000000000000:ℚ) (1394069485290,1398112396731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12227269696173,12238710874626), powerIntervalFromScaled (567930197/503872000:ℚ) (12934381941783,12949870591453)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (23909375610450449/250000000000000000:ℚ) (320997625310,322624132094)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9208142925738,9211660464296), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9436269356900,9438804575822)⟩,⟨powerIntervalFromScaled (93228561719363123/250000000000000000:ℚ) (2356987809071,2361999479335), powerIntervalFromScaled (428039222012460429/1000000000000000000:ℚ) (2884566619360,2889842047820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11397292885121,11404228299950), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11819297822935,11828490130739)⟩,⟨powerIntervalFromScaled (33486422846438123/250000000000000000:ℚ) (525834523659,528115719657), powerIntervalFromScaled (209124226074160429/1000000000000000000:ℚ) (1009981328862,1013390268516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12934381941783,12949870591453), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13295921856691,13313550460455)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (55415320407960429/1000000000000000000:ℚ) (144301763533,145203471924)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9436269356900,9438804575822), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9667396644739,9668910697279)⟩,⟨powerIntervalFromScaled (380293052889158561/1000000000000000000:ℚ) (2425630365084,2430685434199), powerIntervalFromScaled (438145847855618801/1000000000000000000:ℚ) (2984899572859,2990208227257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11819297822935,11828490130739), powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181)⟩,⟨powerIntervalFromScaled (121075585398958561/1000000000000000000:ℚ) (453493706890,455560156841), powerIntervalFromScaled (199843001252118801/1000000000000000000:ℚ) (944991684098,948273959334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13295921856691,13313550460455), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (52180597876518801/1000000000000000000:ℚ) (132130060139,132972930838)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB5T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB5T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB5T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9667396644739,9668910697279), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9901530173120,9901983810423)⟩,⟨powerIntervalFromScaled (194909662258086771/500000000000000000:ℚ) (2515169483525,2520276881231), powerIntervalFromScaled (450406269245179721/1000000000000000000:ℚ) (3108065816129,3113408494381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12687979022121,12702036227343)⟩,⟨powerIntervalFromScaled (54907041412086771/500000000000000000:ℚ) (393054230714,394928287244), powerIntervalFromScaled (192193964283679721/1000000000000000000:ℚ) (892473727139,895648854620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14035020543081,14057165712178)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (50866132789679721/1000000000000000000:ℚ) (127282196278,128101179459)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9901530173120,9901983810423), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10138028850052,10138675275758)⟩,⟨powerIntervalFromScaled (100363327555303443/250000000000000000:ℚ) (2625906447076,2631072094941), powerIntervalFromScaled (232421188079770939/500000000000000000:ℚ) (3255098863654,3260472784341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12687979022121,12702036227343), powerIntervalFromScaled (429003239/377904000:ℚ) (13134696043251,13151364593790)⟩,⟨powerIntervalFromScaled (25046094604503443/250000000000000000:ℚ) (343602112833,345308619411), powerIntervalFromScaled (93098745629720939/500000000000000000:ℚ) (851974835120,855064240530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14035020543081,14057165712178), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14412599493640,14437122939062)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (25746669581720939/500000000000000000:ℚ) (129588212538,130418591841)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358)⟩ ![
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10138028850052,10138675275758), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10377050704971,10378837237224)⟩,⟨powerIntervalFromScaled (415233879117704567/1000000000000000000:ℚ) (2759018032514,2764244634436), powerIntervalFromScaled (240769805147437651/500000000000000000:ℚ) (3427827839120,3433226018760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13134696043251,13151364593790), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13589690717556,13609092072638)⟩,⟨powerIntervalFromScaled (92208395576304567/1000000000000000000:ℚ) (304276460899,305842287091), powerIntervalFromScaled (90936445487487651/500000000000000000:ℚ) (823140561762,826167214357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14412599493640,14437122939062), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14795544791128,14822527606313)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (27041272968037651/500000000000000000:ℚ) (139245565522,140123024180)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10377050704971,10378837237224), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10619054218897,10622021293939)⟩,⟨powerIntervalFromScaled (431228791576180577/1000000000000000000:ℚ) (2916113188435,2921399608482), powerIntervalFromScaled (50050251562648213/100000000000000000:ℚ) (3627398131744,3632808443673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13589690717556,13609092072638), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14052982735775,14075239977209)⟩,⟨powerIntervalFromScaled (85906923249180577/1000000000000000000:ℚ) (274300949946,275754549271), powerIntervalFromScaled (17923851436798213/100000000000000000:ℚ) (805731042909,808719089596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14795544791128,14822527606313), powerIntervalFromScaled (1040238779/856582400:ℚ) (15183866262653,15213390355230)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5865310701078213/100000000000000000:ℚ) (156820605513,157781247393)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10619054218897,10622021293939), powerIntervalFromScaled (26707340599/25697472000:ℚ) (10864044191368,10868232635115)⟩,⟨powerIntervalFromScaled (449459402199719603/1000000000000000000:ℚ) (3098497524154,3103837820025), powerIntervalFromScaled (521704699454283351/1000000000000000000:ℚ) (3854733866450,3860138375794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14052982735775,14075239977209), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14524591527348,14549829341298)⟩,⟨powerIntervalFromScaled (81299731581419603/1000000000000000000:ℚ) (253019396115,254390411330), powerIntervalFromScaled (178311847766483351/1000000000000000000:ℚ) (799635233177,802609631935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15183866262653,15213390355230), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15577573634572,15609721719288)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65223495078683351/1000000000000000000:ℚ) (183216295835,184296488901)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (26707340599/25697472000:ℚ) (10864044191368,10868232635115), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11112025378603,11117476403681)⟩,⟨powerIntervalFromScaled (469946122846992139/1000000000000000000:ℚ) (3307594719911,3312977406552), powerIntervalFromScaled (136291081652869543/250000000000000000:ℚ) (4111327261661,4116701595437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14524591527348,14549829341298), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15004536267846,15032880927083)⟩,⟨powerIntervalFromScaled (78405670506792139/1000000000000000000:ℚ) (239933276055,241252211619), powerIntervalFromScaled (44777398253369543/250000000000000000:ℚ) (804882091070,807868241119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15577573634572,15609721719288), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15976676534712,16011532126507)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (18452845572769543/250000000000000000:ℚ) (219618579132,220854557515)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11112025378603,11117476403681), powerIntervalFromScaled (27271005229/25697472000:ℚ) (11363002494351,11369757697176)⟩,⟨powerIntervalFromScaled (24635425403528979/50000000000000000:ℚ) (3544938417786,3550345725617), powerIntervalFromScaled (285449412881297653/500000000000000000:ℚ) (4398765875957,4404078510115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15004536267846,15032880927083), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15492835886083,15524415232689)⟩,⟨powerIntervalFromScaled (3862137725963979/50000000000000000:ℚ) (234737399298,236035367500), powerIntervalFromScaled (90823868419147653/500000000000000000:ℚ) (821647997711,824671361939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15976676534712,16011532126507), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16381184494520,16418831901735)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (42216855075847653/500000000000000000:ℚ) (267436654385,268863892135)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (27271005229/25697472000:ℚ) (11363002494351,11369757697176), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11616980210701,11625081568617)⟩,⟨powerIntervalFromScaled (517765329189436771/1000000000000000000:ℚ) (3812163811778,3817570943205), powerIntervalFromScaled (598924950503105457/1000000000000000000:ℚ) (4718725209529,4723936759118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15492835886083,15524415232689), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15989509070922,16024452499437)⟩,⟨powerIntervalFromScaled (77828236107436771/1000000000000000000:ℚ) (237348801190,238657328386), powerIntervalFromScaled (185941611329905457/1000000000000000000:ℚ) (850259999857,853345713913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16381184494520,16418831901735), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16791106951134,16831631268863)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (97106750486205457/1000000000000000000:ℚ) (328248417264,329900833530)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11616980210701,11625081568617), powerIntervalFromScaled (27834669859/25697472000:ℚ) (11873963158881,11883453027344)⟩,⟨powerIntervalFromScaled (136283659737650147/250000000000000000:ℚ) (4110999244027,4116373631723), powerIntervalFromScaled (39328677062767461/62500000000000000:ℚ) (5072961456403,5078023971523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15989509070922,16024452499437), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16494574277803,16533012718789)⟩,⟨powerIntervalFromScaled (20044667451525147/250000000000000000:ℚ) (247924117288,249274976154), powerIntervalFromScaled (12000371686386211/62500000000000000:ℚ) (891194856043,894367318645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16791106951134,16831631268863), powerIntervalFromScaled (13230439789/10278988800:ℚ) (17206453249396,17249940352954)⟩,⟨powerIntervalFromScaled (2121476597400147/250000000000000000:ℚ) (9232133322,9327435083), powerIntervalFromScaled (6990384935061211/62500000000000000:ℚ) (403756240659,405665306760)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (27834669859/25697472000:ℚ) (11873963158881,11883453027344), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12133955930022,12144877039840)⟩,⟨powerIntervalFromScaled (114966765665191293/200000000000000000:ℚ) (4443258042072,4448558612218), powerIntervalFromScaled (330958015689351/500000000000000:ℚ) (5463304554700,5468160824594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16494574277803,16533012718789), powerIntervalFromScaled (548302621/428291200:ℚ) (17008049734990,17050115639002)⟩,⟨powerIntervalFromScaled (16861993681951293/200000000000000000:ℚ) (266862610237,268287631746), powerIntervalFromScaled (99927459743251/500000000000000:ℚ) (945074255391,948356695640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13230439789/10278988800:ℚ) (17206453249396,17249940352954), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17627232643787,17673769182320)⟩,⟨powerIntervalFromScaled (4388922815591293/200000000000000000:ℚ) (37140912922,37447619881), powerIntervalFromScaled (64333511163601/500000000000000:ℚ) (495753708401,497947515802)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12133955930022,12144877039840), powerIntervalFromScaled (28398334489/25697472000:ℚ) (12396963075912,12409358530519)⟩,⟨powerIntervalFromScaled (303439838342780087/500000000000000000:ℚ) (4810830764651,4816007207944), powerIntervalFromScaled (696911571721853493/1000000000000000000:ℚ) (5891651636070,5896234503336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17008049734990,17050115639002), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17529953449578,17575780771523)⟩,⟨powerIntervalFromScaled (45118726292580087/500000000000000000:ℚ) (294795082233,296325903150), powerIntervalFromScaled (209502191225053493/1000000000000000000:ℚ) (1012656892570,1016070912094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17627232643787,17673769182320), powerIntervalFromScaled (67647347827/51394944000:ℚ) (18053454300317,18103127690520)⟩,⟨powerIntervalFromScaled (18751380342730087/500000000000000000:ℚ) (81439826147,82017651687), powerIntervalFromScaled (147583900345353493/1000000000000000000:ℚ) (606101679910,608604009916)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (28398334489/25697472000:ℚ) (12396963075912,12409358530519), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12662989109718,12676902382509)⟩,⟨powerIntervalFromScaled (25651535853906783/40000000000000000:ℚ) (5215677964687,5220670017505), powerIntervalFromScaled (146851997121162873/200000000000000000:ℚ) (6359960936289,6364192622863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17529953449578,17575780771523), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18060303213246,18110027397116)⟩,⟨powerIntervalFromScaled (3919035795478783/40000000000000000:ℚ) (332561808531,334229525564), powerIntervalFromScaled (44192189647842873/200000000000000000:ℚ) (1094828266838,1098393357017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67647347827/51394944000:ℚ) (18053454300317,18103127690520), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18485127298335,18538025718301)⟩,⟨powerIntervalFromScaled (2207042510738783/40000000000000000:ℚ) (143389872225,144287226757), powerIntervalFromScaled (33722172633062873/200000000000000000:ℚ) (736711477880,739540897428)⟩⟩]))

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB5T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12662989109718,12676902382509), powerIntervalFromScaled (1703647007/1511616000:ℚ) (12932038506695,12947513438394)⟩,⟨powerIntervalFromScaled (678075672328127583/1000000000000000000:ℚ) (5659823529875,5664560267522), powerIntervalFromScaled (386987671833065527/500000000000000000:ℚ) (6870246197744,6874037643904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18060303213246,18110027397116), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18599116607792,18652874571760)⟩,⟨powerIntervalFromScaled (107539558991527583/1000000000000000000:ℚ) (381184190045,383018912870), powerIntervalFromScaled (117121966656665527/500000000000000000:ℚ) (1192589115084,1196322151793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18485127298335,18538025718301), powerIntervalFromScaled (23047498903/17131648000:ℚ) (18922260632302,18978473015475)⟩,⟨powerIntervalFromScaled (74979714620027583/1000000000000000000:ℚ) (224730398439,225987502960), powerIntervalFromScaled (95880762402215527/500000000000000000:ℚ) (889533196389,892702192431)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (1703647007/1511616000:ℚ) (12932038506695,12947513438394), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13204115704869,13221196500948)⟩,⟨powerIntervalFromScaled (22414271811268939/31250000000000000:ℚ) (6145348623629,6149747767179), powerIntervalFromScaled (816071285810407347/1000000000000000000:ℚ) (7424571570433,7427821787804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18599116607792,18652874571760), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19146411010444,19204341132303)⟩,⟨powerIntervalFromScaled (929236209571141/7812500000000000:ℚ) (441834739016,443865052831), powerIntervalFromScaled (249363475700707347/1000000000000000000:ℚ) (1307043310612,1310958030655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23047498903/17131648000:ℚ) (18922260632302,18978473015475), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19364863213493,19424479242744)⟩,⟨powerIntervalFromScaled (3029013243156439/31250000000000000:ℚ) (327365629867,329014904377), powerIntervalFromScaled (217049073249707347/1000000000000000000:ℚ) (1066547572509,1070061729905)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13204115704869,13221196500948), powerIntervalFromScaled (29525663749/25697472000:ℚ) (13479225105709,13497956333846)⟩,⟨powerIntervalFromScaled (758846206946176639/1000000000000000000:ℚ) (6674386221556,6678353459392), powerIntervalFromScaled (860561048493442117/1000000000000000000:ℚ) (8025047000730,8027642439921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19146411010444,19204341132303), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19702203598977,19764445701917)⟩,⟨powerIntervalFromScaled (132197270139076639/1000000000000000000:ℚ) (515808815428,518061174670), powerIntervalFromScaled (266331517935942117/1000000000000000000:ℚ) (1439385904333,1443492368716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19364863213493,19424479242744), powerIntervalFromScaled (4155155623/3023232000:ℚ) (19812943871657,19876053973456)⟩,⟨powerIntervalFromScaled (121036442985176639/1000000000000000000:ℚ) (453278922987,455344711261), powerIntervalFromScaled (244486297631042117/1000000000000000000:ℚ) (1269760299595,1273617523023)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (29525663749/25697472000:ℚ) (13479225105709,13497956333846), powerIntervalFromScaled (232871063/200761500:ℚ) (13757371074772,13777797662351)⟩,⟨powerIntervalFromScaled (401429251151277731/500000000000000000:ℚ) (7249116219572,7252544544390), powerIntervalFromScaled (453728744714662769/500000000000000000:ℚ) (8673824085131,8675638018417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19702203598977,19764445701917), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (73658799502377731/500000000000000000:ℚ) (604500022560,606998100612), powerIntervalFromScaled (142579820051262769/500000000000000000:ℚ) (1590891798754,1595195848306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4155155623/3023232000:ℚ) (19812943871657,19876053973456), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (73658799502377731/500000000000000000:ℚ) (604500022560,606998100612), powerIntervalFromScaled (137042806417262769/500000000000000000:ℚ) (1501198005062,1505387783124)⟩⟩]))

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB5T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T23Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T23Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T23Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T23Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T23Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T23Pack4Fast.wy smallRowParametersB5T23Pack4Fast.wz smallRowParametersB5T23Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket4

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB5T24Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)]⟩,(9015688273129/8000000000000:ℚ),(7493232273129/8000000000000:ℚ),(-130877/200000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1851535555624,1866049292571), powerIntervalFromScaled (85987307/1606092000:ℚ) (17943786208,18476829318)⟩,⟨powerIntervalFromScaled (897189310287231/500000000000000000:ℚ) (947686782,960678377), powerIntervalFromScaled (530983611849313229/500000000000000000:ℚ) (10919420512801,10920834275656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (689811167926,698403601442)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (437681147220763229/500000000000000000:ℚ) (8228079080525,8230437947273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (18788821/107072800:ℚ) (233085897133,237177667451)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (458703369573113229/500000000000000000:ℚ) (8813509326859,8815145488298)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB5T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (17943786208,18476829318), powerIntervalFromScaled (477677323/3212184000:ℚ) (163020376985,166156965070)⟩,⟨powerIntervalFromScaled (856991519947381199/1000000000000000000:ℚ) (7976324518381,7978975614053), powerIntervalFromScaled (268269444322695163/250000000000000000:ℚ) (11086955709560,11088639673534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (689811167926,698403601442), powerIntervalFromScaled (232871063/535364000:ℚ) (1656102988242,1669946958697)⟩,⟨powerIntervalFromScaled (706612520584681199/1000000000000000000:ℚ) (6012195707654,6016693237855), powerIntervalFromScaled (250562244391595163/250000000000000000:ℚ) (10032918830470,10032967363051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (233085897133,237177667451), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1220942524913,1232887595904)⟩,⟨powerIntervalFromScaled (750318456863981199/1000000000000000000:ℚ) (6564782488324,6568844432143), powerIntervalFromScaled (261980376161420163/250000000000000000:ℚ) (10708785319588,10709864754130)⟩⟩]

private theorem firstLRLChecked : firstLRL.check smallRowParametersB5T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (163020376985,166156965070), powerIntervalFromScaled (853453743/4282912000:ℚ) (306755392768,311743780679)⟩,⟨powerIntervalFromScaled (259816891344753061/250000000000000000:ℚ) (10579655542789,10580533029954), powerIntervalFromScaled (135132244706221099/125000000000000000:ℚ) (11207785254098,11209666412141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1656102988242,1669946958697), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1968672570545,1983541108842)⟩,⟨powerIntervalFromScaled (218021958140678061/250000000000000000:ℚ) (8183023931375,8185435937675), powerIntervalFromScaled (116468712065508599/125000000000000000:ℚ) (9016123377539,9017495918214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1220942524913,1232887595904), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1601557470718,1615195890984)⟩,⟨powerIntervalFromScaled (227230588587128061/250000000000000000:ℚ) (8694345956114,8696133977688), powerIntervalFromScaled (121908217857121099/125000000000000000:ℚ) (9639708150560,9640228038118)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (5/32:ℚ) (181405836657,184804718649)⟩ ![
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (306755392768,311743780679), powerIntervalFromScaled (1154074879/5139494400:ℚ) (397042828068,403017792342)⟩,⟨powerIntervalFromScaled (528273112819679441/500000000000000000:ℚ) (10837971259189,10839255025950), powerIntervalFromScaled (1076557505929226767/1000000000000000000:ℚ) (11139592028187,11141361657327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1968672570545,1983541108842), powerIntervalFromScaled (2095839567/4282912000:ℚ) (2135879705825,2151199064989)⟩,⟨powerIntervalFromScaled (440864049187329441/500000000000000000:ℚ) (8315894117217,8318148372906), powerIntervalFromScaled (910365788151526767/1000000000000000000:ℚ) (8714582643188,8716345043507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1601557470718,1615195890984), powerIntervalFromScaled (11655488347/25697472000:ℚ) (1812769383563,1827158223621)⟩,⟨powerIntervalFromScaled (457066091255729441/500000000000000000:ℚ) (8767457097203,8769152229099), powerIntervalFromScaled (947077298134226767/1000000000000000000:ℚ) (9234255865616,9235337127551)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (181405836657,184804718649), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (1154074879/5139494400:ℚ) (397042828068,403017792342), powerIntervalFromScaled (1605006583/6424368000:ℚ) (499938106389,506920409263)⟩,⟨powerIntervalFromScaled (1056157715756370919/1000000000000000000:ℚ) (10832141401902,10833415898517), powerIntervalFromScaled (860281967544453/800000000000000:ℚ) (11121354892797,11123094799551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/4282912000:ℚ) (2135879705825,2151199064989), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2310427825949,2326152991161)⟩,⟨powerIntervalFromScaled (874234457566570919/1000000000000000000:ℚ) (8212551677465,8214928898753), powerIntervalFromScaled (721175017323893/800000000000000:ℚ) (8590086115550,8592005039112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/25697472000:ℚ) (1812769383563,1827158223621), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2038091708731,2053155111035)⟩,⟨powerIntervalFromScaled (901534245579170919/1000000000000000000:ℚ) (8591000217494,8592918001406), powerIntervalFromScaled (747023843104853/800000000000000:ℚ) (9044919340156,9046253868516)⟩⟩]))

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB5T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (1/16:ℚ) (25066912060,25771638884)⟩ ![
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (499938106389,506920409263), powerIntervalFromScaled (3859665103/12848736000:ℚ) (744404019678,753410758334)⟩,⟨powerIntervalFromScaled (1039450214803483307/1000000000000000000:ℚ) (10582375821867,10583257539445), powerIntervalFromScaled (53743470937750293/50000000000000000:ℚ) (11114047225986,11115775235273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2310427825949,2326152991161), powerIntervalFromScaled (232871063/428291200:ℚ) (2681717146994,2698107226599)⟩,⟨powerIntervalFromScaled (844980567976983307/1000000000000000000:ℚ) (7813074058875,7815908438233), powerIntervalFromScaled (44691022339950293/50000000000000000:ℚ) (8483518266875,8485569070348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2038091708731,2053155111035), powerIntervalFromScaled (6802222079/12848736000:ℚ) (2531554408671,2547706304394)⟩,⟨powerIntervalFromScaled (860020660197483307/1000000000000000000:ℚ) (8017664891036,8020268790909), powerIntervalFromScaled (46052702926040293/50000000000000000:ℚ) (8864894035624,8866463981459)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (25066912060,25771638884), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3859665103/12848736000:ℚ) (744404019678,753410758334), powerIntervalFromScaled (18788821/53536400:ℚ) (1041695499735,1052660397036)⟩,⟨powerIntervalFromScaled (254879429587772551/250000000000000000:ℚ) (10286822570201,10287250746847), powerIntervalFromScaled (526624799016212769/500000000000000000:ℚ) (10788534641557,10789739945251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/428291200:ℚ) (2681717146994,2698107226599), powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364)⟩,⟨powerIntervalFromScaled (203703207979572551/250000000000000000:ℚ) (7407802967412,7411070472255), powerIntervalFromScaled (429759142650412769/500000000000000000:ℚ) (8010804007742,8013415761971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/12848736000:ℚ) (2531554408671,2547706304394), powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364)⟩,⟨powerIntervalFromScaled (203703207979572551/250000000000000000:ℚ) (7407802967412,7411070472255), powerIntervalFromScaled (437267279566562769/500000000000000000:ℚ) (8216682392338,8219054735019)⟩⟩])

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB5T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB5T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB5T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T24Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1041695499735,1052660397036), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1799945175750,1814291855175)⟩,⟨powerIntervalFromScaled (378504325793/400000000000:ℚ) (9222594511847,9223691538488), powerIntervalFromScaled (1036419159389616693/1000000000000000000:ℚ) (10537261618546,10538073310659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364), powerIntervalFromScaled (698613189/1070728000:ℚ) (3975982464751,3992996082933)⟩,⟨powerIntervalFromScaled (7283903917067/10000000000000:ℚ) (6285611880967,6289902802960), powerIntervalFromScaled (832301851113916693/1000000000000000000:ℚ) (7641914793238,7644935955868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364), powerIntervalFromScaled (51477517/75580800:ℚ) (4362397034202,4379183345083)⟩,⟨powerIntervalFromScaled (6897716654917/10000000000000:ℚ) (5803427764818,5808070796992), powerIntervalFromScaled (832301851113916693/1000000000000000000:ℚ) (7641914793238,7644935955868)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1799945175750,1814291855175), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2783723030779,2800252530480)⟩,⟨powerIntervalFromScaled (688238403771707/800000000000000:ℚ) (8021453355886,8024052915022), powerIntervalFromScaled (251235884744521939/250000000000000000:ℚ) (10072404832165,10072511789352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (3975982464751,3992996082933), powerIntervalFromScaled (232871063/321218400:ℚ) (4992069695119,5008151854695)⟩,⟨powerIntervalFromScaled (511606457834507/800000000000000:ℚ) (5194477375941,5199480262608), powerIntervalFromScaled (196834952519496939/250000000000000000:ℚ) (7044749666029,7048377574130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4362397034202,4379183345083), powerIntervalFromScaled (837540147/1070728000:ℚ) (5882814902910,5897282319924)⟩,⟨powerIntervalFromScaled (440476020616187/800000000000000:ℚ) (4171470336077,4176834136430), powerIntervalFromScaled (187174588283221939/250000000000000000:ℚ) (6544025162133,6548104740575)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB5T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2783723030779,2800252530480), powerIntervalFromScaled (310303069/513949440:ℚ) (3362558550826,3379568072042)⟩,⟨powerIntervalFromScaled (211548274609204837/250000000000000000:ℚ) (7829505847531,7832322003613), powerIntervalFromScaled (117726561002892257/125000000000000000:ℚ) (9159143937765,9160326361774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (4992069695119,5008151854695), powerIntervalFromScaled (1630097441/2141456000:ℚ) (5546889648329,5562044790487)⟩,⟨powerIntervalFromScaled (156986356648079837/250000000000000000:ℚ) (5057455715202,5062525533561), powerIntervalFromScaled (90122227698642257/125000000000000000:ℚ) (6192115814847,6196479391922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5882814902910,5897282319924), powerIntervalFromScaled (10700133701/12848736000:ℚ) (6735071409121,6747407145770)⟩,⟨powerIntervalFromScaled (127352297766004837/250000000000000000:ℚ) (3722363367471,3727773729186), powerIntervalFromScaled (78987912601254757/125000000000000000:ℚ) (5104227040321,5109274617769)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (310303069/513949440:ℚ) (3362558550826,3379568072042), powerIntervalFromScaled (1401204777/2141456000:ℚ) (4000476284193,4017480482834)⟩,⟨powerIntervalFromScaled (32694684864744779/40000000000000000:ℚ) (7441850851621,7445083196872), powerIntervalFromScaled (928319489916693399/1000000000000000000:ℚ) (8967534067561,8968970442608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/2141456000:ℚ) (5546889648329,5562044790487), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6133224190180,6147121001294)⟩,⟨powerIntervalFromScaled (24176122790904779/40000000000000000:ℚ) (4782094256174,4787281932877), powerIntervalFromScaled (709886380166393399/1000000000000000000:ℚ) (6053051273537,6057519071748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10700133701/12848736000:ℚ) (6735071409121,6747407145770), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7649532023751,7659026894699)⟩,⟨powerIntervalFromScaled (18128499217284779/40000000000000000:ℚ) (3136478112490,3141827610347), powerIntervalFromScaled (591068204087193399/1000000000000000000:ℚ) (4628310924343,4633554366715)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (4000476284193,4017480482834), powerIntervalFromScaled (9056880599/12848736000:ℚ) (4698242083642,4714701572372)⟩,⟨powerIntervalFromScaled (39588456957183939/50000000000000000:ℚ) (7102890417704,7106462420996), powerIntervalFromScaled (229579210909950449/250000000000000000:ℚ) (8826322316070,8827942007429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6133224190180,6147121001294), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6751308836976,6763598912316)⟩,⟨powerIntervalFromScaled (29343970257463939/50000000000000000:ℚ) (4580334345209,4585593660204), powerIntervalFromScaled (176260513260275449/250000000000000000:ℚ) (5992628528554,5997140154222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7649532023751,7659026894699), powerIntervalFromScaled (159992501/171316480:ℚ) (8626786446102,8632687948683)⟩,⟨powerIntervalFromScaled (19998525075628939/50000000000000000:ℚ) (2611708420902,2616866990282), powerIntervalFromScaled (138352817421000449/250000000000000000:ℚ) (4202768226001,4208126039612)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (9056880599/12848736000:ℚ) (4698242083642,4714701572372), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5456573517650,5471897755619)⟩,⟨powerIntervalFromScaled (192401232224438123/250000000000000000:ℚ) (6813482763583,6817326011333), powerIntervalFromScaled (911948575181418801/1000000000000000000:ℚ) (8736790198391,8738524402802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6751308836976,6763598912316), powerIntervalFromScaled (232871063/267682000:ℚ) (7401370272347,7411688661366)⟩,⟨powerIntervalFromScaled (143906459580763123/250000000000000000:ℚ) (4452230286063,4457528343867), powerIntervalFromScaled (706641899848018801/1000000000000000000:ℚ) (6012561950353,6017059215834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159992501/171316480:ℚ) (8626786446102,8632687948683), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9667396644739,9668910697279)⟩,⟨powerIntervalFromScaled (87475908682938123/250000000000000000:ℚ) (2146997089375,2151857354608), powerIntervalFromScaled (519094138935418801/1000000000000000000:ℚ) (3826506564069,3831912889714)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB5T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB5T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5456573517650,5471897755619), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6276146081007,6289695921571)⟩,⟨powerIntervalFromScaled (375524056700686771/500000000000000000:ℚ) (6574137912271,6578191876556), powerIntervalFromScaled (454669020853270939/500000000000000000:ℚ) (8700172288107,8701952940162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7401370272347,7411688661366), powerIntervalFromScaled (232871063/256974720:ℚ) (8083627042182,8091592754302)⟩,⟨powerIntervalFromScaled (285429215064136771/500000000000000000:ℚ) (4398309869411,4403622623803), powerIntervalFromScaled (357429183118420939/500000000000000000:ℚ) (6115266034610,6119687779992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9667396644739,9668910697279), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10768192088088,10771899564549)⟩,⟨powerIntervalFromScaled (151413874551786771/500000000000000000:ℚ) (1737366040261,1741840875960), powerIntervalFromScaled (244127864498820939/500000000000000000:ℚ) (3498099519113,3503503869166)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6276146081007,6289695921571), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7157598251674,7168688208178)⟩,⟨powerIntervalFromScaled (736248782022304567/1000000000000000000:ℚ) (6385215528116,6389426802670), powerIntervalFromScaled (91059297802288213/100000000000000000:ℚ) (8717769165232,8719527524870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8083627042182,8091592754302), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8798290168588,8803506643845)⟩,⟨powerIntervalFromScaled (572766938455604567/1000000000000000000:ℚ) (4419870471603,4425177465298), powerIntervalFromScaled (72984488190538213/100000000000000000:ℚ) (6304009762029,6308286145715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10768192088088,10771899564549), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11931007810882,11940809446182)⟩,⟨powerIntervalFromScaled (259036658221904567/1000000000000000000:ℚ) (1381993454923,1386019067618), powerIntervalFromScaled (46138837731478213/100000000000000000:ℚ) (3219723522520,3225090835424)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB5T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7157598251674,7168688208178), powerIntervalFromScaled (7553774919/8565824000:ℚ) (7621719634611,7631308671150)⟩,⟨powerIntervalFromScaled (773151798596219603/1000000000000000000:ℚ) (6859538474460,6863339745226), powerIntervalFromScaled (867850296176583351/1000000000000000000:ℚ) (8124834024194,8127314122441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8798290168588,8803506643845), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9167838138060,9171526540351)⟩,⟨powerIntervalFromScaled (619130011676119603/1000000000000000000:ℚ) (4953774215974,4958891063257), powerIntervalFromScaled (703781104485183351/1000000000000000000:ℚ) (5976932453399,5981455318125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11931007810882,11940809446182), powerIntervalFromScaled (1679202277/1511616000:ℚ) (12536384356373,12549571988261)⟩,⟨powerIntervalFromScaled (281325466885119603/1000000000000000000:ℚ) (1559650218107,1563915332010), powerIntervalFromScaled (390509340255783351/1000000000000000000:ℚ) (2521694981594,2526806007630)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (7553774919/8565824000:ℚ) (7621719634611,7631308671150), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8101535666188,8109435942267)⟩,⟨powerIntervalFromScaled (770750168988392139/1000000000000000000:ℚ) (6828342810714,6832172564237), powerIntervalFromScaled (217349195571794543/250000000000000000:ℚ) (8146055113948,8148510450607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9167838138060,9171526540351), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9545563695158,9547619243404)⟩,⟨powerIntervalFromScaled (626931838874692139/1000000000000000000:ℚ) (5045499863568,5050575265487), powerIntervalFromScaled (178696232985569543/250000000000000000:ℚ) (6114345678296,6118768111744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1679202277/1511616000:ℚ) (12536384356373,12549571988261), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13157814183046,13174619829418)⟩,⟨powerIntervalFromScaled (264231780273292139/1000000000000000000:ℚ) (1422790276336,1426873713811), powerIntervalFromScaled (94482577527744543/250000000000000000:ℚ) (2403582521700,2408623966564)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8101535666188,8109435942267), powerIntervalFromScaled (1409448743/1511616000:ℚ) (8597117491679,8603135912711)⟩,⟨powerIntervalFromScaled (38468534325853979/50000000000000000:ℚ) (6810444621050,6814290621843), powerIntervalFromScaled (435973898502047653/500000000000000000:ℚ) (8181098855739,8183513124440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9545563695158,9547619243404), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9931491334740,9931807420587)⟩,⟨powerIntervalFromScaled (31825176786473979/50000000000000000:ℚ) (5158760764800,5163781615524), powerIntervalFromScaled (363772497053547653/500000000000000000:ℚ) (6274926274055,6279225603699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13157814183046,13174619829418), powerIntervalFromScaled (9948580861/8565824000:ℚ) (13795351572508,13816011713433)⟩,⟨powerIntervalFromScaled (12404155322243979/50000000000000000:ℚ) (1297222550604,1301122279118), powerIntervalFromScaled (183159972659147653/500000000000000000:ℚ) (2296175162165,2301145930308)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (1409448743/1511616000:ℚ) (8597117491679,8603135912711), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9108534609514,9112472930495)⟩,⟨powerIntervalFromScaled (769026193001636771/1000000000000000000:ℚ) (6805977294015,6809827339308), powerIntervalFromScaled (875513450770305457/1000000000000000000:ℚ) (8230160820538,8232517223244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9931491334740,9931807420587), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10324113385399,10325645173516)⟩,⟨powerIntervalFromScaled (647708968699536771/1000000000000000000:ℚ) (5292363146868,5297314958958), powerIntervalFromScaled (742076066464205457/1000000000000000000:ℚ) (6459395525459,6463545997991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9948580861/8565824000:ℚ) (13795351572508,13816011713433), powerIntervalFromScaled (762384863/642436800:ℚ) (14449049789081,14473805296006)⟩,⟨powerIntervalFromScaled (232892956450536771/1000000000000000000:ℚ) (1182525384472,1186241694255), powerIntervalFromScaled (355690042687405457/1000000000000000000:ℚ) (2199215818394,2204116446392)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB5T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB5T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9108534609514,9112472930495), powerIntervalFromScaled (5051986501/5139494400:ℚ) (9635854952550,9637509877019)⟩,⟨powerIntervalFromScaled (192432238495775147/250000000000000000:ℚ) (6815091553091,6818933342214), powerIntervalFromScaled (55006462070186211/62500000000000000:ℚ) (8293453502820,8295734621309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10324113385399,10325645173516), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10724559109097,10728048962589)⟩,⟨powerIntervalFromScaled (165168761356525147/250000000000000000:ℚ) (5448304183376,5453169155330), powerIntervalFromScaled (47409094720904961/62500000000000000:ℚ) (6670511766218,6674482397200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14449049789081,14473805296006), powerIntervalFromScaled (31145046457/25697472000:ℚ) (15118961120404,15148057187957)⟩,⟨powerIntervalFromScaled (54668555722325147/250000000000000000:ℚ) (1078267969125,1081803366968), powerIntervalFromScaled (21628242197892461/62500000000000000:ℚ) (2112458957521,2117291502643)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (5051986501/5139494400:ℚ) (9635854952550,9637509877019), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10178308237940,10179144963329)⟩,⟨powerIntervalFromScaled (154281407195411293/200000000000000000:ℚ) (6836870615932,6840692604009), powerIntervalFromScaled (442863426005901/500000000000000:ℚ) (8371207273891,8373394937219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10724559109097,10728048962589), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11133166231895,11138726099404)⟩,⟨powerIntervalFromScaled (135089784473911293/200000000000000000:ℚ) (5627729529307,5632486482192), powerIntervalFromScaled (388428218178551/500000000000000:ℚ) (6907747819696,6911504664219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31145046457/25697472000:ℚ) (15118961120404,15148057187957), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15805136915593,15838822995833)⟩,⟨powerIntervalFromScaled (41087846545331293/200000000000000000:ℚ) (984013909871,987373000905), powerIntervalFromScaled (168708117613201/500000000000000:ℚ) (2035674280128,2040442201948)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10178308237940,10179144963329), powerIntervalFromScaled (8853078793/8565824000:ℚ) (10734928168902,10738469663868)⟩,⟨powerIntervalFromScaled (386984281675330087/500000000000000000:ℚ) (6870158018517,6873949545684), powerIntervalFromScaled (892476340930053493/1000000000000000000:ℚ) (8464833859028,8466907583067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11133166231895,11138726099404), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11549956073648,11557699639070)⟩,⟨powerIntervalFromScaled (346022782915230087/500000000000000000:ℚ) (5831479219157,5836103333613), powerIntervalFromScaled (796990541534553493/1000000000000000000:ℚ) (7171622667221,7175127680641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15805136915593,15838822995833), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16507627621148,16546157360132)⟩,⟨powerIntervalFromScaled (96599896862130087/500000000000000000:ℚ) (899325136029,902514494430), powerIntervalFromScaled (329793473164753493/1000000000000000000:ℚ) (1968650376726,1973358412438)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (8853078793/8565824000:ℚ) (10734928168902,10738469663868), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11307428556595,11313892720560)⟩,⟨powerIntervalFromScaled (31103574501702783/40000000000000000:ℚ) (6917298257906,6921046242697), powerIntervalFromScaled (180092695261362873/200000000000000000:ℚ) (8576054750312,8577991149439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11549956073648,11557699639070), powerIntervalFromScaled (232871063/214145600:ℚ) (11974949643991,11984992305146)⟩,⟨powerIntervalFromScaled (28419176163358783/40000000000000000:ℚ) (6060461204531,6064923566814), powerIntervalFromScaled (163792137166442873/200000000000000000:ℚ) (7463117657005,7466327924952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16507627621148,16546157360132), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17226482814797,17270113991325)⟩,⟨powerIntervalFromScaled (7278689418642783/40000000000000000:ℚ) (823766234248,826794264116), powerIntervalFromScaled (64638706216442873/200000000000000000:ℚ) (1911198328728,1915852362764)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB5T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11307428556595,11313892720560), powerIntervalFromScaled (27858540253/25697472000:ℚ) (11895867075622,11905476504588)⟩,⟨powerIntervalFromScaled (782279365708727583/1000000000000000000:ℚ) (6978510672572,6982201413351), powerIntervalFromScaled (454765699489215527/500000000000000000:ℚ) (8702882832793,8704660054424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11974949643991,11984992305146), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12408167652002,12420626499914)⟩,⟨powerIntervalFromScaled (730764366176127583/1000000000000000000:ℚ) (6315649143522,6319916288842), powerIntervalFromScaled (421389645119415527/500000000000000000:ℚ) (7783271137395,7786138439426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17226482814797,17270113991325), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17961751237408,18010745703844)⟩,⟨powerIntervalFromScaled (171752445783127583/1000000000000000000:ℚ) (756909276653,759786064617), powerIntervalFromScaled (158812986579115527/500000000000000000:ℚ) (1863155212968,1867762141488)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (27858540253/25697472000:ℚ) (11895867075622,11905476504588), powerIntervalFromScaled (56366732443/51394944000:ℚ) (12196080839391,12207347820135)⟩,⟨powerIntervalFromScaled (6395637234702391/7812500000000000:ℚ) (7458857322436,7462072020218), powerIntervalFromScaled (88485175868948151/100000000000000000:ℚ) (8359092510606,8361294805094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12408167652002,12420626499914), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12627867211810,12641578585838)⟩,⟨powerIntervalFromScaled (24225577795987689/31250000000000000:ℚ) (6886419603539,6890196163743), powerIntervalFromScaled (83362170105148151/100000000000000000:ℚ) (7659676228933,7662678268385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17961751237408,18010745703844), powerIntervalFromScaled (4008056491/3023232000:ℚ) (18335555419722,18387330983038)⟩,⟨powerIntervalFromScaled (6270101554737689/31250000000000000:ℚ) (950541006633,953834348292), powerIntervalFromScaled (27826334251088151/100000000000000000:ℚ) (1534841163969,1539074703777)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (56366732443/51394944000:ℚ) (12196080839391,12207347820135), powerIntervalFromScaled (950273073/856582400:ℚ) (12500300241521,12513282148283)⟩,⟨powerIntervalFromScaled (411170212990636801/500000000000000000:ℚ) (7508285457385,7511448541297), powerIntervalFromScaled (889667052540807347/1000000000000000000:ℚ) (8425824220038,8427945602740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12627867211810,12641578585838), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12849630515405,12864624314162)⟩,⟨powerIntervalFromScaled (393603104696686801/500000000000000000:ℚ) (7042998340040,7046627921214), powerIntervalFromScaled (846488415298907347/1000000000000000000:ℚ) (7833509537660,7836321245873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4008056491/3023232000:ℚ) (18335555419722,18387330983038), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18713480823144,18768104448191)⟩,⟨powerIntervalFromScaled (98429097995236801/500000000000000000:ℚ) (924384817152,927625576061), powerIntervalFromScaled (275719594507707347/1000000000000000000:ℚ) (1514328227121,1518535215142)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB5T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12500300241521,12513282148283), powerIntervalFromScaled (57666036317/51394944000:ℚ) (12808532173478,12823286945642)⟩,⟨powerIntervalFromScaled (826313145766576639/1000000000000000000:ℚ) (7561488490642,7564595485087), powerIntervalFromScaled (178951187738257417/200000000000000000:ℚ) (8496530250579,8498565056282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12849630515405,12864624314162), powerIntervalFromScaled (232871063/205579776:ℚ) (13073460070919,13089766399092)⟩,⟨powerIntervalFromScaled (799665200421576639/1000000000000000000:ℚ) (7206911993868,7210382236190), powerIntervalFromScaled (171964582260577417/200000000000000000:ℚ) (8014964031803,8017571024655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18713480823144,18768104448191), powerIntervalFromScaled (23145421407/17131648000:ℚ) (19095533318072,19153072463109)⟩,⟨powerIntervalFromScaled (193334594019876639/1000000000000000000:ℚ) (900244618527,903435880902), powerIntervalFromScaled (54687576105797417/200000000000000000:ℚ) (1496003065017,1500185987421)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (57666036317/51394944000:ℚ) (12808532173478,12823286945642), powerIntervalFromScaled (29157844127/25697472000:ℚ) (13120783460298,13137369597790)⟩,⟨powerIntervalFromScaled (830560820429673383/1000000000000000000:ℚ) (7618505492147,7621551766232), powerIntervalFromScaled (900119401632542117/1000000000000000000:ℚ) (8571254016266,8573196386801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13073460070919,13089766399092), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13299358369347,13317007536515)⟩,⟨powerIntervalFromScaled (812597026557173383/1000000000000000000:ℚ) (7378307153221,7381604931254), powerIntervalFromScaled (873626611888442117/1000000000000000000:ℚ) (8204187073476,8206574164489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23145421407/17131648000:ℚ) (19095533318072,19153072463109), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19481718727966,19542241341309)⟩,⟨powerIntervalFromScaled (190073646077773383/1000000000000000000:ℚ) (878085378346,881230367208), powerIntervalFromScaled (271419287173142117/1000000000000000000:ℚ) (1479850276363,1484011712229)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (29157844127/25697472000:ℚ) (13120783460298,13137369597790), powerIntervalFromScaled (1156183141/1007744000:ℚ) (13437060861971,13455537420738)⟩,⟨powerIntervalFromScaled (417542263231927731/500000000000000000:ℚ) (7679376995738,7682357753271), powerIntervalFromScaled (226439602334110309/250000000000000000:ℚ) (8650040295412,8651884169859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13299358369347,13317007536515), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13527327884805,13546350404256)⟩,⟨powerIntervalFromScaled (413001614056027731/500000000000000000:ℚ) (7557333757263,7560445151683), powerIntervalFromScaled (221975229607885309/250000000000000000:ℚ) (8401329073442,8403480246808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19481718727966,19542241341309), powerIntervalFromScaled (14147113619/10278988800:ℚ) (19872042830154,19935617346881)⟩,⟨powerIntervalFromScaled (93538266924777731/500000000000000000:ℚ) (857874279470,860976345258), powerIntervalFromScaled (67416220642410309/250000000000000000:ℚ) (1465856825063,1469999437092)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1156183141/1007744000:ℚ) (13437060861971,13455537420738), powerIntervalFromScaled (232871063/200761500:ℚ) (13757371074772,13777797662351)⟩,⟨powerIntervalFromScaled (839885322445983421/1000000000000000000:ℚ) (7744145004339,7747055273749), powerIntervalFromScaled (455836956901562769/500000000000000000:ℚ) (8732935229967,8734674334802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13527327884805,13546350404256), powerIntervalFromScaled (232871063/200761500:ℚ) (13757371074772,13777797662351)⟩,⟨powerIntervalFromScaled (839885322445983421/1000000000000000000:ℚ) (7744145004339,7747055273749), powerIntervalFromScaled (451323605759862769/500000000000000000:ℚ) (8606543405838,8608441789564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14147113619/10278988800:ℚ) (19872042830154,19935617346881), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (184344419148183421/1000000000000000000:ℚ) (839580899435,842643510614), powerIntervalFromScaled (134087858492412769/500000000000000000:ℚ) (1454012137983,1458138663108)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB5T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB5T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB5T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB5T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T24Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T24Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1851535555624,1866049292571), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3730645791026,3747714491036)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (345104369439563229/500000000000000000:ℚ) (5808816287017,5813455700631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (689811167926,698403601442)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (437681147220763229/500000000000000000:ℚ) (8228079080525,8230437947273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (416966512945863229/500000000000000000:ℚ) (7663867685628,7666865203448)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3730645791026,3747714491036), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4311155033195,4327980913774)⟩,⟨powerIntervalFromScaled (440809125076981199/1000000000000000000:ℚ) (3011519834400,3016836465017), powerIntervalFromScaled (30953806225826061/50000000000000000:ℚ) (4953142527508,4958259651615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (689811167926,698403601442), powerIntervalFromScaled (232871063/642436800:ℚ) (1117006883237,1128399793969)⟩,⟨powerIntervalFromScaled (760767237057481199/1000000000000000000:ℚ) (6699155840290,6703101307581), powerIntervalFromScaled (46157979341326061/50000000000000000:ℚ) (8894600593585,8896132059220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3216741753832,3233677291969)⟩,⟨powerIntervalFromScaled (550239487257481199/1000000000000000000:ℚ) (4167524396865,4172888927567), powerIntervalFromScaled (37480646138501061/50000000000000000:ℚ) (6555740377744,6559810015257)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4311155033195,4327980913774), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4618369828027,4634917414728)⟩,⟨powerIntervalFromScaled (527312913527906601/1000000000000000000:ℚ) (3915596202823,3920995765227), powerIntervalFromScaled (24205973071139221/40000000000000000:ℚ) (4790747454219,4795931774920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1117006883237,1128399793969), powerIntervalFromScaled (2561581693/6424368000:ℚ) (1372347353957,1385023911536)⟩,⟨powerIntervalFromScaled (852302263847106601/1000000000000000000:ℚ) (7912461593907,7915184979140), powerIntervalFromScaled (36982565670971221/40000000000000000:ℚ) (8914434766360,8915940458819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3216741753832,3233677291969), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3657722476571,3674793364351)⟩,⟨powerIntervalFromScaled (623325318565606601/1000000000000000000:ℚ) (5003031810518,5008126708490), powerIntervalFromScaled (28583626188591221/40000000000000000:ℚ) (6111911002507,6116335255161)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4618369828027,4634917414728), powerIntervalFromScaled (18252371149/25697472000:ℚ) (4776242863956,4792610257570)⟩,⟨powerIntervalFromScaled (69491772892745243/125000000000000000:ℚ) (4230869221703,4236221368206), powerIntervalFromScaled (296518275684487381/500000000000000000:ℚ) (4650910212484,4656145924461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/6424368000:ℚ) (1372347353957,1385023911536), powerIntervalFromScaled (5356034449/12848736000:ℚ) (1510647667667,1523924162161)⟩,⟨powerIntervalFromScaled (110350349085357743/125000000000000000:ℚ) (8330748491786,8332984916961), powerIntervalFromScaled (458819399387987381/500000000000000000:ℚ) (8816775838251,8818407803444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3657722476571,3674793364351), powerIntervalFromScaled (331943657/513949440:ℚ) (3889654176110,3906695396154)⟩,⟨powerIntervalFromScaled (80565708660445243/125000000000000000:ℚ) (5254298464501,5259270456627), powerIntervalFromScaled (344550643257287381/500000000000000000:ℚ) (5795165986726,5799814552669)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (18252371149/25697472000:ℚ) (4776242863956,4792610257570), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4936969150870,4953128307627)⟩,⟨powerIntervalFromScaled (4469049079335087/8000000000000000:ℚ) (4260974369540,4266320140509), powerIntervalFromScaled (148401451990845163/250000000000000000:ℚ) (4657452559550,4662686003479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/12848736000:ℚ) (1510647667667,1523924162161), powerIntervalFromScaled (232871063/535364000:ℚ) (1656102988242,1669946958697)⟩,⟨powerIntervalFromScaled (7095594158479087/8000000000000000:ℚ) (8388139707338,8390306878027), powerIntervalFromScaled (230041331898070163/250000000000000000:ℚ) (8852364547344,8853950679388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3889654176110,3906695396154), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4129260218291,4146203571240)⟩,⟨powerIntervalFromScaled (5114588868444687/8000000000000000:ℚ) (5192282298781,5197286299915), powerIntervalFromScaled (170566169186995163/250000000000000000:ℚ) (5711125076144,5715828945670)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4936969150870,4953128307627), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5100555692779,5116478066121)⟩,⟨powerIntervalFromScaled (139698534208703061/250000000000000000:ℚ) (4262796074584,4268141449710), powerIntervalFromScaled (295839861016350999/500000000000000000:ℚ) (4635328234795,4640569294118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1656102988242,1669946958697), powerIntervalFromScaled (232871063/513949440:ℚ) (1808762216695,1823137928269)⟩,⟨powerIntervalFromScaled (222032037655003061/250000000000000000:ℚ) (8404479368860,8406626716748), powerIntervalFromScaled (459883169147750999/500000000000000000:ℚ) (8846741354656,8848334742556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4129260218291,4146203571240), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4376574664118,4393349533689)⟩,⟨powerIntervalFromScaled (157776747519503061/250000000000000000:ℚ) (5094805830004,5099857938292), powerIntervalFromScaled (336225307645300999/500000000000000000:ℚ) (5591166683690,5595946338955)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5100555692779,5116478066121), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5267009404784,5282665950779)⟩,⟨powerIntervalFromScaled (278231020442042959/500000000000000000:ℚ) (4236756181683,4242107106160), powerIntervalFromScaled (73413053258796099/125000000000000000:ℚ) (4585195101440,4590452841782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/513949440:ℚ) (1808762216695,1823137928269), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1968672570545,1983541108842)⟩,⟨powerIntervalFromScaled (443187262538892959/500000000000000000:ℚ) (8380177224522,8382354038138), powerIntervalFromScaled (114560471709846099/125000000000000000:ℚ) (8800521309880,8802174138477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4376574664118,4393349533689), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4631630802214,4648164201559)⟩,⟨powerIntervalFromScaled (309956107903042959/500000000000000000:ℚ) (4962946428392,4968059242818), powerIntervalFromScaled (82462816117058599/125000000000000000:ℚ) (5436558081155,5441429824951)⟩⟩])

private theorem secondLRRLLChecked : secondLRRLL.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def secondLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (11/64:ℚ) (222874024918,226833570568)⟩ ![
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5267009404784,5282665950779), powerIntervalFromScaled (38477568503/51394944000:ℚ) (5351313586835,5366826173694)⟩,⟨powerIntervalFromScaled (280082693752079441/500000000000000000:ℚ) (4278130917424,4283472915102), powerIntervalFromScaled (287927889302811029/500000000000000000:ℚ) (4454836228597,4460133551723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1968672570545,1983541108842), powerIntervalFromScaled (12342166339/25697472000:ℚ) (2051361244942,2066460634336)⟩,⟨powerIntervalFromScaled (445100970719979441/500000000000000000:ℚ) (8433247251101,8435359585361), powerIntervalFromScaled (452844731014761029/500000000000000000:ℚ) (8649075606096,8650920692957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4631630802214,4648164201559), powerIntervalFromScaled (6075760097/8565824000:ℚ) (4762072206611,4778456772141)⟩,⟨powerIntervalFromScaled (309501163829729441/500000000000000000:ℚ) (4952277490496,4957394993495), powerIntervalFromScaled (319696819431311029/500000000000000000:ℚ) (5193115609065,5198119187278)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/64:ℚ) (222874024918,226833570568), powerIntervalFromScaled (5/32:ℚ) (181405836657,184804718649)⟩ ![
    ⟨⟨powerIntervalFromScaled (38477568503/51394944000:ℚ) (5351313586835,5366826173694), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5436337115521,5451698298125)⟩,⟨powerIntervalFromScaled (69617546908514651/125000000000000000:ℚ) (4242093073731,4247442879978), powerIntervalFromScaled (572101686522526767/1000000000000000000:ℚ) (4412351256784,4417660277097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/25697472000:ℚ) (2051361244942,2066460634336), powerIntervalFromScaled (2095839567/4282912000:ℚ) (2135879705825,2151199064989)⟩,⟨powerIntervalFromScaled (110873787322714651/125000000000000000:ℚ) (8388708209548,8390874691331), powerIntervalFromScaled (902096920711826767/1000000000000000000:ℚ) (8598857173878,8600765156307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6075760097/8565824000:ℚ) (4762072206611,4778456772141), powerIntervalFromScaled (9230075677/12848736000:ℚ) (4894461186181,4910677802193)⟩,⟨powerIntervalFromScaled (76380303107664651/125000000000000000:ℚ) (4859254813596,4864411757662), powerIntervalFromScaled (631025824544926767/1000000000000000000:ℚ) (5093845865010,5098898433527)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (181405836657,184804718649), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5436337115521,5451698298125), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5608545569487,5623581365690)⟩,⟨powerIntervalFromScaled (544491620113670919/1000000000000000000:ℚ) (4103896597007,4109272142832), powerIntervalFromScaled (457138424548213/800000000000000:ℚ) (4404684729574,4409995796827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/4282912000:ℚ) (2135879705825,2151199064989), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2310427825949,2326152991161)⟩,⟨powerIntervalFromScaled (874234457566570919/1000000000000000000:ℚ) (8212551677465,8214928898753), powerIntervalFromScaled (721175017323893/800000000000000:ℚ) (8590086115550,8592005039112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/12848736000:ℚ) (4894461186181,4910677802193), powerIntervalFromScaled (157715779/214145600:ℚ) (5165097669247,5180919904953)⟩,⟨powerIntervalFromScaled (588757766187370919/1000000000000000000:ℚ) (4601828601740,4607080896387), powerIntervalFromScaled (500488498895413/800000000000000:ℚ) (5029928861367,5035011472761)⟩⟩])

private theorem secondLRRLRChecked : secondLRRLR.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split secondLRRLL secondLRRLR

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split secondLRRLLChecked secondLRRLRChecked

private def secondLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (3/32:ℚ) (60180800052,61622348287)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5608545569487,5623581365690), powerIntervalFromScaled (19943365039/25697472000:ℚ) (5783641429282,5798321334119)⟩,⟨powerIntervalFromScaled (534959157224983307/1000000000000000000:ℚ) (3999061900022,4004452421873), powerIntervalFromScaled (140012228602559003/250000000000000000:ℚ) (4276827707122,4282169994972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2310427825949,2326152991161), powerIntervalFromScaled (6753260827/12848736000:ℚ) (2492359779290,2508442804207)⟩,⟨powerIntervalFromScaled (863947010216183307/1000000000000000000:ℚ) (8071350836334,8073892979403), powerIntervalFromScaled (222465172191009003/250000000000000000:ℚ) (8428511207039,8430629315496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5165097669247,5180919904953), powerIntervalFromScaled (9695817803/12848736000:ℚ) (5443571436452,5458919451612)⟩,⟨powerIntervalFromScaled (568899345475683307/1000000000000000000:ℚ) (4376212746069,4381531243363), powerIntervalFromScaled (151098426108559003/250000000000000000:ℚ) (4781985692265,4787173410927)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (60180800052,61622348287), powerIntervalFromScaled (1/16:ℚ) (25066912060,25771638884)⟩ ![
    ⟨⟨powerIntervalFromScaled (19943365039/25697472000:ℚ) (5783641429282,5798321334119), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5961631277756,5975924309201)⟩,⟨powerIntervalFromScaled (523148478485923297/1000000000000000000:ℚ) (3870373326445,3875776698538), powerIntervalFromScaled (27324954323285293/50000000000000000:ℚ) (4126083543838,4131455412175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/12848736000:ℚ) (2492359779290,2508442804207), powerIntervalFromScaled (232871063/428291200:ℚ) (2681717146994,2698107226599)⟩,⟨powerIntervalFromScaled (850930186746123297/1000000000000000000:ℚ) (7893806136000,7896550495716), powerIntervalFromScaled (43781362573245293/50000000000000000:ℚ) (8231728205347,8234082752314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/12848736000:ℚ) (5443571436452,5458919451612), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5729913034611,5744704784653)⟩,⟨powerIntervalFromScaled (546270430940723297/1000000000000000000:ℚ) (4123554478163,4128926774564), powerIntervalFromScaled (29025304287435293/50000000000000000:ℚ) (4507642490390,4512924445408)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (25066912060,25771638884), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5961631277756,5975924309201), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (122702356018872551/250000000000000000:ℚ) (3524937718918,3530343875733), powerIntervalFromScaled (265763436112312769/500000000000000000:ℚ) (3961526270560,3966921178068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/428291200:ℚ) (2681717146994,2698107226599), powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364)⟩,⟨powerIntervalFromScaled (203703207979572551/250000000000000000:ℚ) (7407802967412,7411070472255), powerIntervalFromScaled (429759142650412769/500000000000000000:ℚ) (8010804007742,8013415761971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5729913034611,5744704784653), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (122702356018872551/250000000000000000:ℚ) (3524937718918,3530343875733), powerIntervalFromScaled (277349348269562769/500000000000000000:ℚ) (4217100559214,4222455516816)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7090703224917,7101998266261)⟩,⟨powerIntervalFromScaled (4174901733739/10000000000000:ℚ) (2781010680333,2786246431588), powerIntervalFromScaled (507956820795416693/1000000000000000000:ℚ) (3706824719261,3712235318922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364), powerIntervalFromScaled (698613189/1070728000:ℚ) (3975982464751,3992996082933)⟩,⟨powerIntervalFromScaled (7283903917067/10000000000000:ℚ) (6285611880967,6289902802960), powerIntervalFromScaled (832301851113916693/1000000000000000000:ℚ) (7641914793238,7644935955868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7614823949609,7624436260785)⟩,⟨powerIntervalFromScaled (730492747843/2000000000000:ℚ) (2286322553737,2291286473744), powerIntervalFromScaled (507956820795416693/1000000000000000000:ℚ) (3706824719261,3712235318922)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7090703224917,7101998266261), powerIntervalFromScaled (11239927937/12848736000:ℚ) (7490498843515,7500525814300)⟩,⟨powerIntervalFromScaled (312216541066107/800000000000000:ℚ) (2519437323042,2524547096580), powerIntervalFromScaled (224730836317370559/500000000000000000:ℚ) (3098520456176,3103860757809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (3975982464751,3992996082933), powerIntervalFromScaled (4424550197/6424368000:ℚ) (4468519190529,4485214734909)⟩,⟨powerIntervalFromScaled (553441427417387/800000000000000:ℚ) (5828469808853,5833095962343), powerIntervalFromScaled (380466874325670559/500000000000000000:ℚ) (6701304199787,6705247772493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7614823949609,7624436260785), powerIntervalFromScaled (1179165737/1284873600:ℚ) (8307363277382,8314498473884)⟩,⟨powerIntervalFromScaled (247098728299387/800000000000000:ℚ) (1788418438607,1792948447947), powerIntervalFromScaled (198524800082770559/500000000000000000:ℚ) (2583812124727,2588956455135)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (11239927937/12848736000:ℚ) (7490498843515,7500525814300), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7902094243073,7910712854405)⟩,⟨powerIntervalFromScaled (45868589901403901/125000000000000000:ℚ) (2301951922061,2306926676456), powerIntervalFromScaled (108972043050396939/250000000000000000:ℚ) (2962392270269,2967693908628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/6424368000:ℚ) (4468519190529,4485214734909), powerIntervalFromScaled (232871063/321218400:ℚ) (4992069695119,5008151854695)⟩,⟨powerIntervalFromScaled (82150602397778901/125000000000000000:ℚ) (5406427526457,5411316470421), powerIntervalFromScaled (184521534375046939/250000000000000000:ℚ) (6408575274200,6412767537641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/1284873600:ℚ) (8307363277382,8314498473884), powerIntervalFromScaled (510724979/535364000:ℚ) (9032374579271,9036631243571)⟩,⟨powerIntervalFromScaled (31794610036828901/125000000000000000:ℚ) (1345567775801,1349540262815), powerIntervalFromScaled (88550432203721939/250000000000000000:ℚ) (2185746685561,2190637078809)⟩⟩]))

private theorem secondRLLChecked : secondRLL.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7902094243073,7910712854405), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8325536275848,8332602783017)⟩,⟨powerIntervalFromScaled (87722406834829837/250000000000000000:ℚ) (2155866874983,2160734126639), powerIntervalFromScaled (53746920849217257/125000000000000000:ℚ) (2903703148455,2908985304713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (4992069695119,5008151854695), powerIntervalFromScaled (1630097441/2141456000:ℚ) (5546889648329,5562044790487)⟩,⟨powerIntervalFromScaled (156986356648079837/250000000000000000:ℚ) (5057455715202,5062525533561), powerIntervalFromScaled (90122227698642257/125000000000000000:ℚ) (6192115814847,6196479391922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9032374579271,9036631243571), powerIntervalFromScaled (6361570811/6424368000:ℚ) (9790059784239,9791021502241)⟩,⟨powerIntervalFromScaled (51261938854229837/250000000000000000:ℚ) (981267888109,984621649175), powerIntervalFromScaled (39618416646742257/125000000000000000:ℚ) (1857325748826,1861926838584)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8325536275848,8332602783017), powerIntervalFromScaled (355453673/377904000:ℚ) (8760870840934,8766238103315)⟩,⟨powerIntervalFromScaled (13699654382820779/40000000000000000:ℚ) (2080690968550,2085497283798), powerIntervalFromScaled (432021717414493399/1000000000000000000:ℚ) (2923972543388,2929261623539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/2141456000:ℚ) (5546889648329,5562044790487), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6133224190180,6147121001294)⟩,⟨powerIntervalFromScaled (24176122790904779/40000000000000000:ℚ) (4782094256174,4787281932877), powerIntervalFromScaled (709886380166393399/1000000000000000000:ℚ) (6053051273537,6057519071748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6361570811/6424368000:ℚ) (9790059784239,9791021502241), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10577850236714,10580614473082)⟩,⟨powerIntervalFromScaled (6442148903752779/40000000000000000:ℚ) (688842543639,691556399249), powerIntervalFromScaled (285569366575393399/1000000000000000000:ℚ) (1594241944960,1598550115808)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8760870840934,8766238103315), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9208142925738,9211660464296)⟩,⟨powerIntervalFromScaled (17103662497563939/50000000000000000:ℚ) (2076970506549,2081773703460), powerIntervalFromScaled (110569346991425449/250000000000000000:ℚ) (3026227615177,3031548504116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6133224190180,6147121001294), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6751308836976,6763598912316)⟩,⟨powerIntervalFromScaled (29343970257463939/50000000000000000:ℚ) (4580334345209,4585593660204), powerIntervalFromScaled (176260513260275449/250000000000000000:ℚ) (5992628528554,5997140154222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10577850236714,10580614473082), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11397292885121,11404228299950)⟩,⟨powerIntervalFromScaled (6140823319293939/50000000000000000:ℚ) (463078924059,465174751178), powerIntervalFromScaled (65144862096925449/250000000000000000:ℚ) (1394069485290,1398112396731)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9208142925738,9211660464296), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9436269356900,9438804575822)⟩,⟨powerIntervalFromScaled (93228561719363123/250000000000000000:ℚ) (2356987809071,2361999479335), powerIntervalFromScaled (428039222012460429/1000000000000000000:ℚ) (2884566619360,2889842047820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6751308836976,6763598912316), powerIntervalFromScaled (10944939961/12848736000:ℚ) (7072328613801,7083679478724)⟩,⟨powerIntervalFromScaled (152106689146813123/250000000000000000:ℚ) (4828809519067,4833978805934), powerIntervalFromScaled (673722630888660429/1000000000000000000:ℚ) (5606669033021,5611439105413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11397292885121,11404228299950), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11819297822935,11828490130739)⟩,⟨powerIntervalFromScaled (33486422846438123/250000000000000000:ℚ) (525834523659,528115719657), powerIntervalFromScaled (209124226074160429/1000000000000000000:ℚ) (1009981328862,1013390268516)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9436269356900,9438804575822), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9667396644739,9668910697279)⟩,⟨powerIntervalFromScaled (380293052889158561/1000000000000000000:ℚ) (2425630365084,2430685434199), powerIntervalFromScaled (438145847855618801/1000000000000000000:ℚ) (2984899572859,2990208227257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10944939961/12848736000:ℚ) (7072328613801,7083679478724), powerIntervalFromScaled (232871063/267682000:ℚ) (7401370272347,7411688661366)⟩,⟨powerIntervalFromScaled (606015256480458561/1000000000000000000:ℚ) (4800794535487,4805974930785), powerIntervalFromScaled (674539922165518801/1000000000000000000:ℚ) (5616636739004,5621400616531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11819297822935,11828490130739), powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181)⟩,⟨powerIntervalFromScaled (121075585398958561/1000000000000000000:ℚ) (453493706890,455560156841), powerIntervalFromScaled (199843001252118801/1000000000000000000:ℚ) (944991684098,948273959334)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9667396644739,9668910697279), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9901530173120,9901983810423)⟩,⟨powerIntervalFromScaled (194909662258086771/500000000000000000:ℚ) (2515169483525,2520276881231), powerIntervalFromScaled (450406269245179721/1000000000000000000:ℚ) (3108065816129,3113408494381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7401370272347,7411688661366), powerIntervalFromScaled (11410682087/12848736000:ℚ) (7738460881935,7747651540059)⟩,⟨powerIntervalFromScaled (302626275776286771/500000000000000000:ℚ) (4791944784553,4797128639079), powerIntervalFromScaled (677008906484379721/1000000000000000000:ℚ) (5646782648172,5651527632283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12687979022121,12702036227343)⟩,⟨powerIntervalFromScaled (54907041412086771/500000000000000000:ℚ) (393054230714,394928287244), powerIntervalFromScaled (192193964283679721/1000000000000000000:ℚ) (892473727139,895648854620)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9901530173120,9901983810423), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10138028850052,10138675275758)⟩,⟨powerIntervalFromScaled (100363327555303443/250000000000000000:ℚ) (2625906447076,2631072094941), powerIntervalFromScaled (232421188079770939/500000000000000000:ℚ) (3255098863654,3260472784341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11410682087/12848736000:ℚ) (7738460881935,7747651540059), powerIntervalFromScaled (232871063/256974720:ℚ) (8083627042182,8091592754302)⟩,⟨powerIntervalFromScaled (151540390591703443/250000000000000000:ℚ) (4802492731578,4807672460335), powerIntervalFromScaled (340574652639020939/500000000000000000:ℚ) (5697451087436,5702163784092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12687979022121,12702036227343), powerIntervalFromScaled (429003239/377904000:ℚ) (13134696043251,13151364593790)⟩,⟨powerIntervalFromScaled (25046094604503443/250000000000000000:ℚ) (343602112833,345308619411), powerIntervalFromScaled (93098745629720939/500000000000000000:ℚ) (851974835120,855064240530)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358)⟩ ![
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10138028850052,10138675275758), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10377050704971,10378837237224)⟩,⟨powerIntervalFromScaled (415233879117704567/1000000000000000000:ℚ) (2759018032514,2764244634436), powerIntervalFromScaled (240769805147437651/500000000000000000:ℚ) (3427827839120,3433226018760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8083627042182,8091592754302), powerIntervalFromScaled (232871063/251936000:ℚ) (8436894900497,8443536519766)⟩,⟨powerIntervalFromScaled (608763950863504567/1000000000000000000:ℚ) (4832730908936,4837898621821), powerIntervalFromScaled (343489895540937651/500000000000000000:ℚ) (5769045227692,5773711175490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13134696043251,13151364593790), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13589690717556,13609092072638)⟩,⟨powerIntervalFromScaled (92208395576304567/1000000000000000000:ℚ) (304276460899,305842287091), powerIntervalFromScaled (90936445487487651/500000000000000000:ℚ) (823140561762,826167214357)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358), powerIntervalFromScaled (39/64:ℚ) (3430447738199,3447481632681)⟩ ![
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10377050704971,10378837237224), powerIntervalFromScaled (52569184253/51394944000:ℚ) (10497679453562,10500051178254)⟩,⟨powerIntervalFromScaled (443425803144680577/1000000000000000000:ℚ) (3037747282157,3043071432953), powerIntervalFromScaled (478753985738703689/1000000000000000000:ℚ) (3398814587648,3404209604537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/251936000:ℚ) (8436894900497,8443536519766), powerIntervalFromScaled (23985719489/25697472000:ℚ) (8616575017926,8622516814557)⟩,⟨powerIntervalFromScaled (631179239514380577/1000000000000000000:ℚ) (5095660390408,5100712088776), powerIntervalFromScaled (672769566186103689/1000000000000000000:ℚ) (5595052532169,5599829791295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13589690717556,13609092072638), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13820298338300,13841112150639)⟩,⟨powerIntervalFromScaled (109319705906180577/1000000000000000000:ℚ) (390464411662,392329931965), powerIntervalFromScaled (157489984480203689/1000000000000000000:ℚ) (666625948637,669284524069)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3430447738199,3447481632681), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (52569184253/51394944000:ℚ) (10497679453562,10500051178254), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10619054218897,10622021293939)⟩,⟨powerIntervalFromScaled (452336031595063031/1000000000000000000:ℚ) (3127595440305,3132942846932), powerIntervalFromScaled (48843964076738213/100000000000000000:ℚ) (3500030173203,3505434663304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23985719489/25697472000:ℚ) (8616575017926,8622516814557), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8798290168588,8803506643845)⟩,⟨powerIntervalFromScaled (634187496604463031/1000000000000000000:ℚ) (5131282161418,5136316585692), powerIntervalFromScaled (67655008433098213/100000000000000000:ℚ) (5641176627439,5645925142954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13820298338300,13841112150639), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14052982735775,14075239977209)⟩,⟨powerIntervalFromScaled (107014163268063031/1000000000000000000:ℚ) (378458784693,380284400017), powerIntervalFromScaled (15617775229358213/100000000000000000:ℚ) (658503846554,661141941827)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564)⟩ ![
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10619054218897,10622021293939), powerIntervalFromScaled (3125461699/3023232000:ℚ) (10741175599546,10744748231462)⟩,⟨powerIntervalFromScaled (461807842565019603/1000000000000000000:ℚ) (3224013073263,3229381217730), powerIntervalFromScaled (124671266966439179/250000000000000000:ℚ) (3608115964439,3613525823032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8798290168588,8803506643845), powerIntervalFromScaled (1630097441/1713164800:ℚ) (8982043500928,8986508922171)⟩,⟨powerIntervalFromScaled (637631773494119603/1000000000000000000:ℚ) (5172163586076,5177177738152), powerIntervalFromScaled (170190368224164179/250000000000000000:ℚ) (5692698863121,5697414616256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14052982735775,14075239977209), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14287746330553,14311478172901)⟩,⟨powerIntervalFromScaled (105134848421119603/1000000000000000000:ℚ) (368761144928,370554117425), powerIntervalFromScaled (38823054044489179/250000000000000000:ℚ) (653040686892,655664923696)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (3125461699/3023232000:ℚ) (10741175599546,10744748231462), powerIntervalFromScaled (26707340599/25697472000:ℚ) (10864044191368,10868232635115)⟩,⟨powerIntervalFromScaled (117960939639230837/250000000000000000:ℚ) (3327181204915,3332566847405), powerIntervalFromScaled (509492561389383351/1000000000000000000:ℚ) (3723255957658,3728666302806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1713164800:ℚ) (8982043500928,8986508922171), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9167838138060,9171526540351)⟩,⟨powerIntervalFromScaled (160378592008330837/250000000000000000:ℚ) (5218370857649,5223361525284), powerIntervalFromScaled (685405771251183351/1000000000000000000:ℚ) (5749689446262,5754368162206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14287746330553,14311478172901), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14524591527348,14549829341298)⟩,⟨powerIntervalFromScaled (25921021984655837/250000000000000000:ℚ) (361329809100,363097513259), powerIntervalFromScaled (154835488288683351/1000000000000000000:ℚ) (650228637953,652845715180)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442)⟩ ![
    ⟨⟨powerIntervalFromScaled (26707340599/25697472000:ℚ) (10864044191368,10868232635115), powerIntervalFromScaled (53696513513/51394944000:ℚ) (10987660587545,10992475146325)⟩,⟨powerIntervalFromScaled (482446248582592139/1000000000000000000:ℚ) (3437287665988,3442686798668), powerIntervalFromScaled (260432183822320949/500000000000000000:ℚ) (3845640393320,3851045521064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9167838138060,9171526540351), powerIntervalFromScaled (24917203741/25697472000:ℚ) (9355677178212,9358562365894)⟩,⟨powerIntervalFromScaled (645837526625692139/1000000000000000000:ℚ) (5269974587862,5274938318166), powerIntervalFromScaled (345242486487720949/500000000000000000:ℚ) (5812222697512,5816859819826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14524591527348,14549829341298), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14763520715228,14790296069243)⟩,⟨powerIntervalFromScaled (102664156290792139/1000000000000000000:ℚ) (356134176484,357884080623), powerIntervalFromScaled (77404817023320949/500000000000000000:ℚ) (650069570025,652686241724)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (53696513513/51394944000:ℚ) (10987660587545,10992475146325), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11112025378603,11117476403681)⟩,⟨powerIntervalFromScaled (246808865275138273/500000000000000000:ℚ) (3554526840439,3559934641198), powerIntervalFromScaled (133200671748444543/250000000000000000:ℚ) (3975465516728,3980858856321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24917203741/25697472000:ℚ) (9355677178212,9358562365894), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9545563695158,9547619243404)⟩,⟨powerIntervalFromScaled (325301723288988273/500000000000000000:ℚ) (5327049832474,5331982905090), powerIntervalFromScaled (174000256981769543/250000000000000000:ℚ) (5880377057767,5884967722564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14763520715228,14790296069243), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15004536267846,15032880927083)⟩,⟨powerIntervalFromScaled (51038639105038273/500000000000000000:ℚ) (353155409981,354895058678), powerIntervalFromScaled (38804168556369543/250000000000000000:ℚ) (652575313323,655198366503)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (89/128:ℚ) (4561512611403,4578119024790)⟩ ![
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11112025378603,11117476403681), powerIntervalFromScaled (108238523971/102789888000:ℚ) (11174488606033,11180261760955)⟩,⟨powerIntervalFromScaled (25582905084633979/50000000000000000:ℚ) (3746464729401,3751874533585), powerIntervalFromScaled (53275736644624351/100000000000000000:ℚ) (3974970089085,3980363485637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9545563695158,9547619243404), powerIntervalFromScaled (50533020671/51394944000:ℚ) (9641275711398,9642906459421)⟩,⟨powerIntervalFromScaled (33269681592303979/50000000000000000:ℚ) (5505409596475,5510241117569), powerIntervalFromScaled (68940353479074351/100000000000000000:ℚ) (5798890444364,5803536517792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15004536267846,15032880927083), powerIntervalFromScaled (48865293/40309760:ℚ) (15125827168534,15154968453490)⟩,⟨powerIntervalFromScaled (5709371621958979/50000000000000000:ℚ) (416199200456,418148446126), powerIntervalFromScaled (14350627752194351/100000000000000000:ℚ) (581725135017,584162067318)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4561512611403,4578119024790), powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724)⟩ ![
    ⟨⟨powerIntervalFromScaled (108238523971/102789888000:ℚ) (11174488606033,11180261760955), powerIntervalFromScaled (54260178143/51394944000:ℚ) (11237139152440,11243237042966)⟩,⟨powerIntervalFromScaled (517763511378704907/1000000000000000000:ℚ) (3812144202618,3817551335093), powerIntervalFromScaled (134765838269800439/250000000000000000:ℚ) (4044092816558,4049477394279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50533020671/51394944000:ℚ) (9641275711398,9642906459421), powerIntervalFromScaled (25382945867/25697472000:ℚ) (9737500738632,9738699994978)⟩,⟨powerIntervalFromScaled (668217216177504907/1000000000000000000:ℚ) (5539671532812,5544482565974), powerIntervalFromScaled (173096160635675439/250000000000000000:ℚ) (5835665839486,5840287113492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48865293/40309760:ℚ) (15125827168534,15154968453490), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15247640543647,15277586468889)⟩,⟨powerIntervalFromScaled (114328568786404907/1000000000000000000:ℚ) (416953109044,418904771370), powerIntervalFromScaled (35982374207275439/250000000000000000:ℚ) (584240390451,586684139310)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724), powerIntervalFromScaled (91/128:ℚ) (4785814629929,4802170314495)⟩ ![
    ⟨⟨powerIntervalFromScaled (54260178143/51394944000:ℚ) (11237139152440,11243237042966), powerIntervalFromScaled (108802188601/102789888000:ℚ) (11299977090907,11306402328750)⟩,⟨powerIntervalFromScaled (524012636486127813/1000000000000000000:ℚ) (3879743764476,3885146410663), powerIntervalFromScaled (109102405790257331/200000000000000000:ℚ) (4115169627653,4120543326940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25382945867/25697472000:ℚ) (9737500738632,9738699994978), powerIntervalFromScaled (16999587599/17131648000:ℚ) (9834239154387,9835000199384)⟩,⟨powerIntervalFromScaled (671152849422727813/1000000000000000000:ℚ) (5575364559992,5580153918460), powerIntervalFromScaled (139095174066417331/200000000000000000:ℚ) (5873877544807,5878472690264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15247640543647,15277586468889), powerIntervalFromScaled (62768990701/51394944000:ℚ) (15369976685650,15400735290034)⟩,⟨powerIntervalFromScaled (114579340357727813/1000000000000000000:ℚ) (418293724541,420249679250), powerIntervalFromScaled (28892377966117331/200000000000000000:ℚ) (587409369652,589861684004)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4785814629929,4802170314495), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (108802188601/102789888000:ℚ) (11299977090907,11306402328750), powerIntervalFromScaled (27271005229/25697472000:ℚ) (11363002494351,11369757697176)⟩,⟨powerIntervalFromScaled (530405760284863401/1000000000000000000:ℚ) (3949290108392,3954686332852), powerIntervalFromScaled (276051827266097653/500000000000000000:ℚ) (4188227011841,4193587649686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16999587599/17131648000:ℚ) (9834239154387,9835000199384), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9931491334740,9931807420587)⟩,⟨powerIntervalFromScaled (674200787943763401/1000000000000000000:ℚ) (5612499966841,5617266418502), powerIntervalFromScaled (349338724092097653/500000000000000000:ℚ) (5913536684982,5918104326085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62768990701/51394944000:ℚ) (15369976685650,15400735290034), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15492835886083,15524415232689)⟩,⟨powerIntervalFromScaled (114940006733563401/1000000000000000000:ℚ) (420224227203,422186351873), powerIntervalFromScaled (72551847528947653/500000000000000000:ℚ) (591236833043,593699459140)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (93/128:ℚ) (5015908834064,5031956807754)⟩ ![
    ⟨⟨powerIntervalFromScaled (27271005229/25697472000:ℚ) (11363002494351,11369757697176), powerIntervalFromScaled (109365853231/102789888000:ℚ) (11426215435532,11433303226936)⟩,⟨powerIntervalFromScaled (536943163357536771/1000000000000000000:ℚ) (4020810272906,4026198016469), powerIntervalFromScaled (279419243909255413/500000000000000000:ℚ) (4263291782761,4268637049975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9931491334740,9931807420587), powerIntervalFromScaled (3027323819/3023232000:ℚ) (10029122005184,10029257654331)⟩,⟨powerIntervalFromScaled (677347720618036771/1000000000000000000:ℚ) (5650923510961,5655665881366), powerIntervalFromScaled (350994801889805413/500000000000000000:ℚ) (5954654641443,5959193354054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15492835886083,15524415232689), powerIntervalFromScaled (63234732827/51394944000:ℚ) (15616218435568,15648626611634)⟩,⟨powerIntervalFromScaled (115410824887736771/1000000000000000000:ℚ) (422748570269,424718743118), powerIntervalFromScaled (72927574322655413/500000000000000000:ℚ) (595728210094,598202890069)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5015908834064,5031956807754), powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594)⟩ ![
    ⟨⟨powerIntervalFromScaled (109365853231/102789888000:ℚ) (11426215435532,11433303226936), powerIntervalFromScaled (54823842773/51394944000:ℚ) (11489615987050,11497038996555)⟩,⟨powerIntervalFromScaled (33976570228316451/62500000000000000:ℚ) (4094331634037,4099708710937), powerIntervalFromScaled (282858392191435893/500000000000000000:ℚ) (4340391070937,4345718529382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3023232000:ℚ) (10029122005184,10029257654331), powerIntervalFromScaled (8616229331/8565824000:ℚ) (10126944298447,10127538486361)⟩,⟨powerIntervalFromScaled (42535948417028951/62500000000000000:ℚ) (5690416543789,5695133762768), powerIntervalFromScaled (352713063708835893/500000000000000000:ℚ) (5997412017497,6001920205972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63234732827/51394944000:ℚ) (15616218435568,15648626611634), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15740124623816,15773369740677)⟩,⟨powerIntervalFromScaled (7249503077553951/62500000000000000:ℚ) (425871479700,427851578352), powerIntervalFromScaled (73358242189635893/500000000000000000:ℚ) (600889596406,603378066817)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594), powerIntervalFromScaled (95/128:ℚ) (5251815407755,5267497238841)⟩ ![
    ⟨⟨powerIntervalFromScaled (54823842773/51394944000:ℚ) (11489615987050,11497038996555), powerIntervalFromScaled (109929517861/102789888000:ℚ) (11553204221346,11560965084387)⟩,⟨powerIntervalFromScaled (34403244783724911/62500000000000000:ℚ) (4169881897728,4175245992742), powerIntervalFromScaled (572738797421860729/1000000000000000000:ℚ) (4419552316584,4424859396411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8616229331/8565824000:ℚ) (10126944298447,10127538486361), powerIntervalFromScaled (51930247049/51394944000:ℚ) (10225274644310,10226334202626)⟩,⟨powerIntervalFromScaled (42744687794731161/62500000000000000:ℚ) (5731376486304,5736067194388), powerIntervalFromScaled (709005966282160729/1000000000000000000:ℚ) (6042055667292,6046531507326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15740124623816,15773369740677), powerIntervalFromScaled (21233491651/17131648000:ℚ) (15864554739632,15898644932654)⟩,⟨powerIntervalFromScaled (7292745732056161/62500000000000000:ℚ) (429598451876,431590352104), powerIntervalFromScaled (147687933745260729/1000000000000000000:ℚ) (606727749443,609231739794)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5251815407755,5267497238841), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (109929517861/102789888000:ℚ) (11553204221346,11560965084387), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11616980210701,11625081568617)⟩,⟨powerIntervalFromScaled (111484762971084719/200000000000000000:ℚ) (4247489092373,4252837757972), powerIntervalFromScaled (579904777803605457/1000000000000000000:ℚ) (4500803262529,4506087259419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51930247049/51394944000:ℚ) (10225274644310,10226334202626), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10324113385399,10325645173516)⟩,⟨powerIntervalFromScaled (137473490873104719/200000000000000000:ℚ) (5773815506141,5778478292536), powerIntervalFromScaled (712697735507205457/1000000000000000000:ℚ) (6088205120894,6092647012191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21233491651/17131648000:ℚ) (15864554739632,15898644932654), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15989509070922,16024452499437)⟩,⟨powerIntervalFromScaled (23497344354684719/200000000000000000:ℚ) (433935749306,435941323731), powerIntervalFromScaled (148769725975005457/1000000000000000000:ℚ) (613250082996,615771314218)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (97/128:ℚ) (5493554173516,5508810002598)⟩ ![
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11616980210701,11625081568617), powerIntervalFromScaled (110493182491/102789888000:ℚ) (11680944027241,11689388527261)⟩,⟨powerIntervalFromScaled (141135272239725147/250000000000000000:ℚ) (4327181561460,4332512214957), powerIntervalFromScaled (293607487056436931/500000000000000000:ℚ) (4584171947208,4589430019632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10324113385399,10325645173516), powerIntervalFromScaled (698613189/685265920:ℚ) (10423460863034,10425471768026)⟩,⟨powerIntervalFromScaled (172733191220600147/250000000000000000:ℚ) (5817746038247,5822379439093), powerIntervalFromScaled (358250828321536931/500000000000000000:ℚ) (6135872987564,6140279273788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15989509070922,16024452499437), powerIntervalFromScaled (64166217079/51394944000:ℚ) (16114987904699,16150792751946)⟩,⟨powerIntervalFromScaled (29600166622600147/250000000000000000:ℚ) (438890394425,440911511185), powerIntervalFromScaled (74981044045386931/500000000000000000:ℚ) (620464660398,623004843310)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5493554173516,5508810002598), powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045)⟩ ![
    ⟨⟨powerIntervalFromScaled (110493182491/102789888000:ℚ) (11680944027241,11689388527261), powerIntervalFromScaled (55387507403/51394944000:ℚ) (11745095742936,11753886038170)⟩,⟨powerIntervalFromScaled (142951001694056451/250000000000000000:ℚ) (4408987956293,4414297877009), powerIntervalFromScaled (118933926538933321/200000000000000000:ℚ) (4669686697775,4674915864255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/685265920:ℚ) (10423460863034,10425471768026), powerIntervalFromScaled (26314430119/25697472000:ℚ) (10523317417243,10525814353771)⟩,⟨powerIntervalFromScaled (173652793804031451/250000000000000000:ℚ) (5863180783561,5867783280190), powerIntervalFromScaled (144083589823073321/200000000000000000:ℚ) (6185072129827,6189441096905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64166217079/51394944000:ℚ) (16114987904699,16150792751946), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16240991527088,16277666000148)⟩,⟨powerIntervalFromScaled (29856502644606451/250000000000000000:ℚ) (444470161574,446508682946), powerIntervalFromScaled (30253048989773321/200000000000000000:ℚ) (628380186600,630941020332)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045), powerIntervalFromScaled (99/128:ℚ) (5741144606316,5755913167546)⟩ ![
    ⟨⟨powerIntervalFromScaled (55387507403/51394944000:ℚ) (11745095742936,11753886038170), powerIntervalFromScaled (6532755713/6046464000:ℚ) (11809435429596,11818574179025)⟩,⟨powerIntervalFromScaled (144803208462041179/250000000000000000:ℚ) (4492937228839,4498223555275), powerIntervalFromScaled (301134498848697437/500000000000000000:ℚ) (4757376123331,4762573259709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26314430119/25697472000:ℚ) (10523317417243,10525814353771), powerIntervalFromScaled (52861731301/51394944000:ℚ) (10623683386773,10626673296997)⟩,⟨powerIntervalFromScaled (174600730512741179/250000000000000000:ℚ) (5910132707585,5914702724773), powerIntervalFromScaled (362223415133347437/500000000000000000:ℚ) (6235815661872,6240145536290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16240991527088,16277666000148), powerIntervalFromScaled (12926391841/10278988800:ℚ) (16367520223333,16405072553066)⟩,⟨powerIntervalFromScaled (30140749111016179/250000000000000000:ℚ) (450683567259,452741348238), powerIntervalFromScaled (76339709641097437/500000000000000000:ℚ) (637005999160,639589169543)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5741144606316,5755913167546), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (6532755713/6046464000:ℚ) (11809435429596,11818574179025), powerIntervalFromScaled (27834669859/25697472000:ℚ) (11873963158881,11883453027344)⟩,⟨powerIntervalFromScaled (146691958343812251/250000000000000000:ℚ) (4579058624687,4584318351700), powerIntervalFromScaled (38125831944673711/62500000000000000:ℚ) (4847269108261,4852430944986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52861731301/51394944000:ℚ) (10623683386773,10626673296997), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10724559109097,10728048962589)⟩,⟨powerIntervalFromScaled (175577059962687251/250000000000000000:ℚ) (5958615038853,5963150943068), powerIntervalFromScaled (45536782212317461/62500000000000000:ℚ) (6288116947847,6292405894941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12926391841/10278988800:ℚ) (16367520223333,16405072553066), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16494574277803,16533012718789)⟩,⟨powerIntervalFromScaled (30452966057687251/250000000000000000:ℚ) (457539858825,459618745657), powerIntervalFromScaled (9637801983817461/62500000000000000:ℚ) (646352058244,648959236163)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (101/128:ℚ) (5994605846654,6008824488230)⟩ ![
    ⟨⟨powerIntervalFromScaled (27834669859/25697472000:ℚ) (11873963158881,11883453027344), powerIntervalFromScaled (111620511751/102789888000:ℚ) (11938679002292,11948522660480)⟩,⟨powerIntervalFromScaled (118893853252391293/200000000000000000:ℚ) (4667381676128,4672611652121), powerIntervalFromScaled (61790281282510887/100000000000000000:ℚ) (4939394805683,4944517925101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10724559109097,10728048962589), powerIntervalFromScaled (53327473427/51394944000:ℚ) (10825944920429,10829941714086)⟩,⟨powerIntervalFromScaled (141265472180271293/200000000000000000:ℚ) (6008641267270,6013141364918), powerIntervalFromScaled (73284321780350887/100000000000000000:ℚ) (6341989600069,6346235722319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16494574277803,16533012718789), powerIntervalFromScaled (21699233777/17131648000:ℚ) (16622153973997,16661486804472)⟩,⟨powerIntervalFromScaled (24634570372551293/200000000000000000:ℚ) (465049001665,467150830322), powerIntervalFromScaled (15584170093290887/100000000000000000:ℚ) (656428935708,659061775423)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5994605846654,6008824488230), powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292)⟩ ![
    ⟨⟨powerIntervalFromScaled (111620511751/102789888000:ℚ) (11938679002292,11948522660480), powerIntervalFromScaled (55951172033/51394944000:ℚ) (12003583031181,12013783155618)⟩,⟨powerIntervalFromScaled (301158695579762463/500000000000000000:ℚ) (4757936195359,4763133119481), powerIntervalFromScaled (156484435157874137/250000000000000000:ℚ) (5033782631036,5038863464695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53327473427/51394944000:ℚ) (10825944920429,10829941714086), powerIntervalFromScaled (5356034449/5139494400:ℚ) (10927841155731,10932351913690)⟩,⟨powerIntervalFromScaled (355230257676162463/500000000000000000:ℚ) (6060225142365,6064687678028), powerIntervalFromScaled (184302787204449137/250000000000000000:ℚ) (6397447477143,6401648812462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21699233777/17131648000:ℚ) (16622153973997,16661486804472), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16750259594550,16790495116345)⟩,⟨powerIntervalFromScaled (62323097543412463/500000000000000000:ℚ) (473221665093,475348259706), powerIntervalFromScaled (39397560865249137/250000000000000000:ℚ) (667247803361,669907940789)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292), powerIntervalFromScaled (103/128:ℚ) (6253956712887,6267561416853)⟩ ![
    ⟨⟨powerIntervalFromScaled (55951172033/51394944000:ℚ) (12003583031181,12013783155618), powerIntervalFromScaled (112184176381/102789888000:ℚ) (12068675316743,12079234589784)⟩,⟨powerIntervalFromScaled (610312464506889543/1000000000000000000:ℚ) (4850752267810,4855912687165), powerIntervalFromScaled (634118330298995957/1000000000000000000:ℚ) (5130462255771,5135497081736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/5139494400:ℚ) (10927841155731,10932351913690), powerIntervalFromScaled (17931071851/17131648000:ℚ) (11030248148723,11035279922276)⟩,⟨powerIntervalFromScaled (714707931257689543/1000000000000000000:ℚ) (6113380671439,6117803826117), powerIntervalFromScaled (741692517843995957/1000000000000000000:ℚ) (6454504682006,6458659202024)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16750259594550,16790495116345), powerIntervalFromScaled (65563443457/51394944000:ℚ) (16878891421239,16920037959722)⟩,⟨powerIntervalFromScaled (126232127513089543/1000000000000000000:ℚ) (482069207046,484222378275), powerIntervalFromScaled (159450673962095957/1000000000000000000:ℚ) (678820420500,681509471462)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6253956712887,6267561416853), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (112184176381/102789888000:ℚ) (12068675316743,12079234589784), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12133955930022,12144877039840)⟩,⟨powerIntervalFromScaled (618454740571554103/1000000000000000000:ℚ) (4945860245611,4950980552475), powerIntervalFromScaled (321222407796251/500000000000000:ℚ) (5229463601192,5234448541372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17931071851/17131648000:ℚ) (11030248148723,11035279922276), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11133166231895,11138726099404)⟩,⟨powerIntervalFromScaled (719069834615154103/1000000000000000000:ℚ) (6168122117624,6172504006965), powerIntervalFromScaled (373143766197251/500000000000000:ℚ) (6513175559888,6517281168239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65563443457/51394944000:ℚ) (16878891421239,16920037959722), powerIntervalFromScaled (548302621/428291200:ℚ) (17008049734990,17050115639002)⟩,⟨powerIntervalFromScaled (127930880655354103/1000000000000000000:ℚ) (491603657737,493785201091), powerIntervalFromScaled (80711602571451/500000000000000:ℚ) (691159120797,693878679227)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264)⟩ ![
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12133955930022,12144877039840), powerIntervalFromScaled (112747841011/102789888000:ℚ) (12199424941912,12210710582483)⟩,⟨powerIntervalFromScaled (313372235744580087/500000000000000000:ℚ) (5043290741186,5048367170245), powerIntervalFromScaled (81364678539029627/125000000000000000:ℚ) (5330816832410,5335747849894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11133166231895,11138726099404), powerIntervalFromScaled (54258957679/51394944000:ℚ) (11236595736517,11242690803329)⟩,⟨powerIntervalFromScaled (361773224702280087/500000000000000000:ℚ) (6224463997854,6228802670389), powerIntervalFromScaled (93874549765617127/125000000000000000:ℚ) (6573474696201,6577529226808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17008049734990,17050115639002), powerIntervalFromScaled (66029185583/51394944000:ℚ) (17137734815880,17180728457678)⟩,⟨powerIntervalFromScaled (64871341984830087/500000000000000000:ℚ) (501837702426,504049396528), powerIntervalFromScaled (20438505976929627/125000000000000000:ℚ) (704276798639,707028434759)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264), powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931)⟩ ![
    ⟨⟨powerIntervalFromScaled (112747841011/102789888000:ℚ) (12199424941912,12210710582483), powerIntervalFromScaled (56514836663/51394944000:ℚ) (12265082423154,12276735294252)⟩,⟨powerIntervalFromScaled (7939773841257059/12500000000000000:ℚ) (5143074620980,5148103246567), powerIntervalFromScaled (659536398328721939/1000000000000000000:ℚ) (5434552352427,5439425248839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54258957679/51394944000:ℚ) (11236595736517,11242690803329), powerIntervalFromScaled (9081971457/8565824000:ℚ) (11340536992645,11347174391010)⟩,⟨powerIntervalFromScaled (9101724970309559/12500000000000000:ℚ) (6282421080746,6286714516121), powerIntervalFromScaled (755819318868221939/1000000000000000000:ℚ) (6635416914362,6639418129720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66029185583/51394944000:ℚ) (17137734815880,17180728457678), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17267946943146,17311876718340)⟩,⟨powerIntervalFromScaled (1645847061147059/12500000000000000:ℚ) (512784663434,515028268231), powerIntervalFromScaled (165705410931921939/1000000000000000000:ℚ) (718186895008,720972153464)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931), powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343)⟩ ![
    ⟨⟨powerIntervalFromScaled (56514836663/51394944000:ℚ) (12265082423154,12276735294252), powerIntervalFromScaled (113311505641/102789888000:ℚ) (12330928444340,12342951251525)⟩,⟨powerIntervalFromScaled (160941823997479429/250000000000000000:ℚ) (5245242999326,5250219732680), powerIntervalFromScaled (668301953617019767/1000000000000000000:ℚ) (5540700796359,5545511209217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9081971457/8565824000:ℚ) (11340536992645,11347174391010), powerIntervalFromScaled (10944939961/10278988800:ℚ) (11444990329134,11452177218123)⟩,⟨powerIntervalFromScaled (183211174832529429/250000000000000000:ℚ) (6342008384420,6346254491621), powerIntervalFromScaled (760756496667919767/1000000000000000000:ℚ) (6699017273556,6702962863010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17267946943146,17311876718340), powerIntervalFromScaled (22164975903/17131648000:ℚ) (17398686395189,17443560722686)⟩,⟨powerIntervalFromScaled (33426587218454429/250000000000000000:ℚ) (524458481561,526735736478), powerIntervalFromScaled (168015501617819767/1000000000000000000:ℚ) (732903382970,735723780938)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (113311505641/102789888000:ℚ) (12330928444340,12342951251525), powerIntervalFromScaled (28398334489/25697472000:ℚ) (12396963075912,12409358530519)⟩,⟨powerIntervalFromScaled (652500883520409921/1000000000000000000:ℚ) (5349827232450,5354747818985), powerIntervalFromScaled (677214320290053493/1000000000000000000:ℚ) (5649293025787,5654036425884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10944939961/10278988800:ℚ) (11444990329134,11452177218123), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11549956073648,11557699639070)⟩,⟨powerIntervalFromScaled (737666772665309921/1000000000000000000:ℚ) (6403241174231,6407437789812), powerIntervalFromScaled (765808131810653493/1000000000000000000:ℚ) (6764291066437,6768178644470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22164975903/17131648000:ℚ) (17398686395189,17443560722686), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17529953449578,17575780771523)⟩,⟨powerIntervalFromScaled (135858659420009921/1000000000000000000:ℚ) (536873697035,539186319079), powerIntervalFromScaled (170438525205153493/1000000000000000000:ℚ) (748440752892,751297778150)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825)⟩ ![
    ⟨⟨powerIntervalFromScaled (28398334489/25697472000:ℚ) (12396963075912,12409358530519), powerIntervalFromScaled (113875170271/102789888000:ℚ) (12463186388164,12475957207293)⟩,⟨powerIntervalFromScaled (26455316554770783/40000000000000000:ℚ) (5456858912610,5461718929191), powerIntervalFromScaled (27450948905211257/40000000000000000:ℚ) (5760360123231,5765031812021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11549956073648,11557699639070), powerIntervalFromScaled (18396813977/17131648000:ℚ) (11655434552666,11663742006985)⟩,⟨powerIntervalFromScaled (29704177356002783/40000000000000000:ℚ) (6466134960444,6470279846755), powerIntervalFromScaled (30838976914267257/40000000000000000:ℚ) (6831253816766,6835080921275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17529953449578,17575780771523), powerIntervalFromScaled (13392133967/10278988800:ℚ) (17661748383060,17708537164774)⟩,⟨powerIntervalFromScaled (5524996724846783/40000000000000000:ℚ) (550045430120,552395111932), powerIntervalFromScaled (6918987410547257/40000000000000000:ℚ) (764813997425,767709106386)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (113875170271/102789888000:ℚ) (12463186388164,12475957207293), powerIntervalFromScaled (57078501293/51394944000:ℚ) (12529598451242,12542747357747)⟩,⟨powerIntervalFromScaled (41900851816391059/62500000000000000:ℚ) (5566369862375,5571164714616), powerIntervalFromScaled (695480383121636351/1000000000000000000:ℚ) (5873933386767,5878528493772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18396813977/17131648000:ℚ) (11655434552666,11663742006985), powerIntervalFromScaled (1630097441/1511616000:ℚ) (11761426091494,11770304673751)⟩,⟨powerIntervalFromScaled (46728618591366059/62500000000000000:ℚ) (6530705495841,6534796339248), powerIntervalFromScaled (776255566671436351/1000000000000000000:ℚ) (6899921277023,6903685367604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13392133967/10278988800:ℚ) (17661748383060,17708537164774), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17794071471559,17841830201486)⟩,⟨powerIntervalFromScaled (8781584043022309/62500000000000000:ℚ) (563989361518,566377769375), powerIntervalFromScaled (175624183632036351/1000000000000000000:ℚ) (782038596360,784973212081)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600)⟩ ![
    ⟨⟨powerIntervalFromScaled (57078501293/51394944000:ℚ) (12529598451242,12542747357747), powerIntervalFromScaled (114438834901/102789888000:ℚ) (12596199335143,12609729057624)⟩,⟨powerIntervalFromScaled (679593269206956713/1000000000000000000:ℚ) (5678392129041,5683117048612), powerIntervalFromScaled (1762086306199651/2500000000000000:ℚ) (5990044324768,5994557804992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1511616000:ℚ) (11761426091494,11770304673751), powerIntervalFromScaled (55656184057/51394944000:ℚ) (11867931014274,11877387990004)⟩,⟨powerIntervalFromScaled (752827375968956713/1000000000000000000:ℚ) (6596968773275,6601003182390), powerIntervalFromScaled (1954129396136651/2500000000000000:ℚ) (6970309425944,6974007882174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17794071471559,17841830201486), powerIntervalFromScaled (67426411961/51394944000:ℚ) (17926922990187,17975660179831)⟩,⟨powerIntervalFromScaled (143000156986256713/1000000000000000000:ℚ) (578721712668,581150484438), powerIntervalFromScaled (445968051120401/2500000000000000:ℚ) (800130501406,803106011569)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (114438834901/102789888000:ℚ) (12596199335143,12609729057624), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12662989109718,12676902382509)⟩,⟨powerIntervalFromScaled (688922072525242689/1000000000000000000:ℚ) (5792957979188,5797608021135), powerIntervalFromScaled (142867271936542873/200000000000000000:ℚ) (6108724650781,6113151282144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55656184057/51394944000:ℚ) (11867931014274,11877387990004), powerIntervalFromScaled (232871063/214145600:ℚ) (11974949643991,11984992305146)⟩,⟨powerIntervalFromScaled (758113080261542689/1000000000000000000:ℚ) (6664941023169,6668916527068), powerIntervalFromScaled (157432638353922873/200000000000000000:ℚ) (7042434466045,7046064585761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67426411961/51394944000:ℚ) (17926922990187,17975660179831), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18060303213246,18110027397116)⟩,⟨powerIntervalFromScaled (145609571064542689/1000000000000000000:ℚ) (594259226060,596729969111), powerIntervalFromScaled (36252798835662873/200000000000000000:ℚ) (819106120976,822123875833)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543)⟩ ![
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12662989109718,12676902382509), powerIntervalFromScaled (115002499531/102789888000:ℚ) (12729967844674,12744267407832)⟩,⟨powerIntervalFromScaled (698400275384327583/1000000000000000000:ℚ) (5910099893361,5914669933441), powerIntervalFromScaled (723986111998546567/1000000000000000000:ℚ) (6230006278522,6234340659302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11974949643991,11984992305146), powerIntervalFromScaled (56121926183/51394944000:ℚ) (12082482302485,12093117967352)⟩,⟨powerIntervalFromScaled (763515219432327583/1000000000000000000:ℚ) (6734638710958,6738552757408), powerIntervalFromScaled (792790058571246567/1000000000000000000:ℚ) (7116312821082,7119871818669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18060303213246,18110027397116), powerIntervalFromScaled (22630718029/17131648000:ℚ) (18194212414234,18244932149787)⟩,⟨powerIntervalFromScaled (148333801188827583/1000000000000000000:ℚ) (610619145639,613133434710), powerIntervalFromScaled (184254701645746567/1000000000000000000:ℚ) (838982305016,842043615315)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (115002499531/102789888000:ℚ) (12729967844674,12744267407832), powerIntervalFromScaled (57642165923/51394944000:ℚ) (12797135609569,12811824208867)⟩,⟨powerIntervalFromScaled (177007028082165967/250000000000000000:ℚ) (6029850560907,6034335292936), powerIntervalFromScaled (146756799002857021/200000000000000000:ℚ) (6353921317003,6358157863298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56121926183/51394944000:ℚ) (12082482302485,12093117967352), powerIntervalFromScaled (28177398623/25697472000:ℚ) (12190529310456,12201765323581)⟩,⟨powerIntervalFromScaled (192258500214315967/250000000000000000:ℚ) (6806078534510,6809928488192), powerIntervalFromScaled (159706509846637021/200000000000000000:ℚ) (7191961133491,7195446138166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22630718029/17131648000:ℚ) (18194212414234,18244932149787), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18328650865849,18380374733433)⟩,⟨powerIntervalFromScaled (37793264968015967/250000000000000000:ℚ) (627819197424,630378572451), powerIntervalFromScaled (37471907611657021/200000000000000000:ℚ) (859776329957,862882464843)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876)⟩ ![
    ⟨⟨powerIntervalFromScaled (57642165923/51394944000:ℚ) (12797135609569,12811824208867), powerIntervalFromScaled (115566164161/102789888000:ℚ) (12864492473819,12879572860732)⟩,⟨powerIntervalFromScaled (717805816109038181/1000000000000000000:ℚ) (6152242874925,6156636808144), powerIntervalFromScaled (185932555666088911/250000000000000000:ℚ) (6480502065802,6484635009003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28177398623/25697472000:ℚ) (12190529310456,12201765323581), powerIntervalFromScaled (18862556103/17131648000:ℚ) (12299090987478,12310934719584)⟩,⟨powerIntervalFromScaled (774669630223838181/1000000000000000000:ℚ) (6879277421478,6883060562211), powerIntervalFromScaled (201097713143913911/250000000000000000:ℚ) (7269396261812,7272804315905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18328650865849,18380374733433), powerIntervalFromScaled (68357896213/51394944000:ℚ) (18463618839996,18516355442792)⟩,⟨powerIntervalFromScaled (154127557903038181/1000000000000000000:ℚ) (645877570376,648483534285), powerIntervalFromScaled (47644674259088911/250000000000000000:ℚ) (881505883827,884658068717)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (115566164161/102789888000:ℚ) (12864492473819,12879572860732), powerIntervalFromScaled (1703647007/1511616000:ℚ) (12932038506695,12947513438394)⟩,⟨powerIntervalFromScaled (727733617712067877/1000000000000000000:ℚ) (6277309927357,6281607383809), powerIntervalFromScaled (376912503628015527/500000000000000000:ℚ) (6609781010425,6613804394705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18862556103/17131648000:ℚ) (12299090987478,12310934719584), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12408167652002,12420626499914)⟩,⟨powerIntervalFromScaled (780422311560067877/1000000000000000000:ℚ) (6954252526640,6957966047606), powerIntervalFromScaled (405182577945065527/500000000000000000:ℚ) (7348635278046,7351963335293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68357896213/51394944000:ℚ) (18463618839996,18516355442792), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18599116607792,18652874571760)⟩,⟨powerIntervalFromScaled (157197504375467877/1000000000000000000:ℚ) (664812897610,667466914077), powerIntervalFromScaled (96956185319165527/500000000000000000:ℚ) (904189051560,907388466005)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130)⟩ ![
    ⟨⟨powerIntervalFromScaled (1703647007/1511616000:ℚ) (12932038506695,12947513438394), powerIntervalFromScaled (116129828791/102789888000:ℚ) (12999773777324,13015646016663)⟩,⟨powerIntervalFromScaled (5764154268664891/7812500000000000:ℚ) (6405085004220,6409280116141), powerIntervalFromScaled (76406855949679597/100000000000000000:ℚ) (6741790817824,6745698497640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12408167652002,12420626499914), powerIntervalFromScaled (11410682087/10278988800:ℚ) (12517759621367,12530841007938)⟩,⟨powerIntervalFromScaled (24571632726925189/31250000000000000:ℚ) (7031021229188,7034662235159), powerIntervalFromScaled (81645564496609597/100000000000000000:ℚ) (7429695465038,7432940388870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18599116607792,18652874571760), powerIntervalFromScaled (68823638339/51394944000:ℚ) (18735144439568,18789932413389)⟩,⟨powerIntervalFromScaled (2505986042445407/15625000000000000:ℚ) (684644238007,687347729185), powerIntervalFromScaled (19736074938709597/100000000000000000:ℚ) (927844300561,931092076084)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (116129828791/102789888000:ℚ) (12999773777324,13015646016663), powerIntervalFromScaled (58205830553/51394944000:ℚ) (13067698354691,13083970670199)⟩,⟨powerIntervalFromScaled (187010107420905251/250000000000000000:ℚ) (6535601580949,6539688288177), powerIntervalFromScaled (77446108851928151/100000000000000000:ℚ) (6876564332013,6880349969628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11410682087/10278988800:ℚ) (12517759621367,12530841007938), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12627867211810,12641578585838)⟩,⟨powerIntervalFromScaled (198069909529930251/250000000000000000:ℚ) (7109601130012,7113166635577), powerIntervalFromScaled (82266250411498151/100000000000000000:ℚ) (7512594313804,7515752875636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68823638339/51394944000:ℚ) (18735144439568,18789932413389), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18871702604878,18927529259900)⟩,⟨powerIntervalFromScaled (40921142678380251/250000000000000000:ℚ) (705391058264,708145402488), powerIntervalFromScaled (20092402229488151/100000000000000000:ℚ) (952490466546,955787684467)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700)⟩ ![
    ⟨⟨powerIntervalFromScaled (58205830553/51394944000:ℚ) (13067698354691,13083970670199), powerIntervalFromScaled (116693493421/102789888000:ℚ) (13135812307639,13152487473509)⟩,⟨powerIntervalFromScaled (379209946729336801/500000000000000000:ℚ) (6668893317877,6672865365275), powerIntervalFromScaled (7850028019064383/10000000000000000:ℚ) (7014134569816,7017791632826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12627867211810,12641578585838), powerIntervalFromScaled (57519152561/51394944000:ℚ) (12738490738472,12752839574629)⟩,⟨powerIntervalFromScaled (399192341673336801/500000000000000000:ℚ) (7190010048938,7193496976733), powerIntervalFromScaled (8289859161945383/10000000000000000:ℚ) (7597349520856,7600418398385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18871702604878,18927529259900), powerIntervalFromScaled (4619292031/3426329600:ℚ) (19008791372500,19065665402683)⟩,⟨powerIntervalFromScaled (83551050270636801/500000000000000000:ℚ) (727073215436,729879744899), powerIntervalFromScaled (2046023768877383/10000000000000000:ℚ) (978146739691,981494428935)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (116693493421/102789888000:ℚ) (13135812307639,13152487473509), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13204115704869,13221196500948)⟩,⟨powerIntervalFromScaled (76895036192343073/100000000000000000:ℚ) (6804994055846,6808844990737), powerIntervalFromScaled (795693905716007347/1000000000000000000:ℚ) (7154534716728,7158056475617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57519152561/51394944000:ℚ) (12738490738472,12752839574629), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12849630515405,12864624314162)⟩,⟨powerIntervalFromScaled (80460758060203073/100000000000000000:ℚ) (7272266021959,7275671200895), powerIntervalFromScaled (835426062632707347/1000000000000000000:ℚ) (7683978985521,7686954761018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4619292031/3426329600:ℚ) (19008791372500,19065665402683), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19146411010444,19204341132303)⟩,⟨powerIntervalFromScaled (17063589878793073/100000000000000000:ℚ) (749710939992,752570938402), powerIntervalFromScaled (208395999229907347/1000000000000000000:ℚ) (1004832651115,1008231786011)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13204115704869,13221196500948), powerIntervalFromScaled (58769495183/51394944000:ℚ) (13341291106274,13359191524883)⟩,⟨powerIntervalFromScaled (772722687842476639/1000000000000000000:ℚ) (6853961283008,6857767661270), powerIntervalFromScaled (164874878471297417/200000000000000000:ℚ) (7535509625954,7538644077602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12849630515405,12864624314162), powerIntervalFromScaled (232871063/205579776:ℚ) (13073460070919,13089766399092)⟩,⟨powerIntervalFromScaled (799665200421576639/1000000000000000000:ℚ) (7206911993868,7210382236190), powerIntervalFromScaled (171964582260577417/200000000000000000:ℚ) (8014964031803,8017571024655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19146411010444,19204341132303), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19423243965520,19483312510231)⟩,⟨powerIntervalFromScaled (160310589307676639/1000000000000000000:ℚ) (684190740364,686893109719), powerIntervalFromScaled (46028972359797417/200000000000000000:ℚ) (1162137978619,1165820014911)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (58769495183/51394944000:ℚ) (13341291106274,13359191524883), powerIntervalFromScaled (29525663749/25697472000:ℚ) (13479225105709,13497956333846)⟩,⟨powerIntervalFromScaled (794502146824073383/1000000000000000000:ℚ) (7138840323862,7142377409802), powerIntervalFromScaled (846843508352942117/1000000000000000000:ℚ) (7838324489985,7841130845083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13073460070919,13089766399092), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13299358369347,13317007536515)⟩,⟨powerIntervalFromScaled (812597026557173383/1000000000000000000:ℚ) (7378307153221,7381604931254), powerIntervalFromScaled (873626611888442117/1000000000000000000:ℚ) (8204187073476,8206574164489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19423243965520,19483312510231), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19702203598977,19764445701917)⟩,⟨powerIntervalFromScaled (167853210016973383/1000000000000000000:ℚ) (731866408830,734684345109), powerIntervalFromScaled (238648222428342117/1000000000000000000:ℚ) (1225584937932,1229371945615)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (29525663749/25697472000:ℚ) (13479225105709,13497956333846), powerIntervalFromScaled (59333159813/51394944000:ℚ) (13617918247750,13637491517300)⟩,⟨powerIntervalFromScaled (408444558403827731/500000000000000000:ℚ) (7435475427465,7438714373741), powerIntervalFromScaled (217478561198835309/250000000000000000:ℚ) (8153159726558,8155606755136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13299358369347,13317007536515), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13527327884805,13546350404256)⟩,⟨powerIntervalFromScaled (413001614056027731/500000000000000000:ℚ) (7557333757263,7560445151683), powerIntervalFromScaled (221975229607885309/250000000000000000:ℚ) (8401329073442,8403480246808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19702203598977,19764445701917), powerIntervalFromScaled (35459738953/25697472000:ℚ) (19983292027677,20047743002731)⟩,⟨powerIntervalFromScaled (87931984132277731/500000000000000000:ℚ) (783603455137,786541632178), powerIntervalFromScaled (61904098867135309/250000000000000000:ℚ) (1293648610284,1297542856011)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (59333159813/51394944000:ℚ) (13617918247750,13637491517300), powerIntervalFromScaled (232871063/200761500:ℚ) (13757371074772,13777797662351)⟩,⟨powerIntervalFromScaled (839885322445983421/1000000000000000000:ℚ) (7744145004339,7747055273749), powerIntervalFromScaled (446794087612612769/500000000000000000:ℚ) (8480288526426,8482343296214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13527327884805,13546350404256), powerIntervalFromScaled (232871063/200761500:ℚ) (13757371074772,13777797662351)⟩,⟨powerIntervalFromScaled (839885322445983421/1000000000000000000:ℚ) (7744145004339,7747055273749), powerIntervalFromScaled (451323605759862769/500000000000000000:ℚ) (8606543405838,8608441789564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35459738953/25697472000:ℚ) (19983292027677,20047743002731), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (184344419148183421/1000000000000000000:ℚ) (839580899435,842643510614), powerIntervalFromScaled (128525398616262769/500000000000000000:ℚ) (1366498523737,1370501712475)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T24Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T24Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T24Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T24Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T24Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T24Pack4Fast.wy smallRowParametersB5T24Pack4Fast.wz smallRowParametersB5T24Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket4

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8100818273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3789914273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-86179/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8554899273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3216803273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-65737/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8669610273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5324242273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-350933/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(747574441/1606092000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9266026273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5792690273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-494649/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9015688273129/8000000000000:ℚ)):ℝ)*|u|^p+(((7493232273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-130877/200000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB5T20Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB5T21Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB5T22Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB5T23Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket4.smallRow310TriangleB5T24Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
