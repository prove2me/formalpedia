-- Prove2me | solution 1 for Hlawka310.small_row_band_7_packet_27_28_29_30
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:40:51.351678+00:00
-- url     : https://prove2.me/submissions/8d5b7f4e-b968-47b3-b008-408e8e31da3e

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

def smallRowParametersB7T27Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(8543152273129/8000000000000:ℚ),(3212072273129/8000000000000:ℚ),(-60127/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1822845858075,1837134703460), powerIntervalFromScaled (3978399/1070728000:ℚ) (50427054,53328986)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (42501985394977299/40000000000000000:ℚ) (10925366823320,10926768123600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (973606579118,984065355724), powerIntervalFromScaled (379754819/3212184000:ℚ) (95168292323,97222155991)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (39089708004033299/40000000000000000:ℚ) (9669305060444,9669775603675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1822845858075,1837134703460), powerIntervalFromScaled (12240313/200761500:ℚ) (22466962452,23104322534)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (42501985394977299/40000000000000000:ℚ) (10925366823320,10926768123600)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB7T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (50427054,53328986), powerIntervalFromScaled (1530954473/12848736000:ℚ) (96805955714,98887422735)⟩,⟨powerIntervalFromScaled (433608253472570029/500000000000000000:ℚ) (8121100397265,8123546513848), powerIntervalFromScaled (497384382264464671/500000000000000000:ℚ) (9923672768612,9923782796133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (95168292323,97222155991), powerIntervalFromScaled (3002232961/12848736000:ℚ) (420255187140,426409864213)⟩,⟨powerIntervalFromScaled (417232131398670029/500000000000000000:ℚ) (7676974741654,7679912069416), powerIntervalFromScaled (492628489001014671/500000000000000000:ℚ) (9785363151477,9785670389742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (22466962452,23104322534), powerIntervalFromScaled (306312941/1606092000:ℚ) (269936081505,274446053431)⟩,⟨powerIntervalFromScaled (424830321937770029/500000000000000000:ℚ) (7882060117446,7884775106250), powerIntervalFromScaled (496263555494564671/500000000000000000:ℚ) (9891022055797,9891178891422)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (1530954473/12848736000:ℚ) (96805955714,98887422735), powerIntervalFromScaled (1515040877/8565824000:ℚ) (229027875375,233029976970)⟩,⟨powerIntervalFromScaled (7579380580001721/7812500000000000:ℚ) (9567112172183,9567724844872), powerIntervalFromScaled (1028686512267879289/1000000000000000000:ℚ) (10421193745416,10421816814180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (420255187140,426409864213), powerIntervalFromScaled (7487679607/25697472000:ℚ) (680010997021,688448356637)⟩,⟨powerIntervalFromScaled (28894339883547509/31250000000000000:ℚ) (8918203728938,8919681364121), powerIntervalFromScaled (996341589125279289/1000000000000000000:ℚ) (9946601934621,9946678998047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (269936081505,274446053431), powerIntervalFromScaled (821016319/3212184000:ℚ) (511048358217,518067661265)⟩,⟨powerIntervalFromScaled (29426779556585009/31250000000000000:ℚ) (9159287829514,9160451822833), powerIntervalFromScaled (1011373499688779289/1000000000000000000:ℚ) (10166338914735,10166581961349)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (1515040877/8565824000:ℚ) (229027875375,233029976970), powerIntervalFromScaled (10573458947/51394944000:ℚ) (318410056615,323484748150)⟩,⟨powerIntervalFromScaled (1004973607249478597/1000000000000000000:ℚ) (10072633471784,10072739110425), powerIntervalFromScaled (1033794879690764339/1000000000000000000:ℚ) (10496769258275,10497506769116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7487679607/25697472000:ℚ) (680010997021,688448356637), powerIntervalFromScaled (968151347/3023232000:ℚ) (835465415032,845033174172)⟩,⟨powerIntervalFromScaled (952818764647278597/1000000000000000000:ℚ) (9318320190838,9319272253379), powerIntervalFromScaled (988696567526164339/1000000000000000000:ℚ) (9835307063601,9835543412406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (511048358217,518067661265), powerIntervalFromScaled (74016923/256974720:ℚ) (663102344095,671407451550)⟩,⟨powerIntervalFromScaled (970181336909478597/1000000000000000000:ℚ) (9567409259228,9568021521008), powerIntervalFromScaled (1005592831406564339/1000000000000000000:ℚ) (10081688050639,10081806911721)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (10573458947/51394944000:ℚ) (318410056615,323484748150), powerIntervalFromScaled (1507084079/6424368000:ℚ) (423905856246,430096933027)⟩,⟨powerIntervalFromScaled (1012781692152924383/1000000000000000000:ℚ) (10186993871491,10187267375165), powerIntervalFromScaled (520466493893185033/500000000000000000:ℚ) (10602660830996,10603560017946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (968151347/3023232000:ℚ) (835465415032,845033174172), powerIntervalFromScaled (747574441/2141456000:ℚ) (1008371890313,1019040108434)⟩,⟨powerIntervalFromScaled (953887374612224383/1000000000000000000:ℚ) (9333590867003,9334522371967), powerIntervalFromScaled (494613725972335033/500000000000000000:ℚ) (9843022813247,9843248177733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74016923/256974720:ℚ) (663102344095,671407451550), powerIntervalFromScaled (257351689/803046000:ℚ) (836786735513,846363491092)⟩,⟨powerIntervalFromScaled (971155036346424383/1000000000000000000:ℚ) (9581439537481,9582032378417), powerIntervalFromScaled (503231879519185033/500000000000000000:ℚ) (10094427481615,10094564966124)⟩⟩])))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (423905856246,430096933027), powerIntervalFromScaled (265487967/1007744000:ℚ) (545901481953,553232043932)⟩,⟨powerIntervalFromScaled (254171047542673149/250000000000000000:ℚ) (10244303408777,10244661736943), powerIntervalFromScaled (1044252879155911463/1000000000000000000:ℚ) (10652024108238,10652999188922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (1008371890313,1019040108434), powerIntervalFromScaled (19425000269/51394944000:ℚ) (1199003876260,1210726869532)⟩,⟨powerIntervalFromScaled (237733676902673149/250000000000000000:ℚ) (9291415815219,9292404008747), powerIntervalFromScaled (985806275749211463/1000000000000000000:ℚ) (9793333743035,9793629692644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (836786735513,846363491092), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1032521706631,1043332146445)⟩,⟨powerIntervalFromScaled (241918544979848149/250000000000000000:ℚ) (9531312875145,9531974965133), powerIntervalFromScaled (1002964791229211463/1000000000000000000:ℚ) (10043277264810,10043340115742)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (265487967/1007744000:ℚ) (545901481953,553232043932), powerIntervalFromScaled (7511550001/25697472000:ℚ) (684745790216,693219832892)⟩,⟨powerIntervalFromScaled (508346440480566077/500000000000000000:ℚ) (10244431148838,10244789666594), powerIntervalFromScaled (1043768471402392897/1000000000000000000:ℚ) (10644816984826,10645780964159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19425000269/51394944000:ℚ) (1199003876260,1210726869532), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1407616839499,1420334016365)⟩,⟨powerIntervalFromScaled (471990731306916077/500000000000000000:ℚ) (9192336047966,9193456326526), powerIntervalFromScaled (978458231971692897/1000000000000000000:ℚ) (9686879566533,9687325509470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1032521706631,1043332146445), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1250693786137,1262677673341)⟩,⟨powerIntervalFromScaled (479873548458116077/500000000000000000:ℚ) (9417467662107,9418285608855), powerIntervalFromScaled (995106448934592897/1000000000000000000:ℚ) (9928594238070,9928697196691)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (5/32:ℚ) (174794457136,178069466054)⟩ ![
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (684745790216,693219832892), powerIntervalFromScaled (16506313687/51394944000:ℚ) (840757479421,850361212568)⟩,⟨powerIntervalFromScaled (1012827365301858733/1000000000000000000:ℚ) (10187664012625,10187938505484), powerIntervalFromScaled (64969001552601901/62500000000000000:ℚ) (10581435870287,10582302527305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1407616839499,1420334016365), powerIntervalFromScaled (7463809213/17131648000:ℚ) (1634450694365,1648087289908)⟩,⟨powerIntervalFromScaled (933054757567858733/1000000000000000000:ℚ) (9037315630305,9038639466664), powerIntervalFromScaled (60451057494583151/62500000000000000:ℚ) (9524734191133,9525405341214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1250693786137,1262677673341), powerIntervalFromScaled (2683984823/6424368000:ℚ) (1491661316493,1504737453231)⟩,⟨powerIntervalFromScaled (947389741235558733/1000000000000000000:ℚ) (9240860200579,9241915982518), powerIntervalFromScaled (61431826578095651/62500000000000000:ℚ) (9751319142430,9751674491127)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (174794457136,178069466054), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (16506313687/51394944000:ℚ) (840757479421,850361212568), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1014230337240,1024933299359)⟩,⟨powerIntervalFromScaled (502557977223328237/500000000000000000:ℚ) (10074714711139,10074823387978), powerIntervalFromScaled (1031495621176015971/1000000000000000000:ℚ) (10462731729733,10463417600325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/17131648000:ℚ) (1634450694365,1648087289908), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1879731761581,1894199489003)⟩,⟨powerIntervalFromScaled (459094667741128237/500000000000000000:ℚ) (8827756171538,8829349059621), powerIntervalFromScaled (952126299681615971/1000000000000000000:ℚ) (9308428923918,9309394282912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2683984823/6424368000:ℚ) (1491661316493,1504737453231), powerIntervalFromScaled (144618763/321218400:ℚ) (1755758650755,1769826015116)⟩,⟨powerIntervalFromScaled (465313341435478237/500000000000000000:ℚ) (9002980928092,9004349331925), powerIntervalFromScaled (966405237468815971/1000000000000000000:ℚ) (9513059896129,9513747107757)⟩⟩]))

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB7T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1014230337240,1024933299359), powerIntervalFromScaled (747574441/1606092000:ℚ) (1887935602613,1902428468325)⟩,⟨powerIntervalFromScaled (925073884089770289/1000000000000000000:ℚ) (8924615562728,8926084977145), powerIntervalFromScaled (513133483138112769/500000000000000000:ℚ) (10385457865288,10386027096757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1879731761581,1894199489003), powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810)⟩,⟨powerIntervalFromScaled (808704791041270289/1000000000000000000:ℚ) (7333257513068,7336549603896), powerIntervalFromScaled (469858411921062769/500000000000000000:ℚ) (9131733410620,9132933720027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1755758650755,1769826015116), powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810)⟩,⟨powerIntervalFromScaled (808704791041270289/1000000000000000000:ℚ) (7333257513068,7336549603896), powerIntervalFromScaled (476057067462362769/500000000000000000:ℚ) (9308255190442,9309220782843)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB7T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T27Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1887935602613,1902428468325), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4543008523946,4559480579648)⟩,⟨powerIntervalFromScaled (104959678443/156250000000:ℚ) (5592065700917,5596771050766), powerIntervalFromScaled (248644761293701851/250000000000000000:ℚ) (9920908104499,9921022101469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810), powerIntervalFromScaled (306420629/377904000:ℚ) (6331135286121,6344424428848)⟩,⟨powerIntervalFromScaled (308279723197/625000000000:ℚ) (3561395587642,3566720232266), powerIntervalFromScaled (219606621028726851/250000000000000000:ℚ) (8274908853156,8277176569643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810), powerIntervalFromScaled (674132563/803046000:ℚ) (6828583803728,6840543277062)⟩,⟨powerIntervalFromScaled (2218178361469/5000000000000:ℚ) (3050463568276,3055708992079), powerIntervalFromScaled (219606621028726851/250000000000000000:ℚ) (8274908853156,8277176569643)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4543008523946,4559480579648), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8480982904648,8487395034144)⟩,⟨powerIntervalFromScaled (166933251568864967/500000000000000000:ℚ) (2013822392653,2018497814344), powerIntervalFromScaled (461986949193379971/500000000000000000:ℚ) (8909117385050,8910606658640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6331135286121,6344424428848), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10927371196659,10931838013564)⟩,⟨powerIntervalFromScaled (44711102597864967/500000000000000000:ℚ) (293927675124,295431647090), powerIntervalFromScaled (372580611084629971/500000000000000000:ℚ) (6506978804897,6511026184670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6828583803728,6840543277062), powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (347708185204279971/500000000000000000:ℚ) (5882293794167,5886812315155)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB7T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8480982904648,8487395034144), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13750342953248,13770538373038)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (55227587909240047/62500000000000000:ℚ) (8346770672950,8348953616963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10927371196659,10931838013564), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16872253389567,16912973549300)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (39937661084171297/62500000000000000:ℚ) (5198433301485,5203356998335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174), powerIntervalFromScaled (1090913437/803046000:ℚ) (19440982677109,19500633133219)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22940779114013299/40000000000000000:ℚ) (4438947907551,4444167844231)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13750342953248,13770538373038), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16898989570099,16939897859797)⟩,⟨powerIntervalFromScaled (36014665537441579/1000000000000000000:ℚ) (77850698411,78399621611), powerIntervalFromScaled (596664950746966567/1000000000000000000:ℚ) (4703060222162,4708196957928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16872253389567,16912973549300), powerIntervalFromScaled (5944789937/4282912000:ℚ) (20370527511610,20437428431513)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (313738391634158421/1000000000000000000:ℚ) (1838955408475,1843467147560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19440982677109,19500633133219), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23696670063716,23791070911745)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649102639657358421/1000000000000000000:ℚ) (5318900218304,5323761524976)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16898989570099,16939897859797), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (282740521495162769/500000000000000000:ℚ) (4348354932983,4353598238135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (20370527511610,20437428431513), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24226489674022,24325479793212)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7218359350372367/15625000000000000:ℚ) (3236419233272,3241706824851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23696670063716,23791070911745), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (57143503185687231/500000000000000000:ℚ) (420623977740,422557022316), powerIntervalFromScaled (6906975357184621/7812500000000000:ℚ) (8353000734072,8355176286501)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB7T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T27Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T27Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1822845858075,1837134703460), powerIntervalFromScaled (3690131417/6424368000:ℚ) (2985938797058,3002539901053)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (343090962675358421/1000000000000000000:ℚ) (2095618249551,2100362562257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (973606579118,984065355724), powerIntervalFromScaled (49037531/100380750:ℚ) (2097753177764,2112835114463)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (428014890571058421/1000000000000000000:ℚ) (2894837967536,2900035524550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1822845858075,1837134703460), powerIntervalFromScaled (322836769/535364000:ℚ) (3319920966577,3336755667662)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (343090962675358421/1000000000000000000:ℚ) (2095618249551,2100362562257)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (2985938797058,3002539901053), powerIntervalFromScaled (19124323/30232320:ℚ) (3684934864005,3701848743280)⟩,⟨powerIntervalFromScaled (9590964291209953/62500000000000000:ℚ) (646932355971,649500698035), powerIntervalFromScaled (424326259825955381/1000000000000000000:ℚ) (2858466107823,2863650755058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2097753177764,2112835114463), powerIntervalFromScaled (120138137/214145600:ℚ) (2836340640452,2852782557112)⟩,⟨powerIntervalFromScaled (14897627954759953/62500000000000000:ℚ) (1230976036446,1234713097406), powerIntervalFromScaled (513144821755355381/1000000000000000000:ℚ) (3773201288581,3778526713177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3319920966577,3336755667662), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4252164467550,4268877354752)⟩,⟨powerIntervalFromScaled (6047035469509953/62500000000000000:ℚ) (329781175803,331413402022), powerIntervalFromScaled (390928042874055381/1000000000000000000:ℚ) (2535846796457,2540886566990)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (19124323/30232320:ℚ) (3684934864005,3701848743280), powerIntervalFromScaled (739617643/1070728000:ℚ) (4464113865599,4480659921300)⟩,⟨powerIntervalFromScaled (272947236602518643/1000000000000000000:ℚ) (1500400277222,1504524302008), powerIntervalFromScaled (20413707125117299/40000000000000000:ℚ) (3743139652141,3748466036728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/214145600:ℚ) (2836340640452,2852782557112), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3696741251512,3713654829207)⟩,⟨powerIntervalFromScaled (349647745811818643/1000000000000000000:ℚ) (2154380029114,2159170967821), powerIntervalFromScaled (23808084019329299/40000000000000000:ℚ) (4686225579583,4691368271941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4252164467550,4268877354752), powerIntervalFromScaled (120138137/160609200:ℚ) (5310370635762,5325810736666)⟩,⟨powerIntervalFromScaled (188432155065918643/1000000000000000000:ℚ) (873222802925,876309087848), powerIntervalFromScaled (18144788710937299/40000000000000000:ℚ) (3151268711500,3156538968918)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4464113865599,4480659921300), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4884175919422,4900257036074)⟩,⟨powerIntervalFromScaled (193539772805620029/500000000000000000:ℚ) (2499461249726,2504481083882), powerIntervalFromScaled (15477336882814861/31250000000000000:ℚ) (3582798217055,3588123750854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3696741251512,3713654829207), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4173475215512,4190237839222)⟩,⟨powerIntervalFromScaled (229040732648220029/500000000000000000:ℚ) (3196650274025,3201930178631), powerIntervalFromScaled (279302754716199/488281250000000:ℚ) (4421914281029,4427138817379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5310370635762,5325810736666), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5887447108464,5901771613728)⟩,⟨powerIntervalFromScaled (143464043922920029/500000000000000000:ℚ) (1613982792205,1618248122640), powerIntervalFromScaled (6416392238027743/15625000000000000:ℚ) (2724876727726,2730008142805)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4884175919422,4900257036074), powerIntervalFromScaled (12581456729/17131648000:ℚ) (5101892377509,5117666431388)⟩,⟨powerIntervalFromScaled (428375496559136277/1000000000000000000:ℚ) (2898401511583,2903600297721), powerIntervalFromScaled (481016736002425311/1000000000000000000:ℚ) (3433129828216,3438445203941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4173475215512,4190237839222), powerIntervalFromScaled (8838385661/12848736000:ℚ) (4423615201591,4440196768412)⟩,⟨powerIntervalFromScaled (496122462856736277/1000000000000000000:ℚ) (3591759704892,3597085555980), powerIntervalFromScaled (552086806393425311/1000000000000000000:ℚ) (4198718465454,4203994361528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5887447108464,5901771613728), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6188100580107,6201739540965)⟩,⟨powerIntervalFromScaled (319968185601436277/1000000000000000000:ℚ) (1892541517109,1897105873488), powerIntervalFromScaled (380689617098225311/1000000000000000000:ℚ) (2439415580812,2444400832243)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (12581456729/17131648000:ℚ) (5101892377509,5117666431388), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5324757234887,5340172890752)⟩,⟨powerIntervalFromScaled (108496263295881503/250000000000000000:ℚ) (2954013361602,2959230512253), powerIntervalFromScaled (242292284741714671/500000000000000000:ℚ) (3470392565747,3475711337641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8838385661/12848736000:ℚ) (4423615201591,4440196768412), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4681654645578,4697981509805)⟩,⟨powerIntervalFromScaled (124551047819556503/250000000000000000:ℚ) (3613797155334,3619123649227), powerIntervalFromScaled (276206143537614671/500000000000000000:ℚ) (4202335004149,4207610202432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6188100580107,6201739540965), powerIntervalFromScaled (878544601/1070728000:ℚ) (6496875531298,6509740852231)⟩,⟨powerIntervalFromScaled (79257064258906503/250000000000000000:ℚ) (1867192975419,1871732719334), powerIntervalFromScaled (187981874611814671/500000000000000000:ℚ) (2395304362435,2400262847773)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344)⟩ ![
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5324757234887,5340172890752), powerIntervalFromScaled (1524146347/2015488000:ℚ) (5438126014782,5453342850094)⟩,⟨powerIntervalFromScaled (875252786968399/1953125000000000:ℚ) (3095707347755,3100964504527), powerIntervalFromScaled (237037626506029009/500000000000000000:ℚ) (3360997228866,3366304361438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4681654645578,4697981509805), powerIntervalFromScaled (18375384511/25697472000:ℚ) (4813648278921,4829819426133)⟩,⟨powerIntervalFromScaled (15952555291372509/31250000000000000:ℚ) (3744630044388,3749956389589), powerIntervalFromScaled (269192755971479009/500000000000000000:ℚ) (4047373239351,4052674247696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6496875531298,6509740852231), powerIntervalFromScaled (21317941487/25697472000:ℚ) (6654318810161,6666763600166)⟩,⟨powerIntervalFromScaled (1276513093439923/3906250000000000:ℚ) (1951750662637,1956370604165), powerIntervalFromScaled (178431711685479009/500000000000000000:ℚ) (2219636092343,2224476092437)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1074222734078,1085272655344), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (1524146347/2015488000:ℚ) (5438126014782,5453342850094), powerIntervalFromScaled (39239519069/51394944000:ℚ) (5552788699919,5567793437821)⟩,⟨powerIntervalFromScaled (28032846509213279/62500000000000000:ℚ) (3099705580903,3104963728296), powerIntervalFromScaled (118481622000392929/250000000000000000:ℚ) (3359456629233,3364763561481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18375384511/25697472000:ℚ) (4813648278921,4829819426133), powerIntervalFromScaled (3101375929/4282912000:ℚ) (4947630616401,4963626742080)⟩,⟨powerIntervalFromScaled (31808888357594529/62500000000000000:ℚ) (3728143807903,3733470540943), powerIntervalFromScaled (134093565396917929/250000000000000000:ℚ) (4025304815479,4030608808699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21317941487/25697472000:ℚ) (6654318810161,6666763600166), powerIntervalFromScaled (431016251/513949440:ℚ) (6813804682720,6825806111795)⟩,⟨powerIntervalFromScaled (20170267296875779/62500000000000000:ℚ) (1916402673576,1920989748763), powerIntervalFromScaled (88076802115917929/250000000000000000:ℚ) (2178359767031,2183169062540)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (21/64:ℚ) (880979330706,890851521410)⟩ ![
    ⟨⟨powerIntervalFromScaled (39239519069/51394944000:ℚ) (5552788699919,5567793437821), powerIntervalFromScaled (79226612579/102789888000:ℚ) (5668747521464,5683526739427)⟩,⟨powerIntervalFromScaled (224103011953420643/500000000000000000:ℚ) (3096480357035,3101737705914), powerIntervalFromScaled (236531985931857543/500000000000000000:ℚ) (3350528867332,3355834618562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/4282912000:ℚ) (4947630616401,4963626742080), powerIntervalFromScaled (18841126637/25697472000:ℚ) (5083606171234,5099407678485)⟩,⟨powerIntervalFromScaled (253308965000520643/500000000000000000:ℚ) (3703297879193,3708624997289), powerIntervalFromScaled (266789890107757543/500000000000000000:ℚ) (3994705660066,4000013502147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6813804682720,6825806111795), powerIntervalFromScaled (7261227871/8565824000:ℚ) (6975337147458,6986872121052)⟩,⟨powerIntervalFromScaled (158935742872170643/500000000000000000:ℚ) (1874452398290,1878999241466), powerIntervalFromScaled (173481186791807543/500000000000000000:ℚ) (2130251807484,2135023885574)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (880979330706,890851521410), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (79226612579/102789888000:ℚ) (5668747521464,5683526739427), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5786004693224,5800544823977)⟩,⟨powerIntervalFromScaled (44717508238441571/100000000000000000:ℚ) (3086081302092,3091336043194), powerIntervalFromScaled (471492355692879289/1000000000000000000:ℚ) (3334280612002,3339584125402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18841126637/25697472000:ℚ) (5083606171234,5099407678485), powerIntervalFromScaled (190739977/256974720:ℚ) (5221579410554,5237166412571)⟩,⟨powerIntervalFromScaled (50351292352501571/100000000000000000:ℚ) (3670188143612,3675515399654), powerIntervalFromScaled (530006490715879289/1000000000000000000:ℚ) (3955686161103,3960998418877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7261227871/8565824000:ℚ) (6975337147458,6986872121052), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7138920167582,7149965328530)⟩,⟨powerIntervalFromScaled (31223303192911571/100000000000000000:ℚ) (1826079955183,1830578717033), powerIntervalFromScaled (340833393093479289/1000000000000000000:ℚ) (2075504926483,2080232734915)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (19/64:ℚ) (708289015821,716943233973)⟩ ![
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5786004693224,5800544823977), powerIntervalFromScaled (80721761461/102789888000:ℚ) (5904562411941,5918849744398)⟩,⟨powerIntervalFromScaled (445437107624678597/1000000000000000000:ℚ) (3068575444379,3073825680880), powerIntervalFromScaled (469216486652481651/1000000000000000000:ℚ) (3310795611373,3316095687582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5221579410554,5237166412571), powerIntervalFromScaled (6435622921/8565824000:ℚ) (5361554756446,5376907078921)⟩,⟨powerIntervalFromScaled (499631374172378597/1000000000000000000:ℚ) (3628930048736,3634256871345), powerIntervalFromScaled (525659014919481651/1000000000000000000:ℚ) (3908375989525,3913692853714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7138920167582,7149965328530), powerIntervalFromScaled (22249425739/25697472000:ℚ) (7304557671707,7315089402132)⟩,⟨powerIntervalFromScaled (305813141851278597/1000000000000000000:ℚ) (1771491857870,1775934128145), powerIntervalFromScaled (333924939216681651/1000000000000000000:ℚ) (2014337320557,2019013190785)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (708289015821,716943233973), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (80721761461/102789888000:ℚ) (5904562411941,5918849744398), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6024422857583,6038443537746)⟩,⟨powerIntervalFromScaled (442996674673498763/1000000000000000000:ℚ) (3044047130956,3049290812489), powerIntervalFromScaled (466241426034164339/1000000000000000000:ℚ) (3280174652484,3285469884722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6435622921/8565824000:ℚ) (5361554756446,5376907078921), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5503536586942,5518633770431)⟩,⟨powerIntervalFromScaled (494977651404998763/1000000000000000000:ℚ) (3579658717437,3584984132410), powerIntervalFromScaled (520542191583664339/1000000000000000000:ℚ) (3852924235148,3858245442909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22249425739/25697472000:ℚ) (7304557671707,7315089402132), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7472253554520,7482247977696)⟩,⟨powerIntervalFromScaled (298616230678498763/1000000000000000000:ℚ) (1710921909094,1715298641791), powerIntervalFromScaled (326241900057564339/1000000000000000000:ℚ) (1946993500592,1951609073310)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (17/64:ℚ) (555784339435,563201257541)⟩ ![
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6024422857583,6038443537746), powerIntervalFromScaled (27405636781/34263296000:ℚ) (6145588193625,6159328225482)⟩,⟨powerIntervalFromScaled (439858562907424383/1000000000000000000:ℚ) (3012598011309,3017832869481), powerIntervalFromScaled (92514494013590897/200000000000000000:ℚ) (3242535585619,3247824296460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5503536586942,5518633770431), powerIntervalFromScaled (19772610889/25697472000:ℚ) (5647529236984,5662350539225)⟩,⟨powerIntervalFromScaled (489556331533124383/1000000000000000000:ℚ) (3522529137953,3527851691170), powerIntervalFromScaled (102932219426410897/200000000000000000:ℚ) (3789499616973,3794824376038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7472253554520,7482247977696), powerIntervalFromScaled (267237269/302323200:ℚ) (7642011677425,7651444659613)⟩,⟨powerIntervalFromScaled (290646919494324383/1000000000000000000:ℚ) (1644632329113,1648933770517), powerIntervalFromScaled (63557880074850897/200000000000000000:ℚ) (1873745328487,1878291481986)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (555784339435,563201257541), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (27405636781/34263296000:ℚ) (6145588193625,6159328225482), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6268060567322,6281505813727)⟩,⟨powerIntervalFromScaled (436027776015658971/1000000000000000000:ℚ) (2974347089665,2979570575175), powerIntervalFromScaled (229107587042685033/500000000000000000:ℚ) (3198013416013,3203293595903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19772610889/25697472000:ℚ) (5647529236984,5662350539225), powerIntervalFromScaled (1557/2000:ℚ) (5793536999351,5808061397536)⟩,⟨powerIntervalFromScaled (483372217634758971/1000000000000000000:ℚ) (3457716435514,3463034117388), powerIntervalFromScaled (254010534874735033/500000000000000000:ℚ) (3718290773183,3723617687681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (267237269/302323200:ℚ) (7642011677425,7651444659613), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7813835869164,7822683021417)⟩,⟨powerIntervalFromScaled (281910055246658971/1000000000000000000:ℚ) (1572915158640,1577130778756), powerIntervalFromScaled (154286412852685033/500000000000000000:ℚ) (1794893293638,1799360075433)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6268060567322,6281505813727), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6516934937214,6529747641056)⟩,⟨powerIntervalFromScaled (104758157614573149/250000000000000000:ℚ) (2806522370351,2811687416998), powerIntervalFromScaled (459837408048311463/1000000000000000000:ℚ) (3214566454937,3219849910679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5793536999351,5808061397536), powerIntervalFromScaled (10235612039/12848736000:ℚ) (6091614826749,6105481237316)⟩,⟨powerIntervalFromScaled (115364817708073149/250000000000000000:ℚ) (3231142629931,3236429242478), powerIntervalFromScaled (507289764845411463/1000000000000000000:ℚ) (3710474215667,3715801247249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7813835869164,7822683021417), powerIntervalFromScaled (11706890527/12848736000:ℚ) (8163697614438,8171298927981)⟩,⟨powerIntervalFromScaled (63719375441448149/250000000000000000:ℚ) (1357536603865,1361465066646), powerIntervalFromScaled (305259877864111463/1000000000000000000:ℚ) (1766811987630,1771249302495)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6516934937214,6529747641056), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6771062830929,6783184771444)⟩,⟨powerIntervalFromScaled (203848193552966077/500000000000000000:ℚ) (2696302391496,2701421204917), powerIntervalFromScaled (446665125876292897/1000000000000000000:ℚ) (3080941477721,3086194911187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10235612039/12848736000:ℚ) (6091614826749,6105481237316), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6397803601625,6410924621703)⟩,⟨powerIntervalFromScaled (222461201040016077/500000000000000000:ℚ) (3063397073897,3068645950235), powerIntervalFromScaled (489197136922792897/1000000000000000000:ℚ) (3518754217319,3524076534452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11706890527/12848736000:ℚ) (8163697614438,8171298927981), powerIntervalFromScaled (397992053/428291200:ℚ) (8521868789716,8528123690032)⟩,⟨powerIntervalFromScaled (116601247623566077/500000000000000000:ℚ) (1192246348172,1195921153098), powerIntervalFromScaled (281988858153892897/1000000000000000000:ℚ) (1573557497904,1577773907394)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6771062830929,6783184771444), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7295145436826,7305706806565)⟩,⟨powerIntervalFromScaled (367292805902158733/1000000000000000000:ℚ) (2315033697164,2319940441998), powerIntervalFromScaled (438465086025215971/1000000000000000000:ℚ) (2998666118706,3003896916553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6397803601625,6410924621703), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7034645048891,7046004444371)⟩,⟨powerIntervalFromScaled (393263042121558733/1000000000000000000:ℚ) (2558003702272,2563055242026), powerIntervalFromScaled (475791008955615971/1000000000000000000:ℚ) (3378781566108,3384090937294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8521868789716,8528123690032), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9263257017584,9266509475065)⟩,⟨powerIntervalFromScaled (171212539052158733/1000000000000000000:ℚ) (759147475383,761984923867), powerIntervalFromScaled (263384490146515971/1000000000000000000:ℚ) (1424233089079,1428255430412)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7295145436826,7305706806565), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (273940436198670289/1000000000000000000:ℚ) (1508382580663,1512516932467), powerIntervalFromScaled (199087728158812769/500000000000000000:ℚ) (2604815783488,2609891277931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7034645048891,7046004444371), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (273940436198670289/1000000000000000000:ℚ) (1508382580663,1512516932467), powerIntervalFromScaled (212112747555562769/500000000000000000:ℚ) (2857474551516,2862658837466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9263257017584,9266509475065), powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430)⟩,⟨powerIntervalFromScaled (30615256079270289/1000000000000000000:ℚ) (61406369946,61860581154), powerIntervalFromScaled (100682149120912769/500000000000000000:ℚ) (962137337858,965402408401)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10885126503871,10889381675373)⟩,⟨powerIntervalFromScaled (387518324627/10000000000000:ℚ) (86643437502,87240848062), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (429021187/401523000:ℚ) (11545885287890,11553535987768)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10842970023459,10847014748430), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14400275679589,14424495273102)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1573797636551/5000000000000:ℚ) (1847705485840,1852225969593)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10885126503871,10889381675373), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11556778808882,11564486984802)⟩,⟨powerIntervalFromScaled (13078654035964967/500000000000000000:ℚ) (48794767562,49172048181), powerIntervalFromScaled (129545267548421403/1000000000000000000:ℚ) (505125421856,507312397258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11545885287890,11553535987768), powerIntervalFromScaled (473147337/428291200:ℚ) (12412756337241,12425126035889)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (63469389146521403/1000000000000000000:ℚ) (178135566981,179176849411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14400275679589,14424495273102), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15374957107431,15405464816953)⟩,⟨powerIntervalFromScaled (221969650023378597/1000000000000000000:ℚ) (1109293343930,1112828590622), powerIntervalFromScaled (178970237571585033/500000000000000000:ℚ) (2229429133860,2234276254867)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11556778808882,11564486984802), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12250162758699,12261625358420)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (207496889012851/1953125000000000:ℚ) (378062299329,379858379874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (473147337/428291200:ℚ) (12412756337241,12425126035889), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13313555839744,13331126449418)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (116099752781079289/1000000000000000000:ℚ) (430405660832,432369275201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15374957107431,15405464816953), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16384140712644,16421461131115)⟩,⟨powerIntervalFromScaled (8611856958760009/31250000000000000:ℚ) (1521584221642,1525735518762), powerIntervalFromScaled (425133220950779289/1000000000000000000:ℚ) (2866410770763,2871598294758)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12250162758699,12261625358420), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12605035259621,12618490397358)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (15590345467843497/250000000000000000:ℚ) (173611047322,174632383161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13313555839744,13331126449418), powerIntervalFromScaled (4964344433/4282912000:ℚ) (13776737314344,13797093429111)⟩,⟨powerIntervalFromScaled (10994481558281503/250000000000000000:ℚ) (104231095521,104921710985), powerIntervalFromScaled (59551575072714671/500000000000000000:ℚ) (446767350023,448781380327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16384140712644,16421461131115), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16901724832782,16942652380314)⟩,⟨powerIntervalFromScaled (87759103380781503/250000000000000000:ℚ) (2166890867517,2171691431388), powerIntervalFromScaled (216829522632864671/500000000000000000:ℚ) (2950772278458,2955988400684)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12605035259621,12618490397358), powerIntervalFromScaled (567930197/503872000:ℚ) (12965377788448,12980903554992)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (54734334339963723/1000000000000000000:ℚ) (143487068444,144370995502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/4282912000:ℚ) (13776737314344,13797093429111), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14248470547972,14271737807061)⟩,⟨powerIntervalFromScaled (62435871132336277/1000000000000000000:ℚ) (173914069425,174936746459), powerIntervalFromScaled (141228108650725311/1000000000000000000:ℚ) (573033133647,575409083170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16901724832782,16942652380314), powerIntervalFromScaled (331943657/256974720:ℚ) (17427998780285,17472669435570)⟩,⟨powerIntervalFromScaled (374934622976136277/1000000000000000000:ℚ) (2385732228218,2390684750740), powerIntervalFromScaled (461321271501625311/1000000000000000000:ℚ) (3229731167464,3235017516011)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (29/64:ℚ) (1780554585454,1794705161783)⟩ ![
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12965377788448,12980903554992), powerIntervalFromScaled (116605334629/102789888000:ℚ) (13147604097204,13164194742172)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (33539327544307127/1000000000000000000:ℚ) (70159471640,70664800249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14248470547972,14271737807061), powerIntervalFromScaled (10161559929/8565824000:ℚ) (14487551144029,14512321616262)⟩,⟨powerIntervalFromScaled (94769948408092873/1000000000000000000:ℚ) (319956027390,321553698000), powerIntervalFromScaled (2149036381815243/15625000000000000:ℚ) (551294921212,553611719034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17427998780285,17472669435570), powerIntervalFromScaled (33427236763/25697472000:ℚ) (17694400979974,17740994674632)⟩,⟨powerIntervalFromScaled (412722771639392873/1000000000000000000:ℚ) (2745000962961,2750140992484), powerIntervalFromScaled (224807438609949/488281250000000:ℚ) (3220370924278,3225655499480)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1780554585454,1794705161783), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (116605334629/102789888000:ℚ) (13147604097204,13164194742172), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13331202437371,13348877818440)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (30766921874448101/1000000000000000000:ℚ) (61851265135,62308116259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10161559929/8565824000:ℚ) (14487551144029,14512321616262), powerIntervalFromScaled (614351017/513949440:ℚ) (14728778127218,14755083851705)⟩,⟨powerIntervalFromScaled (103227782808051899/1000000000000000000:ℚ) (362514169335,364258519727), powerIntervalFromScaled (73513512561718937/500000000000000000:ℚ) (607727977268,610195873471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33427236763/25697472000:ℚ) (17694400979974,17740994674632), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17962983454834,18011534773814)⟩,⟨powerIntervalFromScaled (423912766402551899/1000000000000000000:ℚ) (2854397894371,2859581056137), powerIntervalFromScaled (236336058667168937/500000000000000000:ℚ) (3346475322507,3351780526150)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (31/64:ℚ) (2059188713941,2074169921546)⟩ ![
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13331202437371,13348877818440), powerIntervalFromScaled (39366827837/34263296000:ℚ) (13516174300365,13534954385849)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14235912072860437/500000000000000000:ℚ) (55228630650,55645683583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (614351017/513949440:ℚ) (14728778127218,14755083851705), powerIntervalFromScaled (30950421913/25697472000:ℚ) (14972154276112,15000027499437)⟩,⟨powerIntervalFromScaled (55642872419489563/500000000000000000:ℚ) (404585908113,406468112164), powerIntervalFromScaled (156119703540437229/1000000000000000000:ℚ) (663405773691,666015281500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17962983454834,18011534773814), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18233748779561,18284292502606)⟩,⟨powerIntervalFromScaled (217353138800289563/500000000000000000:ℚ) (2961187567729,2966406976523), powerIntervalFromScaled (484546203857337229/1000000000000000000:ℚ) (3469991197586,3475309935995)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2059188713941,2074169921546), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (39366827837/34263296000:ℚ) (13516174300365,13534954385849), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13328660372429971/500000000000000000:ℚ) (50163324617,50549163531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30950421913/25697472000:ℚ) (14972154276112,15000027499437), powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998)⟩,⟨powerIntervalFromScaled (59470338414920029/500000000000000000:ℚ) (445877323008,447888633498), powerIntervalFromScaled (164812900617387371/1000000000000000000:ℚ) (718054909138,720796809202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18233748779561,18284292502606), powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830)⟩,⟨powerIntervalFromScaled (222550063587370029/500000000000000000:ℚ) (3065184825888,3070434173232), powerIntervalFromScaled (496024409400587371/1000000000000000000:ℚ) (3590722747197,3596048563227)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (65/128:ℚ) (2282618767349,2298139301022)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105), powerIntervalFromScaled (15896246023/13705318400:ℚ) (13796210693298,13816685516825)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (8298376931574959/500000000000000000:ℚ) (25104832336,25323283241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998), powerIntervalFromScaled (12519891403/10278988800:ℚ) (15341254220443,15371539605574)⟩,⟨powerIntervalFromScaled (67459682174225041/500000000000000000:ℚ) (536027240527,538301752785), powerIntervalFromScaled (6424405003433299/40000000000000000:ℚ) (691464133182,694142398130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18506699514108,18559270614830), powerIntervalFromScaled (68484570967/51394944000:ℚ) (18643995206065,18697593171063)⟩,⟨powerIntervalFromScaled (231910540286925041/500000000000000000:ℚ) (3255329439250,3260620437347), powerIntervalFromScaled (19728619265389299/40000000000000000:ℚ) (3561057272478,3566381901554)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (65/128:ℚ) (2282618767349,2298139301022), powerIntervalFromScaled (33/64:ℚ) (2359869817091,2375552900222)⟩ ![
    ⟨⟨powerIntervalFromScaled (15896246023/13705318400:ℚ) (13796210693298,13816685516825), powerIntervalFromScaled (119595632393/102789888000:ℚ) (13890244521267,13911294360663)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7978827837667359/500000000000000000:ℚ) (23705233989,23913491184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12519891403/10278988800:ℚ) (15341254220443,15371539605574), powerIntervalFromScaled (31416164039/25697472000:ℚ) (15465365098397,15496470883678)⟩,⟨powerIntervalFromScaled (69273348519582641/500000000000000000:ℚ) (557209327619,559542340236), powerIntervalFromScaled (164548452592620619/1000000000000000000:ℚ) (716372445564,719110362171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68484570967/51394944000:ℚ) (18643995206065,18697593171063), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18781838203874,18836471848837)⟩,⟨powerIntervalFromScaled (234410397800682641/500000000000000000:ℚ) (3306717768797,3312017223667), powerIntervalFromScaled (498548549108520619/1000000000000000000:ℚ) (3617446669372,3622773250917)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2359869817091,2375552900222), powerIntervalFromScaled (67/128:ℚ) (2438514464623,2454351089638)⟩ ![
    ⟨⟨powerIntervalFromScaled (119595632393/102789888000:ℚ) (13890244521267,13911294360663), powerIntervalFromScaled (239938839227/205579776000:ℚ) (13984622836916,14006252766527)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7720132950343811/500000000000000000:ℚ) (22590896890,22790952197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31416164039/25697472000:ℚ) (15465365098397,15496470883678), powerIntervalFromScaled (21021733047/17131648000:ℚ) (15590015326062,15621949727160)⟩,⟨powerIntervalFromScaled (71035895906156189/500000000000000000:ℚ) (578040786866,580430191430), powerIntervalFromScaled (168384813312465021/1000000000000000000:ℚ) (740901521187,743696953112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18781838203874,18836471848837), powerIntervalFromScaled (68950313093/51394944000:ℚ) (18920228823464,18975906988059)⟩,⟨powerIntervalFromScaled (236859551180006189/500000000000000000:ℚ) (3357309330465,3362615981795), powerIntervalFromScaled (503780539402365021/1000000000000000000:ℚ) (3673038126733,3678365387847)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (67/128:ℚ) (2438514464623,2454351089638), powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528)⟩ ![
    ⟨⟨powerIntervalFromScaled (239938839227/205579776000:ℚ) (13984622836916,14006252766527), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14079345823044,14101560930822)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1880620736817379/125000000000000000:ℚ) (21751004670,21944825334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21021733047/17131648000:ℚ) (15590015326062,15621949727160), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15715205242740,15747976500759)⟩,⟨powerIntervalFromScaled (18186785377507621/125000000000000000:ℚ) (598495159663,600938875069), powerIntervalFromScaled (172118812414828913/1000000000000000000:ℚ) (765024779839,767875626324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68950313093/51394944000:ℚ) (18920228823464,18975906988059), powerIntervalFromScaled (1017399767/755808000:ℚ) (19059167379879,19115898927695)⟩,⟨powerIntervalFromScaled (59814454095032621/125000000000000000:ℚ) (3407083885963,3412396540660), powerIntervalFromScaled (508911055108428913/1000000000000000000:ℚ) (3727810384790,3733137124587)⟩⟩]))

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528), powerIntervalFromScaled (69/128:ℚ) (2599999616873,2616115372513)⟩ ![
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14079345823044,14101560930822), powerIntervalFromScaled (241433988109/205579776000:ℚ) (14174413661975,14197219049450)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14772132138518497/1000000000000000000:ℚ) (21177203703,21366737881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15715205242740,15747976500759), powerIntervalFromScaled (63530941267/51394944000:ℚ) (15840935186694,15874551568112)⟩,⟨powerIntervalFromScaled (148813809831081503/1000000000000000000:ℚ) (618547188009,621043161035), powerIntervalFromScaled (43937515071235657/250000000000000000:ℚ) (788716725772,791620921831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (19059167379879,19115898927695), powerIntervalFromScaled (23138685073/17131648000:ℚ) (19198654187277,19256448005772)⟩,⟨powerIntervalFromScaled (483210023544981503/1000000000000000000:ℚ) (3456021673734,3461339204783), powerIntervalFromScaled (128484926012735657/250000000000000000:ℚ) (3781742654232,3787067742724)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (69/128:ℚ) (2599999616873,2616115372513), powerIntervalFromScaled (35/64:ℚ) (2682847539833,2699088424738)⟩ ![
    ⟨⟨powerIntervalFromScaled (241433988109/205579776000:ℚ) (14174413661975,14197219049450), powerIntervalFromScaled (4843631251/4111595520:ℚ) (14269826535565,14293227317816)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7311068185889761/500000000000000000:ℚ) (20863813931,21050997450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63530941267/51394944000:ℚ) (15840935186694,15874551568112), powerIntervalFromScaled (125027083/100774400:ℚ) (15967205495155,16001675291760)⟩,⟨powerIntervalFromScaled (76015008050060239/500000000000000000:ℚ) (638172748182,640718953835), powerIntervalFromScaled (179278172380848663/1000000000000000000:ℚ) (811952893512,814908409950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23138685073/17131648000:ℚ) (19198654187277,19256448005772), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19338689558943,19397554559384)⟩,⟨powerIntervalFromScaled (243900958079210239/500000000000000000:ℚ) (3504103400264,3509424745564), powerIntervalFromScaled (518866099143248663/1000000000000000000:ℚ) (3834814607792,3840136984749)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2682847539833,2699088424738), powerIntervalFromScaled (71/128:ℚ) (2767103899464,2783459986994)⟩ ![
    ⟨⟨powerIntervalFromScaled (4843631251/4111595520:ℚ) (14269826535565,14293227317816), powerIntervalFromScaled (80976378997/68526592000:ℚ) (14365584625202,14389585930829)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (7297672858413193/500000000000000000:ℚ) (20807994901,20994759018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125027083/100774400:ℚ) (15967205495155,16001675291760), powerIntervalFromScaled (63996683393/51394944000:ℚ) (16094016504331,16129348033157)⟩,⟨powerIntervalFromScaled (77571275121086807/500000000000000000:ℚ) (657348791795,659943233467), powerIntervalFromScaled (182702769096272423/1000000000000000000:ℚ) (834709799291,837714642567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19338689558943,19397554559384), powerIntervalFromScaled (13976359469/10278988800:ℚ) (19479273807291,19539218924701)⟩,⟨powerIntervalFromScaled (246145478310486807/500000000000000000:ℚ) (3551310231926,3556634393101), powerIntervalFromScaled (523689858250672423/1000000000000000000:ℚ) (3887006372332,3892325046125)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2767103899464,2783459986994), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (80976378997/68526592000:ℚ) (14365584625202,14389585930829), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14461688111813,14486295082906)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3673030700269781/250000000000000000:ℚ) (21009854837,21198134620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63996683393/51394944000:ℚ) (16094016504331,16129348033157), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16221368549410,16257570152676)⟩,⟨powerIntervalFromScaled (39537766277955219/250000000000000000:ℚ) (676053293273,678694002725), powerIntervalFromScaled (23252934453618023/125000000000000000:ℚ) (856964897397,860017109357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13976359469/10278988800:ℚ) (19479273807291,19539218924701), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19620407243867,19681441436973)⟩,⟨powerIntervalFromScaled (124169198851955219/250000000000000000:ℚ) (3597623787302,3602949828494), powerIntervalFromScaled (66051325507330523/125000000000000000:ℚ) (3938298521392,3943612567813)⟩⟩]))

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (73/128:ℚ) (2939856290437,2956412108412)⟩ ![
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14461688111813,14486295082906), powerIntervalFromScaled (14377899169/12092928000:ℚ) (14558137175860,14583354967973)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3728206468053207/250000000000000000:ℚ) (21472494642,21664237536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16221368549410,16257570152676), powerIntervalFromScaled (21487475173/17131648000:ℚ) (16349261964574,16386342009614)⟩,⟨powerIntervalFromScaled (40263804471871793/250000000000000000:ℚ) (694265202938,696950240126), powerIntervalFromScaled (11827495115889623/62500000000000000:ℚ) (878696540870,881794198355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19620407243867,19681441436973), powerIntervalFromScaled (70347539471/51394944000:ℚ) (19762090179357,19824222430532)⟩,⟨powerIntervalFromScaled (125239771833296793/250000000000000000:ℚ) (3643026129979,3648353176625), powerIntervalFromScaled (33314247746627123/62500000000000000:ℚ) (3988672068182,3993980629243)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (2939856290437,2956412108412), powerIntervalFromScaled (37/64:ℚ) (3028359400291,3044999303853)⟩ ![
    ⟨⟨powerIntervalFromScaled (14377899169/12092928000:ℚ) (14558137175860,14583354967973), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14654931997347,14680765779469)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (15257808910198957/1000000000000000000:ℚ) (22201984219,22399158334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21487475173/17131648000:ℚ) (16349261964574,16386342009614), powerIntervalFromScaled (32347648291/25697472000:ℚ) (16477697082995,16515663962204)⟩,⟨powerIntervalFromScaled (163854669961201043/1000000000000000000:ℚ) (711964405004,714691857774), powerIntervalFromScaled (192351742204109947/1000000000000000000:ℚ) (899883946055,903025160403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70347539471/51394944000:ℚ) (19762090179357,19824222430532), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19904322923593,19967562238804)⟩,⟨powerIntervalFromScaled (505137491439501043/1000000000000000000:ℚ) (3687499761788,3692826999374), powerIntervalFromScaled (537541569864109947/1000000000000000000:ℚ) (4038108458992,4043410741706)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3028359400291,3044999303853), powerIntervalFromScaled (75/128:ℚ) (3118285105875,3134998283832)⟩ ![
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14654931997347,14680765779469), powerIntervalFromScaled (49183886951/41115955200:ℚ) (14752072755823,14778527710350)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1965927716843851/125000000000000000:ℚ) (23207274411,23411876117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32347648291/25697472000:ℚ) (16477697082995,16515663962204), powerIntervalFromScaled (12985633529/10278988800:ℚ) (16606674236851,16645536367618)⟩,⟨powerIntervalFromScaled (20818635853756149/125000000000000000:ℚ) (729131679891,731899663556), powerIntervalFromScaled (195358575550384221/1000000000000000000:ℚ) (920507160563,923690077012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19904322923593,19967562238804), powerIntervalFromScaled (23604427199/17131648000:ℚ) (20047105785557,20111461194309)⟩,⟨powerIntervalFromScaled (63651458861231149/125000000000000000:ℚ) (3731027616446,3736354289243), powerIntervalFromScaled (541951058219484221/1000000000000000000:ℚ) (4086589566989,4091884842136)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3118285105875,3134998283832), powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679)⟩ ![
    ⟨⟨powerIntervalFromScaled (49183886951/41115955200:ℚ) (14752072755823,14778527710350), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14849559630381,14876640953087)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (16322010108207151/1000000000000000000:ℚ) (24500053125,24714113573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12985633529/10278988800:ℚ) (16606674236851,16645536367618), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16736193757329,16775959581977)⟩,⟨powerIntervalFromScaled (169138137994592849/1000000000000000000:ℚ) (745748670398,748555327195), powerIntervalFromScaled (1586080520746257/8000000000000000:ℚ) (940547034300,943769831301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23604427199/17131648000:ℚ) (20047105785557,20111461194309), powerIntervalFromScaled (3552307633/2569747200:ℚ) (20190439073384,20255919628671)⟩,⟨powerIntervalFromScaled (513181292865192849/1000000000000000000:ℚ) (3773593053589,3778918463381), powerIntervalFromScaled (4370048558101457/8000000000000000:ℚ) (4134097686397,4139385287265)⟩⟩]))

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679), powerIntervalFromScaled (77/128:ℚ) (3302418032556,3319244463222)⟩ ![
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14849559630381,14876640953087), powerIntervalFromScaled (82471527879/68526592000:ℚ) (14947392799665,14975105699674)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (8520957917490859/500000000000000000:ℚ) (26094557956,26320148290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16736193757329,16775959581977), powerIntervalFromScaled (65393909771/51394944000:ℚ) (16866255974630,16906933960354)⟩,⟨powerIntervalFromScaled (85810748429909141/500000000000000000:ℚ) (761797851261,764641349725), powerIntervalFromScaled (100527929126347303/500000000000000000:ℚ) (959985193222,963246081675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (20190439073384,20255919628671), powerIntervalFromScaled (71279023723/51394944000:ℚ) (20334323094370,20400937872618)⟩,⟨powerIntervalFromScaled (258523014232659141/500000000000000000:ℚ) (3815179853185,3820503357966), powerIntervalFromScaled (275228124739547303/500000000000000000:ℚ) (4180615527006,4185894848122)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3302418032556,3319244463222), powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640)⟩ ![
    ⟨⟨powerIntervalFromScaled (82471527879/68526592000:ℚ) (14947392799665,14975105699674), powerIntervalFromScaled (124081079039/102789888000:ℚ) (15045572441868,15073922141629)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (447186921426379/25000000000000000:ℚ) (28007359464,28246594561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65393909771/51394944000:ℚ) (16866255974630,16906933960354), powerIntervalFromScaled (32813390417/25697472000:ℚ) (16996861217979,17038459856785)⟩,⟨powerIntervalFromScaled (4349971015986121/25000000000000000:ℚ) (777262501780,780141036018), powerIntervalFromScaled (50936401641298109/250000000000000000:ℚ) (978804015567,982101237983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71279023723/51394944000:ℚ) (20334323094370,20400937872618), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20478758154977,20546516255993)⟩,⟨powerIntervalFromScaled (13020138815336121/25000000000000000:ℚ) (3855772210283,3861093222951), powerIntervalFromScaled (138637811621498109/250000000000000000:ℚ) (4226126209040,4231396704876)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (15045572441868,15073922141629), powerIntervalFromScaled (1040238779/856582400:ℚ) (15242971855580,15272610875342)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (29809527080681357/1000000000000000000:ℚ) (59059928089,59500137547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (16996861217979,17038459856785), powerIntervalFromScaled (826156537/642436800:ℚ) (17259702094861,17303167614792)⟩,⟨powerIntervalFromScaled (165319350530418643/1000000000000000000:ℚ) (721280503120,724030024228), powerIntervalFromScaled (109795982317980901/500000000000000000:ℚ) (1091977988051,1095482990970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20478758154977,20546516255993), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20769282616756,20839354755983)⟩,⟨powerIntervalFromScaled (513509044230218643/1000000000000000000:ℚ) (3777114265665,3782439539754), powerIntervalFromScaled (286605339377530901/500000000000000000:ℚ) (4435456877910,4440677765005)⟩⟩])

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949)⟩ ![
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15242971855580,15272610875342), powerIntervalFromScaled (125576227921/102789888000:ℚ) (15441759288187,15472708676931)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (32454915194478781/1000000000000000000:ℚ) (66870507047,67356826244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17259702094861,17303167614792), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17524719002447,17570085667752)⟩,⟨powerIntervalFromScaled (169218108733621219/1000000000000000000:ℚ) (746263814684,749071661744), powerIntervalFromScaled (224548706306955381/1000000000000000000:ℚ) (1128172034932,1131739809731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20769282616756,20839354755983), powerIntervalFromScaled (36221689519/25697472000:ℚ) (21062014893902,21134437749821)⟩,⟨powerIntervalFromScaled (520176160923121219/1000000000000000000:ℚ) (3848967097592,3854288571370), powerIntervalFromScaled (580983914513855381/1000000000000000000:ℚ) (4523597694261,4528793377025)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (125576227921/102789888000:ℚ) (15441759288187,15472708676931), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15641936149334,15674217061641)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35609531250491453/1000000000000000000:ℚ) (76574693858,77116464148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17524719002447,17570085667752), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17791914539959,17839216811215)⟩,⟨powerIntervalFromScaled (172686440175508547/1000000000000000000:ℚ) (768713196786,771572417971), powerIntervalFromScaled (57268998322124857/250000000000000000:ℚ) (1161553698281,1165177873857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (21062014893902,21134437749821), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21356957408552,21431767844812)⟩,⟨powerIntervalFromScaled (526416029321008547/1000000000000000000:ℚ) (3916601065889,3921917188460), powerIntervalFromScaled (147082774162049857/250000000000000000:ℚ) (4607408684947,4612578096297)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020)⟩ ![
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15641936149334,15674217061641), powerIntervalFromScaled (42357125601/34263296000:ℚ) (15843503841717,15877137537338)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1963794732593369/50000000000000000:ℚ) (88360450930,88967174048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17791914539959,17839216811215), powerIntervalFromScaled (33744874669/25697472000:ℚ) (18061291291570,18110563824741)⟩,⟨powerIntervalFromScaled (8786097220531631/50000000000000000:ℚ) (788532410772,791436195815), powerIntervalFromScaled (58292801106649547/250000000000000000:ℚ) (1192012660468,1195687084277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21356957408552,21431767844812), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21654112569956,21731347634554)⟩,⟨powerIntervalFromScaled (26611311563496631/50000000000000000:ℚ) (3979911003815,3985220585353), powerIntervalFromScaled (148812396351974547/250000000000000000:ℚ) (4686771742237,4691914242718)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (42357125601/34263296000:ℚ) (15843503841717,15877137537338), powerIntervalFromScaled (31954737811/25697472000:ℚ) (16046463761162,16081471604588)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4345647342320067/100000000000000000:ℚ) (102430623379,103111909146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33744874669/25697472000:ℚ) (18061291291570,18110563824741), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18332851826586,18384129472092)⟩,⟨powerIntervalFromScaled (17832227156209933/100000000000000000:ℚ) (805636322505,808577984518), powerIntervalFromScaled (29603971801488953/125000000000000000:ℚ) (1219448480290,1223167198440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21654112569956,21731347634554), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21953482774619,22033179699094)⟩,⟨powerIntervalFromScaled (53760439940069933/100000000000000000:ℚ) (4038797969684,4044100158614), powerIntervalFromScaled (75217099639013953/125000000000000000:ℚ) (4761574805269,4766690160794)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (16046463761162,16081471604588), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16456565830605,16494386479984)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36902629410655341/500000000000000000:ℚ) (222059089768,223285901358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18332851826586,18384129472092), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18882534450885,18937927645540)⟩,⟨powerIntervalFromScaled (77416773860544659/500000000000000000:ℚ) (655437059537,658026729192), powerIntervalFromScaled (66964076436328077/250000000000000000:ℚ) (1459695219604,1463765618673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21953482774619,22033179699094), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22558877836934,22643610905939)⟩,⟨powerIntervalFromScaled (258448321262194659/500000000000000000:ℚ) (3813569703874,3818893294666), powerIntervalFromScaled (159606157946303077/250000000000000000:ℚ) (5191566321256,5196493453773)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16456565830605,16494386479984), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16872253389567,16912973549300)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5380194622008797/62500000000000000:ℚ) (278033262666,279478387949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18882534450885,18937927645540), powerIntervalFromScaled (1090913437/803046000:ℚ) (19440982677109,19500633133219)⟩,⟨powerIntervalFromScaled (9782109254741203/62500000000000000:ℚ) (665853251421,668468824288), powerIntervalFromScaled (2187420183283659/8000000000000000:ℚ) (1504258649774,1508387673950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22558877836934,22643610905939), powerIntervalFromScaled (157715779/107072800:ℚ) (23173161518292,23263081840580)⟩,⟨powerIntervalFromScaled (32759255417547453/62500000000000000:ℚ) (3891975843613,3897294111720), powerIntervalFromScaled (5197379149172459/8000000000000000:ℚ) (5325721770135,5330579425001)⟩⟩])

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16872253389567,16912973549300), powerIntervalFromScaled (13230439789/10278988800:ℚ) (17293537364582,17337244562071)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (100464903567407327/1000000000000000000:ℚ) (348428090237,350124739825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19440982677109,19500633133219), powerIntervalFromScaled (1179165737/856582400:ℚ) (20008216543334,20072267496365)⟩,⟨powerIntervalFromScaled (156408025186792673/1000000000000000000:ℚ) (665196309501,667810255693), powerIntervalFromScaled (277222298119358421/1000000000000000000:ℚ) (1534853548345,1539021710424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23173161518292,23263081840580), powerIntervalFromScaled (19158764543/12848736000:ℚ) (23796352546819,23891612671153)⟩,⟨powerIntervalFromScaled (529625909305092673/1000000000000000000:ℚ) (3951537424443,3956850119057), powerIntervalFromScaled (659156815598158421/1000000000000000000:ℚ) (5439680886865,5444475679094)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (13230439789/10278988800:ℚ) (17293537364582,17337244562071), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17720428579009,17767211158217)⟩,⟨powerIntervalFromScaled (9341858952627539/1000000000000000000:ℚ) (10842991440,10950637671), powerIntervalFromScaled (23393616101724007/200000000000000000:ℚ) (435116265460,437094485871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/856582400:ℚ) (20008216543334,20072267496365), powerIntervalFromScaled (527069327/377904000:ℚ) (20584255866946,20652852061597)⟩,⟨powerIntervalFromScaled (30899967473315993/200000000000000000:ℚ) (653374439048,655958950970), powerIntervalFromScaled (279222231385372461/1000000000000000000:ℚ) (1551055755954,1555244285367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19158764543/12848736000:ℚ) (23796352546819,23891612671153), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24428469460337,24529223363312)⟩,⟨powerIntervalFromScaled (106662687543015993/200000000000000000:ℚ) (3991793096149,3997101286947), powerIntervalFromScaled (666859361556872461/1000000000000000000:ℚ) (5532788207965,5537529073600)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17720428579009,17767211158217), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18591075516327,18644277125621)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (199656388170866567/1000000000000000000:ℚ) (950239494474,953481357101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20584255866946,20652852061597), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21762829083980,21840955965052)⟩,⟨powerIntervalFromScaled (86726340622833433/1000000000000000000:ℚ) (281073366659,282529847292), powerIntervalFromScaled (67852878798381847/200000000000000000:ℚ) (2061562364857,2066278567022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24428469460337,24529223363312), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25719554167234,25831763209200)⟩,⟨powerIntervalFromScaled (471147699961933433/1000000000000000000:ℚ) (3330720699205,3336023707024), powerIntervalFromScaled (147669023681341847/200000000000000000:ℚ) (6420213309241,6424331512526)⟩⟩])

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18591075516327,18644277125621), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19484278803930,19544262462078)⟩,⟨powerIntervalFromScaled (63073182381127/3906250000000000:ℚ) (24116667419,24327933402), powerIntervalFromScaled (49780280227529283/200000000000000000:ℚ) (1311290537496,1315151132035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21762829083980,21840955965052), powerIntervalFromScaled (1885184137/1284873600:ℚ) (22976856649764,23065110971668)⟩,⟨powerIntervalFromScaled (13654791125530717/200000000000000000:ℚ) (198173426391,199301094069), powerIntervalFromScaled (5249033066709867/15625000000000000:ℚ) (2032102396389,2036793624798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25719554167234,25831763209200), powerIntervalFromScaled (3387186643/2141456000:ℚ) (27046560292000,27170857219540)⟩,⟨powerIntervalFromScaled (92789292790610717/200000000000000000:ℚ) (3256615054484,3261906278391), powerIntervalFromScaled (11664261579009867/15625000000000000:ℚ) (6524226544714,6528259645756)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19484278803930,19544262462078), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (60650817448335063/1000000000000000000:ℚ) (166698577186,167689106501), powerIntervalFromScaled (153476059803612769/500000000000000000:ℚ) (1781138364634,1785590792928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1885184137/1284873600:ℚ) (22976856649764,23065110971668), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24226489674022,24325479793212)⟩,⟨powerIntervalFromScaled (21152832488087231/500000000000000000:ℚ) (98492339812,99153056538), powerIntervalFromScaled (325171505787364937/1000000000000000000:ℚ) (1937668702672,1942275662946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3387186643/2141456000:ℚ) (27046560292000,27170857219540), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (224638014599887231/500000000000000000:ℚ) (3107285109436,3112545114287), powerIntervalFromScaled (747289353083164937/1000000000000000000:ℚ) (6534143983287,6538168844205)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T27Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T27Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T27Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T27Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T27Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T27Pack4Fast.wy smallRowParametersB7T27Pack4Fast.wz smallRowParametersB7T27Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB7T28Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(8660047273129/8000000000000:ℚ),(5323999273129/8000000000000:ℚ),(-346411/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1822845858075,1837134703460), powerIntervalFromScaled (3978399/1070728000:ℚ) (50427054,53328986)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (42501985394977299/40000000000000000:ℚ) (10925366823320,10926768123600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (18788821/107072800:ℚ) (225112911365,229064717717)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36786370316629299/40000000000000000:ℚ) (8848408648842,8849975337982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (973606579118,984065355724), powerIntervalFromScaled (379754819/3212184000:ℚ) (95168292323,97222155991)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (39089708004033299/40000000000000000:ℚ) (9669305060444,9669775603675)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB7T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (50427054,53328986), powerIntervalFromScaled (1530954473/12848736000:ℚ) (96805955714,98887422735)⟩,⟨powerIntervalFromScaled (433608253472570029/500000000000000000:ℚ) (8121100397265,8123546513848), powerIntervalFromScaled (497384382264464671/500000000000000000:ℚ) (9923672768612,9923782796133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (225112911365,229064717717), powerIntervalFromScaled (1776981197/6424368000:ℚ) (607069313351,614921610760)⟩,⟨powerIntervalFromScaled (407806544071320029/500000000000000000:ℚ) (7424949235498,7428148921612), powerIntervalFromScaled (486131258048914671/500000000000000000:ℚ) (9597405370983,9597976075749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/3212184000:ℚ) (95168292323,97222155991), powerIntervalFromScaled (3002232961/12848736000:ℚ) (420255187140,426409864213)⟩,⟨powerIntervalFromScaled (417232131398670029/500000000000000000:ℚ) (7676974741654,7679912069416), powerIntervalFromScaled (492628489001014671/500000000000000000:ℚ) (9785363151477,9785670389742)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (1530954473/12848736000:ℚ) (96805955714,98887422735), powerIntervalFromScaled (1515040877/8565824000:ℚ) (229027875375,233029976970)⟩,⟨powerIntervalFromScaled (7579380580001721/7812500000000000:ℚ) (9567112172183,9567724844872), powerIntervalFromScaled (1028686512267879289/1000000000000000000:ℚ) (10421193745416,10421816814180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (607069313351,614921610760), powerIntervalFromScaled (1401204777/4282912000:ℚ) (875350851770,885185994983)⟩,⟨powerIntervalFromScaled (28279534763716259/31250000000000000:ℚ) (8642362667502,8644187592128), powerIntervalFromScaled (977660176504179289/1000000000000000000:ℚ) (9675339918119,9675802019127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/12848736000:ℚ) (420255187140,426409864213), powerIntervalFromScaled (7487679607/25697472000:ℚ) (680010997021,688448356637)⟩,⟨powerIntervalFromScaled (28894339883547509/31250000000000000:ℚ) (8918203728938,8919681364121), powerIntervalFromScaled (996341589125279289/1000000000000000000:ℚ) (9946601934621,9946678998047)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (1515040877/8565824000:ℚ) (229027875375,233029976970), powerIntervalFromScaled (1507084079/6424368000:ℚ) (423905856246,430096933027)⟩,⟨powerIntervalFromScaled (994312388761778597/1000000000000000000:ℚ) (9917022694514,9917142268195), powerIntervalFromScaled (524935602955185033/500000000000000000:ℚ) (10735726746969,10736831274539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (875350851770,885185994983), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1197398458068,1209113186070)⟩,⟨powerIntervalFromScaled (916410763457478597/1000000000000000000:ℚ) (8802787517968,8804411987073), powerIntervalFromScaled (492619454135435033/500000000000000000:ℚ) (9785100985208,9785408594617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7487679607/25697472000:ℚ) (680010997021,688448356637), powerIntervalFromScaled (747574441/2141456000:ℚ) (1008371890313,1019040108434)⟩,⟨powerIntervalFromScaled (935418071221078597/1000000000000000000:ℚ) (9070774131434,9072054356288), powerIntervalFromScaled (502386446872885033/500000000000000000:ℚ) (10069699096216,10069800452310)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (423905856246,430096933027), powerIntervalFromScaled (265487967/1007744000:ℚ) (545901481953,553232043932)⟩,⟨powerIntervalFromScaled (254171047542673149/250000000000000000:ℚ) (10244303408777,10244661736943), powerIntervalFromScaled (1044252879155911463/1000000000000000000:ℚ) (10652024108238,10652999188922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1197398458068,1209113186070), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1379032306187,1391622194756)⟩,⟨powerIntervalFromScaled (233211293772073149/250000000000000000:ℚ) (9034350359631,9035678052448), powerIntervalFromScaled (966903618973711463/1000000000000000000:ℚ) (9520227500069,9520904852927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/2141456000:ℚ) (1008371890313,1019040108434), powerIntervalFromScaled (19425000269/51394944000:ℚ) (1199003876260,1210726869532)⟩,⟨powerIntervalFromScaled (237733676902673149/250000000000000000:ℚ) (9291415815219,9292404008747), powerIntervalFromScaled (985806275749211463/1000000000000000000:ℚ) (9793333743035,9793629692644)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (265487967/1007744000:ℚ) (545901481953,553232043932), powerIntervalFromScaled (7511550001/25697472000:ℚ) (684745790216,693219832892)⟩,⟨powerIntervalFromScaled (508346440480566077/500000000000000000:ℚ) (10244431148838,10244789666594), powerIntervalFromScaled (1043768471402392897/1000000000000000000:ℚ) (10644816984826,10645780964159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1379032306187,1391622194756), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1574625138818,1588034210798)⟩,⟨powerIntervalFromScaled (463605721585266077/500000000000000000:ℚ) (8954756851718,8956187532138), powerIntervalFromScaled (960455388978992897/1000000000000000000:ℚ) (9427622267882,9428426393169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19425000269/51394944000:ℚ) (1199003876260,1210726869532), powerIntervalFromScaled (10454106977/25697472000:ℚ) (1407616839499,1420334016365)⟩,⟨powerIntervalFromScaled (471990731306916077/500000000000000000:ℚ) (9192336047966,9193456326526), powerIntervalFromScaled (978458231971692897/1000000000000000000:ℚ) (9686879566533,9687325509470)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (684745790216,693219832892), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1014230337240,1024933299359)⟩,⟨powerIntervalFromScaled (995370156622758733/1000000000000000000:ℚ) (9932438093611,9932535528699), powerIntervalFromScaled (1047096790096515971/1000000000000000000:ℚ) (10694367352900,10695407798952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1574625138818,1588034210798), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2008295640720,2023138822238)⟩,⟨powerIntervalFromScaled (895549604334858733/1000000000000000000:ℚ) (8511598754738,8513583892363), powerIntervalFromScaled (958108855236315971/1000000000000000000:ℚ) (9393993833308,9394843669753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/25697472000:ℚ) (1407616839499,1420334016365), powerIntervalFromScaled (5968660331/12848736000:ℚ) (1879731761581,1894199489003)⟩,⟨powerIntervalFromScaled (908443537658358733/1000000000000000000:ℚ) (8691213141661,8692977478290), powerIntervalFromScaled (974809685168215971/1000000000000000000:ℚ) (9634158096927,9634677699334)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1014230337240,1024933299359), powerIntervalFromScaled (747574441/1606092000:ℚ) (1887935602613,1902428468325)⟩,⟨powerIntervalFromScaled (925073884089770289/1000000000000000000:ℚ) (8924615562728,8926084977145), powerIntervalFromScaled (513133483138112769/500000000000000000:ℚ) (10385457865288,10386027096757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2008295640720,2023138822238), powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810)⟩,⟨powerIntervalFromScaled (808704791041270289/1000000000000000000:ℚ) (7333257513068,7336549603896), powerIntervalFromScaled (463430217964112769/500000000000000000:ℚ) (8949805169850,8951242223660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/12848736000:ℚ) (1879731761581,1894199489003), powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810)⟩,⟨powerIntervalFromScaled (808704791041270289/1000000000000000000:ℚ) (7333257513068,7336549603896), powerIntervalFromScaled (469858411921062769/500000000000000000:ℚ) (9131733410620,9132933720027)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T28Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1887935602613,1902428468325), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3060118678684,3076785842535)⟩,⟨powerIntervalFromScaled (1640022831493/2000000000000:ℚ) (7483513835447,7486653643653), powerIntervalFromScaled (951269708816429711/1000000000000000000:ℚ) (9296197845754,9297179625515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810), powerIntervalFromScaled (51477517/75580800:ℚ) (4329017201949,4345675068711)⟩,⟨powerIntervalFromScaled (6931224931289/10000000000000:ℚ) (5853970673152,5858508355315), powerIntervalFromScaled (835117147756529711/1000000000000000000:ℚ) (7685750746143,7688678720293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810), powerIntervalFromScaled (2978362567/4282912000:ℚ) (4529807452882,4546292331049)⟩,⟨powerIntervalFromScaled (6730607668951/10000000000000:ℚ) (5608111184179,5612806763779), powerIntervalFromScaled (835117147756529711/1000000000000000000:ℚ) (7685750746143,7688678720293)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3060118678684,3076785842535), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4543008523946,4559480579648)⟩,⟨powerIntervalFromScaled (683860572917084029/1000000000000000000:ℚ) (5740051022152,5744663762006), powerIntervalFromScaled (219340184391926851/250000000000000000:ℚ) (8260246968112,8262531870094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4329017201949,4345675068711), powerIntervalFromScaled (837540147/1070728000:ℚ) (5853986457722,5868382977870)⟩,⟨powerIntervalFromScaled (552970333094884029/1000000000000000000:ℚ) (4208537949321,4213811940298), powerIntervalFromScaled (187617721310301851/250000000000000000:ℚ) (6574822138494,6578812973713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/4282912000:ℚ) (4529807452882,4546292331049), powerIntervalFromScaled (306420629/377904000:ℚ) (6331135286121,6344424428848)⟩,⟨powerIntervalFromScaled (505366187997084029/1000000000000000000:ℚ) (3689938846323,3695266071843), powerIntervalFromScaled (182597965036976851/250000000000000000:ℚ) (6319438190575,6323636523135)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4543008523946,4559480579648), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6346957389747,6360206922105)⟩,⟨powerIntervalFromScaled (273292657170814967/500000000000000000:ℚ) (4137738202223,4143025182317), powerIntervalFromScaled (3154747795578827/3906250000000000:ℚ) (7318831670799,7322138149285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5853986457722,5868382977870), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7630577579553,7640048923571)⟩,⟨powerIntervalFromScaled (209300557097514967/500000000000000000:ℚ) (2802301380758,2807464773848), powerIntervalFromScaled (2642647040197577/3906250000000000:ℚ) (5650238013193,5654907625884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306420629/377904000:ℚ) (6331135286121,6344424428848), powerIntervalFromScaled (11901515071/12848736000:ℚ) (8462471560497,8468954580551)⟩,⟨powerIntervalFromScaled (167855274248514967/500000000000000000:ℚ) (2030091781976,2034781283502), powerIntervalFromScaled (19650086232833741/31250000000000000:ℚ) (5077663890481,5082646080848)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6346957389747,6360206922105), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8480982904648,8487395034144)⟩,⟨powerIntervalFromScaled (205933344675635329/500000000000000000:ℚ) (2736687319048,2741823815788), powerIntervalFromScaled (371789505903329971/500000000000000000:ℚ) (6486805349604,6490869346309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7630577579553,7640048923571), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9664369250885,9665882829291)⟩,⟨powerIntervalFromScaled (147008954918285329/500000000000000000:ℚ) (1672571711102,1676905348983), powerIntervalFromScaled (307608496413029971/500000000000000000:ℚ) (4918201878776,4923254921545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11901515071/12848736000:ℚ) (8462471560497,8468954580551), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10927371196659,10931838013564)⟩,⟨powerIntervalFromScaled (83711195704635329/500000000000000000:ℚ) (734723495950,737504554291), powerIntervalFromScaled (266013797365829971/500000000000000000:ℚ) (3977741310252,3983051140205)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB7T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8480982904648,8487395034144), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10948526631062,10953099720858)⟩,⟨powerIntervalFromScaled (11249354535430701/40000000000000000:ℚ) (1567406777217,1571615612433), powerIntervalFromScaled (686268480802681357/1000000000000000000:ℚ) (5769599802725,5774193385368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9664369250885,9665882829291), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11950619133776,11960436880291)⟩,⟨powerIntervalFromScaled (7220005897698701/40000000000000000:ℚ) (820050300956,823023473650), powerIntervalFromScaled (567929846178981357/1000000000000000000:ℚ) (4375890443657,4381126932266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10927371196659,10931838013564), powerIntervalFromScaled (14867942441/12848736000:ℚ) (13726420832771,13746470812071)⟩,⟨powerIntervalFromScaled (75870170578701/40000000000000000:ℚ) (1055937685,1070020983), powerIntervalFromScaled (441629651601581357/1000000000000000000:ℚ) (3030334613208,3035574505671)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10948526631062,10953099720858), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13750342953248,13770538373038)⟩,⟨powerIntervalFromScaled (155406023164444619/1000000000000000000:ℚ) (658980228827,661578736471), powerIntervalFromScaled (39805439619152547/62500000000000000:ℚ) (5173310982600,5178247184644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11950619133776,11960436880291), powerIntervalFromScaled (762384863/642436800:ℚ) (14498603216449,14523443623089)⟩,⟨powerIntervalFromScaled (80115498159344619/1000000000000000000:ℚ) (250332239812,251671602945), powerIntervalFromScaled (33542361477190047/62500000000000000:ℚ) (4028632768839,4033936323120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14867942441/12848736000:ℚ) (13726420832771,13746470812071), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16872253389567,16912973549300)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22443600858471297/62500000000000000:ℚ) (2239965502490,2244820215356)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13750342953248,13770538373038), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16898989570099,16939897859797)⟩,⟨powerIntervalFromScaled (36014665537441579/1000000000000000000:ℚ) (77850698411,78399621611), powerIntervalFromScaled (596664950746966567/1000000000000000000:ℚ) (4703060222162,4708196957928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14498603216449,14523443623089), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17313855676742,17357708150955)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (521838924426866567/1000000000000000000:ℚ) (3866953459805,3872273677116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16872253389567,16912973549300), powerIntervalFromScaled (5944789937/4282912000:ℚ) (20370527511610,20437428431513)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (313738391634158421/1000000000000000000:ℚ) (1838955408475,1843467147560)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16898989570099,16939897859797), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18605158304228,18658465321993)⟩,⟨powerIntervalFromScaled (3272701521814641/31250000000000000:ℚ) (370228164215,371998298314), powerIntervalFromScaled (83621999152089283/200000000000000000:ℚ) (2797499816102,2802661317007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17313855676742,17357708150955), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18822887516600,18877830493790)⟩,⟨powerIntervalFromScaled (323398169993627/3906250000000000:ℚ) (262633217329,264020067493), powerIntervalFromScaled (75324677019229283/200000000000000000:ℚ) (2401446138926,2406408421006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/4282912000:ℚ) (20370527511610,20437428431513), powerIntervalFromScaled (37151953307/25697472000:ℚ) (22253484018459,22335667020690)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2054638446653371/7812500000000000:ℚ) (1421147330478,1425165429982)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18605158304228,18658465321993), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (60650817448335063/1000000000000000000:ℚ) (166698577186,167689106501), powerIntervalFromScaled (197432084788712769/500000000000000000:ℚ) (2573231966174,2578291433560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18822887516600,18877830493790), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (60650817448335063/1000000000000000000:ℚ) (166698577186,167689106501), powerIntervalFromScaled (186545624170112769/500000000000000000:ℚ) (2368616846652,2373558568648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37151953307/25697472000:ℚ) (22253484018459,22335667020690), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24226489674022,24325479793212)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (325171505787364937/1000000000000000000:ℚ) (1937668702672,1942275662946)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T28Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T28Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1822845858075,1837134703460), powerIntervalFromScaled (3690131417/6424368000:ℚ) (2985938797058,3002539901053)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (343090962675358421/1000000000000000000:ℚ) (2095618249551,2100362562257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (120138137/321218400:ℚ) (1171870017899,1183451973642)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (485149760965558421/1000000000000000000:ℚ) (3476307103838,3481626361383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (973606579118,984065355724), powerIntervalFromScaled (49037531/100380750:ℚ) (2097753177764,2112835114463)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (428014890571058421/1000000000000000000:ℚ) (2894837967536,2900035524550)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (2985938797058,3002539901053), powerIntervalFromScaled (739617643/1070728000:ℚ) (4464113865599,4480659921300)⟩,⟨powerIntervalFromScaled (4723394428584953/62500000000000000:ℚ) (229877224447,231135655537), powerIntervalFromScaled (23209691392905299/40000000000000000:ℚ) (4515164759954,4520362962413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1171870017899,1183451973642), powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867)⟩,⟨powerIntervalFromScaled (17668621206291203/62500000000000000:ℚ) (1579341088939,1583564588824), powerIntervalFromScaled (30465966509541299/40000000000000000:ℚ) (6718373918589,6722241785457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49037531/100380750:ℚ) (2097753177764,2112835114463), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3696741251512,3713654829207)⟩,⟨powerIntervalFromScaled (9517176254166203/62500000000000000:ℚ) (639674464667,642224477631), powerIntervalFromScaled (26762433870081299/40000000000000000:ℚ) (5559490904576,5564215884531)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB7T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4464113865599,4480659921300), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4884175919422,4900257036074)⟩,⟨powerIntervalFromScaled (193539772805620029/500000000000000000:ℚ) (2499461249726,2504481083882), powerIntervalFromScaled (15477336882814861/31250000000000000:ℚ) (3582798217055,3588123750854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867), powerIntervalFromScaled (713423611/1284873600:ℚ) (2773204000763,2789567967035)⟩,⟨powerIntervalFromScaled (299074226257570029/500000000000000000:ℚ) (4720151960206,4725282559238), powerIntervalFromScaled (10973732130140243/15625000000000000:ℚ) (5967780229268,5972239724886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3696741251512,3713654829207), powerIntervalFromScaled (1434252433/2141456000:ℚ) (4173475215512,4190237839222)⟩,⟨powerIntervalFromScaled (229040732648220029/500000000000000000:ℚ) (3196650274025,3201930178631), powerIntervalFromScaled (279302754716199/488281250000000:ℚ) (4421914281029,4427138817379)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4884175919422,4900257036074), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5324757234887,5340172890752)⟩,⟨powerIntervalFromScaled (406124850622736277/1000000000000000000:ℚ) (2681132951030,2686244896681), powerIntervalFromScaled (253178107646064671/500000000000000000:ℚ) (3700503508304,3705830654647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/1284873600:ℚ) (2773204000763,2789567967035), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3183136299385,3199894911148)⟩,⟨powerIntervalFromScaled (620152648583136277/1000000000000000000:ℚ) (4975948068438,4980976304549), powerIntervalFromScaled (358726703579014671/500000000000000000:ℚ) (6156575182725,6160898083859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/2141456000:ℚ) (4173475215512,4190237839222), powerIntervalFromScaled (2267814181/3212184000:ℚ) (4681654645578,4697981509805)⟩,⟨powerIntervalFromScaled (470343988717436277/1000000000000000000:ℚ) (3322423912487,3327725720607), powerIntervalFromScaled (288713142841564671/500000000000000000:ℚ) (4483189805554,4488397354533)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB7T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5324757234887,5340172890752), powerIntervalFromScaled (39239519069/51394944000:ℚ) (5552788699919,5567793437821)⟩,⟨powerIntervalFromScaled (13646386504847509/31250000000000000:ℚ) (2980892295651,2986117777408), powerIntervalFromScaled (121315841497767929/250000000000000000:ℚ) (3477496325515,3482815678949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3183136299385,3199894911148), powerIntervalFromScaled (7832849299/12848736000:ℚ) (3399612488292,3416479524549)⟩,⟨powerIntervalFromScaled (20369242483822509/31250000000000000:ℚ) (5351408552819,5356252343439), powerIntervalFromScaled (174856364885317929/250000000000000000:ℚ) (5931898508941,5936382996739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267814181/3212184000:ℚ) (4681654645578,4697981509805), powerIntervalFromScaled (3101375929/4282912000:ℚ) (4947630616401,4963626742080)⟩,⟨powerIntervalFromScaled (7767203714519067/15625000000000000:ℚ) (3602113730504,3607439907902), powerIntervalFromScaled (137393406230492929/250000000000000000:ℚ) (4170826659992,4176107785930)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (39239519069/51394944000:ℚ) (5552788699919,5567793437821), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5786004693224,5800544823977)⟩,⟨powerIntervalFromScaled (218252107725920643/500000000000000000:ℚ) (2979096000644,2984320936615), powerIntervalFromScaled (483088237847379289/1000000000000000000:ℚ) (3454749310483,3460066727510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/12848736000:ℚ) (3399612488292,3416479524549), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3623818235975,3640730889911)⟩,⟨powerIntervalFromScaled (326242804429220643/500000000000000000:ℚ) (5359444234835,5364283651598), powerIntervalFromScaled (698405859010079289/1000000000000000000:ℚ) (5919270469840,5923763678697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/4282912000:ℚ) (4947630616401,4963626742080), powerIntervalFromScaled (190739977/256974720:ℚ) (5221579410554,5237166412571)⟩,⟨powerIntervalFromScaled (246421028296220643/500000000000000000:ℚ) (3557119329304,3562443773996), powerIntervalFromScaled (543604046199179289/1000000000000000000:ℚ) (4104810689022,4110103114761)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5786004693224,5800544823977), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6024422857583,6038443537746)⟩,⟨powerIntervalFromScaled (433477728289878597/1000000000000000000:ℚ) (2948970159579,2954185707747), powerIntervalFromScaled (478097197905864339/1000000000000000000:ℚ) (3402732510575,3408044682650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3623818235975,3640730889911), powerIntervalFromScaled (331943657/513949440:ℚ) (3855794415992,3872687290811)⟩,⟨powerIntervalFromScaled (650053352983378597/1000000000000000000:ℚ) (5330284459265,5335139664516), powerIntervalFromScaled (694315843630764339/1000000000000000000:ℚ) (5868699911763,5873227653963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (190739977/256974720:ℚ) (5221579410554,5237166412571), powerIntervalFromScaled (9769869913/12848736000:ℚ) (5503536586942,5518633770431)⟩,⟨powerIntervalFromScaled (485458705021378597/1000000000000000000:ℚ) (3479541441796,3484860958755), powerIntervalFromScaled (534539726172864339/1000000000000000000:ℚ) (4005208618985,4010515178064)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6024422857583,6038443537746), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6268060567322,6281505813727)⟩,⟨powerIntervalFromScaled (427640804082924383/1000000000000000000:ℚ) (2891142669682,2896338945423), powerIntervalFromScaled (235165853844785033/500000000000000000:ℚ) (3322297184925,3327598974488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3855794415992,3872687290811), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4095580945168,4112386103918)⟩,⟨powerIntervalFromScaled (644552775063824383/1000000000000000000:ℚ) (5264524677261,5269414639215), powerIntervalFromScaled (343597275924335033/500000000000000000:ℚ) (5780976873309,5785563021500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9769869913/12848736000:ℚ) (5503536586942,5518633770431), powerIntervalFromScaled (1557/2000:ℚ) (5793536999351,5808061397536)⟩,⟨powerIntervalFromScaled (474985245702024383/1000000000000000000:ℚ) (3370425895343,3375734231670), powerIntervalFromScaled (261210167376835033/500000000000000000:ℚ) (3873248901400,3878568650303)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB7T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6268060567322,6281505813727), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6516934937214,6529747641056)⟩,⟨powerIntervalFromScaled (104758157614573149/250000000000000000:ℚ) (2806522370351,2811687416998), powerIntervalFromScaled (459837408048311463/1000000000000000000:ℚ) (3214566454937,3219849910679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4095580945168,4112386103918), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4343216831932,4359863845056)⟩,⟨powerIntervalFromScaled (159005252514573149/250000000000000000:ℚ) (5163037931841,5167979196745), powerIntervalFromScaled (677085370263711463/1000000000000000000:ℚ) (5657166069250,5661831367915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5793536999351,5808061397536), powerIntervalFromScaled (10235612039/12848736000:ℚ) (6091614826749,6105481237316)⟩,⟨powerIntervalFromScaled (115364817708073149/250000000000000000:ℚ) (3231142629931,3236429242478), powerIntervalFromScaled (507289764845411463/1000000000000000000:ℚ) (3710474215667,3715801247249)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6516934937214,6529747641056), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6771062830929,6783184771444)⟩,⟨powerIntervalFromScaled (203848193552966077/500000000000000000:ℚ) (2696302391496,2701421204917), powerIntervalFromScaled (446665125876292897/1000000000000000000:ℚ) (3080941477721,3086194911187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4343216831932,4359863845056), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4598740220966,4615156211748)⟩,⟨powerIntervalFromScaled (312249621537766077/500000000000000000:ℚ) (5026978096986,5031983604427), powerIntervalFromScaled (664036936404492897/1000000000000000000:ℚ) (5498613272942,5503374197529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10235612039/12848736000:ℚ) (6091614826749,6105481237316), powerIntervalFromScaled (5234241551/6424368000:ℚ) (6397803601625,6410924621703)⟩,⟨powerIntervalFromScaled (222461201040016077/500000000000000000:ℚ) (3063397073897,3068645950235), powerIntervalFromScaled (489197136922792897/1000000000000000000:ℚ) (3518754217319,3524076534452)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (5/32:ℚ) (174794457136,178069466054)⟩ ![
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6771062830929,6783184771444), powerIntervalFromScaled (8744993143/10278988800:ℚ) (7030460869073,7041832726814)⟩,⟨powerIntervalFromScaled (393680213877258733/1000000000000000000:ℚ) (2561968660152,2567022276618), powerIntervalFromScaled (26929520048145651/62500000000000000:ℚ) (2923113271509,2928320407064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4598740220966,4615156211748), powerIntervalFromScaled (9230075677/12848736000:ℚ) (4862188434548,4878298122586)⟩,⟨powerIntervalFromScaled (610033674300058733/1000000000000000000:ℚ) (4857787507238,4862865452919), powerIntervalFromScaled (40506536360414401/62500000000000000:ℚ) (5306957318329,5311824987958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/6424368000:ℚ) (6397803601625,6410924621703), powerIntervalFromScaled (713423611/856582400:ℚ) (6712136236515,6724422296367)⟩,⟨powerIntervalFromScaled (425421256921958733/1000000000000000000:ℚ) (2869248215582,2874436759285), powerIntervalFromScaled (29262390231295651/62500000000000000:ℚ) (3300305194350,3305603657415)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (174794457136,178069466054), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (8744993143/10278988800:ℚ) (7030460869073,7041832726814), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7295145436826,7305706806565)⟩,⟨powerIntervalFromScaled (188519301863028237/500000000000000000:ℚ) (2405314724554,2410279386450), powerIntervalFromScaled (412525282210815971/1000000000000000000:ℚ) (2743082384513,2748221601998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/12848736000:ℚ) (4862188434548,4878298122586), powerIntervalFromScaled (157715779/214145600:ℚ) (5133598010907,5149323753758)⟩,⟨powerIntervalFromScaled (296338454503378237/500000000000000000:ℚ) (4657210250517,4662363003847), powerIntervalFromScaled (629352525663315971/1000000000000000000:ℚ) (5084150452165,5089129605535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713423611/856582400:ℚ) (6712136236515,6724422296367), powerIntervalFromScaled (2733556307/3212184000:ℚ) (7034645048891,7046004444371)⟩,⟨powerIntervalFromScaled (201504419972728237/500000000000000000:ℚ) (2651135266547,2656233264646), powerIntervalFromScaled (444357745466615971/1000000000000000000:ℚ) (3057719328388,3062966698833)⟩⟩]))

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB7T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (1/16:ℚ) (23714743834,24381456035)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7295145436826,7305706806565), powerIntervalFromScaled (22983844519/25697472000:ℚ) (7840438568073,7849193465342)⟩,⟨powerIntervalFromScaled (330397384388070289/1000000000000000000:ℚ) (1983327716034,1987976233035), powerIntervalFromScaled (197750584184991827/500000000000000000:ℚ) (2579298361409,2584360950495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5133598010907,5149323753758), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5700443696056,5715159371105)⟩,⟨powerIntervalFromScaled (543800793811770289/1000000000000000000:ℚ) (4106981168407,4112273246918), powerIntervalFromScaled (305827955480941827/500000000000000000:ℚ) (4876670218084,4881740496403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/3212184000:ℚ) (7034645048891,7046004444371), powerIntervalFromScaled (1899994559/2141456000:ℚ) (7704317639448,7713540211542)⟩,⟨powerIntervalFromScaled (343962709768070289/1000000000000000000:ℚ) (2103401248965,2108151872951), powerIntervalFromScaled (210775603581741827/500000000000000000:ℚ) (2831198427394,2836372957337)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (23714743834,24381456035), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (22983844519/25697472000:ℚ) (7840438568073,7849193465342), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (56712846572157817/200000000000000000:ℚ) (1586416053600,1590648185325), powerIntervalFromScaled (171823071596462769/500000000000000000:ℚ) (2100573875165,2105322211249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5700443696056,5715159371105), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (98729648357877817/200000000000000000:ℚ) (3565622651441,3570947486394), powerIntervalFromScaled (278822815197312769/500000000000000000:ℚ) (4260619287714,4265882621997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/2141456000:ℚ) (7704317639448,7713540211542), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (56712846572157817/200000000000000000:ℚ) (1586416053600,1590648185325), powerIntervalFromScaled (178629118027712769/500000000000000000:ℚ) (2223224328675,2228066945168)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB7T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T28Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9604831038752,9606607607193)⟩,⟨powerIntervalFromScaled (1670292392807/10000000000000:ℚ) (732204454009,734979630043), powerIntervalFromScaled (299356382505229711/1000000000000000000:ℚ) (1717120385748,1721503966140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7595635667405,7605223756913)⟩,⟨powerIntervalFromScaled (3671676243087/10000000000000:ℚ) (2313881171008,2318787143933), powerIntervalFromScaled (510107749437029711/1000000000000000000:ℚ) (3740622765485,3745949214637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (1066432811/1070728000:ℚ) (9912756964174,9913155418776)⟩,⟨powerIntervalFromScaled (170468072653/1250000000000:ℚ) (544493252759,546791289402), powerIntervalFromScaled (299356382505229711/1000000000000000000:ℚ) (1717120385748,1721503966140)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9604831038752,9606607607193), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10885126503871,10889381675373)⟩,⟨powerIntervalFromScaled (50870463344584029/1000000000000000000:ℚ) (128933845102,129748197285), powerIntervalFromScaled (55722375390226851/250000000000000000:ℚ) (1116015123343,1119562004688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7595635667405,7605223756913), powerIntervalFromScaled (510724979/535364000:ℚ) (9023867264980,9028119920060)⟩,⟨powerIntervalFromScaled (236996638875884029/1000000000000000000:ℚ) (1220688760222,1224409459478), powerIntervalFromScaled (105952259673901851/250000000000000000:ℚ) (2853377641478,2858560429394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1070728000:ℚ) (9912756964174,9913155418776), powerIntervalFromScaled (429021187/401523000:ℚ) (11545885287890,11553535987768)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (48024227254676851/250000000000000000:ℚ) (898142887945,901280550555)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB7T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10885126503871,10889381675373), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12250162758699,12261625358420)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5418863677364991/31250000000000000:ℚ) (773381504627,776251288608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9023867264980,9028119920060), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10583379431804,10586145113078)⟩,⟨powerIntervalFromScaled (61995747622164967/500000000000000000:ℚ) (473805551421,475901003789), powerIntervalFromScaled (5617649399449683/15625000000000000:ℚ) (2243902634356,2248760165639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11545885287890,11553535987768), powerIntervalFromScaled (3665040559/3212184000:ℚ) (13313555839744,13331126449418)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (75253319194835033/500000000000000000:ℚ) (628852867381,631375329174)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12250162758699,12261625358420), powerIntervalFromScaled (567930197/503872000:ℚ) (12965377788448,12980903554992)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (90221584432163723/1000000000000000000:ℚ) (297773944448,299291966419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10583379431804,10586145113078), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11411167935072,11418111793066)⟩,⟨powerIntervalFromScaled (59397506729535329/500000000000000000:ℚ) (445079856837,447088728178), powerIntervalFromScaled (256899917121663723/1000000000000000000:ℚ) (1373301172846,1377252245102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3665040559/3212184000:ℚ) (13313555839744,13331126449418), powerIntervalFromScaled (7562952181/6424368000:ℚ) (14248470547972,14271737807061)⟩,⟨powerIntervalFromScaled (16117723672336277/1000000000000000000:ℚ) (24053394891,24264198837), powerIntervalFromScaled (83283793970214671/500000000000000000:ℚ) (729250003703,732018264672)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12965377788448,12980903554992), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13331202437371,13348877818440)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (48989552750048101/1000000000000000000:ℚ) (122029413166,122809937064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11411167935072,11418111793066), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11837689587738,11846896199503)⟩,⟨powerIntervalFromScaled (4031381663741389/31250000000000000:ℚ) (502046493336,504224599320), powerIntervalFromScaled (204410538087648101/1000000000000000000:ℚ) (983473943747,986780100873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7562952181/6424368000:ℚ) (14248470547972,14271737807061), powerIntervalFromScaled (614351017/513949440:ℚ) (14728778127218,14755083851705)⟩,⟨powerIntervalFromScaled (79319723202351899/1000000000000000000:ℚ) (246708198324,248033405538), powerIntervalFromScaled (5056704749389861/31250000000000000:ℚ) (699052100859,701748673579)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13331202437371,13348877818440), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22577253522129971/500000000000000000:ℚ) (108329739239,109041425585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11837689587738,11846896199503), powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174)⟩,⟨powerIntervalFromScaled (115458096585862771/1000000000000000000:ℚ) (426935140088,428887945677), powerIntervalFromScaled (97252896003779971/500000000000000000:ℚ) (914643137787,917814265451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (614351017/513949440:ℚ) (14728778127218,14755083851705), powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998)⟩,⟨powerIntervalFromScaled (47301530970220029/500000000000000000:ℚ) (319133284771,320728042051), powerIntervalFromScaled (180832506296537229/1000000000000000000:ℚ) (822257054688,825235019017)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB7T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB7T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14079345823044,14101560930822)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5406891576542379/125000000000000000:ℚ) (101738087286,102415772250)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12716109006751,12730197377612)⟩,⟨powerIntervalFromScaled (4140963908414701/40000000000000000:ℚ) (364035306616,365784760051), powerIntervalFromScaled (23280131573104879/125000000000000000:ℚ) (858429516533,861484816216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998), powerIntervalFromScaled (15824517551/12848736000:ℚ) (15715205242740,15747976500759)⟩,⟨powerIntervalFromScaled (13532623199907621/125000000000000000:ℚ) (388622719856,390453404106), powerIntervalFromScaled (7930152584173299/40000000000000000:ℚ) (940503717572,943726429043)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14079345823044,14101560930822), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14461688111813,14486295082906)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10829000754219781/250000000000000000:ℚ) (101947302083,102626075569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12716109006751,12730197377612), powerIntervalFromScaled (429003239/377904000:ℚ) (13168054297503,13184765181245)⟩,⟨powerIntervalFromScaled (23307144600439343/250000000000000000:ℚ) (312382631072,313953367255), powerIntervalFromScaled (44909921161544781/250000000000000000:ℚ) (814345810585,817306556875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15824517551/12848736000:ℚ) (15715205242740,15747976500759), powerIntervalFromScaled (8028694307/6424368000:ℚ) (16221368549410,16257570152676)⟩,⟨powerIntervalFromScaled (30067484738180219/250000000000000000:ℚ) (453175423040,455208959975), powerIntervalFromScaled (53512979685335657/250000000000000000:ℚ) (1051968154638,1055401741421)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB7T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (37/64:ℚ) (3028359400291,3044999303853)⟩ ![
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14461688111813,14486295082906), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14654931997347,14680765779469)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (24902715314898957/1000000000000000000:ℚ) (45414013557,45769909550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13168054297503,13184765181245), powerIntervalFromScaled (1960339421/1713164800:ℚ) (13397221076412,13415289382590)⟩,⟨powerIntervalFromScaled (6741583803010377/62500000000000000:ℚ) (386549740153,388373665021), powerIntervalFromScaled (154266096745898957/1000000000000000000:ℚ) (651930940418,654511837150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8028694307/6424368000:ℚ) (16221368549410,16257570152676), powerIntervalFromScaled (32347648291/25697472000:ℚ) (16477697082995,16515663962204)⟩,⟨powerIntervalFromScaled (151065328444801043/1000000000000000000:ℚ) (632265856558,634797036575), powerIntervalFromScaled (12635757319577123/62500000000000000:ℚ) (967781105036,971057109547)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3028359400291,3044999303853), powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679)⟩ ![
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14654931997347,14680765779469), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14849559630381,14876640953087)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (26036085955807151/1000000000000000000:ℚ) (48464780273,48839989007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1960339421/1713164800:ℚ) (13397221076412,13415289382590), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13628521126106,13647977917516)⟩,⟨powerIntervalFromScaled (104397269459815779/1000000000000000000:ℚ) (368529411308,370293887604), powerIntervalFromScaled (151807178049307151/1000000000000000000:ℚ) (636806747065,639349485035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32347648291/25697472000:ℚ) (16477697082995,16515663962204), powerIntervalFromScaled (5430086559/4282912000:ℚ) (16736193757329,16775959581977)⟩,⟨powerIntervalFromScaled (156240422608992849/1000000000000000000:ℚ) (664155278274,666766644808), powerIntervalFromScaled (208400896986284221/1000000000000000000:ℚ) (1011645663895,1015005043788)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679), powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640)⟩ ![
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14849559630381,14876640953087), powerIntervalFromScaled (124081079039/102789888000:ℚ) (15045572441868,15073922141629)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (691769844636379/25000000000000000:ℚ) (52973568508,53376812463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13628521126106,13647977917516), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13861957309240,13882833861324)⟩,⟨powerIntervalFromScaled (50677075825152697/500000000000000000:ℚ) (352942538550,354654564236), powerIntervalFromScaled (3744366105323879/25000000000000000:ℚ) (624390008429,626901029618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5430086559/4282912000:ℚ) (16736193757329,16775959581977), powerIntervalFromScaled (32813390417/25697472000:ℚ) (16996861217979,17038459856785)⟩,⟨powerIntervalFromScaled (4024815472733621/25000000000000000:ℚ) (693871037562,696555122756), powerIntervalFromScaled (107104223947897303/500000000000000000:ℚ) (1053092116037,1056527738780)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (15045572441868,15073922141629), powerIntervalFromScaled (1040238779/856582400:ℚ) (15242971855580,15272610875342)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (29809527080681357/1000000000000000000:ℚ) (59059928089,59500137547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13861957309240,13882833861324), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14097532469857,14119860269564)⟩,⟨powerIntervalFromScaled (49369384943419099/500000000000000000:ℚ) (339717558769,341384299493), powerIntervalFromScaled (148171040343481357/1000000000000000000:ℚ) (614648202608,617134089313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32813390417/25697472000:ℚ) (16996861217979,17038459856785), powerIntervalFromScaled (826156537/642436800:ℚ) (17259702094861,17303167614792)⟩,⟨powerIntervalFromScaled (165319350530418643/1000000000000000000:ℚ) (721280503120,724030024228), powerIntervalFromScaled (109795982317980901/500000000000000000:ℚ) (1091977988051,1095482990970)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB7T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949)⟩ ![
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15242971855580,15272610875342), powerIntervalFromScaled (125576227921/102789888000:ℚ) (15441759288187,15472708676931)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (32454915194478781/1000000000000000000:ℚ) (66870507047,67356826244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14097532469857,14119860269564), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14335249433660,14359060178316)⟩,⟨powerIntervalFromScaled (96553842636644619/1000000000000000000:ℚ) (328792145800,330420912998), powerIntervalFromScaled (146998853766778781/1000000000000000000:ℚ) (607557878889,610025331453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826156537/642436800:ℚ) (17259702094861,17303167614792), powerIntervalFromScaled (11093044181/8565824000:ℚ) (17524719002447,17570085667752)⟩,⟨powerIntervalFromScaled (169218108733621219/1000000000000000000:ℚ) (746263814684,749071661744), powerIntervalFromScaled (224548706306955381/1000000000000000000:ℚ) (1128172034932,1131739809731)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (125576227921/102789888000:ℚ) (15441759288187,15472708676931), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15641936149334,15674217061641)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35609531250491453/1000000000000000000:ℚ) (76574693858,77116464148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14335249433660,14359060178316), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14575111008265,14600436604461)⟩,⟨powerIntervalFromScaled (23700506846725143/250000000000000000:ℚ) (320114251836,321712482365), powerIntervalFromScaled (146260516703191453/1000000000000000000:ℚ) (603105167501,605560982176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093044181/8565824000:ℚ) (17524719002447,17570085667752), powerIntervalFromScaled (16756001803/12848736000:ℚ) (17791914539959,17839216811215)⟩,⟨powerIntervalFromScaled (172686440175508547/1000000000000000000:ℚ) (768713196786,771572417971), powerIntervalFromScaled (57268998322124857/250000000000000000:ℚ) (1161553698281,1165177873857)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020)⟩ ![
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15641936149334,15674217061641), powerIntervalFromScaled (42357125601/34263296000:ℚ) (15843503841717,15877137537338)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1963794732593369/50000000000000000:ℚ) (88360450930,88967174048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14575111008265,14600436604461), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14817119983456,14843992545950)⟩,⟨powerIntervalFromScaled (23371480863125453/250000000000000000:ℚ) (313643091352,315218328626), powerIntervalFromScaled (7297920437938369/50000000000000000:ℚ) (601286217340,603737264189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16756001803/12848736000:ℚ) (17791914539959,17839216811215), powerIntervalFromScaled (33744874669/25697472000:ℚ) (18061291291570,18110563824741)⟩,⟨powerIntervalFromScaled (8786097220531631/50000000000000000:ℚ) (788532410772,791436195815), powerIntervalFromScaled (58292801106649547/250000000000000000:ℚ) (1192012660468,1195687084277)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (42357125601/34263296000:ℚ) (15843503841717,15877137537338), powerIntervalFromScaled (31954737811/25697472000:ℚ) (16046463761162,16081471604588)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4345647342320067/100000000000000000:ℚ) (102430623379,103111909146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14817119983456,14843992545950), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15061279131434,15089730982063)⟩,⟨powerIntervalFromScaled (11576009323873547/125000000000000000:ℚ) (309350035737,310909912233), powerIntervalFromScaled (14609485924930067/100000000000000000:ℚ) (602107552250,604560752966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33744874669/25697472000:ℚ) (18061291291570,18110563824741), powerIntervalFromScaled (2831478811/2141456000:ℚ) (18332851826586,18384129472092)⟩,⟨powerIntervalFromScaled (17832227156209933/100000000000000000:ℚ) (805636322505,808577984518), powerIntervalFromScaled (29603971801488953/125000000000000000:ℚ) (1219448480290,1223167198440)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB7T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495)⟩ ![
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (16046463761162,16081471604588), powerIntervalFromScaled (1512547361/1209292800:ℚ) (16250817296691,16287220756737)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9630737279581131/200000000000000000:ℚ) (118999840371,119765343375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15061279131434,15089730982063), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15307591207057,15337654873670)⟩,⟨powerIntervalFromScaled (23042742860421923/250000000000000000:ℚ) (307219387240,308771608113), powerIntervalFromScaled (29334429874141131/200000000000000000:ℚ) (605586338542,608048644024)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/2141456000:ℚ) (18332851826586,18384129472092), powerIntervalFromScaled (6842123359/5139494400:ℚ) (18606598699644,18659916501436)⟩,⟨powerIntervalFromScaled (36097024028898869/200000000000000000:ℚ) (819950568841,822923524780), powerIntervalFromScaled (60013797833728077/250000000000000000:ℚ) (1243770298832,1247527535071)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (1512547361/1209292800:ℚ) (16250817296691,16287220756737), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16456565830605,16494386479984)⟩,⟨powerIntervalFromScaled (94695134748549/62500000000000000:ℚ) (760527229,771036632), powerIntervalFromScaled (26684952634205341/500000000000000000:ℚ) (138292010922,139151360153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15307591207057,15337654873670), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15556058948081,15587767163476)⟩,⟨powerIntervalFromScaled (5761065862923549/62500000000000000:ℚ) (307249003695,308801331129), powerIntervalFromScaled (73846257115905341/500000000000000000:ℚ) (611750558977,614228926511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6842123359/5139494400:ℚ) (18606598699644,18659916501436), powerIntervalFromScaled (17221743929/12848736000:ℚ) (18882534450885,18937927645540)⟩,⟨powerIntervalFromScaled (91104117513444659/500000000000000000:ℚ) (831411310216,834409060179), powerIntervalFromScaled (15177437149976451/62500000000000000:ℚ) (1264896606755,1268686740476)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262)⟩ ![
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16456565830605,16494386479984), powerIntervalFromScaled (130061674567/102789888000:ℚ) (16663710738544,16702970253460)⟩,⟨powerIntervalFromScaled (50710120523541/8000000000000000:ℚ) (6153236044,6219420357), powerIntervalFromScaled (29553728252258239/500000000000000000:ℚ) (160538352531,161501077165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15556058948081,15587767163476), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15806685075388,15840070776269)⟩,⟨powerIntervalFromScaled (741029702276341/8000000000000000:ℚ) (309450750892,311010988738), powerIntervalFromScaled (74579072378458239/500000000000000000:ℚ) (620639091241,623140461119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17221743929/12848736000:ℚ) (18882534450885,18937927645540), powerIntervalFromScaled (11558786307/8565824000:ℚ) (19160661606141,19218165621957)⟩,⟨powerIntervalFromScaled (91744702761741761/500000000000000000:ℚ) (839965059998,842981165554), powerIntervalFromScaled (1961446174274059/8000000000000000:ℚ) (1282755066216,1286572609577)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (130061674567/102789888000:ℚ) (16663710738544,16702970253460), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16872253389567,16912973549300)⟩,⟨powerIntervalFromScaled (11687799756487839/1000000000000000000:ℚ) (15041357399,15183491274), powerIntervalFromScaled (4085538947390047/62500000000000000:ℚ) (185975866133,187051319831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15806685075388,15840070776269), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16059472293218,16094568619164)⟩,⟨powerIntervalFromScaled (93528292770087839/1000000000000000000:ℚ) (313850767131,315426745306), powerIntervalFromScaled (9441949342115047/62500000000000000:ℚ) (632301691954,634832963369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11558786307/8565824000:ℚ) (19160661606141,19218165621957), powerIntervalFromScaled (1090913437/803046000:ℚ) (19440982677109,19500633133219)⟩,⟨powerIntervalFromScaled (11520403975091203/62500000000000000:ℚ) (845568583956,848596645619), powerIntervalFromScaled (247078158635412161/1000000000000000000:ℚ) (1297282382164,1301121956426)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB7T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245)⟩ ![
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16872253389567,16912973549300), powerIntervalFromScaled (43852274483/34263296000:ℚ) (17082195146215,17124397832716)⟩,⟨powerIntervalFromScaled (17564668245541579/1000000000000000000:ℚ) (27272080493,27506093820), powerIntervalFromScaled (14431129311500481/200000000000000000:ℚ) (214846169030,216043454397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16059472293218,16094568619164), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16314423289387,16351263581830)⟩,⟨powerIntervalFromScaled (94878093334141579/1000000000000000000:ℚ) (320489533602,322089091713), powerIntervalFromScaled (30686751238480481/200000000000000000:ℚ) (646798890059,649366896138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19440982677109,19500633133219), powerIntervalFromScaled (35142101047/25697472000:ℚ) (19723500161525,19785332867013)⟩,⟨powerIntervalFromScaled (36943456439339519/200000000000000000:ℚ) (848188865345,851222499342), powerIntervalFromScaled (248528835184158421/1000000000000000000:ℚ) (1308424219125,1312280530264)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (43852274483/34263296000:ℚ) (17082195146215,17124397832716), powerIntervalFromScaled (13230439789/10278988800:ℚ) (17293537364582,17337244562071)⟩,⟨powerIntervalFromScaled (5992942113171621/250000000000000000:ℚ) (42955430966,43295546648), powerIntervalFromScaled (79470727902607327/1000000000000000000:ℚ) (247394607029,248722501336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16314423289387,16351263581830), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16571540735512,16610158536729)⟩,⟨powerIntervalFromScaled (24170092746721621/250000000000000000:ℚ) (329421753931,331052723612), powerIntervalFromScaled (156247913585407327/1000000000000000000:ℚ) (664201796053,666813277908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35142101047/25697472000:ℚ) (19723500161525,19785332867013), powerIntervalFromScaled (1179165737/856582400:ℚ) (20008216543334,20072267496365)⟩,⟨powerIntervalFromScaled (184659773628392673/1000000000000000000:ℚ) (847803133083,850835947513), powerIntervalFromScaled (62382631244178379/250000000000000000:ℚ) (1316135160641,1320002974308)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (13230439789/10278988800:ℚ) (17293537364582,17337244562071), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17720428579009,17767211158217)⟩,⟨powerIntervalFromScaled (9341858952627539/1000000000000000000:ℚ) (10842991440,10950637671), powerIntervalFromScaled (23393616101724007/200000000000000000:ℚ) (435116265460,437094485871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16571540735512,16610158536729), powerIntervalFromScaled (548302621/428291200:ℚ) (17092285584348,17134559828364)⟩,⟨powerIntervalFromScaled (72606991937927539/1000000000000000000:ℚ) (216812201159,218017568907), powerIntervalFromScaled (37833548683124007/200000000000000000:ℚ) (878206993190,881303635580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/856582400:ℚ) (20008216543334,20072267496365), powerIntervalFromScaled (527069327/377904000:ℚ) (20584255866946,20652852061597)⟩,⟨powerIntervalFromScaled (30899967473315993/200000000000000000:ℚ) (653374439048,655958950970), powerIntervalFromScaled (279222231385372461/1000000000000000000:ℚ) (1551055755954,1555244285367)⟩⟩])

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB7T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17720428579009,17767211158217), powerIntervalFromScaled (67647347827/51394944000:ℚ) (18152937755153,18202884870284)⟩,⟨powerIntervalFromScaled (4908543096978153/200000000000000000:ℚ) (44458158168,44807942669), powerIntervalFromScaled (135609501816411781/1000000000000000000:ℚ) (540037373779,542323052935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17092285584348,17134559828364), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17621727896600,17667795138014)⟩,⟨powerIntervalFromScaled (15610337742378153/200000000000000000:ℚ) (240968016233,242270642919), powerIntervalFromScaled (198423801282511781/1000000000000000000:ℚ) (941681972211,944907009157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527069327/377904000:ℚ) (20584255866946,20652852061597), powerIntervalFromScaled (18153228181/12848736000:ℚ) (21169120249934,21242407926507)⟩,⟨powerIntervalFromScaled (150773226977288219/1000000000000000000:ℚ) (630480707047,633007330378), powerIntervalFromScaled (55881918027481847/200000000000000000:ℚ) (1552576366724,1556766795027)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (67647347827/51394944000:ℚ) (18152937755153,18202884870284), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18591075516327,18644277125621)⟩,⟨powerIntervalFromScaled (41900623688319333/1000000000000000000:ℚ) (97117848592,97771333097), powerIntervalFromScaled (156405470556466567/1000000000000000000:ℚ) (665180438045,667794344926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17621727896600,17667795138014), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18159888483137,18209886848244)⟩,⟨powerIntervalFromScaled (85339651426019333/1000000000000000000:ℚ) (274532433275,275964422466), powerIntervalFromScaled (209526456411766567/1000000000000000000:ℚ) (1019637312856,1023011582304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18153228181/12848736000:ℚ) (21169120249934,21242407926507), powerIntervalFromScaled (1532174937/1070728000:ℚ) (21762829083980,21840955965052)⟩,⟨powerIntervalFromScaled (145212778921633433/1000000000000000000:ℚ) (596804309042,599243573809), powerIntervalFromScaled (277767260254780667/1000000000000000000:ℚ) (1539263169085,1543436898807)⟩⟩])

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB7T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18591075516327,18644277125621), powerIntervalFromScaled (23047498903/17131648000:ℚ) (19034852388839,19091399248484)⟩,⟨powerIntervalFromScaled (959891500765133/15625000000000000:ℚ) (169848643816,170853262559), powerIntervalFromScaled (22421471663210141/125000000000000000:ℚ) (812572242344,815529113383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18159888483137,18209886848244), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18706787915074,18760857086847)⟩,⟨powerIntervalFromScaled (2952727256645891/31250000000000000:ℚ) (318562839548,320155575075), powerIntervalFromScaled (27811309578085141/125000000000000000:ℚ) (1113097691007,1116639529829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1532174937/1070728000:ℚ) (21762829083980,21840955965052), powerIntervalFromScaled (18618970307/12848736000:ℚ) (22365401555378,22448516832745)⟩,⟨powerIntervalFromScaled (17225447932452359/125000000000000000:ℚ) (552848796914,555169863681), powerIntervalFromScaled (8571209449285359/31250000000000000:ℚ) (1511104260220,1515242119159)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (23047498903/17131648000:ℚ) (19034852388839,19091399248484), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19484278803930,19544262462078)⟩,⟨powerIntervalFromScaled (649663579755509/7812500000000000:ℚ) (264335723367,265729079092), powerIntervalFromScaled (40904742777289283/200000000000000000:ℚ) (984269494826,987577170826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18706787915074,18760857086847), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19262446529774,19320727733190)⟩,⟨powerIntervalFromScaled (824300086699259/7812500000000000:ℚ) (374283765754,376067361626), powerIntervalFromScaled (47466032252589283/200000000000000000:ℚ) (1223199074195,1226923777604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18618970307/12848736000:ℚ) (22365401555378,22448516832745), powerIntervalFromScaled (1885184137/1284873600:ℚ) (22976856649764,23065110971668)⟩,⟨powerIntervalFromScaled (25706240553490717/200000000000000000:ℚ) (499359645828,501529989470), powerIntervalFromScaled (4201998636723357/15625000000000000:ℚ) (1468233988334,1472315771370)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19484278803930,19544262462078), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (60650817448335063/1000000000000000000:ℚ) (166698577186,167689106501), powerIntervalFromScaled (153476059803612769/500000000000000000:ℚ) (1781138364634,1785590792928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19262446529774,19320727733190), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (60650817448335063/1000000000000000000:ℚ) (166698577186,167689106501), powerIntervalFromScaled (164567673511412769/500000000000000000:ℚ) (1972270470437,1976909064692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1885184137/1284873600:ℚ) (22976856649764,23065110971668), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24226489674022,24325479793212)⟩,⟨powerIntervalFromScaled (21152832488087231/500000000000000000:ℚ) (98492339812,99153056538), powerIntervalFromScaled (325171505787364937/1000000000000000000:ℚ) (1937668702672,1942275662946)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T28Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T28Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T28Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T28Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T28Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T28Pack4Fast.wy smallRowParametersB7T28Pack4Fast.wz smallRowParametersB7T28Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB7T29Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(747574441/1606092000:ℚ)],![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(9264816273129/8000000000000:ℚ),(5817056273129/8000000000000:ℚ),(-123949/250000:ℚ)⟩

private def firstL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1822845858075,1837134703460), powerIntervalFromScaled (85987307/1606092000:ℚ) (16923390073,17426121011)⟩,⟨powerIntervalFromScaled (846169503537231/500000000000000000:ℚ) (893907541,906048184), powerIntervalFromScaled (42501985394977299/40000000000000000:ℚ) (10925366823320,10926768123600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (18788821/107072800:ℚ) (225112911365,229064717717)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36786370316629299/40000000000000000:ℚ) (8848408648842,8849975337982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1822845858075,1837134703460), powerIntervalFromScaled (3978399/1070728000:ℚ) (50427054,53328986)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (42501985394977299/40000000000000000:ℚ) (10925366823320,10926768123600)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (16923390073,17426121011), powerIntervalFromScaled (477677323/3212184000:ℚ) (156923713653,159942999092)⟩,⟨powerIntervalFromScaled (430555474654720029/500000000000000000:ℚ) (8037711885799,8040252968291), powerIntervalFromScaled (537258302774485033/500000000000000000:ℚ) (11105320112351,11107007445646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (225112911365,229064717717), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1197398458068,1209113186070)⟩,⟨powerIntervalFromScaled (378096965305820029/500000000000000000:ℚ) (6648195476732,6652124019393), powerIntervalFromScaled (525131351155685033/500000000000000000:ℚ) (10741566990601,10742680585596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (50427054,53328986), powerIntervalFromScaled (1507084079/6424368000:ℚ) (423905856246,430096933027)⟩,⟨powerIntervalFromScaled (417047777957970029/500000000000000000:ℚ) (7672020023892,7674962626071), powerIntervalFromScaled (536384475371235033/500000000000000000:ℚ) (11078982151666,11080627355123)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (156923713653,159942999092), powerIntervalFromScaled (1605006583/6424368000:ℚ) (486260697892,493051977502)⟩,⟨powerIntervalFromScaled (255675549203423149/250000000000000000:ℚ) (10332877811766,10333368154275), powerIntervalFromScaled (1099878997752815971/1000000000000000000:ℚ) (11489746951405,11492059419071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1197398458068,1209113186070), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2008295640720,2023138822238)⟩,⟨powerIntervalFromScaled (217423378085023149/250000000000000000:ℚ) (8155008181034,8157415327523), powerIntervalFromScaled (995831523311315971/1000000000000000000:ℚ) (9939164194707,9939251959371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (423905856246,430096933027), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1014230337240,1024933299359)⟩,⟨powerIntervalFromScaled (242378516156998149/250000000000000000:ℚ) (9557798112439,9558423660902), powerIntervalFromScaled (1073180783493515971/1000000000000000000:ℚ) (11085186889127,11086842009422)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (486260697892,493051977502), powerIntervalFromScaled (18788821/53536400:ℚ) (1020107158633,1030844816838)⟩,⟨powerIntervalFromScaled (1012232249238470289/1000000000000000000:ℚ) (10178933234578,10179194845087), powerIntervalFromScaled (539531965105512769/500000000000000000:ℚ) (11173942457400,11175739983359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2008295640720,2023138822238), powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810)⟩,⟨powerIntervalFromScaled (808704791041270289/1000000000000000000:ℚ) (7333257513068,7336549603896), powerIntervalFromScaled (463430217964112769/500000000000000000:ℚ) (8949805169850,8951242223660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1014230337240,1024933299359), powerIntervalFromScaled (747574441/1606092000:ℚ) (1887935602613,1902428468325)⟩,⟨powerIntervalFromScaled (925073884089770289/1000000000000000000:ℚ) (8924615562728,8926084977145), powerIntervalFromScaled (513133483138112769/500000000000000000:ℚ) (10385457865288,10386027096757)⟩⟩])))

private theorem firstLChecked : firstL.check smallRowParametersB7T29Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1020107158633,1030844816838), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1771591262861,1785711944015)⟩,⟨powerIntervalFromScaled (1898237611197/2000000000000:ℚ) (9265507931519,9266530811405), powerIntervalFromScaled (1038052553214429711/1000000000000000000:ℚ) (10559890276682,10560723975557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810), powerIntervalFromScaled (51477517/75580800:ℚ) (4329017201949,4345675068711)⟩,⟨powerIntervalFromScaled (6931224931289/10000000000000:ℚ) (5853970673152,5858508355315), powerIntervalFromScaled (835117147756529711/1000000000000000000:ℚ) (7685750746143,7688678720293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1887935602613,1902428468325), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3060118678684,3076785842535)⟩,⟨powerIntervalFromScaled (1640022831493/2000000000000:ℚ) (7483513835447,7486653643653), powerIntervalFromScaled (951269708816429711/1000000000000000000:ℚ) (9296197845754,9297179625515)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1771591262861,1785711944015), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2750956169418,2767291102412)⟩,⟨powerIntervalFromScaled (863079520640684029/1000000000000000000:ℚ) (8064568583889,8067079216876), powerIntervalFromScaled (251553369787501851/250000000000000000:ℚ) (10090766012643,10090898142159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4329017201949,4345675068711), powerIntervalFromScaled (837540147/1070728000:ℚ) (5853986457722,5868382977870)⟩,⟨powerIntervalFromScaled (552970333094884029/1000000000000000000:ℚ) (4208537949321,4213811940298), powerIntervalFromScaled (187617721310301851/250000000000000000:ℚ) (6574822138494,6578812973713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3060118678684,3076785842535), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4543008523946,4559480579648)⟩,⟨powerIntervalFromScaled (683860572917084029/1000000000000000000:ℚ) (5740051022152,5744663762006), powerIntervalFromScaled (219340184391926851/250000000000000000:ℚ) (8260246968112,8262531870094)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2750956169418,2767291102412), powerIntervalFromScaled (1401204777/2141456000:ℚ) (3966683495806,3983544056728)⟩,⟨powerIntervalFromScaled (392125800439664967/500000000000000000:ℚ) (7011603606988,7015206607622), powerIntervalFromScaled (3854768246566327/3906250000000000:ℚ) (9808058519224,9808333589654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5853986457722,5868382977870), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7630577579553,7640048923571)⟩,⟨powerIntervalFromScaled (209300557097514967/500000000000000000:ℚ) (2802301380758,2807464773848), powerIntervalFromScaled (2642647040197577/3906250000000000:ℚ) (5650238013193,5654907625884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4543008523946,4559480579648), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6346957389747,6360206922105)⟩,⟨powerIntervalFromScaled (273292657170814967/500000000000000000:ℚ) (4137738202223,4143025182317), powerIntervalFromScaled (3154747795578827/3906250000000000:ℚ) (7318831670799,7322138149285)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (3966683495806,3983544056728), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5426053669698,5441292195743)⟩,⟨powerIntervalFromScaled (358238486595685329/500000000000000000:ℚ) (6144338839574,6148670850304), powerIntervalFromScaled (490803200600379971/500000000000000000:ℚ) (9732443464240,9732825413761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7630577579553,7640048923571), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9664369250885,9665882829291)⟩,⟨powerIntervalFromScaled (147008954918285329/500000000000000000:ℚ) (1672571711102,1676905348983), powerIntervalFromScaled (307608496413029971/500000000000000000:ℚ) (4918201878776,4923254921545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6346957389747,6360206922105), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8480982904648,8487395034144)⟩,⟨powerIntervalFromScaled (205933344675635329/500000000000000000:ℚ) (2736687319048,2741823815788), powerIntervalFromScaled (371789505903329971/500000000000000000:ℚ) (6486805349604,6490869346309)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB7T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5426053669698,5441292195743), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6249133907932,6262625430759)⟩,⟨powerIntervalFromScaled (30011251695826701/40000000000000000:ℚ) (6572395828140,6576388703101), powerIntervalFromScaled (227161304587869781/250000000000000000:ℚ) (8694031969348,8695792797727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9664369250885,9665882829291), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10775608317484,10779318347345)⟩,⟨powerIntervalFromScaled (11944480029482701/40000000000000000:ℚ) (1710886505346,1715263198837), powerIntervalFromScaled (121203415058194781/250000000000000000:ℚ) (3472789540202,3478108510672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8480982904648,8487395034144), powerIntervalFromScaled (25310114221/25697472000:ℚ) (9674311650425,9675781148126)⟩,⟨powerIntervalFromScaled (16358628826358701/40000000000000000:ℚ) (2708574474697,2713698753707), powerIntervalFromScaled (150788073714119781/250000000000000000:ℚ) (4777946286832,4783055473718)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6249133907932,6262625430759), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7135469780599,7146525451332)⟩,⟨powerIntervalFromScaled (45921358373372877/62500000000000000:ℚ) (6374492795130,6378647637765), powerIntervalFromScaled (909453380474281357/1000000000000000000:ℚ) (8705330289741,8707077043224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10775608317484,10779318347345), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11950619133776,11960436880291)⟩,⟨powerIntervalFromScaled (15834411942379127/62500000000000000:ℚ) (1345672562139,1349583834775), powerIntervalFromScaled (456805939519081357/1000000000000000000:ℚ) (3183655692264,3188932930349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/25697472000:ℚ) (9674311650425,9675781148126), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10948526631062,10953099720858)⟩,⟨powerIntervalFromScaled (22130269188835377/62500000000000000:ℚ) (2194430035460,2199251418774), powerIntervalFromScaled (566935606224981357/1000000000000000000:ℚ) (4364704124284,4369943412440)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7135469780599,7146525451332), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8085758196072,8093643086626)⟩,⟨powerIntervalFromScaled (723095551805644619/1000000000000000000:ℚ) (6227430811542,6231700273547), powerIntervalFromScaled (91425987953500067/100000000000000000:ℚ) (8772621949791,8774284436562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11950619133776,11960436880291), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13191446940577,13208295543950)⟩,⟨powerIntervalFromScaled (211630306073244619/1000000000000000000:ℚ) (1034628046875,1038030001777), powerIntervalFromScaled (43274494421730067/100000000000000000:ℚ) (2941690519758,2946903732790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10948526631062,10953099720858), powerIntervalFromScaled (28276541591/25697472000:ℚ) (12306452528016,12318228039588)⟩,⟨powerIntervalFromScaled (300637056509444619/1000000000000000000:ℚ) (1727862206594,1732257577199), powerIntervalFromScaled (53295419448870067/100000000000000000:ℚ) (3987865686590,3993174342741)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8085758196072,8093643086626), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9100663073133,9104597990642)⟩,⟨powerIntervalFromScaled (178869164936121923/250000000000000000:ℚ) (6131811213334,6136152514007), powerIntervalFromScaled (57697742337840047/62500000000000000:ℚ) (8897710080784,8899213946664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13191446940577,13208295543950), powerIntervalFromScaled (762384863/642436800:ℚ) (14498603216449,14523443623089)⟩,⟨powerIntervalFromScaled (43398024124946923/250000000000000000:ℚ) (774609679773,777482235897), powerIntervalFromScaled (25787187684683797/62500000000000000:ℚ) (2743759662148,2748899166513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28276541591/25697472000:ℚ) (12306452528016,12318228039588), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13750342953248,13770538373038)⟩,⟨powerIntervalFromScaled (62220655376221923/250000000000000000:ℚ) (1311146009940,1315006388716), powerIntervalFromScaled (31318402763190047/62500000000000000:ℚ) (3644464156579,3649791221639)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9100663073133,9104597990642), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10179981757497,10180818620461)⟩,⟨powerIntervalFromScaled (711922589471041579/1000000000000000000:ℚ) (6087366405261,6091740365191), powerIntervalFromScaled (187251101930704007/200000000000000000:ℚ) (9082639482056,9083904198137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14498603216449,14523443623089), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15872580872471,15906410698542)⟩,⟨powerIntervalFromScaled (139363381662941579/1000000000000000000:ℚ) (562014012959,564360130883), powerIntervalFromScaled (79292299064384007/200000000000000000:ℚ) (2588452453161,2593519713753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13750342953248,13770538373038), powerIntervalFromScaled (10414322987/8565824000:ℚ) (15280948566920,15310836997494)⟩,⟨powerIntervalFromScaled (198920751767741579/1000000000000000000:ℚ) (945129228498,948361056896), powerIntervalFromScaled (94257504328404007/200000000000000000:ℚ) (3332164758012,3337467971581)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10179981757497,10180818620461), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11320360579914,11326832136782)⟩,⟨powerIntervalFromScaled (142429597767018153/200000000000000000:ℚ) (6090182067547,6094553972337), powerIntervalFromScaled (953701070322066567/1000000000000000000:ℚ) (9330927969208,9331863061599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15872580872471,15906410698542), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17313855676742,17357708150955)⟩,⟨powerIntervalFromScaled (21812077483558153/200000000000000000:ℚ) (392821838737,394666165982), powerIntervalFromScaled (384441158824666567/1000000000000000000:ℚ) (2474612718342,2479618497450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10414322987/8565824000:ℚ) (15280948566920,15310836997494), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16898989570099,16939897859797)⟩,⟨powerIntervalFromScaled (30168283306718153/200000000000000000:ℚ) (630897298366,633424985723), powerIntervalFromScaled (443604389379766567/1000000000000000000:ℚ) (3050149344491,3055394683428)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB7T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11320360579914,11326832136782), powerIntervalFromScaled (27858540253/25697472000:ℚ) (11915093696003,11924718656148)⟩,⟨powerIntervalFromScaled (12157829926290133/15625000000000000:ℚ) (6931420242829,6935097464012), powerIntervalFromScaled (113305408368372641/125000000000000000:ℚ) (8663271605056,8665070645579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17313855676742,17357708150955), powerIntervalFromScaled (2249576947/1713164800:ℚ) (18059873813018,18109135929483)⟩,⟨powerIntervalFromScaled (4989355873408391/31250000000000000:ℚ) (685492909610,688156682706), powerIntervalFromScaled (38386719658022641/125000000000000000:ℚ) (1782339111473,1786792798879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16898989570099,16939897859797), powerIntervalFromScaled (22311859659/17131648000:ℚ) (17741015723620,17787947831230)⟩,⟨powerIntervalFromScaled (749133585056127/3906250000000000:ℚ) (895966903096,899100119841), powerIntervalFromScaled (43572545991060141/125000000000000000:ℚ) (2144779314615,2149562795732)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (27858540253/25697472000:ℚ) (11915093696003,11924718656148), powerIntervalFromScaled (950273073/856582400:ℚ) (12526277537108,12539286422008)⟩,⟨powerIntervalFromScaled (12244602222120393/15625000000000000:ℚ) (7003807060459,7007417336279), powerIntervalFromScaled (183299916634009283/200000000000000000:ℚ) (8804033892676,8805656787758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (18059873813018,18109135929483), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18822887516600,18877830493790)⟩,⟨powerIntervalFromScaled (1170313554980509/7812500000000000:ℚ) (624545253597,627056673534), powerIntervalFromScaled (60404314293709283/200000000000000000:ℚ) (1739498749910,1743906783630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22311859659/17131648000:ℚ) (17741015723620,17787947831230), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18605158304228,18658465321993)⟩,⟨powerIntervalFromScaled (5366770381787661/31250000000000000:ℚ) (762544676290,765389877105), powerIntervalFromScaled (66781476081669283/200000000000000000:ℚ) (2014182591225,2018858326694)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12526277537108,12539286422008), powerIntervalFromScaled (29157844127/25697472000:ℚ) (13153976702008,13170604799470)⟩,⟨powerIntervalFromScaled (790315993586835063/1000000000000000000:ℚ) (7090948837151,7094477088022), powerIntervalFromScaled (927676270519870689/1000000000000000000:ℚ) (8961315530702,8962737763249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18822887516600,18877830493790), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19602951976389,19663851217334)⟩,⟨powerIntervalFromScaled (140991351800435063/1000000000000000000:ℚ) (571630343085,574002512096), powerIntervalFromScaled (298015272570670689/1000000000000000000:ℚ) (1705894328957,1710265483602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18605158304228,18658465321993), powerIntervalFromScaled (69902006347/51394944000:ℚ) (19491499874064,19551539148240)⟩,⟨powerIntervalFromScaled (152222558709835063/1000000000000000000:ℚ) (639353781044,641902981407), powerIntervalFromScaled (319788193807870689/1000000000000000000:ℚ) (1890986502228,1895549362974)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (29157844127/25697472000:ℚ) (13153976702008,13170604799470), powerIntervalFromScaled (232871063/200761500:ℚ) (13798254578791,13818741869136)⟩,⟨powerIntervalFromScaled (798095699110942177/1000000000000000000:ℚ) (7193148265658,7196578346867), powerIntervalFromScaled (469991164899712769/500000000000000000:ℚ) (9135502689675,9136698038345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19602951976389,19663851217334), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (133244229939042177/1000000000000000000:ℚ) (526332978283,528580314747), powerIntervalFromScaled (147542401180662769/500000000000000000:ℚ) (1681445189299,1685788910690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69902006347/51394944000:ℚ) (19491499874064,19551539148240), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (133244229939042177/1000000000000000000:ℚ) (526332978283,528580314747), powerIntervalFromScaled (153115006296912769/500000000000000000:ℚ) (1775020603176,1779466598114)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB7T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T29Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T29Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1822845858075,1837134703460), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3696741251512,3713654829207)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (27862063148837299/40000000000000000:ℚ) (5896326459455,5900835413939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (33544415080445299/40000000000000000:ℚ) (7732760023168,7735637647848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1822845858075,1837134703460), powerIntervalFromScaled (739617643/1070728000:ℚ) (4464113865599,4480659921300)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (27862063148837299/40000000000000000:ℚ) (5896326459455,5900835413939)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB7T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3696741251512,3713654829207), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4277699259535,4294394566556)⟩,⟨powerIntervalFromScaled (223832896281520029/500000000000000000:ℚ) (3091029694558,3096285682886), powerIntervalFromScaled (312549841041564671/500000000000000000:ℚ) (5034040291721,5039042594480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3183136299385,3199894911148)⟩,⟨powerIntervalFromScaled (278557879051920029/500000000000000000:ℚ) (4254706530422,4259971121112), powerIntervalFromScaled (377703248376664671/500000000000000000:ℚ) (6638084805877,6642022002149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4464113865599,4480659921300), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5324757234887,5340172890752)⟩,⟨powerIntervalFromScaled (171543980071720029/500000000000000000:ℚ) (2095591458536,2100335749444), powerIntervalFromScaled (274181210337214671/500000000000000000:ℚ) (4157405424716,4162688971150)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4277699259535,4294394566556), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4585451678340,4601881319542)⟩,⟨powerIntervalFromScaled (2083107734308673/3906250000000000:ℚ) (3991379160802,3996687400910), powerIntervalFromScaled (610597181885779289/1000000000000000000:ℚ) (4864344072832,4869419368218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3183136299385,3199894911148), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3623818235975,3640730889911)⟩,⟨powerIntervalFromScaled (19668456967066259/31250000000000000:ℚ) (5084600049783,5089578992209), powerIntervalFromScaled (720053477900779289/1000000000000000000:ℚ) (6189195819868,6193494264255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5324757234887,5340172890752), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5786004693224,5800544823977)⟩,⟨powerIntervalFromScaled (12919038423110009/31250000000000000:ℚ) (2751673083153,2756815921543), powerIntervalFromScaled (505891384350579289/1000000000000000000:ℚ) (3695542072843,3700869261812)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4585451678340,4601881319542), powerIntervalFromScaled (18252371149/25697472000:ℚ) (4743675576235,4759931367146)⟩,⟨powerIntervalFromScaled (561328945349878597/1000000000000000000:ℚ) (4301792285257,4307046542417), powerIntervalFromScaled (598152499394264339/1000000000000000000:ℚ) (4720198611902,4725329194061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3623818235975,3640730889911), powerIntervalFromScaled (331943657/513949440:ℚ) (3855794415992,3872687290811)⟩,⟨powerIntervalFromScaled (650053352983378597/1000000000000000000:ℚ) (5330284459265,5335139664516), powerIntervalFromScaled (694315843630764339/1000000000000000000:ℚ) (5868699911763,5873227653963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5786004693224,5800544823977), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6024422857583,6038443537746)⟩,⟨powerIntervalFromScaled (433477728289878597/1000000000000000000:ℚ) (2948970159579,2954185707747), powerIntervalFromScaled (478097197905864339/1000000000000000000:ℚ) (3402732510575,3408044682650)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (18252371149/25697472000:ℚ) (4743675576235,4759931367146), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984)⟩,⟨powerIntervalFromScaled (563705114257224383/1000000000000000000:ℚ) (4328419878039,4333667960875), powerIntervalFromScaled (299203217912185033/500000000000000000:ℚ) (4723126236357,4728255758331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3855794415992,3872687290811), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4095580945168,4112386103918)⟩,⟨powerIntervalFromScaled (644552775063824383/1000000000000000000:ℚ) (5264524677261,5269414639215), powerIntervalFromScaled (343597275924335033/500000000000000000:ℚ) (5780976873309,5785563021500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6024422857583,6038443537746), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6268060567322,6281505813727)⟩,⟨powerIntervalFromScaled (427640804082924383/1000000000000000000:ℚ) (2891142669682,2896338945423), powerIntervalFromScaled (235165853844785033/500000000000000000:ℚ) (3322297184925,3327598974488)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5068859442185,5084682869537)⟩,⟨powerIntervalFromScaled (140884776902548149/250000000000000000:ℚ) (4326557906912,4331806429219), powerIntervalFromScaled (596162582883611463/1000000000000000000:ℚ) (4697276770414,4702415562381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4095580945168,4112386103918), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4343216831932,4359863845056)⟩,⟨powerIntervalFromScaled (159005252514573149/250000000000000000:ℚ) (5163037931841,5167979196745), powerIntervalFromScaled (677085370263711463/1000000000000000000:ℚ) (5657166069250,5661831367915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6268060567322,6281505813727), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6516934937214,6529747641056)⟩,⟨powerIntervalFromScaled (104758157614573149/250000000000000000:ℚ) (2806522370351,2811687416998), powerIntervalFromScaled (459837408048311463/1000000000000000000:ℚ) (3214566454937,3219849910679)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5068859442185,5084682869537), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5235835381939,5251399261017)⟩,⟨powerIntervalFromScaled (280437469074316077/500000000000000000:ℚ) (4296710535047,4301965943497), powerIntervalFromScaled (591472675379192897/1000000000000000000:ℚ) (4643393221458,4648550673988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4343216831932,4359863845056), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4598740220966,4615156211748)⟩,⟨powerIntervalFromScaled (312249621537766077/500000000000000000:ℚ) (5026978096986,5031983604427), powerIntervalFromScaled (664036936404492897/1000000000000000000:ℚ) (5498613272942,5503374197529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6516934937214,6529747641056), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6771062830929,6783184771444)⟩,⟨powerIntervalFromScaled (203848193552966077/500000000000000000:ℚ) (2696302391496,2701421204917), powerIntervalFromScaled (446665125876292897/1000000000000000000:ℚ) (3080941477721,3086194911187)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5235835381939,5251399261017), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5578594473441,5593549974570)⟩,⟨powerIntervalFromScaled (538508489101658733/1000000000000000000:ℚ) (4048723839305,4054024659310), powerIntervalFromScaled (591987830924215971/1000000000000000000:ℚ) (4649302382392,4654457832473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4598740220966,4615156211748), powerIntervalFromScaled (157715779/214145600:ℚ) (5133598010907,5149323753758)⟩,⟨powerIntervalFromScaled (582931111182858733/1000000000000000000:ℚ) (4545762517046,4550951468807), powerIntervalFromScaled (655697347021515971/1000000000000000000:ℚ) (5398025843472,5402844017884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6771062830929,6783184771444), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7295145436826,7305706806565)⟩,⟨powerIntervalFromScaled (367292805902158733/1000000000000000000:ℚ) (2315033697164,2319940441998), powerIntervalFromScaled (438465086025215971/1000000000000000000:ℚ) (2998666118706,3003896916553)⟩⟩])

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB7T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (1/16:ℚ) (23714743834,24381456035)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5578594473441,5593549974570), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5933147690004,5947372431950)⟩,⟨powerIntervalFromScaled (520579487727270289/1000000000000000000:ℚ) (3853327513732,3858648694052), powerIntervalFromScaled (283578132354241827/500000000000000000:ℚ) (4367186000837,4372424671441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5133598010907,5149323753758), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5700443696056,5715159371105)⟩,⟨powerIntervalFromScaled (543800793811770289/1000000000000000000:ℚ) (4106981168407,4112273246918), powerIntervalFromScaled (305827955480941827/500000000000000000:ℚ) (4876670218084,4881740496403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7295145436826,7305706806565), powerIntervalFromScaled (22983844519/25697472000:ℚ) (7840438568073,7849193465342)⟩,⟨powerIntervalFromScaled (330397384388070289/1000000000000000000:ℚ) (1983327716034,1987976233035), powerIntervalFromScaled (197750584184991827/500000000000000000:ℚ) (2579298361409,2584360950495)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (23714743834,24381456035), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5933147690004,5947372431950), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (98729648357877817/200000000000000000:ℚ) (3565622651441,3570947486394), powerIntervalFromScaled (267187615499912769/500000000000000000:ℚ) (4003408227107,4008715008948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5700443696056,5715159371105), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (98729648357877817/200000000000000000:ℚ) (3565622651441,3570947486394), powerIntervalFromScaled (278822815197312769/500000000000000000:ℚ) (4260619287714,4265882621997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/25697472000:ℚ) (7840438568073,7849193465342), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (56712846572157817/200000000000000000:ℚ) (1586416053600,1590648185325), powerIntervalFromScaled (171823071596462769/500000000000000000:ℚ) (2100573875165,2105322211249)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB7T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T29Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7068167004677,7079426147250)⟩,⟨powerIntervalFromScaled (16789895411/40000000000:ℚ) (2813518339517,2818686106576), powerIntervalFromScaled (510107749437029711/1000000000000000000:ℚ) (3740622765485,3745949214637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7595635667405,7605223756913)⟩,⟨powerIntervalFromScaled (3671676243087/10000000000000:ℚ) (2313881171008,2318787143933), powerIntervalFromScaled (510107749437029711/1000000000000000000:ℚ) (3740622765485,3745949214637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9604831038752,9606607607193)⟩,⟨powerIntervalFromScaled (1670292392807/10000000000000:ℚ) (732204454009,734979630043), powerIntervalFromScaled (299356382505229711/1000000000000000000:ℚ) (1717120385748,1721503966140)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7068167004677,7079426147250), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7884885179755,7893485021604)⟩,⟨powerIntervalFromScaled (350460128721484029/1000000000000000000:ℚ) (2161696206563,2166492786677), powerIntervalFromScaled (119138976242101851/250000000000000000:ℚ) (3386719484077,3392029810681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7595635667405,7605223756913), powerIntervalFromScaled (510724979/535364000:ℚ) (9023867264980,9028119920060)⟩,⟨powerIntervalFromScaled (236996638875884029/1000000000000000000:ℚ) (1220688760222,1224409459478), powerIntervalFromScaled (105952259673901851/250000000000000000:ℚ) (2853377641478,2858560429394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9604831038752,9606607607193), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10885126503871,10889381675373)⟩,⟨powerIntervalFromScaled (50870463344584029/1000000000000000000:ℚ) (128933845102,129748197285), powerIntervalFromScaled (55722375390226851/250000000000000000:ℚ) (1116015123343,1119562004688)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB7T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7884885179755,7893485021604), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8311421234798,8318475761473)⟩,⟨powerIntervalFromScaled (175379215202414967/500000000000000000:ℚ) (2164384622309,2169183266408), powerIntervalFromScaled (429569399960021403/1000000000000000000:ℚ) (2910209646573,2915412460241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9023867264980,9028119920060), powerIntervalFromScaled (6361570811/6424368000:ℚ) (9788136631625,9789098160707)⟩,⟨powerIntervalFromScaled (101848095240714967/500000000000000000:ℚ) (978457237940,981753795599), powerIntervalFromScaled (315671191437521403/1000000000000000000:ℚ) (1855528567183,1860056818351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10885126503871,10889381675373), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11556778808882,11564486984802)⟩,⟨powerIntervalFromScaled (13078654035964967/500000000000000000:ℚ) (48794767562,49172048181), powerIntervalFromScaled (129545267548421403/1000000000000000000:ℚ) (505125421856,507312397258)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8311421234798,8318475761473), powerIntervalFromScaled (355453673/377904000:ℚ) (8750146172728,8755506864746)⟩,⟨powerIntervalFromScaled (341462205686120711/1000000000000000000:ℚ) (2081101045039,2085833473673), powerIntervalFromScaled (3365423160804529/7812500000000000:ℚ) (2922140543412,2927347356044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6361570811/6424368000:ℚ) (9788136631625,9789098160707), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10583379431804,10586145113078)⟩,⟨powerIntervalFromScaled (158398380852920711/1000000000000000000:ℚ) (677598250686,680242747919), powerIntervalFromScaled (8846957028133741/31250000000000000:ℚ) (1582644889013,1586872425415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11556778808882,11564486984802), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12250162758699,12261625358420)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (207496889012851/1953125000000000:ℚ) (378062299329,379858379874)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB7T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8750146172728,8755506864746), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9201111877707,9204626730383)⟩,⟨powerIntervalFromScaled (170071759863685329/500000000000000000:ℚ) (2069370868581,2074093587578), powerIntervalFromScaled (440223243029263723/1000000000000000000:ℚ) (3016247421648,3021483327976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10583379431804,10586145113078), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11411167935072,11418111793066)⟩,⟨powerIntervalFromScaled (59397506729535329/500000000000000000:ℚ) (445079856837,447088728178), powerIntervalFromScaled (256899917121663723/1000000000000000000:ℚ) (1373301172846,1377252245102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12250162758699,12261625358420), powerIntervalFromScaled (567930197/503872000:ℚ) (12965377788448,12980903554992)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (90221584432163723/1000000000000000000:ℚ) (297773944448,299291966419)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9201111877707,9204626730383), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9431200961725,9433734818933)⟩,⟨powerIntervalFromScaled (11572510978022639/31250000000000000:ℚ) (2342962861066,2347888058539), powerIntervalFromScaled (425416143824148101/1000000000000000000:ℚ) (2869197838691,2874386364325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11411167935072,11418111793066), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11837689587738,11846896199503)⟩,⟨powerIntervalFromScaled (4031381663741389/31250000000000000:ℚ) (502046493336,504224599320), powerIntervalFromScaled (204410538087648101/1000000000000000000:ℚ) (983473943747,986780100873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12965377788448,12980903554992), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13331202437371,13348877818440)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (48989552750048101/1000000000000000000:ℚ) (122029413166,122809937064)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9431200961725,9433734818933), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9664369250885,9665882829291)⟩,⟨powerIntervalFromScaled (377294763474162771/1000000000000000000:ℚ) (2407702340550,2412668466725), powerIntervalFromScaled (217577327304429971/500000000000000000:ℚ) (2965650456389,2970871257218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11837689587738,11846896199503), powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174)⟩,⟨powerIntervalFromScaled (115458096585862771/1000000000000000000:ℚ) (426935140088,428887945677), powerIntervalFromScaled (97252896003779971/500000000000000000:ℚ) (914643137787,917814265451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13331202437371,13348877818440), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22577253522129971/500000000000000000:ℚ) (108329739239,109041425585)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB7T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB7T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB7T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9664369250885,9665882829291), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9900622960865,9901076556605)⟩,⟨powerIntervalFromScaled (15457447192442701/40000000000000000:ℚ) (2493394762599,2498411198512), powerIntervalFromScaled (55883790562204879/125000000000000000:ℚ) (3085025232396,3090279705832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12716109006751,12730197377612)⟩,⟨powerIntervalFromScaled (4140963908414701/40000000000000000:ℚ) (364035306616,365784760051), powerIntervalFromScaled (23280131573104879/125000000000000000:ℚ) (858429516533,861484816216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14079345823044,14101560930822)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5406891576542379/125000000000000000:ℚ) (101738087286,102415772250)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9900622960865,9901076556605), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10139321742675,10139968250819)⟩,⟨powerIntervalFromScaled (99427067861089343/250000000000000000:ℚ) (2600352305703,2605425568973), powerIntervalFromScaled (115297072308694781/250000000000000000:ℚ) (3228371203797,3233657297133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12716109006751,12730197377612), powerIntervalFromScaled (429003239/377904000:ℚ) (13168054297503,13184765181245)⟩,⟨powerIntervalFromScaled (23307144600439343/250000000000000000:ℚ) (312382631072,313953367255), powerIntervalFromScaled (44909921161544781/250000000000000000:ℚ) (814345810585,817306556875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14079345823044,14101560930822), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14461688111813,14486295082906)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10829000754219781/250000000000000000:ℚ) (101947302083,102626075569)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679)⟩ ![
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10139321742675,10139968250819), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10380624077043,10382411224494)⟩,⟨powerIntervalFromScaled (25697072291110377/62500000000000000:ℚ) (2729764093723,2734897620625), powerIntervalFromScaled (477597111423007151/1000000000000000000:ℚ) (3397534327704,3402845912679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13168054297503,13184765181245), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13628521126106,13647977917516)⟩,⟨powerIntervalFromScaled (5287280459722877/62500000000000000:ℚ) (271047027395,272465873953), powerIntervalFromScaled (174723855940207151/1000000000000000000:ℚ) (781998205365,784887378861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14461688111813,14486295082906), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14849559630381,14876640953087)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (45360474509207151/1000000000000000000:ℚ) (109052343604,109767721180)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10380624077043,10382411224494), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10624989198006,10627957931343)⟩,⟨powerIntervalFromScaled (213420872324202697/500000000000000000:ℚ) (2883254396997,2888447914745), powerIntervalFromScaled (496304363563181357/1000000000000000000:ℚ) (3593683633633,3599009548617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13628521126106,13647977917516), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14097532469857,14119860269564)⟩,⟨powerIntervalFromScaled (38825755413152697/500000000000000000:ℚ) (239165347700,240460842344), powerIntervalFromScaled (171514658656881357/1000000000000000000:ℚ) (761105172527,763947091114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14849559630381,14876640953087), powerIntervalFromScaled (1040238779/856582400:ℚ) (15242971855580,15272610875342)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (49410808229381357/1000000000000000000:ℚ) (123565318460,124353415558)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10624989198006,10627957931343), powerIntervalFromScaled (26707340599/25697472000:ℚ) (10872422693639,10876614367572)⟩,⟨powerIntervalFromScaled (444798423711044619/1000000000000000000:ℚ) (3062150159669,3067398706598), powerIntervalFromScaled (517286540268591453/1000000000000000000:ℚ) (3817772648743,3823096012957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14097532469857,14119860269564), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14575111008265,14600436604461)⟩,⟨powerIntervalFromScaled (72416200022144619/1000000000000000000:ℚ) (215980434294,217182385814), powerIntervalFromScaled (170032213083491453/1000000000000000000:ℚ) (751514377915,754334327272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15242971855580,15272610875342), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15641936149334,15674217061641)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (55488274511191453/1000000000000000000:ℚ) (146383492569,147281003228)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (26707340599/25697472000:ℚ) (10872422693639,10876614367572), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11122930102764,11128386477176)⟩,⟨powerIntervalFromScaled (116261632582475453/250000000000000000:ℚ) (3267901419247,3273194594040), powerIntervalFromScaled (54056458823100067/100000000000000000:ℚ) (4071326044932,4076623616526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14575111008265,14600436604461), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15061279131434,15089730982063)⟩,⟨powerIntervalFromScaled (17228019960300453/250000000000000000:ℚ) (200885040121,202024164703), powerIntervalFromScaled (17029575676840067/100000000000000000:ℚ) (753216588393,756040449825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15641936149334,15674217061641), powerIntervalFromScaled (31954737811/25697472000:ℚ) (16046463761162,16081471604588)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6361324266150067/100000000000000000:ℚ) (178725676990,179769548548)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11122930102764,11128386477176), powerIntervalFromScaled (27271005229/25697472000:ℚ) (11376516915902,11383280152929)⟩,⟨powerIntervalFromScaled (121902110878946923/250000000000000000:ℚ) (3502073321868,3507394525523), powerIntervalFromScaled (283079312330555341/500000000000000000:ℚ) (4355968496519,4361209942062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15061279131434,15089730982063), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15556058948081,15587767163476)⟩,⟨powerIntervalFromScaled (16789935615271923/250000000000000000:ℚ) (193466719328,194574372130), powerIntervalFromScaled (86161860897055341/500000000000000000:ℚ) (766355625270,769209496461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (16046463761162,16081471604588), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16456565830605,16494386479984)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36902629410655341/500000000000000000:ℚ) (222059089768,223285901358)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (27271005229/25697472000:ℚ) (11376516915902,11383280152929), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11633188576188,11641301237365)⟩,⟨powerIntervalFromScaled (4100045333399541/8000000000000000:ℚ) (3766337702098,3771663376507), powerIntervalFromScaled (37130500338902547/62500000000000000:ℚ) (4673417232062,4678564397807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15556058948081,15587767163476), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16059472293218,16094568619164)⟩,⟨powerIntervalFromScaled (537431427960341/8000000000000000:ℚ) (193547463385,194655460936), powerIntervalFromScaled (11008362637783797/62500000000000000:ℚ) (791233722743,794143525379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16456565830605,16494386479984), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16872253389567,16912973549300)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5380194622008797/62500000000000000:ℚ) (278033262666,279478387949)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11633188576188,11641301237365), powerIntervalFromScaled (27834669859/25697472000:ℚ) (11892950480263,11902455523709)⟩,⟨powerIntervalFromScaled (539758899146241579/1000000000000000000:ℚ) (4062464568494,4067763435359), powerIntervalFromScaled (624371384905307327/1000000000000000000:ℚ) (5025474669101,5030480856915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16059472293218,16094568619164), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16571540735512,16610158536729)⟩,⟨powerIntervalFromScaled (68988597844241579/1000000000000000000:ℚ) (201210971723,202351469811), powerIntervalFromScaled (181743013202307327/1000000000000000000:ℚ) (828312094216,831303162107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16872253389567,16912973549300), powerIntervalFromScaled (13230439789/10278988800:ℚ) (17293537364582,17337244562071)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (100464903567407327/1000000000000000000:ℚ) (348428090237,350124739825)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (27834669859/25697472000:ℚ) (11892950480263,11902455523709), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12155807979145,12166748756796)⟩,⟨powerIntervalFromScaled (569388099094727539/1000000000000000000:ℚ) (4392313760663,4397546064164), powerIntervalFromScaled (131405353788104007/200000000000000000:ℚ) (5414021300815,5418830551301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16571540735512,16610158536729), powerIntervalFromScaled (548302621/428291200:ℚ) (17092285584348,17134559828364)⟩,⟨powerIntervalFromScaled (72606991937927539/1000000000000000000:ℚ) (216812201159,218017568907), powerIntervalFromScaled (37833548683124007/200000000000000000:ℚ) (878206993190,881303635580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13230439789/10278988800:ℚ) (17293537364582,17337244562071), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17720428579009,17767211158217)⟩,⟨powerIntervalFromScaled (9341858952627539/1000000000000000000:ℚ) (10842991440,10950637671), powerIntervalFromScaled (23393616101724007/200000000000000000:ℚ) (435116265460,437094485871)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12155807979145,12166748756796), powerIntervalFromScaled (28398334489/25697472000:ℚ) (12421766379067,12434186633959)⟩,⟨powerIntervalFromScaled (120282507823478153/200000000000000000:ℚ) (4757826971411,4762943727645), powerIntervalFromScaled (692071561802811781/1000000000000000000:ℚ) (5841008953552,5845555338549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17092285584348,17134559828364), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17621727896600,17667795138014)⟩,⟨powerIntervalFromScaled (15610337742378153/200000000000000000:ℚ) (240968016233,242270642919), powerIntervalFromScaled (198423801282511781/1000000000000000000:ℚ) (941681972211,944907009157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17720428579009,17767211158217), powerIntervalFromScaled (67647347827/51394944000:ℚ) (18152937755153,18202884870284)⟩,⟨powerIntervalFromScaled (4908543096978153/200000000000000000:ℚ) (44458158168,44807942669), powerIntervalFromScaled (135609501816411781/1000000000000000000:ℚ) (540037373779,542323052935)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (28398334489/25697472000:ℚ) (12421766379067,12434186633959), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12690830942298,12704774805892)⟩,⟨powerIntervalFromScaled (635850855661219333/1000000000000000000:ℚ) (5161020263474,5165962519272), powerIntervalFromScaled (729522608165066567/1000000000000000000:ℚ) (6308454491396,6312661417649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17621727896600,17667795138014), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18159888483137,18209886848244)⟩,⟨powerIntervalFromScaled (85339651426019333/1000000000000000000:ℚ) (274532433275,275964422466), powerIntervalFromScaled (209526456411766567/1000000000000000000:ℚ) (1019637312856,1023011582304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67647347827/51394944000:ℚ) (18152937755153,18202884870284), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18591075516327,18644277125621)⟩,⟨powerIntervalFromScaled (41900623688319333/1000000000000000000:ℚ) (97117848592,97771333097), powerIntervalFromScaled (156405470556466567/1000000000000000000:ℚ) (665180438045,667794344926)⟩⟩]))

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12690830942298,12704774805892), powerIntervalFromScaled (1703647007/1511616000:ℚ) (12963006887934,12978518877486)⟩,⟨powerIntervalFromScaled (2627816770112377/3906250000000000:ℚ) (5603977156882,5608675260088), powerIntervalFromScaled (96174528838572641/125000000000000000:ℚ) (6818434009039,6822213534453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18159888483137,18209886848244), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18706787915074,18760857086847)⟩,⟨powerIntervalFromScaled (2952727256645891/31250000000000000:ℚ) (318562839548,320155575075), powerIntervalFromScaled (27811309578085141/125000000000000000:ℚ) (1113097691007,1116639529829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18591075516327,18644277125621), powerIntervalFromScaled (23047498903/17131648000:ℚ) (19034852388839,19091399248484)⟩,⟨powerIntervalFromScaled (959891500765133/15625000000000000:ℚ) (169848643816,170853262559), powerIntervalFromScaled (22421471663210141/125000000000000000:ℚ) (812572242344,815529113383)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (1703647007/1511616000:ℚ) (12963006887934,12978518877486), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13238299392677,13255424408650)⟩,⟨powerIntervalFromScaled (2781409154498067/3906250000000000:ℚ) (6088842320884,6093215203784), powerIntervalFromScaled (162341652795389283/200000000000000000:ℚ) (7373077527183,7376329690737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18706787915074,18760857086847), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19262446529774,19320727733190)⟩,⟨powerIntervalFromScaled (824300086699259/7812500000000000:ℚ) (374283765754,376067361626), powerIntervalFromScaled (47466032252589283/200000000000000000:ℚ) (1223199074195,1226923777604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23047498903/17131648000:ℚ) (19034852388839,19091399248484), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19484278803930,19544262462078)⟩,⟨powerIntervalFromScaled (649663579755509/7812500000000000:ℚ) (264335723367,265729079092), powerIntervalFromScaled (40904742777289283/200000000000000000:ℚ) (984269494826,987577170826)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13238299392677,13255424408650), powerIntervalFromScaled (29525663749/25697472000:ℚ) (13516713591582,13535496915101)⟩,⟨powerIntervalFromScaled (753826782023735063/1000000000000000000:ℚ) (6617815872990,6621770350123), powerIntervalFromScaled (856474084962970689/1000000000000000000:ℚ) (7974564184729,7977176350818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19262446529774,19320727733190), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19826884436632,19889520424323)⟩,⟨powerIntervalFromScaled (118424431101535063/1000000000000000000:ℚ) (443053053800,445055716569), powerIntervalFromScaled (254059371253270689/1000000000000000000:ℚ) (1351175673323,1355094938339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19484278803930,19544262462078), powerIntervalFromScaled (4155155623/3023232000:ℚ) (19939365099639,20002877890540)⟩,⟨powerIntervalFromScaled (107088684479835063/1000000000000000000:ℚ) (382490639187,384301281691), powerIntervalFromScaled (231876143837670689/1000000000000000000:ℚ) (1182353511450,1186012124072)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (29525663749/25697472000:ℚ) (13516713591582,13535496915101), powerIntervalFromScaled (232871063/200761500:ℚ) (13798254578791,13818741869136)⟩,⟨powerIntervalFromScaled (798095699110942177/1000000000000000000:ℚ) (7193148265658,7196578346867), powerIntervalFromScaled (451854320421012769/500000000000000000:ℚ) (8625117908142,8626964125815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19826884436632,19889520424323), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (133244229939042177/1000000000000000000:ℚ) (526332978283,528580314747), powerIntervalFromScaled (136345778168512769/500000000000000000:ℚ) (1498347549216,1502468908373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4155155623/3023232000:ℚ) (19939365099639,20002877890540), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (133244229939042177/1000000000000000000:ℚ) (526332978283,528580314747), powerIntervalFromScaled (130721745018162769/500000000000000000:ℚ) (1408926553363,1412927758038)⟩⟩]))

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T29Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T29Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T29Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T29Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T29Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T29Pack4Fast.wy smallRowParametersB7T29Pack4Fast.wz smallRowParametersB7T29Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB7T30Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)]⟩,(9017014273129/8000000000000:ℚ),(7515814273129/8000000000000:ℚ),(-13117/20000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1822845858075,1837134703460), powerIntervalFromScaled (85987307/1606092000:ℚ) (16923390073,17426121011)⟩,⟨powerIntervalFromScaled (846169503537231/500000000000000000:ℚ) (893907541,906048184), powerIntervalFromScaled (42501985394977299/40000000000000000:ℚ) (10925366823320,10926768123600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (672942137492,681324446805)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35153446581137299/40000000000000000:ℚ) (8280547166276,8282808263982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (18788821/107072800:ℚ) (225112911365,229064717717)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36786370316629299/40000000000000000:ℚ) (8848408648842,8849975337982)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB7T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (16923390073,17426121011), powerIntervalFromScaled (477677323/3212184000:ℚ) (156923713653,159942999092)⟩,⟨powerIntervalFromScaled (430555474654720029/500000000000000000:ℚ) (8037711885799,8040252968291), powerIntervalFromScaled (537258302774485033/500000000000000000:ℚ) (11105320112351,11107007445646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (672942137492,681324446805), powerIntervalFromScaled (232871063/535364000:ℚ) (1628758398193,1642373785221)⟩,⟨powerIntervalFromScaled (356433935348270029/500000000000000000:ℚ) (6099177497121,6103542823577), powerIntervalFromScaled (502739889849335033/500000000000000000:ℚ) (10080034765957,10080151211859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (225112911365,229064717717), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1197398458068,1209113186070)⟩,⟨powerIntervalFromScaled (378096965305820029/500000000000000000:ℚ) (6648195476732,6652124019393), powerIntervalFromScaled (525131351155685033/500000000000000000:ℚ) (10741566990601,10742680585596)⟩⟩]

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (156923713653,159942999092), powerIntervalFromScaled (853453743/4282912000:ℚ) (297016805694,301846826869)⟩,⟨powerIntervalFromScaled (260455677969248149/250000000000000000:ℚ) (10615883014839,10616802497636), powerIntervalFromScaled (1082666248232392897/1000000000000000000:ℚ) (11228398256616,11230283662324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1628758398193,1642373785221), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1939269020263,1953915486174)⟩,⟨powerIntervalFromScaled (219153961486623149/250000000000000000:ℚ) (8250004078934,8252300964500), powerIntervalFromScaled (935482779778392897/1000000000000000000:ℚ) (9071690788234,9072969815759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1197398458068,1209113186070), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1574625138818,1588034210798)⟩,⟨powerIntervalFromScaled (228300993371023149/250000000000000000:ℚ) (8757825110793,8759506191249), powerIntervalFromScaled (978618773790892897/1000000000000000000:ℚ) (9689201478422,9689644167765)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (5/32:ℚ) (174794457136,178069466054)⟩ ![
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (297016805694,301846826869), powerIntervalFromScaled (1154074879/5139494400:ℚ) (385357332810,391156445988)⟩,⟨powerIntervalFromScaled (1058747841959858733/1000000000000000000:ℚ) (10868391196991,10869702828734), powerIntervalFromScaled (67392307705864401/62500000000000000:ℚ) (11162056456298,11163834852001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1939269020263,1953915486174), powerIntervalFromScaled (2095839567/4282912000:ℚ) (2105567492409,2120669440600)⟩,⟨powerIntervalFromScaled (885796542498658733/1000000000000000000:ℚ) (8376525710720,8378673291692), powerIntervalFromScaled (57128231364808151/62500000000000000:ℚ) (8769704047833,8771370204092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1574625138818,1588034210798), powerIntervalFromScaled (11655488347/25697472000:ℚ) (1784330746737,1798493855382)⟩,⟨powerIntervalFromScaled (918014101020458733/1000000000000000000:ℚ) (8825295135159,8826891140565), powerIntervalFromScaled (59407255623839401/62500000000000000:ℚ) (9285441279216,9286437480929)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (174794457136,178069466054), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (1154074879/5139494400:ℚ) (385357332810,391156445988), powerIntervalFromScaled (1605006583/6424368000:ℚ) (486260697892,493051977502)⟩,⟨powerIntervalFromScaled (529152043316178237/500000000000000000:ℚ) (10861746959065,10863048162254), powerIntervalFromScaled (1077035635837115971/1000000000000000000:ℚ) (11143317638395,11145065911706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/4282912000:ℚ) (2105567492409,2120669440600), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2279295690769,2294808965368)⟩,⟨powerIntervalFromScaled (439064193922878237/500000000000000000:ℚ) (8270807001925,8273079530061), powerIntervalFromScaled (905014619877215971/1000000000000000000:ℚ) (8643332392844,8645156118619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/25697472000:ℚ) (1784330746737,1798493855382), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2008295640720,2023138822238)⟩,⟨powerIntervalFromScaled (452647701079378237/500000000000000000:ℚ) (8647250045156,8649068926021), powerIntervalFromScaled (937138294444415971/1000000000000000000:ℚ) (9095152624456,9096400960790)⟩⟩]))

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB7T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (3/32:ℚ) (57398082288,58772974349)⟩ ![
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (486260697892,493051977502), powerIntervalFromScaled (2356559423/8565824000:ℚ) (599970865952,607764136787)⟩,⟨powerIntervalFromScaled (1054540317243570289/1000000000000000000:ℚ) (10805444389320,10806657459196), powerIntervalFromScaled (67036950366829033/62500000000000000:ℚ) (11076304556766,11077945482265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2279295690769,2294808965368), powerIntervalFromScaled (6753260827/12848736000:ℚ) (2460502420030,2476379871616)⟩,⟨powerIntervalFromScaled (867678743760670289/1000000000000000000:ℚ) (8127424584709,8129863448424), powerIntervalFromScaled (55830481661347783/62500000000000000:ℚ) (8480212386713,8482235548748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2008295640720,2023138822238), powerIntervalFromScaled (12954792221/25697472000:ℚ) (2246659775241,2262100569892)⟩,⟨powerIntervalFromScaled (889106673933070289/1000000000000000000:ℚ) (8422292267931,8424385158614), powerIntervalFromScaled (57524231974154033/62500000000000000:ℚ) (8858649096291,8860202768945)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (57398082288,58772974349), powerIntervalFromScaled (1/16:ℚ) (23714743834,24381456035)⟩ ![
    ⟨⟨powerIntervalFromScaled (2356559423/8565824000:ℚ) (599970865952,607764136787), powerIntervalFromScaled (3859665103/12848736000:ℚ) (726712271583,735504953158)⟩,⟨powerIntervalFromScaled (1047511735139837619/1000000000000000000:ℚ) (10700549921529,10701599932007), powerIntervalFromScaled (532509312728691827/500000000000000000:ℚ) (10962418524957,10963878368954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/12848736000:ℚ) (2460502420030,2476379871616), powerIntervalFromScaled (232871063/428291200:ℚ) (2649235075375,2665426631530)⟩,⟨powerIntervalFromScaled (854519567302637619/1000000000000000000:ℚ) (7947993463394,7950635323683), powerIntervalFromScaled (439482735024791827/500000000000000000:ℚ) (8282327012311,8284586019513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12954792221/25697472000:ℚ) (2246659775241,2262100569892), powerIntervalFromScaled (6802222079/12848736000:ℚ) (2499557166403,2515504912408)⟩,⟨powerIntervalFromScaled (869511739214837619/1000000000000000000:ℚ) (8152518369600,8154928384563), powerIntervalFromScaled (450174867264241827/500000000000000000:ℚ) (8578326977387,8580230719054)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (23714743834,24381456035), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3859665103/12848736000:ℚ) (726712271583,735504953158), powerIntervalFromScaled (18788821/53536400:ℚ) (1020107158633,1030844816838)⟩,⟨powerIntervalFromScaled (204371209180117817/200000000000000000:ℚ) (10320409486438,10320881178866), powerIntervalFromScaled (527509386420962769/500000000000000000:ℚ) (10812596544005,10813820785953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/428291200:ℚ) (2649235075375,2665426631530), powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810)⟩,⟨powerIntervalFromScaled (163665717540677817/200000000000000000:ℚ) (7461089506645,7464252320602), powerIntervalFromScaled (431383246231362769/500000000000000000:ℚ) (8060296133855,8062811619505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/12848736000:ℚ) (2499557166403,2515504912408), powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810)⟩,⟨powerIntervalFromScaled (163665717540677817/200000000000000000:ℚ) (7461089506645,7464252320602), powerIntervalFromScaled (438867141679962769/500000000000000000:ℚ) (8265385047537,8267663931349)⟩⟩])

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB7T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T30Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1020107158633,1030844816838), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1771591262861,1785711944015)⟩,⟨powerIntervalFromScaled (1898237611197/2000000000000:ℚ) (9265507931519,9266530811405), powerIntervalFromScaled (1038052553214429711/1000000000000000000:ℚ) (10559890276682,10560723975557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810), powerIntervalFromScaled (698613189/1070728000:ℚ) (3942172397715,3959041339310)⟩,⟨powerIntervalFromScaled (731785866069/1000000000000:ℚ) (6337065156787,6341249640259), powerIntervalFromScaled (835117147756529711/1000000000000000000:ℚ) (7685750746143,7688678720293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810), powerIntervalFromScaled (51477517/75580800:ℚ) (4329017201949,4345675068711)⟩,⟨powerIntervalFromScaled (6931224931289/10000000000000:ℚ) (5853970673152,5858508355315), powerIntervalFromScaled (835117147756529711/1000000000000000000:ℚ) (7685750746143,7688678720293)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1771591262861,1785711944015), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2750956169418,2767291102412)⟩,⟨powerIntervalFromScaled (863079520640684029/1000000000000000000:ℚ) (8064568583889,8067079216876), powerIntervalFromScaled (251553369787501851/250000000000000000:ℚ) (10090766012643,10090898142159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (3942172397715,3959041339310), powerIntervalFromScaled (232871063/321218400:ℚ) (4960060139060,4976039178523)⟩,⟨powerIntervalFromScaled (642204713029584029/1000000000000000000:ℚ) (5236531973679,5241436371271), powerIntervalFromScaled (197288841416151851/250000000000000000:ℚ) (7075741642517,7079284319693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4329017201949,4345675068711), powerIntervalFromScaled (837540147/1070728000:ℚ) (5853986457722,5868382977870)⟩,⟨powerIntervalFromScaled (552970333094884029/1000000000000000000:ℚ) (4208537949321,4213811940298), powerIntervalFromScaled (187617721310301851/250000000000000000:ℚ) (6574822138494,6578812973713)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB7T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2750956169418,2767291102412), powerIntervalFromScaled (310303069/513949440:ℚ) (3328795906625,3345634639317)⟩,⟨powerIntervalFromScaled (424021271310214967/500000000000000000:ℚ) (7860141720562,7862880843439), powerIntervalFromScaled (942962300993721403/1000000000000000000:ℚ) (9177841758054,9178981230211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (4960060139060,4976039178523), powerIntervalFromScaled (1630097441/2141456000:ℚ) (5516703133102,5531775800043)⟩,⟨powerIntervalFromScaled (314714213273914967/500000000000000000:ℚ) (5085046193979,5090024927023), powerIntervalFromScaled (722051904029521403/1000000000000000000:ℚ) (6214305119469,6218584569205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5853986457722,5868382977870), powerIntervalFromScaled (10700133701/12848736000:ℚ) (6710467551873,6722758224902)⟩,⟨powerIntervalFromScaled (255165092030964967/500000000000000000:ℚ) (3743005784683,3748332172766), powerIntervalFromScaled (632659272163321403/1000000000000000000:ℚ) (5123221027761,5128181635708)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (310303069/513949440:ℚ) (3328795906625,3345634639317), powerIntervalFromScaled (1401204777/2141456000:ℚ) (3966683495806,3983544056728)⟩,⟨powerIntervalFromScaled (818658486487920711/1000000000000000000:ℚ) (7465483861324,7468642174655), powerIntervalFromScaled (29032396793758741/31250000000000000:ℚ) (8980519753657,8981917210424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/2141456000:ℚ) (5516703133102,5531775800043), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6105524746596,6119358795626)⟩,⟨powerIntervalFromScaled (605077012598120711/1000000000000000000:ℚ) (4800235764056,4805336422063), powerIntervalFromScaled (5548796677754529/7812500000000000:ℚ) (6066435228578,6070824406991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10700133701/12848736000:ℚ) (6710467551873,6722758224902), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7630577579553,7640048923571)⟩,⟨powerIntervalFromScaled (453007999803620711/1000000000000000000:ℚ) (3145062747064,3150331612002), powerIntervalFromScaled (18464672902358741/31250000000000000:ℚ) (4636477807743,4641637589897)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (3966683495806,3983544056728), powerIntervalFromScaled (9056880599/12848736000:ℚ) (4665495290683,4681840056618)⟩,⟨powerIntervalFromScaled (396211093551935329/500000000000000000:ℚ) (7118571646928,7122073572889), powerIntervalFromScaled (918569510721463723/1000000000000000000:ℚ) (8833096191359,8834682311984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6105524746596,6119358795626), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6726795642281,6739041093828)⟩,⟨powerIntervalFromScaled (293351041691435329/500000000000000000:ℚ) (4588784306825,4593959748194), powerIntervalFromScaled (704685385642463723/1000000000000000000:ℚ) (5997178836945,6001617623373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7630577579553,7640048923571), powerIntervalFromScaled (159992501/171316480:ℚ) (8614995541393,8620888977929)⟩,⟨powerIntervalFromScaled (199258647486385329/500000000000000000:ℚ) (2608083234730,2613160355464), powerIntervalFromScaled (552180102346763723/1000000000000000000:ℚ) (4199755011576,4205030708114)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (9056880599/12848736000:ℚ) (4665495290683,4681840056618), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5426053669698,5441292195743)⟩,⟨powerIntervalFromScaled (24048894175491389/31250000000000000:ℚ) (6820613996610,6824391573604), powerIntervalFromScaled (455862610856529971/500000000000000000:ℚ) (8737116013686,8738823056479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6726795642281,6739041093828), powerIntervalFromScaled (232871063/267682000:ℚ) (7380776569416,7391066248368)⟩,⟨powerIntervalFromScaled (2244481282629783/3906250000000000:ℚ) (4451025468850,4456242086855), powerIntervalFromScaled (352797593276629971/500000000000000000:ℚ) (6008493113146,6012923873896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159992501/171316480:ℚ) (8614995541393,8620888977929), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9664369250885,9665882829291)⟩,⟨powerIntervalFromScaled (10847048445653889/31250000000000000:ℚ) (2131536093219,2136309185147), powerIntervalFromScaled (258387598321029971/500000000000000000:ℚ) (3812260863185,3817584523168)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB7T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB7T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5426053669698,5441292195743), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6249133907932,6262625430759)⟩,⟨powerIntervalFromScaled (30011251695826701/40000000000000000:ℚ) (6572395828140,6576388703101), powerIntervalFromScaled (227161304587869781/250000000000000000:ℚ) (8694031969348,8695792797727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7380776569416,7391066248368), powerIntervalFromScaled (232871063/256974720:ℚ) (8067719135597,8075669171857)⟩,⟨powerIntervalFromScaled (22759076731434701/40000000000000000:ℚ) (4387680944615,4392914437693), powerIntervalFromScaled (178293232094919781/250000000000000000:ℚ) (6102990670423,6107353202524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9664369250885,9665882829291), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10775608317484,10779318347345)⟩,⟨powerIntervalFromScaled (11944480029482701/40000000000000000:ℚ) (1710886505346,1715263198837), powerIntervalFromScaled (121203415058194781/250000000000000000:ℚ) (3472789540202,3478108510672)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6249133907932,6262625430759), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7135469780599,7146525451332)⟩,⟨powerIntervalFromScaled (45921358373372877/62500000000000000:ℚ) (6374492795130,6378647637765), powerIntervalFromScaled (909453380474281357/1000000000000000000:ℚ) (8705330289741,8707077043224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8067719135597,8075669171857), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8787866489242,8793076784335)⟩,⟨powerIntervalFromScaled (35630412542104127/62500000000000000:ℚ) (4400187383468,4405417649029), powerIntervalFromScaled (727594857707781357/1000000000000000000:ℚ) (6284117329652,6288343198820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10775608317484,10779318347345), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11950619133776,11960436880291)⟩,⟨powerIntervalFromScaled (15834411942379127/62500000000000000:ℚ) (1345672562139,1349583834775), powerIntervalFromScaled (456805939519081357/1000000000000000000:ℚ) (3183655692264,3188932930349)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB7T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7135469780599,7146525451332), powerIntervalFromScaled (7553774919/8565824000:ℚ) (7602577693393,7612142647077)⟩,⟨powerIntervalFromScaled (771245595760544619/1000000000000000000:ℚ) (6842389061182,6846147120921), powerIntervalFromScaled (866238482009291453/1000000000000000000:ℚ) (8107724469700,8110185902953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8787866489242,8793076784335), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9160465782848,9164151219095)⟩,⟨powerIntervalFromScaled (616044738558744619/1000000000000000000:ℚ) (4927871491730,4932920448669), powerIntervalFromScaled (700998811144991453/1000000000000000000:ℚ) (5951401559344,5955872501776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11950619133776,11960436880291), powerIntervalFromScaled (1679202277/1511616000:ℚ) (12562773492854,12575988884756)⟩,⟨powerIntervalFromScaled (274860971992644619/1000000000000000000:ℚ) (1515792807529,1519936691445), powerIntervalFromScaled (384723546691591453/1000000000000000000:ℚ) (2477268524736,2482275823225)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (7553774919/8565824000:ℚ) (7602577693393,7612142647077), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8085758196072,8093643086626)⟩,⟨powerIntervalFromScaled (192130217346225453/250000000000000000:ℚ) (6807104591523,6810894226661), powerIntervalFromScaled (86754908825560067/100000000000000000:ℚ) (8125650519716,8128091418729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9160465782848,9164151219095), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9541453926219,9543508589465)⟩,⟨powerIntervalFromScaled (155883579775250453/250000000000000000:ℚ) (5015635486585,5020646111033), powerIntervalFromScaled (71176027931010067/100000000000000000:ℚ) (6085339100265,6089714538750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1679202277/1511616000:ℚ) (12562773492854,12575988884756), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13191446940577,13208295543950)⟩,⟨powerIntervalFromScaled (64263905913125453/250000000000000000:ℚ) (1374517271545,1378470076990), powerIntervalFromScaled (37152950830950067/100000000000000000:ℚ) (2354146843493,2359079294660)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8085758196072,8093643086626), powerIntervalFromScaled (1409448743/1511616000:ℚ) (8585093277440,8591103280908)⟩,⟨powerIntervalFromScaled (191706532679471923/250000000000000000:ℚ) (6785187232984,6788996348496), powerIntervalFromScaled (434937907665155341/500000000000000000:ℚ) (8157505491089,8159909759362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9541453926219,9543508589465), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9930859193233,9931175258960)⟩,⟨powerIntervalFromScaled (158204733228171923/250000000000000000:ℚ) (5125109872056,5130069572488), powerIntervalFromScaled (362153121157805341/500000000000000000:ℚ) (6242668298618,6246926115794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13191446940577,13208295543950), powerIntervalFromScaled (9948580861/8565824000:ℚ) (13836702795313,13857424864496)⟩,⟨powerIntervalFromScaled (60048493089771923/250000000000000000:ℚ) (1244820848373,1248579732723), powerIntervalFromScaled (179653470439905341/500000000000000000:ℚ) (2241873211846,2246729291607)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (1409448743/1511616000:ℚ) (8585093277440,8591103280908), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9100663073133,9104597990642)⟩,⟨powerIntervalFromScaled (6129407930777941/8000000000000000:ℚ) (6776785167432,6780601723664), powerIntervalFromScaled (54576898079290047/62500000000000000:ℚ) (8203501472037,8205852531456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9930859193233,9931175258960), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10327177188898,10328709431592)⟩,⟨powerIntervalFromScaled (5150118778017941/8000000000000000:ℚ) (5255126053372,5260020886192), powerIntervalFromScaled (46165861105583797/62500000000000000:ℚ) (6424134434790,6428249473810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9948580861/8565824000:ℚ) (13836702795313,13857424864496), powerIntervalFromScaled (762384863/642436800:ℚ) (14498603216449,14523443623089)⟩,⟨powerIntervalFromScaled (1794331424820341/8000000000000000:ℚ) (1126284249610,1129848792475), powerIntervalFromScaled (21754338592583797/62500000000000000:ℚ) (2140188272707,2144968165640)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB7T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9100663073133,9104597990642), powerIntervalFromScaled (5051986501/5139494400:ℚ) (9632545956106,9634200312266)⟩,⟨powerIntervalFromScaled (766584420290541579/1000000000000000000:ℚ) (6782063108705,6785874992644), powerIntervalFromScaled (877623935210807327/1000000000000000000:ℚ) (8263867116542,8266147778768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10327177188898,10328709431592), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10731539951700,10735032076812)⟩,⟨powerIntervalFromScaled (656501243835941579/1000000000000000000:ℚ) (5407696456599,5412509243920), powerIntervalFromScaled (754972523634307327/1000000000000000000:ℚ) (6632514655229,6636456609421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14498603216449,14523443623089), powerIntervalFromScaled (31145046457/25697472000:ℚ) (15177209250167,15206417414807)⟩,⟨powerIntervalFromScaled (209362710036441579/1000000000000000000:ℚ) (1018473455238,1021845561923), powerIntervalFromScaled (337829920879207327/1000000000000000000:ℚ) (2048841211114,2053546704634)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (5051986501/5139494400:ℚ) (9632545956106,9634200312266), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10179981757497,10180818620461)⟩,⟨powerIntervalFromScaled (767981112728227539/1000000000000000000:ℚ) (6800121720857,6803917573533), powerIntervalFromScaled (176613444271244007/200000000000000000:ℚ) (8338848781206,8341041114349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10731539951700,10735032076812), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11144288743487,11149854165542)⟩,⟨powerIntervalFromScaled (671077558220127539/1000000000000000000:ℚ) (5583987970192,5588698213463), powerIntervalFromScaled (154633564359364007/200000000000000000:ℚ) (6867315961333,6871051555822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31145046457/25697472000:ℚ) (15177209250167,15206417414807), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15872580872471,15906410698542)⟩,⟨powerIntervalFromScaled (195421904920127539/1000000000000000000:ℚ) (920943105684,924126896371), powerIntervalFromScaled (65720178390024007/200000000000000000:ℚ) (1967593764002,1972228134403)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10179981757497,10180818620461), powerIntervalFromScaled (8853078793/8565824000:ℚ) (10742012327180,10745556159237)⟩,⟨powerIntervalFromScaled (154055117317918153/200000000000000000:ℚ) (6829821108624,6833590445417), powerIntervalFromScaled (889654183967611781/1000000000000000000:ℚ) (8429869832746,8431953633627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11144288743487,11149854165542), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11565448396090,11573202348201)⟩,⟨powerIntervalFromScaled (137502193538638153/200000000000000000:ℚ) (5784865760497,5789449360029), powerIntervalFromScaled (793223485368611781/1000000000000000000:ℚ) (7129089597432,7132581458877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15872580872471,15906410698542), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16584777029706,16623486839785)⟩,⟨powerIntervalFromScaled (36496503706958153/200000000000000000:ℚ) (833240242890,836241928263), powerIntervalFromScaled (320394272470211781/1000000000000000000:ℚ) (1896224243880,1900792134976)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (8853078793/8565824000:ℚ) (10742012327180,10745556159237), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11320360579914,11326832136782)⟩,⟨powerIntervalFromScaled (773645122572219333/1000000000000000000:ℚ) (6873509897005,6877239888929), powerIntervalFromScaled (897498013353766567/1000000000000000000:ℚ) (8538664421436,8540616634814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11565448396090,11573202348201), powerIntervalFromScaled (232871063/214145600:ℚ) (11995043388464,12005102901019)⟩,⟨powerIntervalFromScaled (705818046148519333/1000000000000000000:ℚ) (6011265618715,6015694408112), powerIntervalFromScaled (815154406462766567/1000000000000000000:ℚ) (7418850160973,7422056044631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16584777029706,16623486839785), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17313855676742,17357708150955)⟩,⟨powerIntervalFromScaled (170557521154919333/1000000000000000000:ℚ) (754908508624,757736252953), powerIntervalFromScaled (313221543101166567/1000000000000000000:ℚ) (1834531548029,1839038843055)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB7T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11320360579914,11326832136782), powerIntervalFromScaled (27858540253/25697472000:ℚ) (11915093696003,11924718656148)⟩,⟨powerIntervalFromScaled (12157829926290133/15625000000000000:ℚ) (6931420242829,6935097464012), powerIntervalFromScaled (113305408368372641/125000000000000000:ℚ) (8663271605056,8665070645579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11995043388464,12005102901019), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12433097857556,12445581737499)⟩,⟨powerIntervalFromScaled (22687962723358391/31250000000000000:ℚ) (6264191898422,6268433175179), powerIntervalFromScaled (104871873261497641/125000000000000000:ℚ) (7737671869953,7740544209900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17313855676742,17357708150955), powerIntervalFromScaled (2249576947/1713164800:ℚ) (18059873813018,18109135929483)⟩,⟨powerIntervalFromScaled (4989355873408391/31250000000000000:ℚ) (685492909610,688156682706), powerIntervalFromScaled (38386719658022641/125000000000000000:ℚ) (1782339111473,1786792798879)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (27858540253/25697472000:ℚ) (11915093696003,11924718656148), powerIntervalFromScaled (56366732443/51394944000:ℚ) (12218625209534,12229913017214)⟩,⟨powerIntervalFromScaled (6363999083555509/7812500000000000:ℚ) (7411372460668,7414585932862), powerIntervalFromScaled (881390071732660879/1000000000000000000:ℚ) (8315723154411,8317942834089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12433097857556,12445581737499), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12655304847710,12669046013601)⟩,⟨powerIntervalFromScaled (24083705720512661/31250000000000000:ℚ) (6835041659206,6838806315726), powerIntervalFromScaled (829589655577360879/1000000000000000000:ℚ) (7611550912477,7614557511890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (18059873813018,18109135929483), powerIntervalFromScaled (4008056491/3023232000:ℚ) (18439252749115,18491321130811)⟩,⟨powerIntervalFromScaled (5889095979231411/31250000000000000:ℚ) (873350863404,876437414960), powerIntervalFromScaled (266912060031160879/1000000000000000000:ℚ) (1452184323828,1456244649483)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (56366732443/51394944000:ℚ) (12218625209534,12229913017214), powerIntervalFromScaled (950273073/856582400:ℚ) (12526277537108,12539286422008)⟩,⟨powerIntervalFromScaled (25568819534711363/31250000000000000:ℚ) (7459406533716,7462571070355), powerIntervalFromScaled (177229286363389283/200000000000000000:ℚ) (8381359633181,8383501454731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12655304847710,12669046013601), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12879635608668,12894664419352)⟩,⟨powerIntervalFromScaled (24458263293011363/31250000000000000:ℚ) (6990883891727,6994506198892), powerIntervalFromScaled (168495693599869283/200000000000000000:ℚ) (7784919286209,7787740562153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4008056491/3023232000:ℚ) (18439252749115,18491321130811), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18822887516600,18877830493790)⟩,⟨powerIntervalFromScaled (5760869310392613/31250000000000000:ℚ) (845711690087,848740056386), powerIntervalFromScaled (52816735571769283/200000000000000000:ℚ) (1429759582089,1433789496204)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB7T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12526277537108,12539286422008), powerIntervalFromScaled (57666036317/51394944000:ℚ) (12838058714541,12852847499767)⟩,⟨powerIntervalFromScaled (822091723557135063/1000000000000000000:ℚ) (7511264058000,7514375262026), powerIntervalFromScaled (445591039090056781/500000000000000000:ℚ) (8451027326781,8453085695724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12879635608668,12894664419352), powerIntervalFromScaled (232871063/205579776:ℚ) (13106093065896,13122440096709)⟩,⟨powerIntervalFromScaled (795132463862935063/1000000000000000000:ℚ) (7154166836859,7157634611714), powerIntervalFromScaled (427923135512056781/500000000000000000:ℚ) (7966026308679,7968648030274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18822887516600,18877830493790), powerIntervalFromScaled (23145421407/17131648000:ℚ) (19210784986550,19268671410835)⟩,⟨powerIntervalFromScaled (180509332450335063/1000000000000000000:ℚ) (820111261254,823084566431), powerIntervalFromScaled (130760540115456781/500000000000000000:ℚ) (1409537420253,1413539473068)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (57666036317/51394944000:ℚ) (12838058714541,12852847499767), powerIntervalFromScaled (29157844127/25697472000:ℚ) (13153976702008,13170604799470)⟩,⟨powerIntervalFromScaled (826261637829549239/1000000000000000000:ℚ) (7566985997911,7570039318248), powerIntervalFromScaled (896498152776570689/1000000000000000000:ℚ) (8524771809465,8526740938136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13106093065896,13122440096709), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13334680125341,13352376166919)⟩,⟨powerIntervalFromScaled (808084501084649239/1000000000000000000:ℚ) (7325042194166,7328342483602), powerIntervalFromScaled (869694717641070689/1000000000000000000:ℚ) (8155024691272,8157431818736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23145421407/17131648000:ℚ) (19210784986550,19268671410835), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19602951976389,19663851217334)⟩,⟨powerIntervalFromScaled (176936996043149239/1000000000000000000:ℚ) (796510122426,799431640529), powerIntervalFromScaled (259225525575670689/1000000000000000000:ℚ) (1391499916867,1395476763760)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (29157844127/25697472000:ℚ) (13153976702008,13170604799470), powerIntervalFromScaled (1156183141/1007744000:ℚ) (13474039385593,13492566791481)⟩,⟨powerIntervalFromScaled (830713206876442177/1000000000000000000:ℚ) (7626614823284,7629605544603), powerIntervalFromScaled (56380986176770989/62500000000000000:ℚ) (8602640063712,8604513961185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13334680125341,13352376166919), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13565399673719,13584475730821)⟩,⟨powerIntervalFromScaled (821522312942442177/1000000000000000000:ℚ) (7503665196721,7506784248207), powerIntervalFromScaled (55251589780939739/62500000000000000:ℚ) (8352070363697,8354247020379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19602951976389,19663851217334), powerIntervalFromScaled (14147113619/10278988800:ℚ) (19999395250803,20063377192607)⟩,⟨powerIntervalFromScaled (173632166763842177/1000000000000000000:ℚ) (774870894586,777744039939), powerIntervalFromScaled (16074890711889739/62500000000000000:ℚ) (1375631520224,1379585912333)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1156183141/1007744000:ℚ) (13474039385593,13492566791481), powerIntervalFromScaled (232871063/200761500:ℚ) (13798254578791,13818741869136)⟩,⟨powerIntervalFromScaled (167089529898231999/200000000000000000:ℚ) (7690194518100,7693117750478), powerIntervalFromScaled (453988030720462769/500000000000000000:ℚ) (8684680482364,8686452944318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13565399673719,13584475730821), powerIntervalFromScaled (232871063/200761500:ℚ) (13798254578791,13818741869136)⟩,⟨powerIntervalFromScaled (167089529898231999/200000000000000000:ℚ) (7690194518100,7693117750478), powerIntervalFromScaled (449420016314162769/500000000000000000:ℚ) (8557322387376,8559251831898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14147113619/10278988800:ℚ) (19999395250803,20063377192607), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (34119236063851999/200000000000000000:ℚ) (755158484510,757986802058), powerIntervalFromScaled (127720237459962769/500000000000000000:ℚ) (1361919166653,1365853941378)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB7T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB7T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T30Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T30Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1822845858075,1837134703460), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3696741251512,3713654829207)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (27862063148837299/40000000000000000:ℚ) (5896326459455,5900835413939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (672942137492,681324446805)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35153446581137299/40000000000000000:ℚ) (8280547166276,8282808263982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (33544415080445299/40000000000000000:ℚ) (7732760023168,7735637647848)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3696741251512,3713654829207), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4277699259535,4294394566556)⟩,⟨powerIntervalFromScaled (223832896281520029/500000000000000000:ℚ) (3091029694558,3096285682886), powerIntervalFromScaled (312549841041564671/500000000000000000:ℚ) (5034040291721,5039042594480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (672942137492,681324446805), powerIntervalFromScaled (232871063/642436800:ℚ) (1094564986631,1105729001258)⟩,⟨powerIntervalFromScaled (383266174546420029/500000000000000000:ℚ) (6781390144235,6785202624245), powerIntervalFromScaled (463739796742564671/500000000000000000:ℚ) (8958540247641,8959966055724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3183136299385,3199894911148)⟩,⟨powerIntervalFromScaled (278557879051920029/500000000000000000:ℚ) (4254706530422,4259971121112), powerIntervalFromScaled (377703248376664671/500000000000000000:ℚ) (6638084805877,6642022002149)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4277699259535,4294394566556), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4585451678340,4601881319542)⟩,⟨powerIntervalFromScaled (2083107734308673/3906250000000000:ℚ) (3991379160802,3996687400910), powerIntervalFromScaled (610597181885779289/1000000000000000000:ℚ) (4864344072832,4869419368218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1094564986631,1105729001258), powerIntervalFromScaled (2561581693/6424368000:ℚ) (1347341246936,1359786819732)⟩,⟨powerIntervalFromScaled (13398203593187817/15625000000000000:ℚ) (7988318464797,7990915209451), powerIntervalFromScaled (928910609176179289/1000000000000000000:ℚ) (8978739306543,8980139062802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3183136299385,3199894911148), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3623818235975,3640730889911)⟩,⟨powerIntervalFromScaled (19668456967066259/31250000000000000:ℚ) (5084600049783,5089578992209), powerIntervalFromScaled (720053477900779289/1000000000000000000:ℚ) (6189195819868,6193494264255)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4585451678340,4601881319542), powerIntervalFromScaled (18252371149/25697472000:ℚ) (4743675576235,4759931367146)⟩,⟨powerIntervalFromScaled (561328945349878597/1000000000000000000:ℚ) (4301792285257,4307046542417), powerIntervalFromScaled (598152499394264339/1000000000000000000:ℚ) (4720198611902,4725329194061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/6424368000:ℚ) (1347341246936,1359786819732), powerIntervalFromScaled (5356034449/12848736000:ℚ) (1484440667218,1497486838584)⟩,⟨powerIntervalFromScaled (887573398206078597/1000000000000000000:ℚ) (8401083102939,8403201383036), powerIntervalFromScaled (921963542534664339/1000000000000000000:ℚ) (8880814573446,8882340013313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3623818235975,3640730889911), powerIntervalFromScaled (331943657/513949440:ℚ) (3855794415992,3872687290811)⟩,⟨powerIntervalFromScaled (650053352983378597/1000000000000000000:ℚ) (5330284459265,5335139664516), powerIntervalFromScaled (694315843630764339/1000000000000000000:ℚ) (5868699911763,5873227653963)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (18252371149/25697472000:ℚ) (4743675576235,4759931367146), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984)⟩,⟨powerIntervalFromScaled (563705114257224383/1000000000000000000:ℚ) (4328419878039,4333667960875), powerIntervalFromScaled (299203217912185033/500000000000000000:ℚ) (4723126236357,4728255758331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/12848736000:ℚ) (1484440667218,1497486838584), powerIntervalFromScaled (232871063/535364000:ℚ) (1628758398193,1642373785221)⟩,⟨powerIntervalFromScaled (891554006933524383/1000000000000000000:ℚ) (8456180136463,8458232299976), powerIntervalFromScaled (462164963363035033/500000000000000000:ℚ) (8914132693283,8915615544580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3855794415992,3872687290811), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4095580945168,4112386103918)⟩,⟨powerIntervalFromScaled (644552775063824383/1000000000000000000:ℚ) (5264524677261,5269414639215), powerIntervalFromScaled (343597275924335033/500000000000000000:ℚ) (5780976873309,5785563021500)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4904808818969,4920862711984), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5068859442185,5084682869537)⟩,⟨powerIntervalFromScaled (140884776902548149/250000000000000000:ℚ) (4326557906912,4331806429219), powerIntervalFromScaled (596162582883611463/1000000000000000000:ℚ) (4697276770414,4702415562381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1628758398193,1642373785221), powerIntervalFromScaled (232871063/513949440:ℚ) (1780349963554,1794499859733)⟩,⟨powerIntervalFromScaled (223139352147648149/250000000000000000:ℚ) (8470086497368,8472121891071), powerIntervalFromScaled (923767624961211463/1000000000000000000:ℚ) (8906212055199,8907705047308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4095580945168,4112386103918), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4343216831932,4359863845056)⟩,⟨powerIntervalFromScaled (159005252514573149/250000000000000000:ℚ) (5163037931841,5167979196745), powerIntervalFromScaled (677085370263711463/1000000000000000000:ℚ) (5657166069250,5661831367915)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334), powerIntervalFromScaled (13/64:ℚ) (309687848395,314663617343)⟩ ![
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5068859442185,5084682869537), powerIntervalFromScaled (37913903873/51394944000:ℚ) (5151981255307,5167678575822)⟩,⟨powerIntervalFromScaled (284623503334066077/500000000000000000:ℚ) (4390723884115,4395956596649), powerIntervalFromScaled (117176173361168849/200000000000000000:ℚ) (4579404430216,4584582867134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/513949440:ℚ) (1780349963554,1794499859733), powerIntervalFromScaled (232871063/503872000:ℚ) (1858890271086,1873293393236)⟩,⟨powerIntervalFromScaled (449342762463366077/500000000000000000:ℚ) (8555173627205,8557105696920), powerIntervalFromScaled (182946362933788849/200000000000000000:ℚ) (8779237915373,8780892076859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4343216831932,4359863845056), powerIntervalFromScaled (3552307633/5139494400:ℚ) (4469990237211,4486530999981)⟩,⟨powerIntervalFromScaled (318680882126116077/500000000000000000:ℚ) (5178945117923,5183878530770), powerIntervalFromScaled (131689025566228849/200000000000000000:ℚ) (5431103290057,5435902934974)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (309687848395,314663617343), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (37913903873/51394944000:ℚ) (5151981255307,5167678575822), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5235835381939,5251399261017)⟩,⟨powerIntervalFromScaled (567065772434147233/1000000000000000000:ℚ) (4366168126838,4371407050962), powerIntervalFromScaled (583160494066992897/1000000000000000000:ℚ) (4548375817948,4553563965785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/503872000:ℚ) (1858890271086,1873293393236), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1939269020263,1953915486174)⟩,⟨powerIntervalFromScaled (896814149918447233/1000000000000000000:ℚ) (8529161675981,8531125463195), powerIntervalFromScaled (912469592489092897/1000000000000000000:ℚ) (8747538579734,8749232564945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/5139494400:ℚ) (4469990237211,4486530999981), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4598740220966,4615156211748)⟩,⟨powerIntervalFromScaled (630690077361047233/1000000000000000000:ℚ) (5099942813019,5104914522417), powerIntervalFromScaled (651359595876592897/1000000000000000000:ℚ) (5345938476728,5350785234753)⟩⟩]))

private theorem secondLRRLLChecked : secondLRRLL.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def secondLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (11/64:ℚ) (215161077425,218983596036)⟩ ![
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5235835381939,5251399261017), powerIntervalFromScaled (38477568503/51394944000:ℚ) (5320422798972,5335845838467)⟩,⟨powerIntervalFromScaled (564278902711958733/1000000000000000000:ℚ) (4334857575586,4340104130039), powerIntervalFromScaled (23193718490638407/40000000000000000:ℚ) (4510626193292,4515825742410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1939269020263,1953915486174), powerIntervalFromScaled (12342166339/25697472000:ℚ) (2021492648483,2036372185050)⟩,⟨powerIntervalFromScaled (894226268053658733/1000000000000000000:ℚ) (8493231539682,8495238949428), powerIntervalFromScaled (36379983937342407/40000000000000000:ℚ) (8705976568959,8707722516698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4598740220966,4615156211748), powerIntervalFromScaled (6075760097/8565824000:ℚ) (4729471423103,4745743821146)⟩,⟨powerIntervalFromScaled (623289104444058733/1000000000000000000:ℚ) (5012754294584,5017766212922), powerIntervalFromScaled (25742099134530407/40000000000000000:ℚ) (5252593764255,5257489905286)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/64:ℚ) (215161077425,218983596036), powerIntervalFromScaled (5/32:ℚ) (174794457136,178069466054)⟩ ![
    ⟨⟨powerIntervalFromScaled (38477568503/51394944000:ℚ) (5320422798972,5335845838467), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5405744477402,5421019215937)⟩,⟨powerIntervalFromScaled (140223379316229079/250000000000000000:ℚ) (4296918455857,4302173817372), powerIntervalFromScaled (35996020247876901/62500000000000000:ℚ) (4466300693875,4471513046668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/25697472000:ℚ) (2021492648483,2036372185050), powerIntervalFromScaled (2095839567/4282912000:ℚ) (2105567492409,2120669440600)⟩,⟨powerIntervalFromScaled (222732123699654079/250000000000000000:ℚ) (8447514676590,8449577273148), powerIntervalFromScaled (56614333688433151/62500000000000000:ℚ) (8654701415347,8656511074119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6075760097/8565824000:ℚ) (4729471423103,4745743821146), powerIntervalFromScaled (9230075677/12848736000:ℚ) (4862188434548,4878298122586)⟩,⟨powerIntervalFromScaled (153791406650004079/250000000000000000:ℚ) (4917602022979,4922655318308), powerIntervalFromScaled (39689466347058151/62500000000000000:ℚ) (5151307480893,5156254490750)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (174794457136,178069466054), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5405744477402,5421019215937), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5578594473441,5593549974570)⟩,⟨powerIntervalFromScaled (274127143462778237/500000000000000000:ℚ) (4156207868945,4161491628314), powerIntervalFromScaled (574996921377915971/1000000000000000000:ℚ) (4455662657494,4460877988688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/4282912000:ℚ) (2105567492409,2120669440600), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2279295690769,2294808965368)⟩,⟨powerIntervalFromScaled (439064193922878237/500000000000000000:ℚ) (8270807001925,8273079530061), powerIntervalFromScaled (905014619877215971/1000000000000000000:ℚ) (8643332392844,8645156118619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/12848736000:ℚ) (4862188434548,4878298122586), powerIntervalFromScaled (157715779/214145600:ℚ) (5133598010907,5149323753758)⟩,⟨powerIntervalFromScaled (296338454503378237/500000000000000000:ℚ) (4657210250517,4662363003847), powerIntervalFromScaled (629352525663315971/1000000000000000000:ℚ) (5084150452165,5089129605535)⟩⟩])

private theorem secondLRRLRChecked : secondLRRLR.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split secondLRRLL secondLRRLR

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split secondLRRLLChecked secondLRRLRChecked

private def secondLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (3/32:ℚ) (57398082288,58772974349)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5578594473441,5593549974570), powerIntervalFromScaled (19943365039/25697472000:ℚ) (5754393023104,5768998690313)⟩,⟨powerIntervalFromScaled (538416861890970289/1000000000000000000:ℚ) (4047717527499,4053018487895), powerIntervalFromScaled (35209864269647783/62500000000000000:ℚ) (4324524922719,4329773923537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2279295690769,2294808965368), powerIntervalFromScaled (6753260827/12848736000:ℚ) (2460502420030,2476379871616)⟩,⟨powerIntervalFromScaled (867678743760670289/1000000000000000000:ℚ) (8127424584709,8129863448424), powerIntervalFromScaled (55830481661347783/62500000000000000:ℚ) (8480212386713,8482235548748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5133598010907,5149323753758), powerIntervalFromScaled (9695817803/12848736000:ℚ) (5413004739868,5428266572982)⟩,⟨powerIntervalFromScaled (572490073624070289/1000000000000000000:ℚ) (4427313677533,4432536766118), powerIntervalFromScaled (37991092160485283/62500000000000000:ℚ) (4832493034385,4837581084497)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (57398082288,58772974349), powerIntervalFromScaled (1/16:ℚ) (23714743834,24381456035)⟩ ![
    ⟨⟨powerIntervalFromScaled (19943365039/25697472000:ℚ) (5754393023104,5768998690313), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5933147690004,5947372431950)⟩,⟨powerIntervalFromScaled (526324987260637619/1000000000000000000:ℚ) (3915611591560,3920927804670), powerIntervalFromScaled (274788204871091827/500000000000000000:ℚ) (4170857534031,4176138654329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/12848736000:ℚ) (2460502420030,2476379871616), powerIntervalFromScaled (232871063/428291200:ℚ) (2649235075375,2665426631530)⟩,⟨powerIntervalFromScaled (854519567302637619/1000000000000000000:ℚ) (7947993463394,7950635323683), powerIntervalFromScaled (439482735024791827/500000000000000000:ℚ) (8282327012311,8284586019513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/12848736000:ℚ) (5413004739868,5428266572982), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5700443696056,5715159371105)⟩,⟨powerIntervalFromScaled (549546293345137619/1000000000000000000:ℚ) (4170523651012,4175804832288), powerIntervalFromScaled (291857619032891827/500000000000000000:ℚ) (4554697833397,4559884027425)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (23714743834,24381456035), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5933147690004,5947372431950), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (98729648357877817/200000000000000000:ℚ) (3565622651441,3570947486394), powerIntervalFromScaled (267187615499912769/500000000000000000:ℚ) (4003408227107,4008715008948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/428291200:ℚ) (2649235075375,2665426631530), powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810)⟩,⟨powerIntervalFromScaled (163665717540677817/200000000000000000:ℚ) (7461089506645,7464252320602), powerIntervalFromScaled (431383246231362769/500000000000000000:ℚ) (8060296133855,8062811619505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5700443696056,5715159371105), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (98729648357877817/200000000000000000:ℚ) (3565622651441,3570947486394), powerIntervalFromScaled (278822815197312769/500000000000000000:ℚ) (4260619287714,4265882621997)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7068167004677,7079426147250)⟩,⟨powerIntervalFromScaled (16789895411/40000000000:ℚ) (2813518339517,2818686106576), powerIntervalFromScaled (510107749437029711/1000000000000000000:ℚ) (3740622765485,3745949214637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810), powerIntervalFromScaled (698613189/1070728000:ℚ) (3942172397715,3959041339310)⟩,⟨powerIntervalFromScaled (731785866069/1000000000000:ℚ) (6337065156787,6341249640259), powerIntervalFromScaled (835117147756529711/1000000000000000000:ℚ) (7685750746143,7688678720293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7595635667405,7605223756913)⟩,⟨powerIntervalFromScaled (3671676243087/10000000000000:ℚ) (2313881171008,2318787143933), powerIntervalFromScaled (510107749437029711/1000000000000000000:ℚ) (3740622765485,3745949214637)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7068167004677,7079426147250), powerIntervalFromScaled (11239927937/12848736000:ℚ) (7470485097270,7480485277149)⟩,⟨powerIntervalFromScaled (391760103166984029/1000000000000000000:ℚ) (2543735277127,2548779269838), powerIntervalFromScaled (450699812973641267/1000000000000000000:ℚ) (3121680658994,3126944118029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (3942172397715,3959041339310), powerIntervalFromScaled (4424550197/6424368000:ℚ) (4435314310483,4451885792836)⟩,⟨powerIntervalFromScaled (694620051598284029/1000000000000000000:ℚ) (5872456544843,5876981743334), powerIntervalFromScaled (763299273669841267/1000000000000000000:ℚ) (6739647398150,6743496662268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7595635667405,7605223756913), powerIntervalFromScaled (1179165737/1284873600:ℚ) (8293111248620,8300234204050)⟩,⟨powerIntervalFromScaled (309785210476884029/1000000000000000000:ℚ) (1805204599534,1809682041151), powerIntervalFromScaled (397952946700841267/1000000000000000000:ℚ) (2602689628532,2607764061549)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (11239927937/12848736000:ℚ) (7470485097270,7480485277149), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7884885179755,7893485021604)⟩,⟨powerIntervalFromScaled (367672878241907103/1000000000000000000:ℚ) (2318534069200,2323443153332), powerIntervalFromScaled (109081023927276851/250000000000000000:ℚ) (2977300375801,2982524764623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/6424368000:ℚ) (4435314310483,4451885792836), powerIntervalFromScaled (232871063/321218400:ℚ) (4960060139060,4976039178523)⟩,⟨powerIntervalFromScaled (659417462550007103/1000000000000000000:ℚ) (5442823395064,5447616404554), powerIntervalFromScaled (184960293596951851/250000000000000000:ℚ) (6439225845798,6443328674102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/1284873600:ℚ) (8293111248620,8300234204050), powerIntervalFromScaled (510724979/535364000:ℚ) (9023867264980,9028119920060)⟩,⟨powerIntervalFromScaled (254209388396307103/1000000000000000000:ℚ) (1352341344600,1356262298392), powerIntervalFromScaled (88515370143526851/250000000000000000:ℚ) (2194223380203,2199044609157)⟩⟩]))

private theorem secondRLLChecked : secondRLL.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7884885179755,7893485021604), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8311421234798,8318475761473)⟩,⟨powerIntervalFromScaled (175379215202414967/500000000000000000:ℚ) (2164384622309,2169183266408), powerIntervalFromScaled (429569399960021403/1000000000000000000:ℚ) (2910209646573,2915412460241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (4960060139060,4976039178523), powerIntervalFromScaled (1630097441/2141456000:ℚ) (5516703133102,5531775800043)⟩,⟨powerIntervalFromScaled (314714213273914967/500000000000000000:ℚ) (5085046193979,5090024927023), powerIntervalFromScaled (722051904029521403/1000000000000000000:ℚ) (6214305119469,6218584569205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9023867264980,9028119920060), powerIntervalFromScaled (6361570811/6424368000:ℚ) (9788136631625,9789098160707)⟩,⟨powerIntervalFromScaled (101848095240714967/500000000000000000:ℚ) (978457237940,981753795599), powerIntervalFromScaled (315671191437521403/1000000000000000000:ℚ) (1855528567183,1860056818351)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8311421234798,8318475761473), powerIntervalFromScaled (355453673/377904000:ℚ) (8750146172728,8755506864746)⟩,⟨powerIntervalFromScaled (341462205686120711/1000000000000000000:ℚ) (2081101045039,2085833473673), powerIntervalFromScaled (3365423160804529/7812500000000000:ℚ) (2922140543412,2927347356044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/2141456000:ℚ) (5516703133102,5531775800043), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6105524746596,6119358795626)⟩,⟨powerIntervalFromScaled (605077012598120711/1000000000000000000:ℚ) (4800235764056,4805336422063), powerIntervalFromScaled (5548796677754529/7812500000000000:ℚ) (6066435228578,6070824406991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6361570811/6424368000:ℚ) (9788136631625,9789098160707), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10583379431804,10586145113078)⟩,⟨powerIntervalFromScaled (158398380852920711/1000000000000000000:ℚ) (677598250686,680242747919), powerIntervalFromScaled (8846957028133741/31250000000000000:ℚ) (1582644889013,1586872425415)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8750146172728,8755506864746), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9201111877707,9204626730383)⟩,⟨powerIntervalFromScaled (170071759863685329/500000000000000000:ℚ) (2069370868581,2074093587578), powerIntervalFromScaled (440223243029263723/1000000000000000000:ℚ) (3016247421648,3021483327976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6105524746596,6119358795626), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6726795642281,6739041093828)⟩,⟨powerIntervalFromScaled (293351041691435329/500000000000000000:ℚ) (4588784306825,4593959748194), powerIntervalFromScaled (704685385642463723/1000000000000000000:ℚ) (5997178836945,6001617623373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10583379431804,10586145113078), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11411167935072,11418111793066)⟩,⟨powerIntervalFromScaled (59397506729535329/500000000000000000:ℚ) (445079856837,447088728178), powerIntervalFromScaled (256899917121663723/1000000000000000000:ℚ) (1373301172846,1377252245102)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229)⟩ ![
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9201111877707,9204626730383), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9431200961725,9433734818933)⟩,⟨powerIntervalFromScaled (11572510978022639/31250000000000000:ℚ) (2342962861066,2347888058539), powerIntervalFromScaled (425416143824148101/1000000000000000000:ℚ) (2869197838691,2874386364325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6726795642281,6739041093828), powerIntervalFromScaled (10944939961/12848736000:ℚ) (7049681420583,7060995937473)⟩,⟨powerIntervalFromScaled (18987319982585139/31250000000000000:ℚ) (4829436216944,4834525475218), powerIntervalFromScaled (672847767366748101/1000000000000000000:ℚ) (5605518743434,5610215906099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11411167935072,11418111793066), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11837689587738,11846896199503)⟩,⟨powerIntervalFromScaled (4031381663741389/31250000000000000:ℚ) (502046493336,504224599320), powerIntervalFromScaled (204410538087648101/1000000000000000000:ℚ) (983473943747,986780100873)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1917131892659,1931712896229), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9431200961725,9433734818933), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9664369250885,9665882829291)⟩,⟨powerIntervalFromScaled (377294763474162771/1000000000000000000:ℚ) (2407702340550,2412668466725), powerIntervalFromScaled (217577327304429971/500000000000000000:ℚ) (2965650456389,2970871257218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10944939961/12848736000:ℚ) (7049681420583,7060995937473), powerIntervalFromScaled (232871063/267682000:ℚ) (7380776569416,7391066248368)⟩,⟨powerIntervalFromScaled (604776421566462771/1000000000000000000:ℚ) (4796752569423,4801854570132), powerIntervalFromScaled (336653304361529971/500000000000000000:ℚ) (5611103822210,5615797572213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11837689587738,11846896199503), powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174)⟩,⟨powerIntervalFromScaled (115458096585862771/1000000000000000000:ℚ) (426935140088,428887945677), powerIntervalFromScaled (97252896003779971/500000000000000000:ℚ) (914643137787,917814265451)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9664369250885,9665882829291), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9900622960865,9901076556605)⟩,⟨powerIntervalFromScaled (15457447192442701/40000000000000000:ℚ) (2493394762599,2498411198512), powerIntervalFromScaled (55883790562204879/125000000000000000:ℚ) (3085025232396,3090279705832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7380776569416,7391066248368), powerIntervalFromScaled (11410682087/12848736000:ℚ) (7720112260038,7729281126243)⟩,⟨powerIntervalFromScaled (24144628913890701/40000000000000000:ℚ) (4783310091296,4788417239484), powerIntervalFromScaled (84428699080567379/125000000000000000:ℚ) (5636967893507,5641645735044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12716109006751,12730197377612)⟩,⟨powerIntervalFromScaled (4140963908414701/40000000000000000:ℚ) (364035306616,365784760051), powerIntervalFromScaled (23280131573104879/125000000000000000:ℚ) (858429516533,861484816216)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2518556487388,2534537413528), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9900622960865,9901076556605), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10139321742675,10139968250819)⟩,⟨powerIntervalFromScaled (99427067861089343/250000000000000000:ℚ) (2600352305703,2605425568973), powerIntervalFromScaled (115297072308694781/250000000000000000:ℚ) (3228371203797,3233657297133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11410682087/12848736000:ℚ) (7720112260038,7729281126243), powerIntervalFromScaled (232871063/256974720:ℚ) (8067719135597,8075669171857)⟩,⟨powerIntervalFromScaled (151034544835139343/250000000000000000:ℚ) (4789359379042,4794464217552), powerIntervalFromScaled (169809839829369781/250000000000000000:ℚ) (5683475809615,5688124613845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12716109006751,12730197377612), powerIntervalFromScaled (429003239/377904000:ℚ) (13168054297503,13184765181245)⟩,⟨powerIntervalFromScaled (23307144600439343/250000000000000000:ℚ) (312382631072,313953367255), powerIntervalFromScaled (44909921161544781/250000000000000000:ℚ) (814345810585,817306556875)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679)⟩ ![
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10139321742675,10139968250819), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10380624077043,10382411224494)⟩,⟨powerIntervalFromScaled (25697072291110377/62500000000000000:ℚ) (2729764093723,2734897620625), powerIntervalFromScaled (477597111423007151/1000000000000000000:ℚ) (3397534327704,3402845912679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8067719135597,8075669171857), powerIntervalFromScaled (232871063/251936000:ℚ) (8423627330592,8430258505479)⟩,⟨powerIntervalFromScaled (37898026784954127/62500000000000000:ℚ) (4815209529743,4820304374054), powerIntervalFromScaled (684757372130807151/1000000000000000000:ℚ) (5751050551686,5755656185912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13168054297503,13184765181245), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13628521126106,13647977917516)⟩,⟨powerIntervalFromScaled (5287280459722877/62500000000000000:ℚ) (271047027395,272465873953), powerIntervalFromScaled (174723855940207151/1000000000000000000:ℚ) (781998205365,784887378861)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679), powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640)⟩ ![
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10380624077043,10382411224494), powerIntervalFromScaled (52569184253/51394944000:ℚ) (10502423438780,10504796235273)⟩,⟨powerIntervalFromScaled (219578957127702697/500000000000000000:ℚ) (3005590424592,3010823252150), powerIntervalFromScaled (11864108727981379/25000000000000000:ℚ) (3366063842769,3371371626946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/251936000:ℚ) (8423627330592,8430258505479), powerIntervalFromScaled (23985719489/25697472000:ℚ) (8604703705366,8610637315807)⟩,⟨powerIntervalFromScaled (314286903101002697/500000000000000000:ℚ) (5074963295787,5079946747036), powerIntervalFromScaled (16756600594108879/25000000000000000:ℚ) (5574101850040,5578818059241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13628521126106,13647977917516), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13861957309240,13882833861324)⟩,⟨powerIntervalFromScaled (50677075825152697/500000000000000000:ℚ) (352942538550,354654564236), powerIntervalFromScaled (3744366105323879/25000000000000000:ℚ) (624390008429,626901029618)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3396632025142,3413498007640), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (52569184253/51394944000:ℚ) (10502423438780,10504796235273), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10624989198006,10627957931343)⟩,⟨powerIntervalFromScaled (223964501854469099/500000000000000000:ℚ) (3093684984177,3098941637033), powerIntervalFromScaled (484124427389481357/1000000000000000000:ℚ) (3465579680918,3470898046856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23985719489/25697472000:ℚ) (8604703705366,8610637315807), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8787866489242,8793076784335)⟩,⟨powerIntervalFromScaled (315708559204869099/500000000000000000:ℚ) (5108533404841,5113501035214), powerIntervalFromScaled (673896400730881357/1000000000000000000:ℚ) (5618285426507,5622974776507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13861957309240,13882833861324), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14097532469857,14119860269564)⟩,⟨powerIntervalFromScaled (49369384943419099/500000000000000000:ℚ) (339717558769,341384299493), powerIntervalFromScaled (148171040343481357/1000000000000000000:ℚ) (614648202608,617134089313)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949)⟩ ![
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10624989198006,10627957931343), powerIntervalFromScaled (3125461699/3023232000:ℚ) (10748322051669,10751897060574)⟩,⟨powerIntervalFromScaled (457270154410844619/1000000000000000000:ℚ) (3188383007984,3193661224993), powerIntervalFromScaled (494253180951878781/1000000000000000000:ℚ) (3572007514662,3577332623354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8787866489242,8793076784335), powerIntervalFromScaled (1630097441/1713164800:ℚ) (8973119313987,8977580298572)⟩,⟨powerIntervalFromScaled (634701830611044619/1000000000000000000:ℚ) (5147401790799,5152350704887), powerIntervalFromScaled (677965451828278781/1000000000000000000:ℚ) (5667911107581,5672569691161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14097532469857,14119860269564), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14335249433660,14359060178316)⟩,⟨powerIntervalFromScaled (96553842636644619/1000000000000000000:ℚ) (328792145800,330420912998), powerIntervalFromScaled (146998853766778781/1000000000000000000:ℚ) (607557878889,610025331453)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3787882200188,3804787669949), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (3125461699/3023232000:ℚ) (10748322051669,10751897060574), powerIntervalFromScaled (26707340599/25697472000:ℚ) (10872422693639,10876614367572)⟩,⟨powerIntervalFromScaled (116796062768950143/250000000000000000:ℚ) (3289869008886,3295165819261), powerIntervalFromScaled (504953254902291453/1000000000000000000:ℚ) (3685535220380,3690862465986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1713164800:ℚ) (8973119313987,8977580298572), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9160465782848,9164151219095)⟩,⟨powerIntervalFromScaled (159607641480875143/250000000000000000:ℚ) (5191636814402,5196563911717), powerIntervalFromScaled (682473528670491453/1000000000000000000:ℚ) (5723051569199,5727675230618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14335249433660,14359060178316), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14575111008265,14600436604461)⟩,⟨powerIntervalFromScaled (23700506846725143/250000000000000000:ℚ) (320114251836,321712482365), powerIntervalFromScaled (146260516703191453/1000000000000000000:ℚ) (603105167501,605560982176)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020)⟩ ![
    ⟨⟨powerIntervalFromScaled (26707340599/25697472000:ℚ) (10872422693639,10876614367572), powerIntervalFromScaled (53696513513/51394944000:ℚ) (10997291814736,11002110593715)⟩,⟨powerIntervalFromScaled (119418529669000453/250000000000000000:ℚ) (3398334621511,3403646297622), powerIntervalFromScaled (25811362011068369/50000000000000000:ℚ) (3806357216488,3811681180478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9160465782848,9164151219095), powerIntervalFromScaled (24917203741/25697472000:ℚ) (9349909471038,9352792880022)⟩,⟨powerIntervalFromScaled (160651472511325453/250000000000000000:ℚ) (5241311318250,5246213266458), powerIntervalFromScaled (34371146565023369/50000000000000000:ℚ) (5783783672429,5788367981509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14575111008265,14600436604461), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14817119983456,14843992545950)⟩,⟨powerIntervalFromScaled (23371480863125453/250000000000000000:ℚ) (313643091352,315218328626), powerIntervalFromScaled (7297920437938369/50000000000000000:ℚ) (601286217340,603737264189)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (53696513513/51394944000:ℚ) (10997291814736,11002110593715), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11122930102764,11128386477176)⟩,⟨powerIntervalFromScaled (61092815634961047/125000000000000000:ℚ) (3513978349690,3519300359742), powerIntervalFromScaled (52807767612130067/100000000000000000:ℚ) (3934674224084,3939988629359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24917203741/25697472000:ℚ) (9349909471038,9352792880022), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9541453926219,9543508589465)⟩,⟨powerIntervalFromScaled (80903789231348547/125000000000000000:ℚ) (5296502667540,5301375875310), powerIntervalFromScaled (69281591049110067/100000000000000000:ℚ) (5850188482937,5854728708853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14817119983456,14843992545950), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15061279131434,15089730982063)⟩,⟨powerIntervalFromScaled (11576009323873547/125000000000000000:ℚ) (309350035737,310909912233), powerIntervalFromScaled (14609485924930067/100000000000000000:ℚ) (602107552250,604560752966)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (89/128:ℚ) (4528480277665,4544966435199)⟩ ![
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11122930102764,11128386477176), powerIntervalFromScaled (108238523971/102789888000:ℚ) (11186037898497,11191817020212)⟩,⟨powerIntervalFromScaled (126688689196871923/250000000000000000:ℚ) (3704759066093,3710086168204), powerIntervalFromScaled (527928309654556031/1000000000000000000:ℚ) (3933048543191,3938363107861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9541453926219,9543508589465), powerIntervalFromScaled (50533020671/51394944000:ℚ) (9638015042657,9639645239163)⟩,⟨powerIntervalFromScaled (165492983723096923/250000000000000000:ℚ) (5473651848360,5478427230023), powerIntervalFromScaled (686075927309056031/1000000000000000000:ℚ) (5767235111233,5771830235034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15061279131434,15089730982063), powerIntervalFromScaled (48865293/40309760:ℚ) (15184165881782,15213419561588)⟩,⟨powerIntervalFromScaled (26148625662471923/250000000000000000:ℚ) (369546951306,371314817945), powerIntervalFromScaled (134093406787556031/1000000000000000000:ℚ) (531240321013,533501446251)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4528480277665,4544966435199), powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495)⟩ ![
    ⟨⟨powerIntervalFromScaled (108238523971/102789888000:ℚ) (11186037898497,11191817020212), powerIntervalFromScaled (54260178143/51394944000:ℚ) (11249338242536,11255442752959)⟩,⟨powerIntervalFromScaled (102563583427220877/200000000000000000:ℚ) (3769690320770,3775015875414), powerIntervalFromScaled (106839254532881131/200000000000000000:ℚ) (4001449826648,4006756849472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50533020671/51394944000:ℚ) (9638015042657,9639645239163), powerIntervalFromScaled (25382945867/25697472000:ℚ) (9735102668968,9736301629972)⟩,⟨powerIntervalFromScaled (132946405886960877/200000000000000000:ℚ) (5507023507662,5511779524290), powerIntervalFromScaled (137799711649681131/200000000000000000:ℚ) (5803159941747,5807731501151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48865293/40309760:ℚ) (15184165881782,15213419561588), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15307591207057,15337654873670)⟩,⟨powerIntervalFromScaled (20919341013000877/200000000000000000:ℚ) (369558318717,371326223208), powerIntervalFromScaled (26876694867181131/200000000000000000:ℚ) (532919892932,535185722332)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495), powerIntervalFromScaled (91/128:ℚ) (4753270188275,4769514651102)⟩ ![
    ⟨⟨powerIntervalFromScaled (54260178143/51394944000:ℚ) (11249338242536,11255442752959), powerIntervalFromScaled (108802188601/102789888000:ℚ) (11312831220019,11319263766801)⟩,⟨powerIntervalFromScaled (32439212092142299/62500000000000000:ℚ) (3836556169282,3841878439169), powerIntervalFromScaled (270304786718260719/500000000000000000:ℚ) (4071821000092,4077118498516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25382945867/25697472000:ℚ) (9735102668968,9736301629972), powerIntervalFromScaled (16999587599/17131648000:ℚ) (9832717241068,9833478168287)⟩,⟨powerIntervalFromScaled (41725372082854799/62500000000000000:ℚ) (5541839373652,5546574875500), powerIntervalFromScaled (346016565396660719/500000000000000000:ℚ) (5840535134377,5845081836721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15307591207057,15337654873670), powerIntervalFromScaled (62768990701/51394944000:ℚ) (15431555448946,15462437285581)⟩,⟨powerIntervalFromScaled (6544377599767299/62500000000000000:ℚ) (370143435855,371913288030), powerIntervalFromScaled (67392138492210719/500000000000000000:ℚ) (535243401996,537515726446)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4753270188275,4769514651102), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (108802188601/102789888000:ℚ) (11312831220019,11319263766801), powerIntervalFromScaled (27271005229/25697472000:ℚ) (11376516915902,11383280152929)⟩,⟨powerIntervalFromScaled (21015340422747339/40000000000000000:ℚ) (3905383947047,3910701074805), powerIntervalFromScaled (273584256467805341/500000000000000000:ℚ) (4144189213249,4149475081948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16999587599/17131648000:ℚ) (9832717241068,9833478168287), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9930859193233,9931175258960)⟩,⟨powerIntervalFromScaled (26823759998623339/40000000000000000:ℚ) (5578111074714,5582824867541), powerIntervalFromScaled (347589955415355341/500000000000000000:ℚ) (5879372170923,5883892677588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62768990701/51394944000:ℚ) (15431555448946,15462437285581), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15556058948081,15587767163476)⟩,⟨powerIntervalFromScaled (4197392380559339/40000000000000000:ℚ) (371304697916,373078411617), powerIntervalFromScaled (67648045021455341/500000000000000000:ℚ) (538215085409,540495695469)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (93/128:ℚ) (4983966264604,4999912040760)⟩ ![
    ⟨⟨powerIntervalFromScaled (27271005229/25697472000:ℚ) (11376516915902,11383280152929), powerIntervalFromScaled (109365853231/102789888000:ℚ) (11440395414959,11447492002341)⟩,⟨powerIntervalFromScaled (4255092721418741/8000000000000000:ℚ) (3976201353507,3981511358734), powerIntervalFromScaled (13846834733356611/25000000000000000:ℚ) (4218581958105,4223853966132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9930859193233,9931175258960), powerIntervalFromScaled (3027323819/3023232000:ℚ) (10029393305306,10029528958122)⟩,⟨powerIntervalFromScaled (5389463156793941/8000000000000000:ℚ) (5615685333785,5620376278336), powerIntervalFromScaled (17460979040029111/25000000000000000:ℚ) (5919682797658,5924175722371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15556058948081,15587767163476), powerIntervalFromScaled (63234732827/51394944000:ℚ) (15681102044047,15713644872393)⟩,⟨powerIntervalFromScaled (842170425377141/8000000000000000:ℚ) (373045333515,374824825453), powerIntervalFromScaled (3397979652909111/25000000000000000:ℚ) (541839896629,544130581122)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4983966264604,4999912040760), powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262)⟩ ![
    ⟨⟨powerIntervalFromScaled (109365853231/102789888000:ℚ) (11440395414959,11447492002341), powerIntervalFromScaled (54823842773/51394944000:ℚ) (11504466801782,11511899405841)⟩,⟨powerIntervalFromScaled (134634237777257119/250000000000000000:ℚ) (4049036444323,4054337220642), powerIntervalFromScaled (280362249034558239/500000000000000000:ℚ) (4295027061479,4300282849409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3023232000:ℚ) (10029393305306,10029528958122), powerIntervalFromScaled (8616229331/8565824000:ℚ) (10128132709132,10128726966775)⟩,⟨powerIntervalFromScaled (169213548753907119/250000000000000000:ℚ) (5654344685315,5659011742307), powerIntervalFromScaled (350912354517208239/500000000000000000:ℚ) (5961647355566,5966111144982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63234732827/51394944000:ℚ) (15681102044047,15713644872393), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15806685075388,15840070776269)⟩,⟨powerIntervalFromScaled (26429953516557119/250000000000000000:ℚ) (375369407471,377156596063), powerIntervalFromScaled (68326917580158239/500000000000000000:ℚ) (546123504140,548426048714)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262), powerIntervalFromScaled (95/128:ℚ) (5220591665425,5236180262950)⟩ ![
    ⟨⟨powerIntervalFromScaled (54823842773/51394944000:ℚ) (11504466801782,11511899405841), powerIntervalFromScaled (109929517861/102789888000:ℚ) (11568731160781,11576502454041)⟩,⟨powerIntervalFromScaled (545334909282387839/1000000000000000000:ℚ) (4123917623653,4129206935776), powerIntervalFromScaled (11354442637888171/20000000000000000:ℚ) (4373552677660,4378789754754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8616229331/8565824000:ℚ) (10128132709132,10128726966775), powerIntervalFromScaled (51930247049/51394944000:ℚ) (10227393870729,10228453648643)⟩,⟨powerIntervalFromScaled (680139789822187839/1000000000000000000:ℚ) (5694485459360,5699127308961), powerIntervalFromScaled (14107110823188171/20000000000000000:ℚ) (6005512232532,6009945110734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15806685075388,15840070776269), powerIntervalFromScaled (21233491651/17131648000:ℚ) (15932808379617,15967045237943)⟩,⟨powerIntervalFromScaled (106280630892187839/1000000000000000000:ℚ) (378281821093,380078625270), powerIntervalFromScaled (2750006090676171/20000000000000000:ℚ) (551072288592,553388474258)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5220591665425,5236180262950), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (109929517861/102789888000:ℚ) (11568731160781,11576502454041), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11633188576188,11641301237365)⟩,⟨powerIntervalFromScaled (22091231111272473/40000000000000000:ℚ) (4200873636499,4206149117287), powerIntervalFromScaled (35929161308408797/62500000000000000:ℚ) (4454187281133,4459403022500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51930247049/51394944000:ℚ) (10227393870729,10228453648643), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10327177188898,10328709431592)⟩,⟨powerIntervalFromScaled (27341598334364473/40000000000000000:ℚ) (5736120194230,5740735465985), powerIntervalFromScaled (44312519371233797/62500000000000000:ℚ) (6050898845742,6055299252727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21233491651/17131648000:ℚ) (15932808379617,15967045237943), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16059472293218,16094568619164)⟩,⟨powerIntervalFromScaled (4278161584076473/40000000000000000:ℚ) (381788309981,383596647965), powerIntervalFromScaled (8653678690683797/62500000000000000:ℚ) (556693338367,559024940001)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (97/128:ℚ) (5463169144598,5478340593187)⟩ ![
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11633188576188,11641301237365), powerIntervalFromScaled (110493182491/102789888000:ℚ) (11697839132054,11706295846044)⟩,⟨powerIntervalFromScaled (559374866912741579/1000000000000000000:ℚ) (4279933561141,4285192708682), powerIntervalFromScaled (582158132734304803/1000000000000000000:ℚ) (4536959659398,4542151303166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10327177188898,10328709431592), powerIntervalFromScaled (698613189/685265920:ℚ) (10427483060958,10429494741917)⟩,⟨powerIntervalFromScaled (687054977325441579/1000000000000000000:ℚ) (5779261704462,5783848975520), powerIntervalFromScaled (712759271463304803/1000000000000000000:ℚ) (6097820205172,6102186525441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16059472293218,16094568619164), powerIntervalFromScaled (64166217079/51394944000:ℚ) (16186677151657,16222641280596)⟩,⟨powerIntervalFromScaled (107740323457541579/1000000000000000000:ℚ) (385895439424,387717227462), powerIntervalFromScaled (139529761031304803/1000000000000000000:ℚ) (562994443637,565343228455)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5463169144598,5478340593187), powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245)⟩ ![
    ⟨⟨powerIntervalFromScaled (110493182491/102789888000:ℚ) (11697839132054,11706295846044), powerIntervalFromScaled (55387507403/51394944000:ℚ) (11762682912253,11771486370123)⟩,⟨powerIntervalFromScaled (283308742127435931/500000000000000000:ℚ) (4361126801676,4366366976363), powerIntervalFromScaled (117919414461760481/200000000000000000:ℚ) (4621898905888,4627063550387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/685265920:ℚ) (10427483060958,10429494741917), powerIntervalFromScaled (26314430119/25697472000:ℚ) (10528311882758,10530810004356)⟩,⟨powerIntervalFromScaled (345342560415785931/500000000000000000:ℚ) (5823923079766,5828480873095), powerIntervalFromScaled (143326535883680481/200000000000000000:ℚ) (6146289583105,6150620143924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64166217079/51394944000:ℚ) (16186677151657,16222641280596), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16314423289387,16351263581830)⟩,⟨powerIntervalFromScaled (54319881542085931/500000000000000000:ℚ) (390610597483,392447748541), powerIntervalFromScaled (28142654069700481/200000000000000000:ℚ) (569984088990,572351814985)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245), powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368)⟩ ![
    ⟨⟨powerIntervalFromScaled (55387507403/51394944000:ℚ) (11762682912253,11771486370123), powerIntervalFromScaled (6532755713/6046464000:ℚ) (11827720000483,11836872899455)⟩,⟨powerIntervalFromScaled (143502233678571621/250000000000000000:ℚ) (4444483080653,4449701502270), powerIntervalFromScaled (18661990068453781/31250000000000000:ℚ) (4709034412983,4714169013932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26314430119/25697472000:ℚ) (10528311882758,10530810004356), powerIntervalFromScaled (52861731301/51394944000:ℚ) (10629664048690,10632655642101)⟩,⟨powerIntervalFromScaled (173607665112421621/250000000000000000:ℚ) (5870117683822,5874644466422), powerIntervalFromScaled (2814924941953207/3906250000000000:ℚ) (6196320512728,6200613582378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16314423289387,16351263581830), powerIntervalFromScaled (12926391841/10278988800:ℚ) (16442711039856,16480435881387)⟩,⟨powerIntervalFromScaled (27413159130271621/250000000000000000:ℚ) (395941985880,397796408288), powerIntervalFromScaled (4437801389910031/31250000000000000:ℚ) (577671444704,580059859041)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (6532755713/6046464000:ℚ) (11827720000483,11836872899455), powerIntervalFromScaled (27834669859/25697472000:ℚ) (11892950480263,11902455523709)⟩,⟨powerIntervalFromScaled (581549520572840509/1000000000000000000:ℚ) (4530032431812,4535226176629), powerIntervalFromScaled (604918242475807327/1000000000000000000:ℚ) (4798395865144,4803497232851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52861731301/51394944000:ℚ) (10629664048690,10632655642101), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10731539951700,10735032076812)⟩,⟨powerIntervalFromScaled (698291865262540509/1000000000000000000:ℚ) (5917859152959,5922353334067), powerIntervalFromScaled (724723837655107327/1000000000000000000:ℚ) (6247926786613,6252180572646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12926391841/10278988800:ℚ) (16442711039856,16480435881387), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16571540735512,16610158536729)⟩,⟨powerIntervalFromScaled (110779219270840509/1000000000000000000:ℚ) (401898608826,403772204863), powerIntervalFromScaled (143419138538507327/1000000000000000000:ℚ) (586066356769,588477194149)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561)⟩ ![
    ⟨⟨powerIntervalFromScaled (27834669859/25697472000:ℚ) (11892950480263,11902455523709), powerIntervalFromScaled (111620511751/102789888000:ℚ) (11958374434936,11968234332366)⟩,⟨powerIntervalFromScaled (589239541537727539/1000000000000000000:ℚ) (4617805192948,4622971190826), powerIntervalFromScaled (612801030870613409/1000000000000000000:ℚ) (4890013232163,4895078028731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10731539951700,10735032076812), powerIntervalFromScaled (53327473427/51394944000:ℚ) (10833939983300,10837939728627)⟩,⟨powerIntervalFromScaled (702269001911627539/1000000000000000000:ℚ) (5967161394705,5971621323999), powerIntervalFromScaled (728942083726913409/1000000000000000000:ℚ) (6301122455109,6305335102591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16571540735512,16610158536729), powerIntervalFromScaled (21699233777/17131648000:ℚ) (16700912707809,16740431904259)⟩,⟨powerIntervalFromScaled (112019784348427539/1000000000000000000:ℚ) (408490259942,410384924371), powerIntervalFromScaled (144942005345713409/1000000000000000000:ℚ) (595179335754,597614316732)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561), powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005)⟩ ![
    ⟨⟨powerIntervalFromScaled (111620511751/102789888000:ℚ) (11958374434936,11968234332366), powerIntervalFromScaled (55951172033/51394944000:ℚ) (12023991947673,12034209414723)⟩,⟨powerIntervalFromScaled (23883171791533197/40000000000000000:ℚ) (4707831998891,4712967030393), powerIntervalFromScaled (124166464546790169/200000000000000000:ℚ) (4983916762524,4988941499071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53327473427/51394944000:ℚ) (10833939983300,10837939728627), powerIntervalFromScaled (5356034449/5139494400:ℚ) (10936864533579,10941379016178)⟩,⟨powerIntervalFromScaled (28254493385713197/40000000000000000:ℚ) (6018038586221,6022462552014), powerIntervalFromScaled (146655153579510169/200000000000000000:ℚ) (6355921824619,6360091414376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21699233777/17131648000:ℚ) (16700912707809,16740431904259), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16830827287217,16871256339336)⟩,⟨powerIntervalFromScaled (4534984093081197/40000000000000000:ℚ) (415727507432,417645125977), powerIntervalFromScaled (29315699089330169/200000000000000000:ℚ) (605021544622,607482373888)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005), powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026)⟩ ![
    ⟨⟨powerIntervalFromScaled (55951172033/51394944000:ℚ) (12023991947673,12034209414723), powerIntervalFromScaled (112184176381/102789888000:ℚ) (12089803101469,12100380859891)⟩,⟨powerIntervalFromScaled (605069075022654057/1000000000000000000:ℚ) (4800143774611,4805244468125), powerIntervalFromScaled (314506195559945997/500000000000000000:ℚ) (5080136976882,5085118010768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/5139494400:ℚ) (10936864533579,10941379016178), powerIntervalFromScaled (17931071851/17131648000:ℚ) (11040313991215,11045350356600)⟩,⟨powerIntervalFromScaled (710572125351754057/1000000000000000000:ℚ) (6070505172625,6074891400061), powerIntervalFromScaled (368862566264645997/500000000000000000:ℚ) (6412339455788,6416464002645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16830827287217,16871256339336), powerIntervalFromScaled (65563443457/51394944000:ℚ) (16961284803225,17002632196277)⟩,⟨powerIntervalFromScaled (114843941384054057/1000000000000000000:ℚ) (423621677705,425564125456), powerIntervalFromScaled (74164428582745997/500000000000000000:ℚ) (615604785604,618093150215)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (112184176381/102789888000:ℚ) (12089803101469,12100380859891), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12155807979145,12166748756796)⟩,⟨powerIntervalFromScaled (122641834900445039/200000000000000000:ℚ) (4894771728452,4899834557327), powerIntervalFromScaled (127468301363984007/200000000000000000:ℚ) (5178704661686,5183638193752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17931071851/17131648000:ℚ) (11040313991215,11045350356600), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11144288743487,11149854165542)⟩,⟨powerIntervalFromScaled (142979726725525039/200000000000000000:ℚ) (6124575865216,6128922514454), powerIntervalFromScaled (148458083569064007/200000000000000000:ℚ) (6470390161604,6474467612623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65563443457/51394944000:ℚ) (16961284803225,17002632196277), powerIntervalFromScaled (548302621/428291200:ℚ) (17092285584348,17134559828364)⟩,⟨powerIntervalFromScaled (23285613469085039/200000000000000000:ℚ) (432184837602,434153977367), powerIntervalFromScaled (30038667328864007/200000000000000000:ℚ) (626941486232,629459053816)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497)⟩ ![
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12155807979145,12166748756796), powerIntervalFromScaled (112747841011/102789888000:ℚ) (12222006663350,12233313194184)⟩,⟨powerIntervalFromScaled (124299976618978153/200000000000000000:ℚ) (4991747345491,4996768625176), powerIntervalFromScaled (645819938402649193/1000000000000000000:ℚ) (5279650862909,5284532934732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11144288743487,11149854165542), powerIntervalFromScaled (54258957679/51394944000:ℚ) (11248789176281,11254890857181)⟩,⟨powerIntervalFromScaled (143868423359038153/200000000000000000:ℚ) (6180265639579,6184570803980), powerIntervalFromScaled (746971861968449193/1000000000000000000:ℚ) (6530089005405,6534117238124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17092285584348,17134559828364), powerIntervalFromScaled (66029185583/51394944000:ℚ) (17223829958136,17267039587854)⟩,⟨powerIntervalFromScaled (23625448745578153/200000000000000000:ℚ) (441429775429,443427456013), powerIntervalFromScaled (152172177882349193/1000000000000000000:ℚ) (639044684661,641593101564)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (112747841011/102789888000:ℚ) (12222006663350,12233313194184), powerIntervalFromScaled (56514836663/51394944000:ℚ) (12288399236563,12300074260617)⟩,⟨powerIntervalFromScaled (629941488318298117/1000000000000000000:ℚ) (5091102381047,5096078266248), powerIntervalFromScaled (654447952253319427/1000000000000000000:ℚ) (5383006879919,5387833371071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54258957679/51394944000:ℚ) (11248789176281,11254890857181), powerIntervalFromScaled (9081971457/8565824000:ℚ) (11353815674111,11360460844233)⟩,⟨powerIntervalFromScaled (723902829956698117/1000000000000000000:ℚ) (6237589733616,6241851437926), powerIntervalFromScaled (751769700960219427/1000000000000000000:ℚ) (6591451298833,6595428119494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66029185583/51394944000:ℚ) (17223829958136,17267039587854), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17355918251176,17400071825979)⟩,⟨powerIntervalFromScaled (119941731782098117/1000000000000000000:ℚ) (451369980984,453398035413), powerIntervalFromScaled (154265622774719427/1000000000000000000:ℚ) (651928014365,654508903763)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805)⟩ ![
    ⟨⟨powerIntervalFromScaled (56514836663/51394944000:ℚ) (12288399236563,12300074260617), powerIntervalFromScaled (113311505641/102789888000:ℚ) (12354985781090,12367032044475)⟩,⟨powerIntervalFromScaled (638534275380065827/1000000000000000000:ℚ) (5192868854304,5197795336151), powerIntervalFromScaled (132645162522274809/200000000000000000:ℚ) (5488804259474,5493570884801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9081971457/8565824000:ℚ) (11353815674111,11360460844233), powerIntervalFromScaled (10944939961/10278988800:ℚ) (11459368620118,11466564537964)⟩,⟨powerIntervalFromScaled (728581026031165827/1000000000000000000:ℚ) (6296563645471,6300779844000), powerIntervalFromScaled (151336833771314809/200000000000000000:ℚ) (6654492599665,6658415741452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17355918251176,17400071825979), powerIntervalFromScaled (22164975903/17131648000:ℚ) (17488550789103,17533656892962)⟩,⟨powerIntervalFromScaled (121871790531365827/1000000000000000000:ℚ) (462019624750,464079868421), powerIntervalFromScaled (31294782230014809/200000000000000000:ℚ) (665605688325,668220648303)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (113311505641/102789888000:ℚ) (12354985781090,12367032044475), powerIntervalFromScaled (28398334489/25697472000:ℚ) (12421766379067,12434186633959)⟩,⟨powerIntervalFromScaled (647278527218531613/1000000000000000000:ℚ) (5297079042090,5301951945315), powerIntervalFromScaled (672153781608311781/1000000000000000000:ℚ) (5597074789857,5601777096762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10944939961/10278988800:ℚ) (11459368620118,11466564537964), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11565448396090,11573202348201)⟩,⟨powerIntervalFromScaled (733376955794331613/1000000000000000000:ℚ) (6357203131385,6361371706179), powerIntervalFromScaled (761715497705511781/1000000000000000000:ℚ) (6719228709633,6723095830898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22164975903/17131648000:ℚ) (17488550789103,17533656892962), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17621727896600,17667795138014)⟩,⟨powerIntervalFromScaled (123917676813031613/1000000000000000000:ℚ) (473393536446,475487765220), powerIntervalFromScaled (158797280807011781/1000000000000000000:ℚ) (680092482821,682743084399)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873)⟩ ![
    ⟨⟨powerIntervalFromScaled (28398334489/25697472000:ℚ) (12421766379067,12434186633959), powerIntervalFromScaled (113875170271/102789888000:ℚ) (12488741112462,12501538117090)⟩,⟨powerIntervalFromScaled (656174524541419333/1000000000000000000:ℚ) (5403765472783,5408580452908), powerIntervalFromScaled (681232119303247337/1000000000000000000:ℚ) (5707850495131,5712483860882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11565448396090,11573202348201), powerIntervalFromScaled (18396813977/17131648000:ℚ) (11672055382467,11680374683344)⟩,⟨powerIntervalFromScaled (738290867916019333/1000000000000000000:ℚ) (6419524203456,6423642962477), powerIntervalFromScaled (766863917600947337/1000000000000000000:ℚ) (6785675672128,6789484354624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17621727896600,17667795138014), powerIntervalFromScaled (13392133967/10278988800:ℚ) (17755449897410,17802486909346)⟩,⟨powerIntervalFromScaled (126079645315819333/1000000000000000000:ℚ) (485507183092,487637171324), powerIntervalFromScaled (161235967549947337/1000000000000000000:ℚ) (695403720908,698091506038)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7044854561407,7056183500873), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (113875170271/102789888000:ℚ) (12488741112462,12501538117090), powerIntervalFromScaled (57078501293/51394944000:ℚ) (12555910063072,12569086581710)⟩,⟨powerIntervalFromScaled (665222545864305983/1000000000000000000:ℚ) (5512960920366,5517713460912), powerIntervalFromScaled (27618443348742877/40000000000000000:ℚ) (5821163629545,5825723258581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18396813977/17131648000:ℚ) (11672055382467,11680374683344), powerIntervalFromScaled (1630097441/1511616000:ℚ) (11779189958354,11788081950376)⟩,⟨powerIntervalFromScaled (743323008997705983/1000000000000000000:ℚ) (6483543127344,6487609802638), powerIntervalFromScaled (30885186268722877/40000000000000000:ℚ) (6853849769885,6857597516991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13392133967/10278988800:ℚ) (17755449897410,17802486909346), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17889717114340,17937732554174)⟩,⟨powerIntervalFromScaled (128357948617905983/1000000000000000000:ℚ) (498376646763,500544145270), powerIntervalFromScaled (6551608208950877/40000000000000000:ℚ) (711555255687,714281735212)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140)⟩ ![
    ⟨⟨powerIntervalFromScaled (57078501293/51394944000:ℚ) (12555910063072,12569086581710), powerIntervalFromScaled (114438834901/102789888000:ℚ) (12623273312530,12636832115482)⟩,⟨powerIntervalFromScaled (337211433773635811/500000000000000000:ℚ) (5624698398611,5629383808310), powerIntervalFromScaled (34992046543687283/50000000000000000:ℚ) (5937046672047,5941527593310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1511616000:ℚ) (11779189958354,11788081950376), powerIntervalFromScaled (55656184057/51394944000:ℚ) (11886852501532,11896324554873)⟩,⟨powerIntervalFromScaled (374236811804085811/500000000000000000:ℚ) (6549276419889,6553288665759), powerIntervalFromScaled (38875647067277283/50000000000000000:ℚ) (6923767522573,6927451757525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17889717114340,17937732554174), powerIntervalFromScaled (67426411961/51394944000:ℚ) (18024529869266,18073532418725)⟩,⟨powerIntervalFromScaled (65376418611485811/500000000000000000:ℚ) (512018602171,514225336147), powerIntervalFromScaled (8323011287347283/50000000000000000:ℚ) (728563453443,731330105018)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7329702705711,7340154982140), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (114438834901/102789888000:ℚ) (12623273312530,12636832115482), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12690830942298,12704774805892)⟩,⟨powerIntervalFromScaled (683775763831123759/1000000000000000000:ℚ) (5739011155412,5743624565437), powerIntervalFromScaled (709371914818766567/1000000000000000000:ℚ) (6055532320950,6059929385224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55656184057/51394944000:ℚ) (11886852501532,11896324554873), powerIntervalFromScaled (232871063/214145600:ℚ) (11995043388464,12005102901019)⟩,⟨powerIntervalFromScaled (753742954318423759/1000000000000000000:ℚ) (6616740846676,6620696237849), powerIntervalFromScaled (783013995918566567/1000000000000000000:ℚ) (6995445684367,6999063748487)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67426411961/51394944000:ℚ) (18024529869266,18073532418725), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18159888483137,18209886848244)⟩,⟨powerIntervalFromScaled (133264559595923759/1000000000000000000:ℚ) (526450294220,528697961093), powerIntervalFromScaled (169246259145166567/1000000000000000000:ℚ) (746445176756,749253442739)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436)⟩ ![
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12690830942298,12704774805892), powerIntervalFromScaled (115002499531/102789888000:ℚ) (12758583033672,12772914740251)⟩,⟨powerIntervalFromScaled (21665047089758391/31250000000000000:ℚ) (5855932667243,5860469028454), powerIntervalFromScaled (179763571916808821/250000000000000000:ℚ) (6176653488726,6180961365993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11995043388464,12005102901019), powerIntervalFromScaled (56121926183/51394944000:ℚ) (12103762994310,12114417391611)⟩,⟨powerIntervalFromScaled (23722851304258391/31250000000000000:ℚ) (6685953419540,6689849449337), powerIntervalFromScaled (197158260762658821/250000000000000000:ℚ) (7068901241461,7072450392383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18159888483137,18209886848244), powerIntervalFromScaled (22630718029/17131648000:ℚ) (18295793275987,18346796186999)⟩,⟨powerIntervalFromScaled (4246667568670891/31250000000000000:ℚ) (541689515660,543979782901), powerIntervalFromScaled (43037133395833821/250000000000000000:ℚ) (765217767637,768069052946)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (115002499531/102789888000:ℚ) (12758583033672,12772914740251), powerIntervalFromScaled (57642165923/51394944000:ℚ) (12826529667786,12841252005692)⟩,⟨powerIntervalFromScaled (35147018338887173/50000000000000000:ℚ) (5975496633780,5979950713977), powerIntervalFromScaled (364444149813940729/500000000000000000:ℚ) (6300443296925,6304656473734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56121926183/51394944000:ℚ) (12103762994310,12114417391611), powerIntervalFromScaled (28177398623/25697472000:ℚ) (12213011692934,12224268428074)⟩,⟨powerIntervalFromScaled (38231936226977173/50000000000000000:ℚ) (6756931394014,6760765472520), powerIntervalFromScaled (397185151782040729/500000000000000000:ℚ) (7144151409534,7147628819434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22630718029/17131648000:ℚ) (18295793275987,18346796186999), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18432244566935,18484260778288)⟩,⟨powerIntervalFromScaled (6931974475907173/50000000000000000:ℚ) (557754584952,560089087832), powerIntervalFromScaled (87583637698190729/500000000000000000:ℚ) (784899030766,787794700714)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374)⟩ ![
    ⟨⟨powerIntervalFromScaled (57642165923/51394944000:ℚ) (12826529667786,12841252005692), powerIntervalFromScaled (115566164161/102789888000:ℚ) (12894670925606,12909786689176)⟩,⟨powerIntervalFromScaled (356376305818716711/500000000000000000:ℚ) (6097736972621,6102103353819), powerIntervalFromScaled (369437099517249303/500000000000000000:ℚ) (6426935071213,6431047848062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28177398623/25697472000:ℚ) (12213011692934,12224268428074), powerIntervalFromScaled (18862556103/17131648000:ℚ) (12322789856915,12334656410468)⟩,⟨powerIntervalFromScaled (385132819754116711/500000000000000000:ℚ) (6829692266730,6833461718958), powerIntervalFromScaled (400112998259849303/500000000000000000:ℚ) (7221213631177,7224616385000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18432244566935,18484260778288), powerIntervalFromScaled (68357896213/51394944000:ℚ) (18569242674194,18622280964446)⟩,⟨powerIntervalFromScaled (70751592055216711/500000000000000000:ℚ) (574664324439,577044663747), powerIntervalFromScaled (89151354559799303/500000000000000000:ℚ) (805507216905,808448594998)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (115566164161/102789888000:ℚ) (12894670925606,12909786689176), powerIntervalFromScaled (1703647007/1511616000:ℚ) (12963006887934,12978518877486)⟩,⟨powerIntervalFromScaled (722718507557824543/1000000000000000000:ℚ) (6222687814185,6226960889898), powerIntervalFromScaled (93626529047222641/125000000000000000:ℚ) (6556162336572,6560168825303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18862556103/17131648000:ℚ) (12322789856915,12334656410468), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12433097857556,12445581737499)⟩,⟨powerIntervalFromScaled (776012221556524543/1000000000000000000:ℚ) (6904253772778,6907955836838), powerIntervalFromScaled (100775042405860141/125000000000000000:ℚ) (7300105573300,7303430666994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68357896213/51394944000:ℚ) (18569242674194,18622280964446), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18706787915074,18760857086847)⟩,⟨powerIntervalFromScaled (144484686621724543/1000000000000000000:ℚ) (592438038927,594865778644), powerIntervalFromScaled (22694382189872641/125000000000000000:ℚ) (827061006532,830049372252)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257)⟩ ![
    ⟨⟨powerIntervalFromScaled (1703647007/1511616000:ℚ) (12963006887934,12978518877486), powerIntervalFromScaled (116129828791/102789888000:ℚ) (13031537635409,13047448657236)⟩,⟨powerIntervalFromScaled (11450598729576643/15625000000000000:ℚ) (6350383496713,6354557469254), powerIntervalFromScaled (759302644333567633/1000000000000000000:ℚ) (6688158812587,6692052933804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12433097857556,12445581737499), powerIntervalFromScaled (11410682087/10278988800:ℚ) (12543936064894,12557044806534)⟩,⟨powerIntervalFromScaled (6108427373149259/7812500000000000:ℚ) (6980633883014,6984265708281), powerIntervalFromScaled (812293547371367633/1000000000000000000:ℚ) (7380845124492,7384089463236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18706787915074,18760857086847), powerIntervalFromScaled (68823638339/51394944000:ℚ) (18844880605989,18899989485914)⟩,⟨powerIntervalFromScaled (576500921191817/3906250000000000:ℚ) (611095494729,613572159664), powerIntervalFromScaled (184924541619567633/1000000000000000000:ℚ) (849579493738,852616080297)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (116129828791/102789888000:ℚ) (13031537635409,13047448657236), powerIntervalFromScaled (58205830553/51394944000:ℚ) (13100263248509,13116576114863)⟩,⟨powerIntervalFromScaled (74311230727563893/100000000000000000:ℚ) (6480858561417,6484927439210), powerIntervalFromScaled (769745677792060879/1000000000000000000:ℚ) (6822958408885,6826733889375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11410682087/10278988800:ℚ) (12543936064894,12557044806534), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12655304847710,12669046013601)⟩,⟨powerIntervalFromScaled (78786531740183893/100000000000000000:ℚ) (7058850801349,7062409446631), powerIntervalFromScaled (818505834843560879/1000000000000000000:ℚ) (7463450392363,7466610788804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68823638339/51394944000:ℚ) (18844880605989,18899989485914), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18983521062464,19039678501126)⟩,⟨powerIntervalFromScaled (15080206864933893/100000000000000000:ℚ) (630656899246,633183972642), powerIntervalFromScaled (188411380734060879/1000000000000000000:ℚ) (873082170453,876168162535)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563)⟩ ![
    ⟨⟨powerIntervalFromScaled (58205830553/51394944000:ℚ) (13100263248509,13116576114863), powerIntervalFromScaled (116693493421/102789888000:ℚ) (13169183807547,13185901336636)⟩,⟨powerIntervalFromScaled (23548147926498863/31250000000000000:ℚ) (6614147747753,6618105342668), powerIntervalFromScaled (780341573885368947/1000000000000000000:ℚ) (6960595220678,6964245590858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12655304847710,12669046013601), powerIntervalFromScaled (57519152561/51394944000:ℚ) (12767204573536,12781585753409)⟩,⟨powerIntervalFromScaled (12405817062041619/15625000000000000:ℚ) (7138922961988,7142405393698), powerIntervalFromScaled (824837413965268947/1000000000000000000:ℚ) (7547939700861,7551012873344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18983521062464,19039678501126), powerIntervalFromScaled (4619292031/3426329600:ℚ) (19122709599139,19179924471017)⟩,⟨powerIntervalFromScaled (2408412815779119/15625000000000000:ℚ) (651142881149,653721802259), powerIntervalFromScaled (192015792489868947/1000000000000000000:ℚ) (897588911009,900725442487)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (116693493421/102789888000:ℚ) (13169183807547,13185901336636), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13238299392677,13255424408650)⟩,⟨powerIntervalFromScaled (4775774101814829/6250000000000000:ℚ) (6750285988833,6754125913523), powerIntervalFromScaled (158218114403129283/200000000000000000:ℚ) (7101103524451,7104622115818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57519152561/51394944000:ℚ) (12767204573536,12781585753409), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12879635608668,12894664419352)⟩,⟨powerIntervalFromScaled (5001249095126079/6250000000000000:ℚ) (7220869026657,7224272116980), powerIntervalFromScaled (166257699083349283/200000000000000000:ℚ) (7634331587572,7637314158382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4619292031/3426329600:ℚ) (19122709599139,19179924471017), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19262446529774,19320727733190)⟩,⟨powerIntervalFromScaled (984959523977329/6250000000000000:ℚ) (672574471172,675206632807), powerIntervalFromScaled (39147598571289283/200000000000000000:ℚ) (923119957102,926308108743)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017)⟩ ![
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13238299392677,13255424408650), powerIntervalFromScaled (117257158051/102789888000:ℚ) (13307610083892,13325145416832)⟩,⟨powerIntervalFromScaled (774861931850635063/1000000000000000000:ℚ) (6889308406948,6893024072216), powerIntervalFromScaled (801992909880995073/1000000000000000000:ℚ) (7244517773739,7247897716348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12879635608668,12894664419352), powerIntervalFromScaled (19328298229/17131648000:ℚ) (12992598318172,13008282403520)⟩,⟨powerIntervalFromScaled (806548233181835063/1000000000000000000:ℚ) (7304707881795,7308028406863), powerIntervalFromScaled (837859288281895073/1000000000000000000:ℚ) (7722644800999,7725533294594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19262446529774,19320727733190), powerIntervalFromScaled (69755122591/51394944000:ℚ) (19402732167255,19462088624316)⟩,⟨powerIntervalFromScaled (161167611102235063/1000000000000000000:ℚ) (694973083585,697659829642), powerIntervalFromScaled (199578196171295073/1000000000000000000:ℚ) (949695903146,952936700306)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (117257158051/102789888000:ℚ) (13307610083892,13325145416832), powerIntervalFromScaled (58769495183/51394944000:ℚ) (13377115961025,13395064446937)⟩,⟨powerIntervalFromScaled (785755215172162289/1000000000000000000:ℚ) (7031250309233,7034834921400), powerIntervalFromScaled (406524411750856781/500000000000000000:ℚ) (7390872595044,7394106814988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19328298229/17131648000:ℚ) (12992598318172,13008282403520), powerIntervalFromScaled (232871063/205579776:ℚ) (13106093065896,13122440096709)⟩,⟨powerIntervalFromScaled (813017650194962289/1000000000000000000:ℚ) (7390458635733,7393693273796), powerIntervalFromScaled (422275000036856781/500000000000000000:ℚ) (7812898297829,7815689139085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69755122591/51394944000:ℚ) (19402732167255,19462088624316), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19543566823598,19604007480145)⟩,⟨powerIntervalFromScaled (164860911851362289/1000000000000000000:ℚ) (718360498336,721103121308), powerIntervalFromScaled (101768307582706781/500000000000000000:ℚ) (977337682064,980632092370)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (58769495183/51394944000:ℚ) (13377115961025,13395064446937), powerIntervalFromScaled (29525663749/25697472000:ℚ) (13516713591582,13535496915101)⟩,⟨powerIntervalFromScaled (789772426266449239/1000000000000000000:ℚ) (7083825432605,7087360446971), powerIntervalFromScaled (842592428128170689/1000000000000000000:ℚ) (7786457657971,7789277264294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13106093065896,13122440096709), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13334680125341,13352376166919)⟩,⟨powerIntervalFromScaled (808084501084649239/1000000000000000000:ℚ) (7325042194166,7328342483602), powerIntervalFromScaled (869694717641070689/1000000000000000000:ℚ) (8155024691272,8157431818736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19543566823598,19604007480145), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19826884436632,19889520424323)⟩,⟨powerIntervalFromScaled (154370075344249239/1000000000000000000:ℚ) (652572950759,655155455954), powerIntervalFromScaled (225947341870870689/1000000000000000000:ℚ) (1138451985215,1142037279372)⟩⟩])

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (29525663749/25697472000:ℚ) (13516713591582,13535496915101), powerIntervalFromScaled (59333159813/51394944000:ℚ) (13657092919843,13676722495827)⟩,⟨powerIntervalFromScaled (812297636441842177/1000000000000000000:ℚ) (7380899401727,7384143685753), powerIntervalFromScaled (54113880616933489/62500000000000000:ℚ) (8102031807031,8104499749235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13334680125341,13352376166919), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13565399673719,13584475730821)⟩,⟨powerIntervalFromScaled (821522312942442177/1000000000000000000:ℚ) (7503665196721,7506784248207), powerIntervalFromScaled (55251589780939739/62500000000000000:ℚ) (8352070363697,8354247020379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19826884436632,19889520424323), powerIntervalFromScaled (35459738953/25697472000:ℚ) (20112401847843,20177269233456)⟩,⟨powerIntervalFromScaled (162242962678942177/1000000000000000000:ℚ) (701757407716,704460478672), powerIntervalFromScaled (14675312835370989/62500000000000000:ℚ) (1204233592817,1207927858776)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (59333159813/51394944000:ℚ) (13657092919843,13676722495827), powerIntervalFromScaled (232871063/200761500:ℚ) (13798254578791,13818741869136)⟩,⟨powerIntervalFromScaled (167089529898231999/200000000000000000:ℚ) (7690194518100,7693117750478), powerIntervalFromScaled (444835354007962769/500000000000000000:ℚ) (8430098559774,8432182086127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13565399673719,13584475730821), powerIntervalFromScaled (232871063/200761500:ℚ) (13798254578791,13818741869136)⟩,⟨powerIntervalFromScaled (167089529898231999/200000000000000000:ℚ) (7690194518100,7693117750478), powerIntervalFromScaled (449420016314162769/500000000000000000:ℚ) (8557322387376,8559251831898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35459738953/25697472000:ℚ) (20112401847843,20177269233456), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (34119236063851999/200000000000000000:ℚ) (755158484510,757986802058), powerIntervalFromScaled (122069907607962769/500000000000000000:ℚ) (1274806952336,1278612341517)⟩⟩])

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T30Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T30Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T30Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T30Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T30Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T30Pack4Fast.wy smallRowParametersB7T30Pack4Fast.wz smallRowParametersB7T30Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8543152273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3212072273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-60127/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(747574441/1606092000:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8660047273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5323999273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-346411/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(747574441/1606092000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9264816273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5817056273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-123949/250000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9017014273129/8000000000000:ℚ)):ℝ)*|u|^p+(((7515814273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-13117/20000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB7T27Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB7T28Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB7T29Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB7T30Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
