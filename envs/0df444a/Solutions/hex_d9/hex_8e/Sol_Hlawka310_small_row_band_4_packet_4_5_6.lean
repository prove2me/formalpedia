-- Prove2me | solution 1 for Hlawka310.small_row_band_4_packet_4_5_6
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T13:39:36.0715+00:00
-- url     : https://prove2.me/submissions/d7f81bf2-35b5-406f-a08c-0eaa17dcc320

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

def smallRowParametersB4T4Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(157/50:ℚ), (63/20:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(6204660273129/8000000000000:ℚ),(3324364273129/8000000000000:ℚ),(208669/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (12240313/401523000:ℚ) (5505243160,5700798428)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (11256471111348657/20000000000000000:ℚ) (4302528852471,4307907231269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (559686231/4282912000:ℚ) (125846680395,128433911526)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10596709566018657/20000000000000000:ℚ) (3937630657056,3943070487342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (232871063/1606092000:ℚ) (157359142220,160427393869)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10596709566018657/20000000000000000:ℚ) (3937630657056,3943070487342)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (5505243160,5700798428), powerIntervalFromScaled (232871063/803046000:ℚ) (698403601439,707103064121)⟩,⟨powerIntervalFromScaled (89538841474573547/200000000000000000:ℚ) (3075308627094,3080684883605), powerIntervalFromScaled (436528346069359753/500000000000000000:ℚ) (8193928813061,8196346829086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (125846680395,128433911526), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1219887164901,1231882647931)⟩,⟨powerIntervalFromScaled (79043249798373547/200000000000000000:ℚ) (2561178426033,2566351212354), powerIntervalFromScaled (430511274207609753/500000000000000000:ℚ) (8028741596164,8031353143233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (157359142220,160427393869), powerIntervalFromScaled (649651937/1606092000:ℚ) (1428424154454,1441411830537)⟩,⟨powerIntervalFromScaled (74852666146253547/200000000000000000:ℚ) (2364435156888,2369491101578), powerIntervalFromScaled (428935651116359753/500000000000000000:ℚ) (7985663213401,7988324407991)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB4T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (698403601439,707103064121), powerIntervalFromScaled (2071358941/6424368000:ℚ) (877230350799,887216070262)⟩,⟨powerIntervalFromScaled (391559161954386957/500000000000000000:ℚ) (6985765691745,6989478524320), powerIntervalFromScaled (418343062635088939/500000000000000000:ℚ) (7697981284219,7700965123380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1219887164901,1231882647931), powerIntervalFromScaled (13928501391/34263296000:ℚ) (1443815818329,1456870814153)⟩,⟨powerIntervalFromScaled (363076424759836957/500000000000000000:ℚ) (6252992106903,6257342510333), powerIntervalFromScaled (392268884461988939/500000000000000000:ℚ) (7004352503514,7008047631578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1428424154454,1441411830537), powerIntervalFromScaled (561399637/1284873600:ℚ) (1686107272124,1700125902941)⟩,⟨powerIntervalFromScaled (350913670320436957/500000000000000000:ℚ) (5948059095216,5952638158668), powerIntervalFromScaled (381842034984338939/500000000000000000:ℚ) (6732874541119,6736820905560)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (2071358941/6424368000:ℚ) (877230350799,887216070262), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1078007781407,1089234350067)⟩,⟨powerIntervalFromScaled (795920961653886107/1000000000000000000:ℚ) (7153976115216,7157526079882), powerIntervalFromScaled (849292492861336511/1000000000000000000:ℚ) (7868763344467,7871557527431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13928501391/34263296000:ℚ) (1443815818329,1456870814153), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1688034592184,1702060203173)⟩,⟨powerIntervalFromScaled (734638376343286107/1000000000000000000:ℚ) (6360498974064,6364763456687), powerIntervalFromScaled (792633946108336511/1000000000000000000:ℚ) (7110667369179,7114259832119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1686107272124,1700125902941), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1966766015695,1981698435755)⟩,⟨powerIntervalFromScaled (706674553085086107/1000000000000000000:ℚ) (6008433423753,6012969014811), powerIntervalFromScaled (768404800728836511/1000000000000000000:ℚ) (6794030390430,6797921549636)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1078007781407,1089234350067), powerIntervalFromScaled (497627963/1284873600:ℚ) (1301054223554,1313454259207)⟩,⟨powerIntervalFromScaled (402043651850925717/500000000000000000:ℚ) (7261935143604,7265377485609), powerIntervalFromScaled (857298603283414249/1000000000000000000:ℚ) (7977842194089,7980512365523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1688034592184,1702060203173), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1952766086652,1967657591384)⟩,⟨powerIntervalFromScaled (369333485242075717/500000000000000000:ℚ) (6411742913997,6415965492515), powerIntervalFromScaled (796295922205714249/1000000000000000000:ℚ) (7158921804114,7162466890917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1966766015695,1981698435755), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2270648700575,2286359927383)⟩,⟨powerIntervalFromScaled (353398368442125717/500000000000000000:ℚ) (6009957788314,6014492270096), powerIntervalFromScaled (768422779854614249/1000000000000000000:ℚ) (6794263641818,6798154588903)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1301054223554,1313454259207), powerIntervalFromScaled (674132563/1606092000:ℚ) (1546664104885,1560149648679)⟩,⟨powerIntervalFromScaled (100951650731712189/125000000000000000:ℚ) (7308706467679,7312101444652), powerIntervalFromScaled (215174808161411227/250000000000000000:ℚ) (8024318385630,8026935046202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1952766086652,1967657591384), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2238219990641,2253857624696)⟩,⟨powerIntervalFromScaled (92280301031499689/125000000000000000:ℚ) (6406336288088,6410563316496), powerIntervalFromScaled (198882011583961227/250000000000000000:ℚ) (7148794772982,7152349842506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2270648700575,2286359927383), powerIntervalFromScaled (429021187/803046000:ℚ) (2597989439559,2614327541996)⟩,⟨powerIntervalFromScaled (87774427065249689/125000000000000000:ℚ) (5952636838515,5957212637440), powerIntervalFromScaled (190934946235886227/250000000000000000:ℚ) (6733595286731,6737541005329)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB4T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1546664104885,1560149648679), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1815111545889,1829575266924)⟩,⟨powerIntervalFromScaled (50406119428643091/62500000000000000:ℚ) (7293901667475,7297311685221), powerIntervalFromScaled (10743666891692117/12500000000000000:ℚ) (8007827842823,8010463535665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2238219990641,2253857624696), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2544594609227,2560844260895)⟩,⟨powerIntervalFromScaled (45835688216324341/62500000000000000:ℚ) (6344405123016,6348682640332), powerIntervalFromScaled (9879222034497117/12500000000000000:ℚ) (7080463266947,7084085137851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2597989439559,2614327541996), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2949009801107,2965806674338)⟩,⟨powerIntervalFromScaled (43304673132305591/62500000000000000:ℚ) (5837062575697,5841719188295), powerIntervalFromScaled (9429510223349617/12500000000000000:ℚ) (6612612980098,6616665499404)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1815111545889,1829575266924), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2106653183693,2121969429479)⟩,⟨powerIntervalFromScaled (800744000930111193/1000000000000000000:ℚ) (7217674438993,7221161193075), powerIntervalFromScaled (853684054310400251/1000000000000000000:ℚ) (7928536740336,7931263242157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2544594609227,2560844260895), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2872078129192,2888791963921)⟩,⟨powerIntervalFromScaled (724061747485911193/1000000000000000000:ℚ) (6226588790469,6230959879099), powerIntervalFromScaled (780735747976600251/1000000000000000000:ℚ) (6954602619918,6958344971969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2949009801107,2965806674338), powerIntervalFromScaled (384895037/642436800:ℚ) (3323920186794,3340992248690)⟩,⟨powerIntervalFromScaled (678841719009011193/1000000000000000000:ℚ) (5664423104335,5669194102270), powerIntervalFromScaled (740294228788600251/1000000000000000000:ℚ) (6432478828019,6436684277454)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2106653183693,2121969429479), powerIntervalFromScaled (882523/1606092:ℚ) (2759971322823,2776546898168)⟩,⟨powerIntervalFromScaled (189114595984725363/250000000000000000:ℚ) (6639609477679,6643638446864), powerIntervalFromScaled (859776625077950551/1000000000000000000:ℚ) (8011700667538,8014331895138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2872078129192,2888791963921), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3591080232158,3608226806650)⟩,⟨powerIntervalFromScaled (168322598272675363/250000000000000000:ℚ) (5596585896305,5601399722284), powerIntervalFromScaled (783234130528050551/1000000000000000000:ℚ) (6987281523120,6990992914557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3323920186794,3340992248690), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4146203571237,4163216446860)⟩,⟨powerIntervalFromScaled (154447857267425363/250000000000000000:ℚ) (4932924165189,4938090350056), powerIntervalFromScaled (738049924767850551/1000000000000000000:ℚ) (6403885568455,6408114611688)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB4T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB4T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2759971322823,2776546898168), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (217161581148798207/500000000000000000:ℚ) (2941485587102,2946822089452), powerIntervalFromScaled (425846433858962769/500000000000000000:ℚ) (7901416916238,7904174208644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3591080232158,3608226806650), powerIntervalFromScaled (927505853/1070728000:ℚ) (7343796316998,7354349213650)⟩,⟨powerIntervalFromScaled (167103934496698207/500000000000000000:ℚ) (2002601582339,2007377613108), powerIntervalFromScaled (384290988392212769/500000000000000000:ℚ) (6796329087353,6800218155598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4146203571237,4163216446860), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (113127535704648207/500000000000000000:ℚ) (1129818686932,1133473825611), powerIntervalFromScaled (356534821438262769/500000000000000000:ℚ) (6088383733265,6092860375853)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB4T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB4T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB4T4Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (429021187/401523000:ℚ) (11522963572403,11530599083566)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (275881437831351793/500000000000000000:ℚ) (4179035530324,4184440040736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7343796316998,7354349213650), powerIntervalFromScaled (14280407417/12848736000:ℚ) (12536710901062,12549962062607)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (225678788970901793/500000000000000000:ℚ) (3112302710755,3117688418254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14327860622961,14351958422747)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11522963572403,11530599083566), powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (655262306497550551/1000000000000000000:ℚ) (5378087824717,5383031245962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14280407417/12848736000:ℚ) (12536710901062,12549962062607), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19206792386898,19265460630056)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (741608006452850551/1000000000000000000:ℚ) (6449235652993,6453427188015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14327860622961,14351958422747), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21902966237916,21983359845506)⟩,⟨powerIntervalFromScaled (24622996615536957/500000000000000000:ℚ) (120594990053,121386760161), powerIntervalFromScaled (1013397927997850551/1000000000000000000:ℚ) (10196905386710,10197200349254)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB4T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22401235939027,22485821832824)⟩,⟨powerIntervalFromScaled (294846225492188077/1000000000000000000:ℚ) (1666261026015,1670689867754), powerIntervalFromScaled (433404699868559753/500000000000000000:ℚ) (8108041339947,8110560601793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19206792386898,19265460630056), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23113229826727,23203896576729)⟩,⟨powerIntervalFromScaled (380537663663988077/1000000000000000000:ℚ) (2422823524461,2427916589499), powerIntervalFromScaled (469308437063809753/500000000000000000:ℚ) (9112393169734,9113647876740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21902966237916,21983359845506), powerIntervalFromScaled (252516587/160609200:ℚ) (26336115168935,26455556876100)⟩,⟨powerIntervalFromScaled (650155048765788077/1000000000000000000:ℚ) (5316694147347,5321671639815), powerIntervalFromScaled (631891452032359753/500000000000000000:ℚ) (14091654931561,14098826916191)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22401235939027,22485821832824), powerIntervalFromScaled (978180511/642436800:ℚ) (24588927962181,24692523773123)⟩,⟨powerIntervalFromScaled (75832913246458827/125000000000000000:ℚ) (4803097822960,4808317998668), powerIntervalFromScaled (931044791189056177/1000000000000000000:ℚ) (9004733067912,9006131501195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23113229826727,23203896576729), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25211400268882,25320576464385)⟩,⟨powerIntervalFromScaled (84732836842708827/125000000000000000:ℚ) (5652440531165,5657219181992), powerIntervalFromScaled (993850060315256177/1000000000000000000:ℚ) (9909892371502,9910025242244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26336115168935,26455556876100), powerIntervalFromScaled (5258722177/3212184000:ℚ) (28716453234344,28858356713285)⟩,⟨powerIntervalFromScaled (125018903620308827/125000000000000000:ℚ) (10002215758069,10002219045424), powerIntervalFromScaled (1347628085205256177/1000000000000000000:ℚ) (15482289870820,15492332423103)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (978180511/642436800:ℚ) (24588927962181,24692523773123), powerIntervalFromScaled (79676453/50190375:ℚ) (26885519979530,27010059188804)⟩,⟨powerIntervalFromScaled (144383462000613547/200000000000000000:ℚ) (6199549016309,6203941116998), powerIntervalFromScaled (213887434626492027/200000000000000000:ℚ) (11033565292343,11035175300830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25211400268882,25320576464385), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27406948005966,27536374138812)⟩,⟨powerIntervalFromScaled (156832908134633547/200000000000000000:ℚ) (6999463771366,7003163563180), powerIntervalFromScaled (224413733626652027/200000000000000000:ℚ) (11838162287941,11841126033325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (28716453234344,28858356713285), powerIntervalFromScaled (2733556307/1606092000:ℚ) (31206802700776,31373202397908)⟩,⟨powerIntervalFromScaled (226933967443873547/200000000000000000:ℚ) (12033451520469,12036756314376), powerIntervalFromScaled (301150298808572027/200000000000000000:ℚ) (18215003437303,18231214204704)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB4T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (26885519979530,27010059188804), powerIntervalFromScaled (10406976421/6424368000:ℚ) (28074853792620,28210607908414)⟩,⟨powerIntervalFromScaled (895955780171016793/1000000000000000000:ℚ) (8511195826402,8513228400927), powerIntervalFromScaled (21716711818070657/20000000000000000:ℚ) (11282322897829,11284342416233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27406948005966,27536374138812), powerIntervalFromScaled (167798991413/102789888000:ℚ) (28541405771174,28681624747561)⟩,⟨powerIntervalFromScaled (948098582814616793/1000000000000000000:ℚ) (9247777554363,9248848855003), powerIntervalFromScaled (22658745496364657/20000000000000000:ℚ) (12006540671787,12009798187696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (31206802700776,31373202397908), powerIntervalFromScaled (2228523133/1284873600:ℚ) (32493420078090,32672848018694)⟩,⟨powerIntervalFromScaled (1328084052295616793/1000000000000000000:ℚ) (15154435947637,15163784362067), powerIntervalFromScaled (30641192038630657/20000000000000000:ℚ) (18683162325496,18700493722574)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406976421/6424368000:ℚ) (28074853792620,28210607908414), powerIntervalFromScaled (5307683429/3212184000:ℚ) (29291650152522,29439124107264)⟩,⟨powerIntervalFromScaled (478336551627425307/500000000000000000:ℚ) (9370754825005,9371656984966), powerIntervalFromScaled (1152955556652358931/1000000000000000000:ℚ) (12318635296613,12322446569155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167798991413/102789888000:ℚ) (28541405771174,28681624747561), powerIntervalFromScaled (85474664297/51394944000:ℚ) (29700406546939,29851871545824)⟩,⟨powerIntervalFromScaled (501664150555125307/500000000000000000:ℚ) (10048801203093,10048873774323), powerIntervalFromScaled (1194230300508358931/1000000000000000000:ℚ) (12970090602210,12975095295934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (32493420078090,32672848018694), powerIntervalFromScaled (5675503051/3212184000:ℚ) (33807763875209,34000749136284)⟩,⟨powerIntervalFromScaled (699264865900925307/500000000000000000:ℚ) (16346545376340,16358466658115), powerIntervalFromScaled (1609118059554358931/1000000000000000000:ℚ) (20075913168960,20096679902325)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (29291650152522,29439124107264), powerIntervalFromScaled (2164751459/1284873600:ℚ) (30535985396592,30695691087392)⟩,⟨powerIntervalFromScaled (254381765331157193/250000000000000000:ℚ) (10257835278699,10258222663298), powerIntervalFromScaled (1220256761472736307/1000000000000000000:ℚ) (13386316647254,13392109462021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (29700406546939,29851871545824), powerIntervalFromScaled (2321328877/1370531840:ℚ) (30884014331116,31047184375300)⟩,⟨powerIntervalFromScaled (264600675191582193/250000000000000000:ℚ) (10867170791040,10868511517597), powerIntervalFromScaled (1255406090263536307/1000000000000000000:ℚ) (13955017492846,13961918124091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (33807763875209,34000749136284), powerIntervalFromScaled (11559396539/6424368000:ℚ) (35149906114514,35356984397261)⟩,⟨powerIntervalFromScaled (367284608398332193/250000000000000000:ℚ) (17569779499739,17584475220073), powerIntervalFromScaled (1686386092459636307/1000000000000000000:ℚ) (21503958480529,21528396844884)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (2164751459/1284873600:ℚ) (30535985396592,30695691087392), powerIntervalFromScaled (2758036933/1606092000:ℚ) (31807934583955,31980390772077)⟩,⟨powerIntervalFromScaled (134813932560798093/125000000000000000:ℚ) (11171001152797,11172836392694), powerIntervalFromScaled (643865956241992407/500000000000000000:ℚ) (14484618698847,14492581995648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (30884014331116,31047184375300), powerIntervalFromScaled (44312500739/25697472000:ℚ) (32092292115102,32267631991995)⟩,⟨powerIntervalFromScaled (139164294242348093/125000000000000000:ℚ) (11703089061472,11705819714254), powerIntervalFromScaled (658228017237892407/500000000000000000:ℚ) (14960434301386,14969376923569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (35149906114514,35356984397261), powerIntervalFromScaled (367743343/200761500:ℚ) (36519917689982,36741631230236)⟩,⟨powerIntervalFromScaled (192487941534823093/125000000000000000:ℚ) (18823474989273,18841145669879), powerIntervalFromScaled (881927979149942407/500000000000000000:ℚ) (22966622083591,22994967339309)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB4T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (31807934583955,31980390772077), powerIntervalFromScaled (22272685901/12848736000:ℚ) (32454287524059,32633315614691)⟩,⟨powerIntervalFromScaled (117299382213757287/100000000000000000:ℚ) (12633575918207,12637957909387), powerIntervalFromScaled (644687634136211971/500000000000000000:ℚ) (14511709019386,14519727456917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (32092292115102,32267631991995), powerIntervalFromScaled (119216781031/68526592000:ℚ) (32705701674940,32887302543849)⟩,⟨powerIntervalFromScaled (120142957525227287/100000000000000000:ℚ) (13084806483449,13090026435718), powerIntervalFromScaled (657386980594111971/500000000000000000:ℚ) (14932436382434,14941320749185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (36519917689982,36741631230236), powerIntervalFromScaled (23743964389/12848736000:ℚ) (37215396333878,37444632859590)⟩,⟨powerIntervalFromScaled (164419213274027287/100000000000000000:ℚ) (20720279991564,20742685362834), powerIntervalFromScaled (885253496381161971/500000000000000000:ℚ) (23093613894649,23122305023833)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (22272685901/12848736000:ℚ) (32454287524059,32633315614691), powerIntervalFromScaled (11240538169/6424368000:ℚ) (33107571540920,33293303754555)⟩,⟨powerIntervalFromScaled (75265981678155929/62500000000000000:ℚ) (13129926668866,13135231697190), powerIntervalFromScaled (661274797987076601/500000000000000000:ℚ) (15062000219085,15071154822784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119216781031/68526592000:ℚ) (32705701674940,32887302543849), powerIntervalFromScaled (180400340137/102789888000:ℚ) (33325301917454,33513282102300)⟩,⟨powerIntervalFromScaled (76837320121162179/62500000000000000:ℚ) (13533480163947,13539556265988), powerIntervalFromScaled (672273715374326601/500000000000000000:ℚ) (15430463692362,15440395824907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (37215396333878,37444632859590), powerIntervalFromScaled (11976177413/6424368000:ℚ) (37917868404740,38154765886171)⟩,⟨powerIntervalFromScaled (105022911739524679/62500000000000000:ℚ) (21391592885517,21415737109166), powerIntervalFromScaled (904347904567876601/500000000000000000:ℚ) (23827058496927,23857767377427)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (33107571540920,33293303754555), powerIntervalFromScaled (907578671/513949440:ℚ) (33767795677250,33960365065572)⟩,⟨powerIntervalFromScaled (617774117962232757/500000000000000000:ℚ) (13632802690162,13639071332342), powerIntervalFromScaled (1355762251919607253/1000000000000000000:ℚ) (15619396622805,15629732533170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (33325301917454,33513282102300), powerIntervalFromScaled (72790203491/41115955200:ℚ) (33951100448194,34145578972267)⟩,⟨powerIntervalFromScaled (628660636788932757/500000000000000000:ℚ) (13986219505351,13993181927330), powerIntervalFromScaled (1374283642589107253/1000000000000000000:ℚ) (15933014383247,15944028022490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (37917868404740,38154765886171), powerIntervalFromScaled (24160745263/12848736000:ℚ) (38627342463364,38872039663626)⟩,⟨powerIntervalFromScaled (858288961153232757/500000000000000000:ℚ) (22070356433183,22096290667279), powerIntervalFromScaled (1846929711725007253/1000000000000000000:ℚ) (24568620473422,24601403582629)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (907578671/513949440:ℚ) (33767795677250,33960365065572), powerIntervalFromScaled (5724464303/3212184000:ℚ) (34434968903956,34634509344147)⟩,⟨powerIntervalFromScaled (633435363122198461/500000000000000000:ℚ) (14142128091423,14149400811691), powerIntervalFromScaled (1389012468163356797/1000000000000000000:ℚ) (16183822063651,16195384312521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (33951100448194,34145578972267), powerIntervalFromScaled (30591779553/17131648000:ℚ) (34583104815811,34784201397254)⟩,⟨powerIntervalFromScaled (642600601669398461/500000000000000000:ℚ) (14442932016335,14450810609550), powerIntervalFromScaled (1403981673474056797/1000000000000000000:ℚ) (16439993557159,16452122113290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (38627342463364,38872039663626), powerIntervalFromScaled (243691357/128487360:ℚ) (39343827006731,39596463476680)⟩,⟨powerIntervalFromScaled (876412702427898461/500000000000000000:ℚ) (22756500518747,22784275786426), powerIntervalFromScaled (1885207881416656797/1000000000000000000:ℚ) (25318228492453,25353142178975)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB4T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (34434968903956,34634509344147), powerIntervalFromScaled (23106247649/12848736000:ℚ) (35109100121363,35315746310502)⟩,⟨powerIntervalFromScaled (1298222510488791253/1000000000000000000:ℚ) (14657829421407,14666146571041), powerIntervalFromScaled (17778743682132887/12500000000000000:ℚ) (16755202703335,16768036213306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (34583104815811,34784201397254), powerIntervalFromScaled (370251691817/205579776000:ℚ) (35221322512970,35429157560335)⟩,⟨powerIntervalFromScaled (1313036101674291253/1000000000000000000:ℚ) (14903527401213,14912351698768), powerIntervalFromScaled (17920507744424137/12500000000000000:ℚ) (16951308449355,16964585002336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (39343827006731,39596463476680), powerIntervalFromScaled (24577526137/12848736000:ℚ) (40067330469023,40328046542236)⟩,⟨powerIntervalFromScaled (1789108320766291253/1000000000000000000:ℚ) (23449956822567,23479624012100), powerIntervalFromScaled (24044118971800387/12500000000000000:ℚ) (26075812985108,26112913468602)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (23106247649/12848736000:ℚ) (35109100121363,35315746310502), powerIntervalFromScaled (11657319043/6424368000:ℚ) (35790198160405,36004085609954)⟩,⟨powerIntervalFromScaled (41550091767027073/31250000000000000:ℚ) (15179835523058,15189237339995), powerIntervalFromScaled (727811299076175611/500000000000000000:ℚ) (17333466898817,17347616482752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (35221322512970,35429157560335), powerIntervalFromScaled (186701014499/102789888000:ℚ) (35865760977239,36080455585108)⟩,⟨powerIntervalFromScaled (10475196685199737/7812500000000000:ℚ) (15367917448063,15377716665607), powerIntervalFromScaled (731629797833875611/500000000000000000:ℚ) (17466868323320,17481325623423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (40067330469023,40328046542236), powerIntervalFromScaled (12392958287/6424368000:ℚ) (40797861222622,41066798010442)⟩,⟨powerIntervalFromScaled (57044561603464573/31250000000000000:ℚ) (24150658733869,24182268598762), powerIntervalFromScaled (980946919100575611/500000000000000000:ℚ) (26841306061796,26880649432831)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (35790198160405,36004085609954), powerIntervalFromScaled (23523028523/12848736000:ℚ) (36478271783782,36699536814157)⟩,⟨powerIntervalFromScaled (1361011366952733199/1000000000000000000:ℚ) (15708077400233,15718604008765), powerIntervalFromScaled (148898106243569619/100000000000000000:ℚ) (17918545079585,17934055440185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (35865760977239,36080455585108), powerIntervalFromScaled (7383379729/4030976000:ℚ) (36516427591960,36738103536629)⟩,⟨powerIntervalFromScaled (1368567648636133199/1000000000000000000:ℚ) (15836015925190,15846818961701), powerIntervalFromScaled (149283773468289619/100000000000000000:ℚ) (17986584373427,18002254841837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (40797861222622,41066798010442), powerIntervalFromScaled (24994307011/12848736000:ℚ) (41535427579078,41812726965734)⟩,⟨powerIntervalFromScaled (1861777673174433199/1000000000000000000:ℚ) (24858541269399,24892144428516), powerIntervalFromScaled (200030007759339619/100000000000000000:ℚ) (27614641434384,27656283654342)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (23523028523/12848736000:ℚ) (36478271783782,36699536814157), powerIntervalFromScaled (296642737/160609200:ℚ) (37173329687094,37402109422318)⟩,⟨powerIntervalFromScaled (696223589188987231/500000000000000000:ℚ) (16242488095178,16254179505716), powerIntervalFromScaled (1522374186865897071/1000000000000000000:ℚ) (18510369634466,18527285363911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (36516427591960,36738103536629), powerIntervalFromScaled (296642737/160609200:ℚ) (37173329687094,37402109422318)⟩,⟨powerIntervalFromScaled (698131379597887231/500000000000000000:ℚ) (16307738485157,16319573923776), powerIntervalFromScaled (1522374186865897071/1000000000000000000:ℚ) (18510369634466,18527285363911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (41535427579078,41812726965734), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42280037790059,42565842427857)⟩,⟨powerIntervalFromScaled (949081378953787231/500000000000000000:ℚ) (25573540997520,25609187935236), powerIntervalFromScaled (2038747487419797071/1000000000000000000:ℚ) (28395754343409,28439751244417)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB4T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB4T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB4T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB4T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB4T4Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB4T4Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (461763727/1070728000:ℚ) (1639428225967,1653274630307)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9562207107154657/20000000000000000:ℚ) (3386686131202,3392122095578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (4253796047/12848736000:ℚ) (928581342926,938903138932)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10213633125044657/20000000000000000:ℚ) (3730541488003,3735994190977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (739617643/2141456000:ℚ) (1017046781537,1027916763627)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10213633125044657/20000000000000000:ℚ) (3730541488003,3735994190977)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1639428225967,1653274630307), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2578604359381,2594910946334)⟩,⟨powerIntervalFromScaled (51782683830313547/200000000000000000:ℚ) (1376980274015,1381030253300), powerIntervalFromScaled (553229591280056177/1000000000000000000:ℚ) (4195345565596,4200746931100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (928581342926,938903138932), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1706226491185,1720317483299)⟩,⟨powerIntervalFromScaled (69274553091013547/200000000000000000:ℚ) (2110460649910,2115329535645), powerIntervalFromScaled (624314279584156177/1000000000000000000:ℚ) (5009533890903,5014665833911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (1017046781537,1027916763627), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1890544135915,1905248082234)⟩,⟨powerIntervalFromScaled (65575941112313547/200000000000000000:ℚ) (1947210567998,1951935593928), powerIntervalFromScaled (615467735723056177/1000000000000000000:ℚ) (4905723773036,4910901693165)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2578604359381,2594910946334), powerIntervalFromScaled (499341369/856582400:ℚ) (3134014934699,3150973695667)⟩,⟨powerIntervalFromScaled (400141055407488077/1000000000000000000:ℚ) (2608142947157,2613340245688), powerIntervalFromScaled (542524170590696429/1000000000000000000:ℚ) (4076766743025,4082188809218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1706226491185,1720317483299), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2190497669172,2206023010807)⟩,⟨powerIntervalFromScaled (494636123893488077/1000000000000000000:ℚ) (3559825761330,3565276307641), powerIntervalFromScaled (629761957410296429/1000000000000000000:ℚ) (5073803327650,5078905205328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1890544135915,1905248082234), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2436541723295,2452596291658)⟩,⟨powerIntervalFromScaled (469978795808388077/1000000000000000000:ℚ) (3302507466536,3307931643825), powerIntervalFromScaled (611330192937296429/1000000000000000000:ℚ) (4857409809024,4862608022223)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697)⟩ ![
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3134014934699,3150973695667), powerIntervalFromScaled (919405471/1511616000:ℚ) (3433531592003,3450645873967)⟩,⟨powerIntervalFromScaled (453431393225376459/1000000000000000000:ℚ) (3133307224291,3138698007399), powerIntervalFromScaled (262416286405679293/500000000000000000:ℚ) (3883196523215,3888641335583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2190497669172,2206023010807), powerIntervalFromScaled (53507991289/102789888000:ℚ) (2457009003468,2473102208994)⟩,⟨powerIntervalFromScaled (551185759722676459/1000000000000000000:ℚ) (4172623488215,4178029209205), powerIntervalFromScaled (309592149682029293/500000000000000000:ℚ) (4949251591597,4954410625468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2436541723295,2452596291658), powerIntervalFromScaled (1654901131/3023232000:ℚ) (2737450283671,2753995553284)⟩,⟨powerIntervalFromScaled (523096425293676459/1000000000000000000:ℚ) (3864362847208,3869809120963), powerIntervalFromScaled (297289946975879293/500000000000000000:ℚ) (4663381825956,4668654295830)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (919405471/1511616000:ℚ) (3433531592003,3450645873967), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3747714491033,3764861284900)⟩,⟨powerIntervalFromScaled (459911261139059007/1000000000000000000:ℚ) (3199227262482,3204632626403), powerIntervalFromScaled (265127028627209753/500000000000000000:ℚ) (3942195936323,3947635297900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53507991289/102789888000:ℚ) (2457009003468,2473102208994), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2739947747733,2756496420504)⟩,⟨powerIntervalFromScaled (560747747578659007/1000000000000000000:ℚ) (4279265091437,4284648798850), powerIntervalFromScaled (313953158053959753/500000000000000000:ℚ) (5051881949136,5056994217883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1654901131/3023232000:ℚ) (2737450283671,2753995553284), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3057170854357,3074068724046)⟩,⟨powerIntervalFromScaled (528990517224459007/1000000000000000000:ℚ) (3928420127032,3933860879076), powerIntervalFromScaled (299931094043809753/500000000000000000:ℚ) (4724297399355,4729547820522)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3747714491033,3764861284900), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4076653517630,4093703101556)⟩,⟨powerIntervalFromScaled (231234810389686957/500000000000000000:ℚ) (3225373671431,3230784258927), powerIntervalFromScaled (265877518155388939/500000000000000000:ℚ) (3958580380186,3964017995184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2739947747733,2756496420504), powerIntervalFromScaled (59073026407/102789888000:ℚ) (3039439341978,3056321892617)⟩,⟨powerIntervalFromScaled (283103870836636957/500000000000000000:ℚ) (4340541725211,4345910996663), powerIntervalFromScaled (316265855320388939/500000000000000000:ℚ) (5106579622663,5111665702490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3057170854357,3074068724046), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3395849029080,3412950659749)⟩,⟨powerIntervalFromScaled (265272432480036957/500000000000000000:ℚ) (3945368655482,3950807686709), powerIntervalFromScaled (300404699989188939/500000000000000000:ℚ) (4735247268028,4740493602076)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797), powerIntervalFromScaled (29/64:ℚ) (1823344584201,1837835224883)⟩ ![
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4076653517630,4093703101556), powerIntervalFromScaled (34508045699/51394944000:ℚ) (4246683841781,4263634130146)⟩,⟨powerIntervalFromScaled (478480983645986107/1000000000000000000:ℚ) (3390538961489,3395975390580), powerIntervalFromScaled (514407902821237431/1000000000000000000:ℚ) (3770549584290,3776001098901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (3039439341978,3056321892617), powerIntervalFromScaled (120928570373/205579776000:ℚ) (3195430232183,3212431342206)⟩,⟨powerIntervalFromScaled (583601262439986107/1000000000000000000:ℚ) (4537584628506,4542898884658), powerIntervalFromScaled (618129320386437431/1000000000000000000:ℚ) (4936883397226,4942047855389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3395849029080,3412950659749), powerIntervalFromScaled (63682706879/102789888000:ℚ) (3572341039764,3589485486330)⟩,⟨powerIntervalFromScaled (545895848027586107/1000000000000000000:ℚ) (4113996322881,4119412433000), powerIntervalFromScaled (582488351676237431/1000000000000000000:ℚ) (4524893766483,4530211953756)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1823344584201,1837835224883), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (34508045699/51394944000:ℚ) (4246683841781,4263634130146), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4420435557257,4437251688602)⟩,⟨powerIntervalFromScaled (476713990664968973/1000000000000000000:ℚ) (3372182894883,3377617051643), powerIntervalFromScaled (512347143763136511/1000000000000000000:ℚ) (3748406753736,3753859004188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120928570373/205579776000:ℚ) (3195430232183,3212431342206), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3355604058070,3372690028031)⟩,⟨powerIntervalFromScaled (583170156722068973/1000000000000000000:ℚ) (4532667254961,4537983040563), powerIntervalFromScaled (617472504722936511/1000000000000000000:ℚ) (4929188106249,4934355916174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63682706879/102789888000:ℚ) (3572341039764,3589485486330), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3753624325767,3770770523679)⟩,⟨powerIntervalFromScaled (543362107157268973/1000000000000000000:ℚ) (4086009051108,4091429685503), powerIntervalFromScaled (579781423964836511/1000000000000000000:ℚ) (4494073138991,4499400653534)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (27/64:ℚ) (1563670161467,1577223760434)⟩ ![
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4420435557257,4437251688602), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4597919090344,4614565416072)⟩,⟨powerIntervalFromScaled (236988094007675717/500000000000000000:ℚ) (3343804521642,3349234873779), powerIntervalFromScaled (509312923835827877/1000000000000000000:ℚ) (3715879803616,3721332783315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3355604058070,3372690028031), powerIntervalFromScaled (7440800323/12092928000:ℚ) (3519975118626,3537111186799)⟩,⟨powerIntervalFromScaled (290860805471325717/500000000000000000:ℚ) (4516156975746,4521477838704), powerIntervalFromScaled (615796073754527877/1000000000000000000:ℚ) (4909564283814,4914740560513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3753624325767,3770770523679), powerIntervalFromScaled (22216378083/34263296000:ℚ) (3939715463799,3956821109037)⟩,⟨powerIntervalFromScaled (269875309359425717/500000000000000000:ℚ) (4046222497145,4051649074060), powerIntervalFromScaled (575994046984827877/1000000000000000000:ℚ) (4451063467859,4456403474811)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1563670161467,1577223760434), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4597919090344,4614565416072), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4779144704822,4795584799709)⟩,⟨powerIntervalFromScaled (235134786894359127/500000000000000000:ℚ) (3305505977930,3310930629208), powerIntervalFromScaled (505307472389714249/1000000000000000000:ℚ) (3673079736967,3678533033048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7440800323/12092928000:ℚ) (3519975118626,3537111186799), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3688557441992,3705707801570)⟩,⟨powerIntervalFromScaled (289628636801309127/500000000000000000:ℚ) (4488113007438,4493442289649), powerIntervalFromScaled (613101869561514249/1000000000000000000:ℚ) (4878078979535,4883268597842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22216378083/34263296000:ℚ) (3939715463799,3956821109037), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4130630712860,4147652282267)⟩,⟨powerIntervalFromScaled (267531412766459127/500000000000000000:ℚ) (3994763966159,4000197368748), powerIntervalFromScaled (571127835044214249/1000000000000000000:ℚ) (4395996231043,4401351333354)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4779144704822,4795584799709), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5152862452711,5168777754396)⟩,⟨powerIntervalFromScaled (55843799410249689/125000000000000000:ℚ) (3065800508429,3071174229678), powerIntervalFromScaled (128222546129711227/250000000000000000:ℚ) (3754237688842,3759689764268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3688557441992,3705707801570), powerIntervalFromScaled (16855144771/25697472000:ℚ) (4038410700340,4055478124192)⟩,⟨powerIntervalFromScaled (69760044787799689/125000000000000000:ℚ) (4249430467272,4254820734111), powerIntervalFromScaled (155487227700461227/250000000000000000:ℚ) (4981709612511,4986854193997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4130630712860,4147652282267), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4526997068516,4543715137333)⟩,⟨powerIntervalFromScaled (63657082123537189/125000000000000000:ℚ) (3715277474012,3720730463249), powerIntervalFromScaled (144435395928761227/250000000000000000:ℚ) (4470892228105,4476226551781)⟩⟩])

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5152862452711,5168777754396), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5541667859978,5556903597112)⟩,⟨powerIntervalFromScaled (27110317364968091/62500000000000000:ℚ) (2935941384369,2941276047885), powerIntervalFromScaled (6235918956909617/12500000000000000:ℚ) (3604661525819,3610113789679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (4038410700340,4055478124192), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4405271040175,4422100162911)⟩,⟨powerIntervalFromScaled (34202838828724341/62500000000000000:ℚ) (4128928293050,4134341873867), powerIntervalFromScaled (7628983647373367/12500000000000000:ℚ) (4845621726160,4850824782935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4526997068516,4543715137333), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4942847583738,4959073905390)⟩,⟨powerIntervalFromScaled (30846752938230591/62500000000000000:ℚ) (3548341712933,3553791685166), powerIntervalFromScaled (7018250687153367/12500000000000000:ℚ) (4287243455104,4292625356106)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5541667859978,5556903597112), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5945637705164,5960033240856)⟩,⟨powerIntervalFromScaled (416937619792411193/1000000000000000000:ℚ) (2770347226531,2775619682396), powerIntervalFromScaled (481028422901500251/1000000000000000000:ℚ) (3417058328591,3422497780780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4405271040175,4422100162911), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4789241969507,4805669623547)⟩,⟨powerIntervalFromScaled (532373981523311193/1000000000000000000:ℚ) (3965342984962,3970779849759), powerIntervalFromScaled (594668104881800251/1000000000000000000:ℚ) (4664397008370,4669669120405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4942847583738,4959073905390), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5378302118325,5393839352400)⟩,⟨powerIntervalFromScaled (473557008638011193/1000000000000000000:ℚ) (3339466313582,3344896052739), powerIntervalFromScaled (540910450525500251/1000000000000000000:ℚ) (4058986456310,4064411189653)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5945637705164,5960033240856), powerIntervalFromScaled (536919011/642436800:ℚ) (6799367239434,6811577695203)⟩,⟨powerIntervalFromScaled (88238826058850363/250000000000000000:ℚ) (2169570586293,2174486864986), powerIntervalFromScaled (475878172930850551/1000000000000000000:ℚ) (3363511226125,3368944257970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4789241969507,4805669623547), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5608912707219,5624017808013)⟩,⟨powerIntervalFromScaled (117927823238600363/250000000000000000:ℚ) (3320385823149,3325812767012), powerIntervalFromScaled (591517746496550551/1000000000000000000:ℚ) (4628184525712,4633469199328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5378302118325,5393839352400), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6308482890203,6322014844144)⟩,⟨powerIntervalFromScaled (100477897335325363/250000000000000000:ℚ) (2625093614771,2630299451365), powerIntervalFromScaled (532611731614750551/1000000000000000000:ℚ) (3967941623126,3973378195102)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6799367239434,6811577695203), powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (223876638028412769/500000000000000000:ℚ) (3075904006472,3081280420286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5608912707219,5624017808013), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9590621294880,9592486045505)⟩,⟨powerIntervalFromScaled (55197092903948207/500000000000000000:ℚ) (394207424258,396100051434), powerIntervalFromScaled (283399364639162769/500000000000000000:ℚ) (4347190907791,4352558535411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6308482890203,6322014844144), powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (248420855489962769/500000000000000000:ℚ) (3583140731400,3588592274585)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15852833574626,15887003065194)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2305051532597/5000000000000:ℚ) (3210451190203,3215858835091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9590621294880,9592486045505), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14701406752791,14727903995840)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10784387487/31250000000:ℚ) (2099095157351,2103954651271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16646192766721,16685879442261)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5408979442261/10000000000000:ℚ) (4058848756107,4064273509656)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15852833574626,15887003065194), powerIntervalFromScaled (574496653/428291200:ℚ) (18747936446930,18803078370233)⟩,⟨powerIntervalFromScaled (19959924688330591/62500000000000000:ℚ) (1873412864806,1878066294930), powerIntervalFromScaled (695369780470550551/1000000000000000000:ℚ) (5867929462768,5872564820914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14701406752791,14727903995840), powerIntervalFromScaled (15788353/12092928:ℚ) (17693896071378,17741140106104)⟩,⟨powerIntervalFromScaled (12763507051861841/62500000000000000:ℚ) (972080334573,975442414274), powerIntervalFromScaled (589175954057650551/1000000000000000000:ℚ) (4601324589651,4606618309755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16646192766721,16685879442261), powerIntervalFromScaled (5928876341/4282912000:ℚ) (20055760563649,20121088374988)⟩,⟨powerIntervalFromScaled (24918419638924341/62500000000000000:ℚ) (2594322002106,2599512218234), powerIntervalFromScaled (827170780946050551/1000000000000000000:ℚ) (7569867224674,7572989662941)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18747936446930,18803078370233), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20292790302200,20360007987595)⟩,⟨powerIntervalFromScaled (277423187157775717/500000000000000000:ℚ) (4213347792992,4218745578288), powerIntervalFromScaled (192856363440136227/250000000000000000:ℚ) (6833254451881,6837109774332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17693896071378,17741140106104), powerIntervalFromScaled (69883017809/51394944000:ℚ) (19301261001463,19360661687169)⟩,⟨powerIntervalFromScaled (224721168380175717/500000000000000000:ℚ) (3092944316506,3098325160215), powerIntervalFromScaled (167872705929486227/250000000000000000:ℚ) (5574651090209,5579478504694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (20055760563649,20121088374988), powerIntervalFromScaled (37056471731/25697472000:ℚ) (21887877161223,21968144641194)⟩,⟨powerIntervalFromScaled (342814392993725717/500000000000000000:ℚ) (5747713840872,5752430611061), powerIntervalFromScaled (233059779780111227/250000000000000000:ℚ) (9021686976926,9023062902471)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20292790302200,20360007987595), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21902966237916,21983359845506)⟩,⟨powerIntervalFromScaled (322869480577486957/500000000000000000:ℚ) (5263790247703,5268796258437), powerIntervalFromScaled (879971512491836511/1000000000000000000:ℚ) (8289328801511,8291632797364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69883017809/51394944000:ℚ) (19301261001463,19360661687169), powerIntervalFromScaled (9083191921/6424368000:ℚ) (20983275950610,21056072770352)⟩,⟨powerIntervalFromScaled (273293015540636957/500000000000000000:ℚ) (4121630505022,4127045332009), powerIntervalFromScaled (787242804976436511/1000000000000000000:ℚ) (7039816900566,7043478045363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (21887877161223,21968144641194), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23805538752676,23902217405201)⟩,⟨powerIntervalFromScaled (402623823528636957/500000000000000000:ℚ) (7277316616383,7280743430717), powerIntervalFromScaled (1071857268461336511/1000000000000000000:ℚ) (11070166344051,11071836087534)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21902966237916,21983359845506), powerIntervalFromScaled (443741869/302323200:ℚ) (22732652616272,22820055942566)⟩,⟨powerIntervalFromScaled (771314013420659007/1000000000000000000:ℚ) (6831806089381,6835662741053), powerIntervalFromScaled (450116405355659753/500000000000000000:ℚ) (8570878180544,8572836272755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (20983275950610,21056072770352), powerIntervalFromScaled (29622717659/20557977600:ℚ) (21852405605856,21932376776840)⟩,⟨powerIntervalFromScaled (679344984690059007/1000000000000000000:ℚ) (5670585868681,5675352916035), powerIntervalFromScaled (405732447069359753/500000000000000000:ℚ) (7359908520585,7363251137826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23805538752676,23902217405201), powerIntervalFromScaled (4621328501/3023232000:ℚ) (24796596850652,24902046219737)⟩,⟨powerIntervalFromScaled (961571264896659007/1000000000000000000:ℚ) (9441236910658,9442041052615), powerIntervalFromScaled (554215919214209753/500000000000000000:ℚ) (11627969176015,11630571196985)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22732652616272,22820055942566), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23578791432323,23673490458952)⟩,⟨powerIntervalFromScaled (816381242249276459/1000000000000000000:ℚ) (7425428666933,7428703514313), powerIntervalFromScaled (475101556088229293/500000000000000000:ℚ) (9277913153652,9278943228880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29622717659/20557977600:ℚ) (21852405605856,21932376776840), powerIntervalFromScaled (75448052927/51394944000:ℚ) (22740350180397,22827819216930)⟩,⟨powerIntervalFromScaled (728356541207676459/1000000000000000000:ℚ) (6280855513094,6285183908505), powerIntervalFromScaled (432817993987129293/500000000000000000:ℚ) (8091941511910,8094479603162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4621328501/3023232000:ℚ) (24796596850652,24902046219737), powerIntervalFromScaled (13340966367/8565824000:ℚ) (25809216751735,25923820541017)⟩,⟨powerIntervalFromScaled (1022775665687276459/1000000000000000000:ℚ) (10335450315008,10335956208987), powerIntervalFromScaled (587618060191479293/500000000000000000:ℚ) (12668974755824,12673421629779)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896)⟩ ![
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23578791432323,23673490458952), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24441422069501,24543706328320)⟩,⟨powerIntervalFromScaled (13447110665713609/15625000000000000:ℚ) (8023167275126,8025785265862), powerIntervalFromScaled (999375239360796429/1000000000000000000:ℚ) (9990834289649,9990847860256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (22740350180397,22827819216930), powerIntervalFromScaled (153678623413/102789888000:ℚ) (23647158766500,23742453598846)⟩,⟨powerIntervalFromScaled (6068523104789617/7812500000000000:ℚ) (6902843329664,6906634254026), powerIntervalFromScaled (919249966413396429/1000000000000000000:ℚ) (8837848050853,8839465503821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (25809216751735,25923820541017), powerIntervalFromScaled (81529011887/51394944000:ℚ) (26843454991771,26967602026839)⟩,⟨powerIntervalFromScaled (16932150227294859/15625000000000000:ℚ) (11249182554492,11251147042065), powerIntervalFromScaled (1241764809212696429/1000000000000000000:ℚ) (13733416133518,13739880914907)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896), powerIntervalFromScaled (39/64:ℚ) (3447481632678,3464600108995)⟩ ![
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24441422069501,24543706328320), powerIntervalFromScaled (5245625161/3426329600:ℚ) (24878933972149,24985120518843)⟩,⟨powerIntervalFromScaled (185150543451768569/200000000000000000:ℚ) (8929732540490,8931229975559), powerIntervalFromScaled (200633911316912601/200000000000000000:ℚ) (10046471899681,10046540999039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (23647158766500,23742453598846), powerIntervalFromScaled (62027952877/41115955200:ℚ) (24107652193270,24206984260962)⟩,⟨powerIntervalFromScaled (169265277391748569/200000000000000000:ℚ) (7828473371028,7831312795422), powerIntervalFromScaled (185071186159292601/200000000000000000:ℚ) (8924117244155,8925622054097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (26843454991771,26967602026839), powerIntervalFromScaled (54847079153/34263296000:ℚ) (27368698411076,27497764460116)⟩,⟨powerIntervalFromScaled (233191201897168569/200000000000000000:ℚ) (12522675467282,12526855144474), powerIntervalFromScaled (250886790142372601/200000000000000000:ℚ) (13939187940503,13946057263415)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3447481632678,3464600108995), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (24878933972149,24985120518843), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25320583341816,25430745870738)⟩,⟨powerIntervalFromScaled (947751822189088077/1000000000000000000:ℚ) (9242815146989,9243893222270), powerIntervalFromScaled (513307765419167309/500000000000000000:ℚ) (10392350784587,10392944109652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62027952877/41115955200:ℚ) (24107652193270,24206984260962), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24572879683912,24676332598515)⟩,⟨powerIntervalFromScaled (870623644301188077/1000000000000000000:ℚ) (8160445127779,8162902774209), powerIntervalFromScaled (475587101808017309/500000000000000000:ℚ) (9291829124972,9292840114294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54847079153/34263296000:ℚ) (27368698411076,27497764460116), powerIntervalFromScaled (20753056393/12848736000:ℚ) (27899367212652,28033451371315)⟩,⟨powerIntervalFromScaled (1196728266081788077/1000000000000000000:ℚ) (13009857763873,13014936908569), powerIntervalFromScaled (643443040448017309/500000000000000000:ℚ) (14470681636275,14478616594349)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (41/64:ℚ) (3838825295561,3855958126395)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25320583341816,25430745870738), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25766374944152,25880587581222)⟩,⟨powerIntervalFromScaled (193907158445232449/200000000000000000:ℚ) (9556200872643,9556843469040), powerIntervalFromScaled (1049851171998956177/1000000000000000000:ℚ) (10738771263926,10739906781863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24572879683912,24676332598515), powerIntervalFromScaled (18570870559/12092928000:ℚ) (25042847161922,25150505070490)⟩,⟨powerIntervalFromScaled (178953085287152449/200000000000000000:ℚ) (8494609085684,8496662250349), powerIntervalFromScaled (976842920925756177/1000000000000000000:ℚ) (9662064585280,9662556613761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (27899367212652,28033451371315), powerIntervalFromScaled (167507664829/102789888000:ℚ) (28435468216983,28574670201904)⟩,⟨powerIntervalFromScaled (245482835861952449/200000000000000000:ℚ) (13501510611276,13507524969346), powerIntervalFromScaled (1319259434067156177/1000000000000000000:ℚ) (15007133549016,15016173511831)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3838825295561,3855958126395), powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774)⟩ ![
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25766374944152,25880587581222), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26216313511365,26334650811456)⟩,⟨powerIntervalFromScaled (495551462980135397/500000000000000000:ℚ) (9869725950389,9869917659814), powerIntervalFromScaled (1072874591390481591/1000000000000000000:ℚ) (11085563622000,11087258548482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18570870559/12092928000:ℚ) (25042847161922,25150505070490), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25517560505672,25629508087233)⟩,⟨powerIntervalFromScaled (459375073868635397/500000000000000000:ℚ) (8830798100130,8832424703430), powerIntervalFromScaled (1002360318968181591/1000000000000000000:ℚ) (10034600391592,10034651808701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167507664829/102789888000:ℚ) (28435468216983,28574670201904), powerIntervalFromScaled (28165146419/17131648000:ℚ) (28977008192348,29121428337056)⟩,⟨powerIntervalFromScaled (629006126621685397/500000000000000000:ℚ) (13997482319904,14004467071563), powerIntervalFromScaled (1351552343950481591/1000000000000000000:ℚ) (15548387932414,15558571685907)⟩⟩])

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774), powerIntervalFromScaled (43/64:ℚ) (4252753742439,4269699893376)⟩ ![
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26216313511365,26334650811456), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26670403742719,26792940687095)⟩,⟨powerIntervalFromScaled (31639111370636933/31250000000000000:ℚ) (10182956986427,10183230867186), powerIntervalFromScaled (273920986841463739/250000000000000000:ℚ) (11432562321968,11434833126839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25517560505672,25629508087233), powerIntervalFromScaled (321269834621/205579776000:ℚ) (25997025549140,26113348011244)⟩,⟨powerIntervalFromScaled (7363877056961577/7812500000000000:ℚ) (9168849892278,9170028476050), powerIntervalFromScaled (256931169945188739/250000000000000000:ℚ) (10408804993779,10409423688144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (28977008192348,29121428337056), powerIntervalFromScaled (170474092199/102789888000:ℚ) (29523993855679,29673733106566)⟩,⟨powerIntervalFromScaled (5033285281088601/3906250000000000:ℚ) (14497625135934,14505614897170), powerIntervalFromScaled (345940797328238739/250000000000000000:ℚ) (16094292890394,16105658637777)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4252753742439,4269699893376), powerIntervalFromScaled (87/128:ℚ) (4359783851002,4376650483887)⟩ ![
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26670403742719,26792940687095), powerIntervalFromScaled (54405207421/34263296000:ℚ) (26899007192084,27023672209128)⟩,⟨powerIntervalFromScaled (1045799875854446897/1000000000000000000:ℚ) (10678111216013,10679150578558), powerIntervalFromScaled (1095098434131696409/1000000000000000000:ℚ) (11423612526553,11425868279673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (25997025549140,26113348011244), powerIntervalFromScaled (645322186801/411159552000:ℚ) (26238541769426,26357083788864)⟩,⟨powerIntervalFromScaled (978462056496546897/1000000000000000000:ℚ) (9685572407560,9686030767864), powerIntervalFromScaled (1028439592105296409/1000000000000000000:ℚ) (10419415087187,10420050160821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (29523993855679,29673733106566), powerIntervalFromScaled (114143799361/68526592000:ℚ) (29799530905539,29951967754844)⟩,⟨powerIntervalFromScaled (1331158887150446897/1000000000000000000:ℚ) (15205868938677,15215325556331), powerIntervalFromScaled (1387927988703296409/1000000000000000000:ℚ) (16165312784640,16176834348239)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4359783851002,4376650483887), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (26899007192084,27023672209128), powerIntervalFromScaled (819326371/513949440:ℚ) (27128650305032,27255462298808)⟩,⟨powerIntervalFromScaled (132055053909671327/125000000000000000:ℚ) (10837664885679,10838958255331), powerIntervalFromScaled (553103882393577731/500000000000000000:ℚ) (11593801663465,11596345415889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (645322186801/411159552000:ℚ) (26238541769426,26357083788864), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26481248082635,26602031157949)⟩,⟨powerIntervalFromScaled (123799236126446327/125000000000000000:ℚ) (9859367412233,9859574256419), powerIntervalFromScaled (520432325350627731/500000000000000000:ℚ) (10604363660002,10605286811370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114143799361/68526592000:ℚ) (29799530905539,29951967754844), powerIntervalFromScaled (42989326471/25697472000:ℚ) (30076431873397,30231591785746)⟩,⟨powerIntervalFromScaled (168311600327858827/125000000000000000:ℚ) (15463184472156,15473186288829), powerIntervalFromScaled (701910356740477731/500000000000000000:ℚ) (16437232224920,16449354644886)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (89/128:ℚ) (4578119024787,4594785894648)⟩ ![
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27128650305032,27255462298808), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27359333659923,27488311587088)⟩,⟨powerIntervalFromScaled (133378202493704961/125000000000000000:ℚ) (10997131730561,10998682456573), powerIntervalFromScaled (223452482592172027/200000000000000000:ℚ) (11763944055242,11766779438857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26481248082635,26602031157949), powerIntervalFromScaled (650887221919/411159552000:ℚ) (26725145205846,26848190900694)⟩,⟨powerIntervalFromScaled (125285674713742461/125000000000000000:ℚ) (10033501522841,10033551304272), powerIntervalFromScaled (210650068864292027/200000000000000000:ℚ) (10789751146303,10790967868950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (30076431873397,30231591785746), powerIntervalFromScaled (345397825453/205579776000:ℚ) (30354697584798,30512606100316)⟩,⟨powerIntervalFromScaled (170225472098267461/125000000000000000:ℚ) (15721478548861,15732034039916), powerIntervalFromScaled (283938372856732027/200000000000000000:ℚ) (16710215243607,16722947597490)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4578119024787,4594785894648), powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777)⟩ ![
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27359333659923,27488311587088), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27591057833149,27722220702796)⟩,⟨powerIntervalFromScaled (1077555247448188487/1000000000000000000:ℚ) (11156493253982,11158304599022), powerIntervalFromScaled (1128262165973394797/1000000000000000000:ℚ) (11934020542719,11937151099330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (650887221919/411159552000:ℚ) (26725145205846,26848190900694), powerIntervalFromScaled (326834869739/205579776000:ℚ) (26970233853496,27095563796446)⟩,⟨powerIntervalFromScaled (1014136402040488487/1000000000000000000:ℚ) (10207793917639,10208105356947), powerIntervalFromScaled (1065596475338394797/1000000000000000000:ℚ) (10975558383920,10977074091600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (345397825453/205579776000:ℚ) (30354697584798,30512606100316), powerIntervalFromScaled (57813506523/34263296000:ℚ) (30634328862227,30795011596302)⟩,⟨powerIntervalFromScaled (1377091639935688487/1000000000000000000:ℚ) (15980733961725,15991851532082), powerIntervalFromScaled (1435541255323994797/1000000000000000000:ℚ) (16984244215261,16997595508775)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777), powerIntervalFromScaled (91/128:ℚ) (4802170314492,4818581895167)⟩ ![
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27591057833149,27722220702796), powerIntervalFromScaled (165814230011/102789888000:ℚ) (27823823399149,27957190272655)⟩,⟨powerIntervalFromScaled (1088029121578812577/1000000000000000000:ℚ) (11315731181744,11317806322309), powerIntervalFromScaled (1139206813583336551/1000000000000000000:ℚ) (12104012188123,12107441369847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (26970233853496,27095563796446), powerIntervalFromScaled (656452257037/411159552000:ℚ) (27216514737401,27344150621725)⟩,⟨powerIntervalFromScaled (1025946723613512577/1000000000000000000:ℚ) (10382433033433,10383011085881), powerIntervalFromScaled (1077902848490336551/1000000000000000000:ℚ) (11161766449838,11163586476717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (30634328862227,30795011596302), powerIntervalFromScaled (348364252823/205579776000:ℚ) (30915326525142,31078809168180)⟩,⟨powerIntervalFromScaled (1392356224486612577/1000000000000000000:ℚ) (16240933702976,16252621687230), powerIntervalFromScaled (1451368703135836551/1000000000000000000:ℚ) (17259301711882,17273280878995)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4802170314492,4818581895167), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (27823823399149,27957190272655), powerIntervalFromScaled (41615970487/25697472000:ℚ) (28057630930421,28193220921296)⟩,⟨powerIntervalFromScaled (1098447052328614197/1000000000000000000:ℚ) (11474827457478,11477169484322), powerIntervalFromScaled (287524036983662913/250000000000000000:ℚ) (12273900270530,12277631440198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (656452257037/411159552000:ℚ) (27216514737401,27344150621725), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27463988566774,27593952150246)⟩,⟨powerIntervalFromScaled (1037716186153814197/1000000000000000000:ℚ) (10557400698542,10558250242625), powerIntervalFromScaled (272542317707412913/250000000000000000:ℚ) (11348356653979,11350486254843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348364252823/205579776000:ℚ) (30915326525142,31078809168180), powerIntervalFromScaled (87461866627/51394944000:ℚ) (31197691389990,31363999707182)⟩,⟨powerIntervalFromScaled (1407597364927914197/1000000000000000000:ℚ) (16502060959115,16514327621664), powerIntervalFromScaled (366793506630812913/250000000000000000:ℚ) (17535370498008,17549986401034)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (93/128:ℚ) (5031956807751,5048056125568)⟩ ![
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (28057630930421,28193220921296), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28292480997536,28430313271271)⟩,⟨powerIntervalFromScaled (34650276619310069/31250000000000000:ℚ) (11633764238159,11636376156715), powerIntervalFromScaled (1160929963504543001/1000000000000000000:ℚ) (12443666281482,12447702713038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27463988566774,27593952150246), powerIntervalFromScaled (132403458431/82231910400:ℚ) (27712656048250,27844969152941)⟩,⟨powerIntervalFromScaled (16397572116456597/15625000000000000:ℚ) (10732678970814,10733804808495), powerIntervalFromScaled (1102395551671543001/1000000000000000000:ℚ) (11535310533229,11537754883697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (31197691389990,31363999707182), powerIntervalFromScaled (117110226731/68526592000:ℚ) (31481424270235,31650584101321)⟩,⟨powerIntervalFromScaled (22231482777731597/15625000000000000:ℚ) (16764099106049,16776952641219), powerIntervalFromScaled (1482957046509543001/1000000000000000000:ℚ) (17812433525966,17827694955670)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5031956807751,5048056125568), powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814)⟩ ![
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28292480997536,28430313271271), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28528374169155,28668467943074)⟩,⟨powerIntervalFromScaled (559557167127672017/500000000000000000:ℚ) (11792523889801,11795408620610), powerIntervalFromScaled (1171708057054127481/1000000000000000000:ℚ) (12613291920776,12617636799684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132403458431/82231910400:ℚ) (27712656048250,27844969152941), powerIntervalFromScaled (332399904857/205579776000:ℚ) (27962517885902,28097202397981)⟩,⟨powerIntervalFromScaled (530565919663372017/500000000000000000:ℚ) (10908250131746,10909656988700), powerIntervalFromScaled (1114581502544827481/1000000000000000000:ℚ) (11722609845722,11725374042468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117110226731/68526592000:ℚ) (31481424270235,31650584101321), powerIntervalFromScaled (176406946939/102789888000:ℚ) (31766525976380,31938563235413)⟩,⟨powerIntervalFromScaled (719004330762622017/500000000000000000:ℚ) (17027031704438,17040480236613), powerIntervalFromScaled (1498717586288027481/1000000000000000000:ℚ) (18090473931319,18106389607014)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814), powerIntervalFromScaled (95/128:ℚ) (5267497238838,5283225895604)⟩ ![
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28528374169155,28668467943074), powerIntervalFromScaled (168412837759/102789888000:ℚ) (28765311012041,28907685555148)⟩,⟨powerIntervalFromScaled (282340828973533131/250000000000000000:ℚ) (11951088983317,11954249362467), powerIntervalFromScaled (1182430227579066521/1000000000000000000:ℚ) (12782759092393,12787415516049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (27962517885902,28097202397981), powerIntervalFromScaled (667582327273/411159552000:ℚ) (28213574781262,28350652650799)⟩,⟨powerIntervalFromScaled (268194421892208131/250000000000000000:ℚ) (11084096680838,11085789206696), powerIntervalFromScaled (1126726937144166521/1000000000000000000:ℚ) (11910236565367,11913325626338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (31766525976380,31938563235413), powerIntervalFromScaled (354297107563/205579776000:ℚ) (32052997315990,32227937991108)⟩,⟨powerIntervalFromScaled (363294624154158131/250000000000000000:ℚ) (17290842495211,17304894078968), powerIntervalFromScaled (1514455471175066521/1000000000000000000:ℚ) (18369475028479,18386053598135)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5267497238838,5283225895604), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (28765311012041,28907685555148), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29003292091072,29147966723907)⟩,⟨powerIntervalFromScaled (227911122997813547/200000000000000000:ℚ) (12109442290527,12112881070079), powerIntervalFromScaled (596548138132088789/500000000000000000:ℚ) (12952049900608,12957020878751)⟩⟩,
    ⟨⟨powerIntervalFromScaled (667582327273/411159552000:ℚ) (28213574781262,28350652650799), powerIntervalFromScaled (20948901401/12848736000:ℚ) (28465827433342,28605320674107)⟩,⟨powerIntervalFromScaled (216876398382233547/200000000000000000:ℚ) (11260201330184,11262184098785), powerIntervalFromScaled (569415835642088789/500000000000000000:ℚ) (12098172876590,12101591741239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354297107563/205579776000:ℚ) (32052997315990,32227937991108), powerIntervalFromScaled (3706045013/2141456000:ℚ) (32340839093718,32518709246908)⟩,⟨powerIntervalFromScaled (293664849076793547/200000000000000000:ℚ) (17555515395250,17570178015490), powerIntervalFromScaled (765085264282138789/500000000000000000:ℚ) (18649420306497,18666670346848)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (97/128:ℚ) (5508810002595,5524108197750)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29003292091072,29147966723907), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29242317969255,29389312063744)⟩,⟨powerIntervalFromScaled (4598764207020521/4000000000000000:ℚ) (12267566780310,12271286628743), powerIntervalFromScaled (24074120128730657/20000000000000000:ℚ) (13121146646205,13126435101335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (28465827433342,28605320674107), powerIntervalFromScaled (673147362391/411159552000:ℚ) (28719276538654,28861207227923)⟩,⟨powerIntervalFromScaled (4383778343928521/4000000000000000:ℚ) (11436546999284,11438824508929), powerIntervalFromScaled (23017910457088657/20000000000000000:ℚ) (12286401169298,12290154698812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (32340839093718,32518709246908), powerIntervalFromScaled (357263534933/205579776000:ℚ) (32630052111324,32810877878197)⟩,⟨powerIntervalFromScaled (5933783008078921/4000000000000000:ℚ) (17821034493236,17836316065325), powerIntervalFromScaled (30917251757636657/20000000000000000:ℚ) (18930293424984,18948223441636)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5508810002595,5524108197750), powerIntervalFromScaled (195/256:ℚ) (5570042244909,5585223318530)⟩ ![
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29242317969255,29389312063744), powerIntervalFromScaled (113357978401/68526592000:ℚ) (29362222883460,29510383989267)⟩,⟨powerIntervalFromScaled (116670174851819043/100000000000000000:ℚ) (12534411964911,12538612983978), powerIntervalFromScaled (240425080748812889/200000000000000000:ℚ) (13095911054113,13101151923107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (28719276538654,28861207227923), powerIntervalFromScaled (1349077242341/822319104000:ℚ) (28846449978253,28989607690544)⟩,⟨powerIntervalFromScaled (111439760545809043/100000000000000000:ℚ) (11719776218226,11722535542747), powerIntervalFromScaled (230009554774352889/200000000000000000:ℚ) (12273143910010,12276873727414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (32630052111324,32810877878197), powerIntervalFromScaled (238670094517/137053184000:ℚ) (32775173084845,32957486482359)⟩,⟨powerIntervalFromScaled (150547516272509043/100000000000000000:ℚ) (18210106104468,18226305242920), powerIntervalFromScaled (309367130610652889/200000000000000000:ℚ) (18947754221227,18965726714935)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (195/256:ℚ) (5570042244909,5585223318530), powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805)⟩ ![
    ⟨⟨powerIntervalFromScaled (113357978401/68526592000:ℚ) (29362222883460,29510383989267), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29482389207739,29631722187052)⟩,⟨powerIntervalFromScaled (234351987949602991/200000000000000000:ℚ) (12614110212417,12618456587561), powerIntervalFromScaled (1207354124789056979/1000000000000000000:ℚ) (13179450626297,13184849299434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1349077242341/822319104000:ℚ) (28846449978253,28989607690544), powerIntervalFromScaled (13518597599/8223191040:ℚ) (28973922791227,29118313069586)⟩,⟨powerIntervalFromScaled (224036529845462991/200000000000000000:ℚ) (11809020704722,11811933966525), powerIntervalFromScaled (1156013213042456979/1000000000000000000:ℚ) (12366529002761,12370426301711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (238670094517/137053184000:ℚ) (32775173084845,32957486482359), powerIntervalFromScaled (179373374309/102789888000:ℚ) (32920637167696,33104444757260)⟩,⟨powerIntervalFromScaled (302610991977302991/200000000000000000:ℚ) (18344591869239,18361111060284), powerIntervalFromScaled (1554626381809856979/1000000000000000000:ℚ) (19087736055494,19106049947412)⟩⟩]))

private theorem secondRRRLLLLChecked : secondRRRLLLL.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805), powerIntervalFromScaled (197/256:ℚ) (5693593549989,5708528823277)⟩ ![
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29482389207739,29631722187052), powerIntervalFromScaled (341373239077/205579776000:ℚ) (29602817011950,29753326733334)⟩,⟨powerIntervalFromScaled (1176803833901775987/1000000000000000000:ℚ) (12693742691559,12698235050267), powerIntervalFromScaled (606284318957485851/500000000000000000:ℚ) (13262930955217,13268488106776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (28973922791227,29118313069586), powerIntervalFromScaled (1354642277459/822319104000:ℚ) (29101695063946,29247323459301)⟩,⟨powerIntervalFromScaled (1125957192250575987/1000000000000000000:ℚ) (11898317241849,11901385533849), powerIntervalFromScaled (580984155255835851/500000000000000000:ℚ) (12459976029633,12464041970261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (32920637167696,33104444757260), powerIntervalFromScaled (718976710921/411159552000:ℚ) (33066444459294,33251752811456)⟩,⟨powerIntervalFromScaled (1520628629897475987/1000000000000000000:ℚ) (18479282266315,18496123466369), powerIntervalFromScaled (781205622863585851/500000000000000000:ℚ) (19227938800972,19246596160099)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (197/256:ℚ) (5693593549989,5708528823277), powerIntervalFromScaled (99/128:ℚ) (5755913167543,5770719719525)⟩ ![
    ⟨⟨powerIntervalFromScaled (341373239077/205579776000:ℚ) (29602817011950,29753326733334), powerIntervalFromScaled (57003815169/34263296000:ℚ) (29723506365831,29875197704231)⟩,⟨powerIntervalFromScaled (47273336365755411/40000000000000000:ℚ) (12773307338200,12777946297623), powerIntervalFromScaled (1217768919384390459/1000000000000000000:ℚ) (13346349906156,13352066199725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1354642277459/822319104000:ℚ) (29101695063946,29247323459301), powerIntervalFromScaled (39924258677/24185856000:ℚ) (29229766882627,29376638953778)⟩,⟨powerIntervalFromScaled (45268848573739411/40000000000000000:ℚ) (11987663764006,11990888169727), powerIntervalFromScaled (1167913044339090459/1000000000000000000:ℚ) (12553482867835,12557718600628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (718976710921/411159552000:ℚ) (33066444459294,33251752811456), powerIntervalFromScaled (120076654101/68526592000:ℚ) (33212595058879,33399410753312)⟩,⟨powerIntervalFromScaled (61127846155131411/40000000000000000:ℚ) (18614175364198,18631340521002), powerIntervalFromScaled (1570190224292490459/1000000000000000000:ℚ) (19368360480481,19387363367000)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5755913167543,5770719719525), powerIntervalFromScaled (199/256:ℚ) (5818595796307,5833269718013)⟩ ![
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (29723506365831,29875197704231), powerIntervalFromScaled (342672542951/205579776000:ℚ) (29844457339012,29997335175733)⟩,⟨powerIntervalFromScaled (1186848643752492003/1000000000000000000:ℚ) (12852802099672,12857588266650), powerIntervalFromScaled (1222954945582643433/1000000000000000000:ℚ) (13429705355870,13435581444373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (29229766882627,29376638953778), powerIntervalFromScaled (1360207312577/822319104000:ℚ) (29358138333332,29506259646940)⟩,⟨powerIntervalFromScaled (1137474695432092003/1000000000000000000:ℚ) (12077058217427,12080439811018), powerIntervalFromScaled (1173847392703343433/1000000000000000000:ℚ) (12647047406366,12651454072178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (33212595058879,33399410753312), powerIntervalFromScaled (721943138291/411159552000:ℚ) (33359089065515,33547418691003)⟩,⟨powerIntervalFromScaled (1535757513057292003/1000000000000000000:ℚ) (18749269241225,18766760293856), powerIntervalFromScaled (1577963297109643433/1000000000000000000:ℚ) (19508999126632,19528349591922)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (199/256:ℚ) (5818595796307,5833269718013), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (342672542951/205579776000:ℚ) (29844457339012,29997335175733), powerIntervalFromScaled (42915274361/25697472000:ℚ) (29965670001004,30119739223709)⟩,⟨powerIntervalFromScaled (1191849516119216793/1000000000000000000:ℚ) (12932224934690,12937158905781), powerIntervalFromScaled (1228126693017155917/1000000000000000000:ℚ) (13512995192494,13519031718222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1360207312577/822319104000:ℚ) (29358138333332,29506259646940), powerIntervalFromScaled (170373728767/102789888000:ℚ) (29486809501975,29636185632547)⟩,⟨powerIntervalFromScaled (1143217615551216793/1000000000000000000:ℚ) (12166498560041,12170038406288), powerIntervalFromScaled (1179771333900955917/1000000000000000000:ℚ) (12740667545877,12745246275948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (721943138291/411159552000:ℚ) (33359089065515,33547418691003), powerIntervalFromScaled (90428293997/51394944000:ℚ) (33505926578090,33695776732516)⟩,⟨powerIntervalFromScaled (1543312688769516793/1000000000000000000:ℚ) (18884561985455,18902380864335), powerIntervalFromScaled (1585730443897855917/1000000000000000000:ℚ) (19649852781722,19669552868360)⟩⟩]))

private theorem secondRRRLLLRChecked : secondRRRLLLR.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRRLLL : SmallRowFastTree := .split secondRRRLLLL secondRRRLLLR

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLLChecked secondRRRLLLRChecked

private def secondRRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (201/256:ℚ) (5945051183977,5959448034065)⟩ ![
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (29965670001004,30119739223709), powerIntervalFromScaled (4586291291/2741063680:ℚ) (30087144421209,30242409923907)⟩,⟨powerIntervalFromScaled (239367200949384803/200000000000000000:ℚ) (13011573813235,13016656174742), powerIntervalFromScaled (1233284138316658931/1000000000000000000:ℚ) (13596217315457,13602414910089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (29486809501975,29636185632547), powerIntervalFromScaled (273154469539/164463820800:ℚ) (29615780474318,29766417004196)⟩,⟨powerIntervalFromScaled (229789990968804803/200000000000000000:ℚ) (12255982761343,12259681915695), powerIntervalFromScaled (1185684846345558931/1000000000000000000:ℚ) (12834341198554,12839093114522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (33505926578090,33695776732516), powerIntervalFromScaled (241636521887/137053184000:ℚ) (33653107695319,33844484985648)⟩,⟨powerIntervalFromScaled (310172332491104803/200000000000000000:ℚ) (19020051694561,19038200321466), powerIntervalFromScaled (1593491644490758931/1000000000000000000:ℚ) (19790919497626,19810971239402)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (201/256:ℚ) (5945051183977,5959448034065), powerIntervalFromScaled (101/128:ℚ) (6008824488227,6023076855085)⟩ ![
    ⟨⟨powerIntervalFromScaled (4586291291/2741063680:ℚ) (30087144421209,30242409923907), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30208880668914,30365347351951)⟩,⟨powerIntervalFromScaled (240361617649963927/200000000000000000:ℚ) (13090846716471,13096078044471), powerIntervalFromScaled (1238427258229197687/1000000000000000000:ℚ) (13679369635368,13685728920000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273154469539/164463820800:ℚ) (29615780474318,29766417004196), powerIntervalFromScaled (684277432627/411159552000:ℚ) (29745051335970,29896953855323)⟩,⟨powerIntervalFromScaled (230934338712143927/200000000000000000:ℚ) (12345508802271,12349368310848), powerIntervalFromScaled (1191587908566397687/1000000000000000000:ℚ) (12928066287982,12932992501900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (241636521887/137053184000:ℚ) (33653107695319,33844484985648), powerIntervalFromScaled (363196389673/205579776000:ℚ) (33800632515742,33993543558011)⟩,⟨powerIntervalFromScaled (311680883132163927/200000000000000000:ℚ) (19155736475735,19174216763803), powerIntervalFromScaled (1601246878835197687/1000000000000000000:ℚ) (19932197335697,19952602757617)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6008824488227,6023076855085), powerIntervalFromScaled (203/256:ℚ) (6072961894396,6087065785277)⟩ ![
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30208880668914,30365347351951), powerIntervalFromScaled (345271150699/205579776000:ℚ) (30330878813294,30488551583345)⟩,⟨powerIntervalFromScaled (1206765745351497987/1000000000000000000:ℚ) (13170041636638,13175422497010), powerIntervalFromScaled (1243556029621629437/1000000000000000000:ℚ) (13762450073928,13768971659104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (29745051335970,29896953855323), powerIntervalFromScaled (1371337382813/822319104000:ℚ) (29874622172394,30027796279201)⟩,⟨powerIntervalFromScaled (1160382812057097987/1000000000000000000:ℚ) (12435074675066,12439095574683), powerIntervalFromScaled (1197480499207229437/1000000000000000000:ℚ) (13021840749020,13026942363375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (33800632515742,33993543558011), powerIntervalFromScaled (727875993031/411159552000:ℚ) (33948501137727,34142952557026)⟩,⟨powerIntervalFromScaled (1565940930034297987/1000000000000000000:ℚ) (19291614445571,19310428299312), powerIntervalFromScaled (1608996126989729437/1000000000000000000:ℚ) (20073684366654,20094445484948)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (203/256:ℚ) (6072961894396,6087065785277), powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694)⟩ ![
    ⟨⟨powerIntervalFromScaled (345271150699/205579776000:ℚ) (30330878813294,30488551583345), powerIntervalFromScaled (1695690209/1007744000:ℚ) (30453138923412,30612022693473)⟩,⟨powerIntervalFromScaled (605854477442000657/500000000000000000:ℚ) (13249156576959,13254687525412), powerIntervalFromScaled (312167607369539369/250000000000000000:ℚ) (13845456563841,13852141049574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1371337382813/822319104000:ℚ) (29874622172394,30027796279201), powerIntervalFromScaled (343529975093/205579776000:ℚ) (30004493068901,30158944368942)⟩,⟨powerIntervalFromScaled (583041645397000657/500000000000000000:ℚ) (12524678383162,12528861701339), powerIntervalFromScaled (300840649256264369/250000000000000000:ℚ) (13115662527683,13120940635405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (727875993031/411159552000:ℚ) (33948501137727,34142952557026), powerIntervalFromScaled (3575290229/2015488000:ℚ) (34096713659468,34292712089931)⟩,⟨powerIntervalFromScaled (786735593663650657/500000000000000000:ℚ) (19427683729967,19446833045272), powerIntervalFromScaled (404184842280989369/250000000000000000:ℚ) (20215378670492,20236497492624)⟩⟩]))

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694), powerIntervalFromScaled (205/256:ℚ) (6202330090586,6216124968335)⟩ ![
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (30453138923412,30612022693473), powerIntervalFromScaled (346570454573/205579776000:ℚ) (30575661068218,30735760757596)⟩,⟨powerIntervalFromScaled (243327539157406077/200000000000000000:ℚ) (13328189551551,13333871133654), powerIntervalFromScaled (1253770434899241759/1000000000000000000:ℚ) (13928387048713,13935235024516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (30004493068901,30158944368942), powerIntervalFromScaled (1376902417931/822319104000:ℚ) (30134664110654,30290398217497)⟩,⟨powerIntervalFromScaled (234354622067186077/200000000000000000:ℚ) (12614317941051,12618664696036), powerIntervalFromScaled (1209234180889341759/1000000000000000000:ℚ) (13209529581018,13214985265503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (34096713659468,34292712089931), powerIntervalFromScaled (730842420401/411159552000:ℚ) (34245270178987,34442822263777)⟩,⟨powerIntervalFromScaled (316199033878526077/200000000000000000:ℚ) (19563942464025,19583429128177), powerIntervalFromScaled (1624476585517341759/1000000000000000000:ℚ) (20357278336379,20378756861051)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6202330090586,6216124968335), powerIntervalFromScaled (103/128:ℚ) (6267561416850,6281195716154)⟩ ![
    ⟨⟨powerIntervalFromScaled (346570454573/205579776000:ℚ) (30575661068218,30735760757596), powerIntervalFromScaled (34722010651/20557977600:ℚ) (30698445316554,30859765850859)⟩,⟨powerIntervalFromScaled (610775973553414787/500000000000000000:ℚ) (13407138585331,13412971336537), powerIntervalFromScaled (629428011550303683/500000000000000000:ℚ) (14011239482969,14018251527882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1376902417931/822319104000:ℚ) (30134664110654,30290398217497), powerIntervalFromScaled (137968493549/82231910400:ℚ) (30265135382668,30422157917660)⟩,⟨powerIntervalFromScaled (588726125675214787/500000000000000000:ℚ) (12703991374178,12708502574963), powerIntervalFromScaled (607547614890353683/500000000000000000:ℚ) (13303439876992,13309074212112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (730842420401/411159552000:ℚ) (34245270178987,34442822263777), powerIntervalFromScaled (366162817043/205579776000:ℚ) (34394170794136,34593283185431)⟩,⟨powerIntervalFromScaled (794256429091864787/500000000000000000:ℚ) (19700388791954,19720214683636), powerIntervalFromScaled (816103878278903683/500000000000000000:ℚ) (20499381462553,20521221679718)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6267561416850,6281195716154), powerIntervalFromScaled (207/256:ℚ) (6333157917534,6346627563075)⟩ ![
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (30698445316554,30859765850859), powerIntervalFromScaled (115956586149/68526592000:ℚ) (30821491737148,30984038048282)⟩,⟨powerIntervalFromScaled (49058067519799813/40000000000000000:ℚ) (13486001713924,13491986159605), powerIntervalFromScaled (25278543428228847/20000000000000000:ℚ) (14094011831751,14101188514369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (30265135382668,30422157917660), powerIntervalFromScaled (1382467453049/822319104000:ℚ) (30395906969811,30554223562061)⟩,⟨powerIntervalFromScaled (47324827784255813/40000000000000000:ℚ) (12793696718808,12798373365142), powerIntervalFromScaled (24418914455786847/20000000000000000:ℚ) (13397391394359,13403205444483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (34394170794136,34593283185431), powerIntervalFromScaled (244602949257/137053184000:ℚ) (34543415602595,34744094961574)⟩,⟨powerIntervalFromScaled (63840969430127813/40000000000000000:ℚ) (19837020866970,19857187856274), powerIntervalFromScaled (32798657254812847/20000000000000000:ℚ) (20641686156227,20663890047092)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (207/256:ℚ) (6333157917534,6346627563075), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (115956586149/68526592000:ℚ) (30821491737148,30984038048282), powerIntervalFromScaled (21782463149/12848736000:ℚ) (30944800398618,31108577424770)⟩,⟨powerIntervalFromScaled (615668448853825307/500000000000000000:ℚ) (13564776983578,13570913639048), powerIntervalFromScaled (634491928637304177/500000000000000000:ℚ) (14176702070854,14184043949352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1382467453049/822319104000:ℚ) (30395906969811,30554223562061), powerIntervalFromScaled (86578123163/51394944000:ℚ) (30526978956802,30686595243177)⟩,⟨powerIntervalFromScaled (594389210486975307/500000000000000000:ℚ) (12883432021923,12888275104335), powerIntervalFromScaled (613392819557654177/500000000000000000:ℚ) (13491382122579,13497376942584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (244602949257/137053184000:ℚ) (34543415602595,34744094961574), powerIntervalFromScaled (45955753841/25697472000:ℚ) (34693004701876,34895257698707)⟩,⟨powerIntervalFromScaled (801764642126175307/500000000000000000:ℚ) (19973836851204,19994346799640), powerIntervalFromScaled (823825942334154177/500000000000000000:ℚ) (20784190533511,20806760070549)⟩⟩]))

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (209/256:ℚ) (6465447502508,6478575532792)⟩ ![
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (30944800398618,31108577424770), powerIntervalFromScaled (349169062321/205579776000:ℚ) (31068371369473,31233384055108)⟩,⟨powerIntervalFromScaled (154525944450547369/125000000000000000:ℚ) (13643462451078,13649751821622), powerIntervalFromScaled (1274026058244336307/1000000000000000000:ℚ) (14259308186616,14266815808778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (30526978956802,30686595243177), powerIntervalFromScaled (1388032488167/822319104000:ℚ) (30658351428216,30819273053322)⟩,⟨powerIntervalFromScaled (149303176427847369/125000000000000000:ℚ) (12973195341104,12978205840918), powerIntervalFromScaled (1232614958065736307/1000000000000000000:ℚ) (13585410061669,13591586696960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (34693004701876,34895257698707), powerIntervalFromScaled (736775275141/411159552000:ℚ) (34842938189320,35046771503144)⟩,⟨powerIntervalFromScaled (201378498241272369/125000000000000000:ℚ) (20110834915607,20131689676116), powerIntervalFromScaled (1655364803047936307/1000000000000000000:ℚ) (20926892719291,20949829866247)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6465447502508,6478575532792), powerIntervalFromScaled (105/128:ℚ) (6532141114261,6545092142347)⟩ ![
    ⟨⟨powerIntervalFromScaled (349169062321/205579776000:ℚ) (31068371369473,31233384055108), powerIntervalFromScaled (58303119043/34263296000:ℚ) (31192204718112,31358458013963)⟩,⟨powerIntervalFromScaled (1241063641146971157/1000000000000000000:ℚ) (13722056183648,13728498764555), powerIntervalFromScaled (319763437996493837/250000000000000000:ℚ) (14341828175850,14349502079097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1388032488167/822319104000:ℚ) (30658351428216,30819273053322), powerIntervalFromScaled (695407502863/411159552000:ℚ) (30790024468480,30952257084654)⟩,⟨powerIntervalFromScaled (1200061647021271157/1000000000000000000:ℚ) (13062984744416,13068163633768), powerIntervalFromScaled (309608414763768837/250000000000000000:ℚ) (13679473222119,13685832708645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (736775275141/411159552000:ℚ) (34842938189320,35046771503144), powerIntervalFromScaled (123043081471/68526592000:ℚ) (34993216162098,35198636481019)⟩,⟨powerIntervalFromScaled (1618520323131671157/1000000000000000000:ℚ) (20248013239853,20269214656812), powerIntervalFromScaled (415767899672893837/250000000000000000:ℚ) (21069790847163,21093097559061)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6532141114261,6545092142347), powerIntervalFromScaled (211/256:ℚ) (6599200955379,6611970824535)⟩ ![
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (31192204718112,31358458013963), powerIntervalFromScaled (70093673239/41115955200:ℚ) (31316300512825,31483799375882)⟩,⟨powerIntervalFromScaled (249181026779842517/200000000000000000:ℚ) (13800556258891,13807152535477), powerIntervalFromScaled (1284066916274101291/1000000000000000000:ℚ) (14424260045745,14432100757162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (30790024468480,30952257084654), powerIntervalFromScaled (278719504657/164463820800:ℚ) (30921998161876,31085547429177)⟩,⟨powerIntervalFromScaled (241137421787202517/200000000000000000:ℚ) (13152798310311,13158146552166), powerIntervalFromScaled (1244241721603601291/1000000000000000000:ℚ) (13773569624777,13780112989046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (34993216162098,35198636481019), powerIntervalFromScaled (739741702511/411159552000:ℚ) (35143838717217,35350852738285)⟩,⟨powerIntervalFromScaled (325201255659562517/200000000000000000:ℚ) (20385370012254,20406919921488), powerIntervalFromScaled (1670772252514401291/1000000000000000000:ℚ) (21212883059328,21236561282483)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6599200955379,6611970824535), powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247)⟩ ![
    ⟨⟨powerIntervalFromScaled (70093673239/41115955200:ℚ) (31316300512825,31483799375882), powerIntervalFromScaled (87779504533/51394944000:ℚ) (31440658821791,31609408215296)⟩,⟨powerIntervalFromScaled (1250732013525066057/1000000000000000000:ℚ) (13878960764682,13885711212323), powerIntervalFromScaled (1289065528992465549/1000000000000000000:ℚ) (14506601813803,14514609850167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (278719504657/164463820800:ℚ) (30921998161876,31085547429177), powerIntervalFromScaled (349095010211/205579776000:ℚ) (31054272592543,31219144178734)⟩,⟨powerIntervalFromScaled (1211301778430166057/1000000000000000000:ℚ) (13242634127505,13248152675676), powerIntervalFromScaled (1250039125336265549/1000000000000000000:ℚ) (13867697300741,13874425559836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739741702511/411159552000:ℚ) (35143838717217,35350852738285), powerIntervalFromScaled (185306229049/102789888000:ℚ) (35294805951512,35503420380713)⟩,⟨powerIntervalFromScaled (1633485833964266057/1000000000000000000:ℚ) (20522903429672,20544803658465), powerIntervalFromScaled (1678466745534165549/1000000000000000000:ℚ) (21356167506513,21380219178537)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247), powerIntervalFromScaled (213/256:ℚ) (6734420368923,6746815369393)⟩ ![
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (31440658821791,31609408215296), powerIntervalFromScaled (117255890023/68526592000:ℚ) (31565279713082,31735284606520)⟩,⟨powerIntervalFromScaled (1255544259788020783/1000000000000000000:ℚ) (13957267799096,13964172883256), powerIntervalFromScaled (80878098008276023/62500000000000000:ℚ) (14588851507745,14597027375553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (31054272592543,31219144178734), powerIntervalFromScaled (1399162558403/822319104000:ℚ) (31186847844472,31353047425015)⟩,⟨powerIntervalFromScaled (1216905636863220783/1000000000000000000:ℚ) (13332490294887,13338180094053), powerIntervalFromScaled (78489115623869773/62500000000000000:ℚ) (13961854291257,13968768452855)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (35294805951512,35503420380713), powerIntervalFromScaled (247569376627/137053184000:ℚ) (35446117961654,35656339513895)⟩,⟨powerIntervalFromScaled (1640958972760120783/1000000000000000000:ℚ) (20660611697423,20682864064525), powerIntervalFromScaled (105384691179369773/62500000000000000:ℚ) (21499642347879,21524069397688)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6734420368923,6746815369393), powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911)⟩ ![
    ⟨⟨powerIntervalFromScaled (117255890023/68526592000:ℚ) (31565279713082,31735284606520), powerIntervalFromScaled (176208661003/102789888000:ℚ) (31690163254662,31861428623749)⟩,⟨powerIntervalFromScaled (1260341852550477441/1000000000000000000:ℚ) (14035475470334,14042535646591), powerIntervalFromScaled (1299019011791822213/1000000000000000000:ℚ) (14671007165435,14679351360932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1399162558403/822319104000:ℚ) (31186847844472,31353047425015), powerIntervalFromScaled (700972537981/411159552000:ℚ) (31319724001514,31487257259556)⟩,⟨powerIntervalFromScaled (1222498665689477441/1000000000000000000:ℚ) (13422364921407,13428226907128), powerIntervalFromScaled (1261601875372522213/1000000000000000000:ℚ) (14056038647624,14063139710009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (247569376627/137053184000:ℚ) (35446117961654,35656339513895), powerIntervalFromScaled (372095671783/205579776000:ℚ) (35597774844148,35809610243243)⟩,⟨powerIntervalFromScaled (1648425677407677441/1000000000000000000:ℚ) (20798493029203,20821099344839), powerIntervalFromScaled (1693837173741222213/1000000000000000000:ℚ) (21643305750940,21668110098763)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911), powerIntervalFromScaled (215/256:ℚ) (6871107819123,6883111082777)⟩ ![
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (31690163254662,31861428623749), powerIntervalFromScaled (353066973943/205579776000:ℚ) (31815309514387,31987840341066)⟩,⟨powerIntervalFromScaled (1265124771772520487/1000000000000000000:ℚ) (14113581896637,14120797610715), powerIntervalFromScaled (65198691908725927/50000000000000000:ℚ) (14753066834807,14761579844012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (31319724001514,31487257259556), powerIntervalFromScaled (82631034913/48371712000:ℚ) (31452901147374,31621773773734)⟩,⟨powerIntervalFromScaled (1228080846457720487/1000000000000000000:ℚ) (13512256125982,13518291224719), powerIntervalFromScaled (63368359072065927/50000000000000000:ℚ) (14150248431076,14157537383158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (35597774844148,35809610243243), powerIntervalFromScaled (745674557251/411159552000:ℚ) (35749776695331,35963232673989)⟩,⟨powerIntervalFromScaled (1655885930721120487/1000000000000000000:ℚ) (20936545646994,20959507712877), powerIntervalFromScaled (85075653573340927/50000000000000000:ℚ) (21787155891469,21812339448859)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6871107819123,6883111082777), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (353066973943/205579776000:ℚ) (31815309514387,31987840341066), powerIntervalFromScaled (2947638549/1713164800:ℚ) (31940718560005,32114519832433)⟩,⟨powerIntervalFromScaled (317473249377782193/250000000000000000:ℚ) (14191585206210,14198956894006), powerIntervalFromScaled (1308914025588618413/1000000000000000000:ℚ) (14835028573777,14843710872515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82631034913/48371712000:ℚ) (31452901147374,31621773773734), powerIntervalFromScaled (35187752777/20557977600:ℚ) (31586379365615,31756597058777)⟩,⟨powerIntervalFromScaled (308413040202457193/250000000000000000:ℚ) (13602162037387,13608371166519), powerIntervalFromScaled (1273121748223018413/1000000000000000000:ℚ) (14244481712706,14251959534038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (745674557251/411159552000:ℚ) (35749776695331,35963232673989), powerIntervalFromScaled (31131573789/17131648000:ℚ) (35902123611377,36117206911190)⟩,⟨powerIntervalFromScaled (415834928901382193/250000000000000000:ℚ) (21074767780980,21098087390319), powerIntervalFromScaled (1709182733464318413/1000000000000000000:ℚ) (21931190953432,21956755623270)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (217/256:ℚ) (7009265365459,7020859864692)⟩ ![
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (31940718560005,32114519832433), powerIntervalFromScaled (354366277817/205579776000:ℚ) (32066390459156,32241467171700)⟩,⟨powerIntervalFromScaled (318661627479761963/250000000000000000:ℚ) (14269483537143,14277011624758), powerIntervalFromScaled (656919776223142407/500000000000000000:ℚ) (14916890450181,14925742504106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (31586379365615,31756597058777), powerIntervalFromScaled (1410292628639/822319104000:ℚ) (31720158739659,31891727205757)⟩,⟨powerIntervalFromScaled (309803147620011963/250000000000000000:ℚ) (13692080794163,13698464862006), powerIntervalFromScaled (639432777925992407/500000000000000000:ℚ) (14338736573353,14346404234146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (35902123611377,36117206911190), powerIntervalFromScaled (748640984621/411159552000:ℚ) (36054815688295,36271533059722)⟩,⟨powerIntervalFromScaled (417696753764061963/250000000000000000:ℚ) (21213157669469,21236836606980), powerIntervalFromScaled (858423070624242407/500000000000000000:ℚ) (22075409128888,22101356805397)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (7009265365459,7020859864692), powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954)⟩ ![
    ⟨⟨powerIntervalFromScaled (354366277817/205579776000:ℚ) (32066390459156,32241467171700), powerIntervalFromScaled (177507964877/102789888000:ℚ) (32192325279376,32368682432601)⟩,⟨powerIntervalFromScaled (639692644622056687/500000000000000000:ℚ) (14347275037342,14354959941108), powerIntervalFromScaled (1318750397262654029/1000000000000000000:ℚ) (14998650541695,15007672806322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1410292628639/822319104000:ℚ) (31720158739659,31891727205757), powerIntervalFromScaled (706537573099/411159552000:ℚ) (31854239352785,32027164305592)⟩,⟨powerIntervalFromScaled (622381058647206687/500000000000000000:ℚ) (13782010544524,13788570450347), powerIntervalFromScaled (1284598584561754029/1000000000000000000:ℚ) (14433011103516,14440869564657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (748640984621/411159552000:ℚ) (36054815688295,36271533059722), powerIntervalFromScaled (375062099153/205579776000:ℚ) (36207853021931,36426211224287)⟩,⟨powerIntervalFromScaled (839113906079006687/500000000000000000:ℚ) (21351713558814,21375753600727), powerIntervalFromScaled (1724503276431254029/1000000000000000000:ℚ) (22219808617931,22246141186679)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954), powerIntervalFromScaled (219/256:ℚ) (7148895051188,7160063600005)⟩ ![
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (32192325279376,32368682432601), powerIntervalFromScaled (118555193897/68526592000:ℚ) (32318523088092,32496165688755)⟩,⟨powerIntervalFromScaled (256821863165727231/200000000000000000:ℚ) (14424957864455,14432799990964), powerIntervalFromScaled (661823269327178441/500000000000000000:ℚ) (15080306935758,15089499856491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (31854239352785,32027164305592), powerIntervalFromScaled (1415857663757/822319104000:ℚ) (31988621288130,32162908449050)⟩,⟨powerIntervalFromScaled (250060144633907231/200000000000000000:ℚ) (13871949446257,13878686080301), powerIntervalFromScaled (645160407341928441/500000000000000000:ℚ) (14527303403256,14535353616325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (36207853021931,36426211224287), powerIntervalFromScaled (250535803997/137053184000:ℚ) (36361235707966,36581241509409)⟩,⟨powerIntervalFromScaled (337132418016827231/200000000000000000:ℚ) (21490433703329,21514836617399), powerIntervalFromScaled (866077060359878441/500000000000000000:ℚ) (22364387628587,22391106966499)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7148895051188,7160063600005), powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129)⟩ ![
    ⟨⟨powerIntervalFromScaled (118555193897/68526592000:ℚ) (32318523088092,32496165688755), powerIntervalFromScaled (89078808407/51394944000:ℚ) (32444983952626,32623917013666)⟩,⟨powerIntervalFromScaled (1288818570108112799/1000000000000000000:ℚ) (14502530185792,14510529931928), powerIntervalFromScaled (332131988834795107/250000000000000000:ℚ) (15161857729509,15171221741666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1415857663757/822319104000:ℚ) (31988621288130,32162908449050), powerIntervalFromScaled (354660045329/205579776000:ℚ) (32123304628693,32298959726745)⟩,⟨powerIntervalFromScaled (1255828390111912799/1000000000000000000:ℚ) (13961895666630,13968809910127), powerIntervalFromScaled (324008056661770107/250000000000000000:ℚ) (14621611582108,14629854489392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250535803997/137053184000:ℚ) (36361235707966,36581241509409), powerIntervalFromScaled (188272656419/102789888000:ℚ) (36514963841920,36736624019437)⟩,⟨powerIntervalFromScaled (1693089832095512799/1000000000000000000:ℚ) (21629316365213,21654083910732), powerIntervalFromScaled (434949663979070107/250000000000000000:ℚ) (22509144376757,22536252352121)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129), powerIntervalFromScaled (221/256:ℚ) (7289998903623,7300724158698)⟩ ![
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (32444983952626,32623917013666), powerIntervalFromScaled (4199586889/2418585600:ℚ) (32571707940195,32751936480725)⟩,⟨powerIntervalFromScaled (646756516305192619/500000000000000000:ℚ) (14579990178260,14588147931224), powerIntervalFromScaled (333348656533700489/250000000000000000:ℚ) (15243301029705,15252836558550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (32123304628693,32298959726745), powerIntervalFromScaled (11371381591/6578552832:ℚ) (32258289457330,32435318229143)⟩,⟨powerIntervalFromScaled (630672550108542619/500000000000000000:ℚ) (14051847382305,14058940107493), powerIntervalFromScaled (325433200244150489/250000000000000000:ℚ) (14715933758988,14724370293504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (36514963841920,36736624019437), powerIntervalFromScaled (44386696433/24185856000:ℚ) (36669037519151,36892358858546)⟩,⟨powerIntervalFromScaled (850255510769892619/500000000000000000:ℚ) (21768359814468,21793493742274), powerIntervalFromScaled (436859215979225489/250000000000000000:ℚ) (22654077086128,22681575558607)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7289998903623,7300724158698), powerIntervalFromScaled (111/128:ℚ) (7361104271597,7371601327175)⟩ ![
    ⟨⟨powerIntervalFromScaled (4199586889/2418585600:ℚ) (32571707940195,32751936480725), powerIntervalFromScaled (59602422917/34263296000:ℚ) (32698695117908,32880224163208)⟩,⟨powerIntervalFromScaled (51927707358212097/40000000000000000:ℚ) (14657336028294,14665652165635), powerIntervalFromScaled (1338246529958137913/1000000000000000000:ℚ) (15324634952664,15334342413433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11371381591/6578552832:ℚ) (32258289457330,32435318229143), powerIntervalFromScaled (712102608217/411159552000:ℚ) (32393575856760,32571984046556)⟩,⟨powerIntervalFromScaled (50674033426752097/40000000000000000:ℚ) (14141802779242,14149074849386), powerIntervalFromScaled (1307422518292937913/1000000000000000000:ℚ) (14810268062108,14818899147615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44386696433/24185856000:ℚ) (36669037519151,36892358858546), powerIntervalFromScaled (126009508841/68526592000:ℚ) (36823456834855,37048446130735)⟩,⟨powerIntervalFromScaled (68317025674036097/40000000000000000:ℚ) (21907562328835,21933064381319), powerIntervalFromScaled (1755068726710837913/1000000000000000000:ℚ) (22799183988106,22827074808742)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7361104271597,7371601327175), powerIntervalFromScaled (223/256:ℚ) (7432578934401,7442843396126)⟩ ![
    ⟨⟨powerIntervalFromScaled (59602422917/34263296000:ℚ) (32698695117908,32880224163208), powerIntervalFromScaled (358264189439/205579776000:ℚ) (32825945552773,33008780134279)⟩,⟨powerIntervalFromScaled (651428752426533553/500000000000000000:ℚ) (14734565931777,14743040821423), powerIntervalFromScaled (1343083645824177907/1000000000000000000:ℚ) (15405857624186,15415737422115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (32393575856760,32571984046556), powerIntervalFromScaled (1426987733993/822319104000:ℚ) (32529163909560,32708957269148)⟩,⟨powerIntervalFromScaled (636172789369133553/500000000000000000:ℚ) (14231760052619,14239212322027), powerIntervalFromScaled (1313101359311077907/1000000000000000000:ℚ) (14904612628885,14913439179900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (36823456834855,37048446130735), powerIntervalFromScaled (757540266731/411159552000:ℚ) (36978221884067,37204885939831)⟩,⟨powerIntervalFromScaled (857666838273883553/500000000000000000:ℚ) (22046922193705,22072794104826), powerIntervalFromScaled (1762694226379377907/1000000000000000000:ℚ) (22944463321733,22972748332962)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7432578934401,7442843396126), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (358264189439/205579776000:ℚ) (32825945552773,33008780134279), powerIntervalFromScaled (11216057543/6424368000:ℚ) (32953459311691,33137604466989)⟩,⟨powerIntervalFromScaled (163438434513060593/125000000000000000:ℚ) (14811678093989,14820312094273), powerIntervalFromScaled (1347905952845433631/1000000000000000000:ℚ) (15486967179492,15497019709849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1426987733993/822319104000:ℚ) (32529163909560,32708957269148), powerIntervalFromScaled (44680320361/25697472000:ℚ) (32665053698171,32846237986931)⟩,⟨powerIntervalFromScaled (159728663972898093/125000000000000000:ℚ) (14321717406734,14329350720778), powerIntervalFromScaled (1318769304839633631/1000000000000000000:ℚ) (14998965605854,15007988527676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (757540266731/411159552000:ℚ) (36978221884067,37204885939831), powerIntervalFromScaled (23719483763/12848736000:ℚ) (37133332761663,37361678389487)⟩,⟨powerIntervalFromScaled (215341888654235593/125000000000000000:ℚ) (22186437702058,22212681197348), powerIntervalFromScaled (1770313345095233631/1000000000000000000:ℚ) (23089913333625,23118594369281)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (225/256:ℚ) (7576637139742,7586423153258)⟩ ![
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (32953459311691,33137604466989), powerIntervalFromScaled (119854497771/68526592000:ℚ) (33081236461458,33266697234276)⟩,⟨powerIntervalFromScaled (656071289299674299/500000000000000000:ℚ) (14888670729526,14897464189219), powerIntervalFromScaled (676356715115461971/500000000000000000:ℚ) (15567961763157,15578187411266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (32665053698171,32846237986931), powerIntervalFromScaled (1432552769111/822319104000:ℚ) (32801245304894,32983826289771)⟩,⟨powerIntervalFromScaled (641651008623674299/500000000000000000:ℚ) (14411673054937,14419488250067), powerIntervalFromScaled (662213167890211971/500000000000000000:ℚ) (15093325148597,15102545337317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (37133332761663,37361678389487), powerIntervalFromScaled (253502231367/137053184000:ℚ) (37288789562357,37518823583185)⟩,⟨powerIntervalFromScaled (865064961798274299/500000000000000000:ℚ) (22326107154384,22352723950962), powerIntervalFromScaled (888963032560911971/500000000000000000:ℚ) (23235532277898,23264611163222)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7576637139742,7586423153258), powerIntervalFromScaled (113/128:ℚ) (7649221177540,7658761298142)⟩ ![
    ⟨⟨powerIntervalFromScaled (119854497771/68526592000:ℚ) (33081236461458,33266697234276), powerIntervalFromScaled (1440852581/822319104:ℚ) (33209277068768,33396058508966)⟩,⟨powerIntervalFromScaled (658381396657812401/500000000000000000:ℚ) (14965542062237,14974495320574), powerIntervalFromScaled (678753028642517201/500000000000000000:ℚ) (15648839529038,15659238670310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1432552769111/822319104000:ℚ) (32801245304894,32983826289771), powerIntervalFromScaled (143533528667/82231910400:ℚ) (32937738811894,33121722267382)⟩,⟨powerIntervalFromScaled (644381838829612401/500000000000000000:ℚ) (14501625219525,14509623123292), powerIntervalFromScaled (665036216563317201/500000000000000000:ℚ) (15187689421639,15197107764160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253502231367/137053184000:ℚ) (37288789562357,37518823583185), powerIntervalFromScaled (380994953893/205579776000:ℚ) (37444592380708,37676321624232)⟩,⟨powerIntervalFromScaled (868759051702762401/500000000000000000:ℚ) (22465928858607,22492920665186), powerIntervalFromScaled (892766184405817201/500000000000000000:ℚ) (23381318416084,23410796967734)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7649221177540,7658761298142), powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770)⟩ ![
    ⟨⟨powerIntervalFromScaled (1440852581/822319104:ℚ) (33209277068768,33396058508966), powerIntervalFromScaled (30126037427/17131648000:ℚ) (33466148922272,33655586871299)⟩,⟨powerIntervalFromScaled (131312807061887287/100000000000000000:ℚ) (14905056842374,14913884315827), powerIntervalFromScaled (68763683207994587/50000000000000000:ℚ) (15949833805165,15960884052144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (32937738811894,33121722267382), powerIntervalFromScaled (360225080447/205579776000:ℚ) (33211631854693,33398437605046)⟩,⟨powerIntervalFromScaled (128597424493147287/100000000000000000:ℚ) (14455661768196,14463566208175), powerIntervalFromScaled (67477936876729587/50000000000000000:ℚ) (15514797548206,15524909492320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (37444592380708,37676321624232), powerIntervalFromScaled (63746361263/34263296000:ℚ) (37757236447811,37992376660761)⟩,⟨powerIntervalFromScaled (173665960181287287/100000000000000000:ℚ) (22449667443744,22476615569586), powerIntervalFromScaled (90447632155304587/50000000000000000:ℚ) (23832015780918,23862738414658)⟩⟩])

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770), powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148)⟩ ![
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (33466148922272,33655586871299), powerIntervalFromScaled (181405876499/102789888000:ℚ) (33724075403685,33916190134370)⟩,⟨powerIntervalFromScaled (330552814776451047/250000000000000000:ℚ) (15056355188987,15065497983976), powerIntervalFromScaled (692419116977826601/500000000000000000:ℚ) (16112615493245,16124021395535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (33211631854693,33398437605046), powerIntervalFromScaled (723232678453/411159552000:ℚ) (33486733481148,33676384714700)⟩,⟨powerIntervalFromScaled (324189888086976047/250000000000000000:ℚ) (14633635254669,14641902794310), powerIntervalFromScaled (680428845994326601/500000000000000000:ℚ) (15705478886059,15715999896170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (37757236447811,37992376660761), powerIntervalFromScaled (383961381263/205579776000:ℚ) (38071265716265,38309844322137)⟩,⟨powerIntervalFromScaled (437830002914926047/250000000000000000:ℚ) (22727871787777,22755569618285), powerIntervalFromScaled (912101826366176601/500000000000000000:ℚ) (24126969357944,24158513045793)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (181405876499/102789888000:ℚ) (33724075403685,33916190134370), powerIntervalFromScaled (45513882109/25697472000:ℚ) (33983057042846,34177868876787)⟩,⟨powerIntervalFromScaled (83202155925818429/62500000000000000:ℚ) (15207134330401,15216593613412), powerIntervalFromScaled (1394343104057782663/1000000000000000000:ℚ) (16274900010309,16286662915498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (33486733481148,33676384714700), powerIntervalFromScaled (10676694059/6046464000:ℚ) (33763044343668,33955564308778)⟩,⟨powerIntervalFromScaled (81718768909962179/62500000000000000:ℚ) (14811559034104,14820192788264), powerIntervalFromScaled (1372112647256882663/1000000000000000000:ℚ) (15896151191986,15907084690278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (38071265716265,38309844322137), powerIntervalFromScaled (96361148737/51394944000:ℚ) (38386680936856,38628725428714)⟩,⟨powerIntervalFromScaled (110372095379443429/62500000000000000:ℚ) (23006648081480,23035102239102), powerIntervalFromScaled (1839428759250482663/1000000000000000000:ℚ) (24422568229849,24454940149830)⟩⟩])

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669)⟩ ![
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (33983057042846,34177868876787), powerIntervalFromScaled (60901726791/34263296000:ℚ) (34243094367968,34440623675401)⟩,⟨powerIntervalFromScaled (1340197630096076539/1000000000000000000:ℚ) (15357380545220,15367157408337), powerIntervalFromScaled (1403788112902507253/1000000000000000000:ℚ) (16436672967057,16448794144337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (33763044343668,33955564308778), powerIntervalFromScaled (728797713571/411159552000:ℚ) (34040565092504,34235977097388)⟩,⟨powerIntervalFromScaled (1318196360178276539/1000000000000000000:ℚ) (14989419343511,14998422357096), powerIntervalFromScaled (1383323455101207253/1000000000000000000:ℚ) (16086800155307,16098149490915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (38386680936856,38628725428714), powerIntervalFromScaled (128975936211/68526592000:ℚ) (38703482857878,38949020798157)⟩,⟨powerIntervalFromScaled (1780560019497076539/1000000000000000000:ℚ) (23285983167958,23315200208665), powerIntervalFromScaled (1854627825178107253/1000000000000000000:ℚ) (24718798798936,24752006060563)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (60901726791/34263296000:ℚ) (34243094367968,34440623675401), powerIntervalFromScaled (18335483231/10278988800:ℚ) (34504187905643,34704455105316)⟩,⟨powerIntervalFromScaled (674550259314632757/500000000000000000:ℚ) (15507080252827,15517175714205), powerIntervalFromScaled (1413173100365642337/1000000000000000000:ℚ) (16597920115334,16610400755967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (34040565092504,34235977097388), powerIntervalFromScaled (73158023113/41115955200:ℚ) (34319296375771,34517623788328)⟩,⟨powerIntervalFromScaled (664423795541432757/500000000000000000:ℚ) (15167202554021,15176577802286), powerIntervalFromScaled (1394489968666842337/1000000000000000000:ℚ) (16277411599244,16289180048539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (38703482857878,38949020798157), powerIntervalFromScaled (194205511159/102789888000:ℚ) (39021672225157,39270731245461)⟩,⟨powerIntervalFromScaled (897569683810132757/500000000000000000:ℚ) (23565864001367,23595850414815), powerIntervalFromScaled (1869800714380142337/1000000000000000000:ℚ) (25015647578416,25049697222837)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457)⟩ ![
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (34504187905643,34704455105316), powerIntervalFromScaled (10823793191/6046464000:ℚ) (34766338180857,34969363739900)⟩,⟨powerIntervalFromScaled (1357943015383519567/1000000000000000000:ℚ) (15656220011531,15666635015873), powerIntervalFromScaled (1422497907738656797/1000000000000000000:ℚ) (16758627346330,16771468564109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (34319296375771,34517623788328), powerIntervalFromScaled (734362748689/411159552000:ℚ) (34599238839459,34800505087104)⟩,⟨powerIntervalFromScaled (1339453862396319567/1000000000000000000:ℚ) (15344895168586,15354645557429), powerIntervalFromScaled (1405612042459056797/1000000000000000000:ℚ) (16467971478662,16480162245527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (39021672225157,39270731245461), powerIntervalFromScaled (22934955059/12092928000:ℚ) (39341249782058,39593857582970)⟩,⟨powerIntervalFromScaled (1809691447334919567/1000000000000000000:ℚ) (23846277644934,23877039854628), powerIntervalFromScaled (1884947292045656797/1000000000000000000:ℚ) (25313101190453,25348000190596)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (10823793191/6046464000:ℚ) (34766338180857,34969363739900), powerIntervalFromScaled (7693922341/4282912000:ℚ) (35029545716996,35235350150797)⟩,⟨powerIntervalFromScaled (683362488302548461/500000000000000000:ℚ) (15804786516798,15815521935831), powerIntervalFromScaled (1431762377704500007/1000000000000000000:ℚ) (16918780688808,16931983520520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (34599238839459,34800505087104), powerIntervalFromScaled (92143158281/51394944000:ℚ) (34880393127445,35084621696943)⟩,⟨powerIntervalFromScaled (675007521232648461/500000000000000000:ℚ) (15522483819740,15532612186001), powerIntervalFromScaled (1416689532319100007/1000000000000000000:ℚ) (16658465877849,16671082093969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (39341249782058,39593857582970), powerIntervalFromScaled (16307393737/8565824000:ℚ) (39662216269515,39918400620394)⟩,⟨powerIntervalFromScaled (912108068362598461/500000000000000000:ℚ) (24127211269017,24158755632477), powerIntervalFromScaled (1900067424664200007/1000000000000000000:ℚ) (25611146364254,25646901624969)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286)⟩ ![
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (35029545716996,35235350150797), powerIntervalFromScaled (185303788121/102789888000:ℚ) (35293811035863,35502414907937)⟩,⟨powerIntervalFromScaled (687723129896456533/500000000000000000:ℚ) (15952766599490,15963823232443), powerIntervalFromScaled (18012079428926637/12500000000000000:ℚ) (17078366307387,17091931713278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (34880393127445,35084621696943), powerIntervalFromScaled (739927783807/411159552000:ℚ) (35162759881516,35369974318814)⟩,⟨powerIntervalFromScaled (680265500418906533/500000000000000000:ℚ) (15699955267403,15710464379164), powerIntervalFromScaled (17846528692522887/12500000000000000:ℚ) (16848881008400,16861925733542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (39662216269515,39918400620394), powerIntervalFromScaled (392860663373/205579776000:ℚ) (39984572426038,40244361164832)⟩,⟨powerIntervalFromScaled (919356657522406533/500000000000000000:ℚ) (24408652149233,24440984958155), powerIntervalFromScaled (23939512250045387/12500000000000000:ℚ) (25909769934219,25946388292432)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (185303788121/102789888000:ℚ) (35293811035863,35502414907937), powerIntervalFromScaled (92976720029/51394944000:ℚ) (35559134657681,35770558579551)⟩,⟨powerIntervalFromScaled (1384106723679491253/1000000000000000000:ℚ) (16100147224215,16111525798296), powerIntervalFromScaled (1450109682964224009/1000000000000000000:ℚ) (17237370500884,17251299365131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (35162759881516,35369974318814), powerIntervalFromScaled (371355150683/205579776000:ℚ) (35446339741375,35656563651436)⟩,⟨powerIntervalFromScaled (1371001608244791253/1000000000000000000:ℚ) (15877296396813,15888188953696), powerIntervalFromScaled (1438710190152724009/1000000000000000000:ℚ) (17039203207133,17052679429436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (39984572426038,40244361164832), powerIntervalFromScaled (197171938529/102789888000:ℚ) (40308318987736,40571740020785)⟩,⟨powerIntervalFromScaled (1853182862696991253/1000000000000000000:ℚ) (24690587664633,24723715145056), powerIntervalFromScaled (1930227827087624009/1000000000000000000:ℚ) (26208958838140,26246447062994)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379)⟩ ![
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (35559134657681,35770558579551), powerIntervalFromScaled (12440206133/6852659200:ℚ) (35825517101110,36039781732175)⟩,⟨powerIntervalFromScaled (1392706228209272549/1000000000000000000:ℚ) (16246915487667,16258616658543), powerIntervalFromScaled (729596105187225611/500000000000000000:ℚ) (17395779700697,17410072831872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (35446339741375,35656563651436), powerIntervalFromScaled (29819712757/16446382080:ℚ) (35731133344661,35944390391301)⟩,⟨powerIntervalFromScaled (1381426736578672549/1000000000000000000:ℚ) (16054494216460,16065772849930), powerIntervalFromScaled (724826538143525611/500000000000000000:ℚ) (17229418934102,17243329570359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (40308318987736,40571740020785), powerIntervalFromScaled (131942363581/68526592000:ℚ) (40633456688329,40900537990177)⟩,⟨powerIntervalFromScaled (1867624661214772549/1000000000000000000:ℚ) (24973005295936,25006933608406), powerIntervalFromScaled (972633918087325611/500000000000000000:ℚ) (26508700115461,26547064908467)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (12440206133/6852659200:ℚ) (35825517101110,36039781732175), powerIntervalFromScaled (46813185983/25697472000:ℚ) (36092958883251,36310084930670)⟩,⟨powerIntervalFromScaled (684201481699007/488281250000000:ℚ) (16393058617052,16405082969331), powerIntervalFromScaled (58728551382663611/40000000000000000:ℚ) (17553580469242,17568238600781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29819712757/16446382080:ℚ) (35731133344661,35944390391301), powerIntervalFromScaled (187068834121/102789888000:ℚ) (36017141326964,36233455232687)⟩,⟨powerIntervalFromScaled (43493945589833323/31250000000000000:ℚ) (16231535856120,16243203129785), powerIntervalFromScaled (58422032590731611/40000000000000000:ℚ) (17419514770645,17433862666596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (40633456688329,40900537990177), powerIntervalFromScaled (99327576107/51394944000:ℚ) (40959986259171,41230755872371)⟩,⟨powerIntervalFromScaled (58813706038795823/31250000000000000:ℚ) (25255892623795,25290627863532), powerIntervalFromScaled (78411235149467611/40000000000000000:ℚ) (26808980905571,26848228900758)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530)⟩ ![
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (36092958883251,36310084930670), powerIntervalFromScaled (187902395869/102789888000:ℚ) (36361460519662,36581468738223)⟩,⟨powerIntervalFromScaled (140972180492087743/100000000000000000:ℚ) (16538563968542,16550912016250), powerIntervalFromScaled (147717425484229619/100000000000000000:ℚ) (17710759498413,17725783289089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (36017141326964,36233455232687), powerIntervalFromScaled (751057854043/411159552000:ℚ) (36304364321834,36523758867671)⟩,⟨powerIntervalFromScaled (140214004929217743/100000000000000000:ℚ) (16408408564946,16420466974861), powerIntervalFromScaled (147140326778709619/100000000000000000:ℚ) (17609477417494,17624265348114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (40959986259171,41230755872371), powerIntervalFromScaled (398793518113/205579776000:ℚ) (41287908429261,41562394464190)⟩,⟨powerIntervalFromScaled (189642454251287743/100000000000000000:ℚ) (25539237327144,25574785524209), powerIntervalFromScaled (197526682743899619/100000000000000000:ℚ) (27109788446157,27149926210222)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (187902395869/102789888000:ℚ) (36361460519662,36581468738223), powerIntervalFromScaled (31425341301/17131648000:ℚ) (36631022524362,36853933716366)⟩,⟨powerIntervalFromScaled (1418137602878433199/1000000000000000000:ℚ) (16683419025785,16696091212852), powerIntervalFromScaled (743036735881843997/500000000000000000:ℚ) (17867303608122,17882693642517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (751057854043/411159552000:ℚ) (36304364321834,36523758867671), powerIntervalFromScaled (376920185801/205579776000:ℚ) (36592802960798,36815301986146)⟩,⟨powerIntervalFromScaled (1412427983095633199/1000000000000000000:ℚ) (16585099709597,16597551684565), powerIntervalFromScaled (741105149370843997/500000000000000000:ℚ) (17799293692960,17814524362746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (41287908429261,41562394464190), powerIntervalFromScaled (66712788633/34263296000:ℚ) (41617223925262,41895454559932)⟩,⟨powerIntervalFromScaled (1910782393838333199/1000000000000000000:ℚ) (25823027181557,25859394301018), powerIntervalFromScaled (995112778060143997/500000000000000000:ℚ) (27411110071605,27452144104060)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (31425341301/17131648000:ℚ) (36631022524362,36853933716366), powerIntervalFromScaled (296642737/160609200:ℚ) (37173329687094,37402109422318)⟩,⟨powerIntervalFromScaled (703861126217987231/500000000000000000:ℚ) (16504206119641,16516477561607), powerIntervalFromScaled (1522374186865897071/1000000000000000000:ℚ) (18510369634466,18527285363911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (36592802960798,36815301986146), powerIntervalFromScaled (296642737/160609200:ℚ) (37173329687094,37402109422318)⟩,⟨powerIntervalFromScaled (701950148039787231/500000000000000000:ℚ) (16438597477419,16450722931130), powerIntervalFromScaled (1522374186865897071/1000000000000000000:ℚ) (18510369634466,18527285363911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (41617223925262,41895454559932), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42280037790059,42565842427857)⟩,⟨powerIntervalFromScaled (953171196262987231/500000000000000000:ℚ) (25735162110081,25771275182103), powerIntervalFromScaled (2038747487419797071/1000000000000000000:ℚ) (28395754343409,28439751244417)⟩⟩])

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB4T4Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB4T4Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB4T4Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB4T4Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB4T4Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB4T4Pack4Fast.wy smallRowParametersB4T4Pack4Fast.wz smallRowParametersB4T4Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB4T5Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(157/50:ℚ), (63/20:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)],![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)]⟩,(5755441273129/8000000000000:ℚ),(4880785273129/8000000000000:ℚ),(74997/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (747574441/6424368000:ℚ) (98066725521,100199010786)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10596709566018657/20000000000000000:ℚ) (3937630657056,3943070487342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (372813509801,378560996890)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10403096001242657/20000000000000000:ℚ) (3832518833899,3837967268950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (427811667213,434129093377)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10403096001242657/20000000000000000:ℚ) (3832518833899,3837967268950)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (98066725521,100199010786), powerIntervalFromScaled (2978362567/12848736000:ℚ) (431520956665,437875574710)⟩,⟨powerIntervalFromScaled (94923391262793547/200000000000000000:ℚ) (3350439482613,3355870756132), powerIntervalFromScaled (707365741324656177/1000000000000000000:ℚ) (6017058307176,6021587614392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (372813509801,378560996890), powerIntervalFromScaled (2782517559/8565824000:ℚ) (891431237711,901511271403)⟩,⟨powerIntervalFromScaled (85650677328933547/200000000000000000:ℚ) (2881365680138,2886681410001), powerIntervalFromScaled (679891062896656177/1000000000000000000:ℚ) (5677275309610,5682038057540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (427811667213,434129093377), powerIntervalFromScaled (296642737/856582400:ℚ) (1022936867857,1033842033751)⟩,⟨powerIntervalFromScaled (83004062081973547/200000000000000000:ℚ) (2751674663079,2756939199923), powerIntervalFromScaled (674391247155456177/1000000000000000000:ℚ) (5610017634230,5614823076454)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/12848736000:ℚ) (431520956665,437875574710), powerIntervalFromScaled (371798021/1070728000:ℚ) (1028845150948,1039785449921)⟩,⟨powerIntervalFromScaled (611259879982088077/1000000000000000000:ℚ) (4856590083506,4861788634892), powerIntervalFromScaled (415227560394109753/500000000000000000:ℚ) (7614009982966,7617085025314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/8565824000:ℚ) (891431237711,901511271403), powerIntervalFromScaled (927505853/2141456000:ℚ) (1654649957002,1668553196571)⟩,⟨powerIntervalFromScaled (548383105317088077/1000000000000000000:ℚ) (4141529251290,4146940635418), powerIntervalFromScaled (392232046341809753/500000000000000000:ℚ) (7003387368793,7007083417976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1022936867857,1033842033751), powerIntervalFromScaled (296642737/642436800:ℚ) (1898747062939,1913476275765)⟩,⟨powerIntervalFromScaled (523890797397688077/1000000000000000000:ℚ) (3872976552907,3878422175118), powerIntervalFromScaled (385656764834509753/500000000000000000:ℚ) (6831799802393,6835656459835)⟩⟩]))

private theorem firstLLChecked : firstLL.check smallRowParametersB4T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1028845150948,1039785449921), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1431952825499,1444956003360)⟩,⟨powerIntervalFromScaled (363672165299486957/500000000000000000:ℚ) (6268052256069,6272390786951), powerIntervalFromScaled (834131012846436511/1000000000000000000:ℚ) (7663512178416,7666533620108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1654649957002,1668553196571), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2131493711133,2146873500297)⟩,⟨powerIntervalFromScaled (328576290452636957/500000000000000000:ℚ) (5400867414725,5405797929597), powerIntervalFromScaled (771550532241036511/1000000000000000000:ℚ) (6834880182372,6838734012283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1898747062939,1913476275765), powerIntervalFromScaled (889928211/1713164800:ℚ) (2445935713811,2462008114773)⟩,⟨powerIntervalFromScaled (312819559728836957/500000000000000000:ℚ) (5025139779760,5030264533946), powerIntervalFromScaled (747140821647336511/1000000000000000000:ℚ) (6519957117687,6524089219614)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1431952825499,1444956003360), powerIntervalFromScaled (437175413/1007744000:ℚ) (1660377509256,1674301964889)⟩,⟨powerIntervalFromScaled (384001266566825717/500000000000000000:ℚ) (6788812256634,6792708158131), powerIntervalFromScaled (821904098874214249/1000000000000000000:ℚ) (7499251931633,7502449396340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2131493711133,2146873500297), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2394244021777,2410216196078)⟩,⟨powerIntervalFromScaled (347205555007375717/500000000000000000:ℚ) (5856063189633,5860706747215), powerIntervalFromScaled (751950010310814249/1000000000000000000:ℚ) (6581628243174,6585707590619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2445935713811,2462008114773), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2747447449577,2764006278097)⟩,⟨powerIntervalFromScaled (329516050906425717/500000000000000000:ℚ) (5423547793642,5428465317040), powerIntervalFromScaled (720505810043014249/1000000000000000000:ℚ) (6181771508551,6186177328718)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (25/64:ℚ) (1325208078169,1337723862780)⟩ ![
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1660377509256,1674301964889), powerIntervalFromScaled (46075105811/102789888000:ℚ) (1781391144450,1795742782424)⟩,⟨powerIntervalFromScaled (98006736559899689/125000000000000000:ℚ) (6998014654350,7001715827621), powerIntervalFromScaled (812209859307360039/1000000000000000000:ℚ) (7369824774814,7373157190555)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2394244021777,2410216196078), powerIntervalFromScaled (36172728267/68526592000:ℚ) (2531760291698,2547987908720)⟩,⟨powerIntervalFromScaled (88603672481199689/125000000000000000:ℚ) (6035335089253,6039851020088), powerIntervalFromScaled (738823208055260039/1000000000000000000:ℚ) (6413732900978,6417953839950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2747447449577,2764006278097), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2905250380955,2922001182996)⟩,⟨powerIntervalFromScaled (83928506552749689/125000000000000000:ℚ) (5573886471197,5578714357058), powerIntervalFromScaled (703502865275260039/1000000000000000000:ℚ) (5968906584655,5973470738989)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1325208078169,1337723862780), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (46075105811/102789888000:ℚ) (1781391144450,1795742782424), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1906968989157,1921723361100)⟩,⟨powerIntervalFromScaled (39233194080408109/50000000000000000:ℚ) (7006004636844,7009698187665), powerIntervalFromScaled (203166385139011227/250000000000000000:ℚ) (7375892457447,7379218621226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36172728267/68526592000:ℚ) (2531760291698,2547987908720), powerIntervalFromScaled (927505853/1713164800:ℚ) (2673392099810,2689846426287)⟩,⟨powerIntervalFromScaled (35392578754473109/50000000000000000:ℚ) (6023123064738,6027647942387), powerIntervalFromScaled (184407156457811227/250000000000000000:ℚ) (6398522589061,6402756036552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2905250380955,2922001182996), powerIntervalFromScaled (296642737/513949440:ℚ) (3067775982538,3084682785500)⟩,⟨powerIntervalFromScaled (33418396958408109/50000000000000000:ℚ) (5536651679830,5541502332084), powerIntervalFromScaled (175069904226386227/250000000000000000:ℚ) (5928822403145,5933415127815)⟩⟩])))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB4T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (23/64:ℚ) (1107714659926,1119109093678)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1906968989157,1921723361100), powerIntervalFromScaled (16347177727/34263296000:ℚ) (2037132789926,2052263885809)⟩,⟨powerIntervalFromScaled (49014315560611841/62500000000000000:ℚ) (7000308655912,7004007642084), powerIntervalFromScaled (406038613299552453/500000000000000000:ℚ) (7368058985653,7371393219422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2673392099810,2689846426287), powerIntervalFromScaled (38027739973/68526592000:ℚ) (2819155106714,2835806261472)⟩,⟨powerIntervalFromScaled (44117175712718091/62500000000000000:ℚ) (5998458891607,6003001726969), powerIntervalFromScaled (367717457766902453/500000000000000000:ℚ) (6370620607014,6374876861068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3067775982538,3084682785500), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3235042225210,3252067728583)⟩,⟨powerIntervalFromScaled (41515541543274341/62500000000000000:ℚ) (5486654940858,5491535579010), powerIntervalFromScaled (347998263630502453/500000000000000000:ℚ) (5875691370889,5880321346440)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1107714659926,1119109093678), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (2037132789926,2052263885809), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2171903724099,2187384006976)⟩,⟨powerIntervalFromScaled (391375392958712809/500000000000000000:ℚ) (6980955558446,6984672960909), powerIntervalFromScaled (10130581035390867/12500000000000000:ℚ) (7346359298164,7349715822412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38027739973/68526592000:ℚ) (2819155106714,2835806261472), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2969064643624,2985881618167)⟩,⟨powerIntervalFromScaled (351450512399162809/500000000000000000:ℚ) (5961415592365,5965985116321), powerIntervalFromScaled (9153053139405867/12500000000000000:ℚ) (6330107672196,6334396718590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3235042225210,3252067728583), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3407066701873,3424172301097)⟩,⟨powerIntervalFromScaled (329535978252662809/500000000000000000:ℚ) (5424029052100,5428946298307), powerIntervalFromScaled (8633194241285867/12500000000000000:ℚ) (5809651085903,5814326371102)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (21/64:ℚ) (910929023655,921136828453)⟩ ![
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2171903724099,2187384006976), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2311302431273,2327102870261)⟩,⟨powerIntervalFromScaled (780230656851911193/1000000000000000000:ℚ) (6948001947065,6951750525167), powerIntervalFromScaled (161555014504309861/200000000000000000:ℚ) (7310855934500,7314248724054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2969064643624,2985881618167), powerIntervalFromScaled (39882751679/68526592000:ℚ) (3123135727082,3140086405337)⟩,⟨powerIntervalFromScaled (698932303344311193/1000000000000000000:ℚ) (5912092779348,5916697309703), powerIntervalFromScaled (145611796113809861/200000000000000000:ℚ) (6277090862493,6281422242136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3407066701873,3424172301097), powerIntervalFromScaled (12755637691/20557977600:ℚ) (3583866644339,3601012453672)⟩,⟨powerIntervalFromScaled (652839698510811193/1000000000000000000:ℚ) (5348937985667,5353897714091), powerIntervalFromScaled (136851754948829861/200000000000000000:ℚ) (5730869918755,5735597800413)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (910929023655,921136828453), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2311302431273,2327102870261), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2455349042169,2471439143794)⟩,⟨powerIntervalFromScaled (776670406612783643/1000000000000000000:ℚ) (6901532267429,6905324414687), powerIntervalFromScaled (804064965772000251/1000000000000000000:ℚ) (7261639134452,7265081774806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39882751679/68526592000:ℚ) (3123135727082,3140086405337), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3281383072686,3298434249956)⟩,⟨powerIntervalFromScaled (693970895996583643/1000000000000000000:ℚ) (5850616852785,5855264161800), powerIntervalFromScaled (722881636191100251/1000000000000000000:ℚ) (6211703820533,6216086497523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12755637691/20557977600:ℚ) (3583866644339,3601012453672), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3765458939079,3782603813551)⟩,⟨powerIntervalFromScaled (645553939637083643/1000000000000000000:ℚ) (5261577404601,5266584591088), powerIntervalFromScaled (676808544465400251/1000000000000000000:ℚ) (5639547506915,5644334350111)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB4T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2455349042169,2471439143794), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2757464110796,2774036354744)⟩,⟨powerIntervalFromScaled (189177359570325363/250000000000000000:ℚ) (6642842991941,6646869129495), powerIntervalFromScaled (404204530731512091/500000000000000000:ℚ) (7319276765627,7322660976663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3281383072686,3298434249956), powerIntervalFromScaled (21332634619/34263296000:ℚ) (3610463984139,3627612281173)⟩,⟨powerIntervalFromScaled (167837961409600363/250000000000000000:ℚ) (5572958239005,5577786696899), powerIntervalFromScaled (362902829205662091/500000000000000000:ℚ) (6248605832664,6252959683890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3765458939079,3782603813551), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4143086491931,4160101129508)⟩,⟨powerIntervalFromScaled (154525740201225363/250000000000000000:ℚ) (4936574493189,4941739086241), powerIntervalFromScaled (338699035886012091/500000000000000000:ℚ) (5646756698878,5651538966646)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2757464110796,2774036354744), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3078400756608,3095316338256)⟩,⟨powerIntervalFromScaled (743470896573911359/1000000000000000000:ℚ) (6473020023018,6477191697541), powerIntervalFromScaled (794695532367650551/1000000000000000000:ℚ) (7137820430307,7141386293820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/34263296000:ℚ) (3610463984139,3627612281173), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3956419551252,3973519527914)⟩,⟨powerIntervalFromScaled (655650577608111359/1000000000000000000:ℚ) (5382764355223,5387705138490), powerIntervalFromScaled (709395545033350551/1000000000000000000:ℚ) (6042409654237,6046920385345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4143086491931,4160101129508), powerIntervalFromScaled (296642737/428291200:ℚ) (4540078081713,4556783303990)⟩,⟨powerIntervalFromScaled (597324200000511359/1000000000000000000:ℚ) (4694997822895,4700258995295), powerIntervalFromScaled (656133294254150551/1000000000000000000:ℚ) (5388580239553,5393517733753)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB4T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB4T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB4T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3078400756608,3095316338256), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4553179285493,4569871465870)⟩,⟨powerIntervalFromScaled (306327821885698207/500000000000000000:ℚ) (4872870477224,4878062273633), powerIntervalFromScaled (403475607488210807/500000000000000000:ℚ) (7299917825292,7303321736347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3956419551252,3973519527914), powerIntervalFromScaled (6492540971/8565824000:ℚ) (5511095502468,5526389382599)⟩,⟨powerIntervalFromScaled (258501926049248207/500000000000000000:ℚ) (3798502068584,3803952379388), powerIntervalFromScaled (359574667756010807/500000000000000000:ℚ) (6164702360778,6169121282555)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4540078081713,4556783303990), powerIntervalFromScaled (2076499159/2569747200:ℚ) (6324102783556,6337595346661)⟩,⟨powerIntervalFromScaled (217941627846148207/500000000000000000:ℚ) (2957001749117,2962343315470), powerIntervalFromScaled (330391741232960807/500000000000000000:ℚ) (5444709114510,5449614389931)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4553179285493,4569871465870), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (479200633273471281/1000000000000000000:ℚ) (3398023992158,3403461305533), powerIntervalFromScaled (336186035725462769/500000000000000000:ℚ) (5585389120188,5590209898448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/8565824000:ℚ) (5511095502468,5526389382599), powerIntervalFromScaled (927505853/1070728000:ℚ) (7343796316998,7354349213650)⟩,⟨powerIntervalFromScaled (379085339969271281/1000000000000000000:ℚ) (2409268018482,2414352653378), powerIntervalFromScaled (288290224876712769/500000000000000000:ℚ) (4457714069761,4463052185083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/2569747200:ℚ) (6324102783556,6337595346661), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (271132542385171281/1000000000000000000:ℚ) (1473374865539,1477560263279), powerIntervalFromScaled (247639860822312769/500000000000000000:ℚ) (3566624138924,3572074999208)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB4T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB4T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB4T5Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10872370963368,10876621148523)⟩,⟨powerIntervalFromScaled (400278851477/10000000000000:ℚ) (88973582405,89598091490), powerIntervalFromScaled (275881437831351793/500000000000000000:ℚ) (4179035530324,4184440040736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7343796316998,7354349213650), powerIntervalFromScaled (927505853/856582400:ℚ) (11855822152186,11865257043275)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (225678788970901793/500000000000000000:ℚ) (3112302710755,3117688418254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (296642737/256974720:ℚ) (13596110968786,13615642309477)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10872370963368,10876621148523), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16698392947222,16738448967131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (488906840160350551/1000000000000000000:ℚ) (3499489308915,3504936221606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/856582400:ℚ) (11855822152186,11865257043275), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17513765983370,17559689411052)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (571030884552450551/1000000000000000000:ℚ) (4394901335597,4400256727731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13596110968786,13615642309477), powerIntervalFromScaled (296642737/214145600:ℚ) (20084571338423,20150128161102)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (830074759557450551/1000000000000000000:ℚ) (7608893601561,7611974156793)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB4T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16698392947222,16738448967131), powerIntervalFromScaled (34137785149/25697472000:ℚ) (18363614617445,18415843660027)⟩,⟨powerIntervalFromScaled (212955275344276459/1000000000000000000:ℚ) (1033723713492,1037204528545), powerIntervalFromScaled (229905791228709753/500000000000000000:ℚ) (3198209919918,3203615074211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17513765983370,17559689411052), powerIntervalFromScaled (927505853/685265920:ℚ) (19112570646418,19170510540587)⟩,⟨powerIntervalFromScaled (294492578959076459/1000000000000000000:ℚ) (1663329383618,1667754783439), powerIntervalFromScaled (267639135256709753/500000000000000000:ℚ) (3997124332717,4002557443604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20084571338423,20150128161102), powerIntervalFromScaled (296642737/205579776:ℚ) (21918060854138,21998580684659)⟩,⟨powerIntervalFromScaled (551573114464376459/1000000000000000000:ℚ) (4176926844031,4182331754167), powerIntervalFromScaled (409042642460309753/500000000000000000:ℚ) (7448181554689,7451432667425)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (34137785149/25697472000:ℚ) (18363614617445,18415843660027), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20113404146035,20179190350071)⟩,⟨powerIntervalFromScaled (296219886718688077/1000000000000000000:ℚ) (1677663919662,1682106076445), powerIntervalFromScaled (562923641535896429/1000000000000000000:ℚ) (4303651539332,4309029656256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/685265920:ℚ) (19112570646418,19170510540587), powerIntervalFromScaled (12057576089/8565824000:ℚ) (20785977355253,20857168920201)⟩,⟨powerIntervalFromScaled (371115489615988077/1000000000000000000:ℚ) (2335313019838,2340349654591), powerIntervalFromScaled (630721498548896429/1000000000000000000:ℚ) (5085150593180,5090247036964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21918060854138,21998580684659), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23837103078051,23934058113539)⟩,⟨powerIntervalFromScaled (651664510387988077/1000000000000000000:ℚ) (5334815812922,5339783357169), powerIntervalFromScaled (938410417882696429/1000000000000000000:ℚ) (9109452368511,9110711026586)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB4T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20113404146035,20179190350071), powerIntervalFromScaled (37104212519/25697472000:ℚ) (21948266706171,22029039268578)⟩,⟨powerIntervalFromScaled (47235015834058827/125000000000000000:ℚ) (2398037365437,2403114930415), powerIntervalFromScaled (664696340734556177/1000000000000000000:ℚ) (5492081506483,5496958922534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (20785977355253,20857168920201), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22534396959825,22620112121422)⟩,⟨powerIntervalFromScaled (55642180949283827/125000000000000000:ℚ) (3049573130018,3054942423379), powerIntervalFromScaled (723803626018956177/1000000000000000000:ℚ) (6223332085599,6227705714169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23837103078051,23934058113539), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25842169167826,25957074045869)⟩,⟨powerIntervalFromScaled (93781252484258827/125000000000000000:ℚ) (6559807116218,6563905227994), powerIntervalFromScaled (1057499818463656177/1000000000000000000:ℚ) (10853591327672,10854910244419)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (21948266706171,22029039268578), powerIntervalFromScaled (25230546241/17131648000:ℚ) (22897753339587,22986568734832)⟩,⟨powerIntervalFromScaled (510891383030814197/1000000000000000000:ℚ) (3732789678169,3738242331155), powerIntervalFromScaled (133417625547052027/200000000000000000:ℚ) (5521102802241,5525962851935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22534396959825,22620112121422), powerIntervalFromScaled (10202564383/6852659200:ℚ) (23436861305075,23530326429517)⟩,⟨powerIntervalFromScaled (569504408396214197/1000000000000000000:ℚ) (4377673767829,4383033666940), powerIntervalFromScaled (144292779440752027/200000000000000000:ℚ) (6193836617094,6198233134465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25842169167826,25957074045869), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26877104174939,27001564898346)⟩,⟨powerIntervalFromScaled (900281629196314197/1000000000000000000:ℚ) (8571560167644,8573517405188), powerIntervalFromScaled (213717548817332027/200000000000000000:ℚ) (11020727818994,11022316918699)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (25230546241/17131648000:ℚ) (22897753339587,22986568734832), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23868689684551,23965921495329)⟩,⟨powerIntervalFromScaled (110559969548733547/200000000000000000:ℚ) (4190564675878,4195966972980), powerIntervalFromScaled (714490785910343001/1000000000000000000:ℚ) (6106196273003,6110659569754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/6852659200:ℚ) (23436861305075,23530326429517), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24358226932040,24459773308765)⟩,⟨powerIntervalFromScaled (121342128858493547/200000000000000000:ℚ) (4803647756674,4808867714541), powerIntervalFromScaled (763875967253943001/1000000000000000000:ℚ) (6735357085331,6739301224743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26877104174939,27001564898346), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27933714939357,28068125547420)⟩,⟨powerIntervalFromScaled (190146986255773547/200000000000000000:ℚ) (9285533425147,9286553052911), powerIntervalFromScaled (1124711191119443001/1000000000000000000:ℚ) (11879031231647,11882065956095)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB4T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB4T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23868689684551,23965921495329), powerIntervalFromScaled (78658066093/51394944000:ℚ) (24861134098756,24967161171300)⟩,⟨powerIntervalFromScaled (594272750673116793/1000000000000000000:ℚ) (4659847592593,4665121305685), powerIntervalFromScaled (15229818343842657/20000000000000000:ℚ) (6704522789183,6708494468229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24358226932040,24459773308765), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25298541583331,25408504813202)⟩,⟨powerIntervalFromScaled (643226475422016793/1000000000000000000:ℚ) (5233766437820,5238788283493), powerIntervalFromScaled (16112505627646657/20000000000000000:ℚ) (7282324759406,7285746507609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27933714939357,28068125547420), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29012056211723,29156815726237)⟩,⟨powerIntervalFromScaled (1000775276153716793/1000000000000000000:ℚ) (10011360744788,10011377607579), powerIntervalFromScaled (23609127453716657/20000000000000000:ℚ) (12751507819231,12756106538807)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694)⟩ ![
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (24861134098756,24967161171300), powerIntervalFromScaled (158799345871/102789888000:ℚ) (25365439806051,25476008201298)⟩,⟨powerIntervalFromScaled (332367241715100657/500000000000000000:ℚ) (5492543937298,5497421078406), powerIntervalFromScaled (756643966055758931/1000000000000000000:ℚ) (6641999678474,6646026554754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25298541583331,25408504813202), powerIntervalFromScaled (21332634619/13705318400:ℚ) (25775819513029,25890118351603)⟩,⟨powerIntervalFromScaled (354237615943850657/500000000000000000:ℚ) (6030911145522,6035430321669), powerIntervalFromScaled (798054981086258931/1000000000000000000:ℚ) (7182138124411,7185660245770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29012056211723,29156815726237), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29559392669020,29709477809018)⟩,⟨powerIntervalFromScaled (539913347363450657/500000000000000000:ℚ) (11190965984590,11192834152807), powerIntervalFromScaled (1179990926827758931/1000000000000000000:ℚ) (12744142136018,12748727271754)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (158799345871/102789888000:ℚ) (25365439806051,25476008201298), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25875143983080,25990350352895)⟩,⟨powerIntervalFromScaled (342865852298975307/500000000000000000:ℚ) (5748979833319,5753695765412), powerIntervalFromScaled (779229394429141759/1000000000000000000:ℚ) (6934923070306,6938683957575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/13705318400:ℚ) (25775819513029,25890118351603), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26257852273848,26376572212590)⟩,⟨powerIntervalFromScaled (363384837647875307/500000000000000000:ℚ) (6260787255440,6265131520322), powerIntervalFromScaled (817851580398641759/1000000000000000000:ℚ) (7445059750393,7448314125729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29559392669020,29709477809018), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30112181908143,30267694267971)⟩,⟨powerIntervalFromScaled (552563495447425307/500000000000000000:ℚ) (11577209714698,11579725225513), powerIntervalFromScaled (1206963785936741759/1000000000000000000:ℚ) (13173208337519,13178595191861)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB4T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247)⟩ ![
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25875143983080,25990350352895), powerIntervalFromScaled (161765773241/102789888000:ℚ) (26390253660913,26510195294609)⟩,⟨powerIntervalFromScaled (706616360550566057/1000000000000000000:ℚ) (6007707457234,6012243576374), powerIntervalFromScaled (801707182194436307/1000000000000000000:ℚ) (7230416788341,7233890797556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26257852273848,26376572212590), powerIntervalFromScaled (108518184801/68526592000:ℚ) (26744645632812,26867872686486)⟩,⟨powerIntervalFromScaled (744887189627366057/1000000000000000000:ℚ) (6491121131383,6495277604361), powerIntervalFromScaled (837474921382136307/1000000000000000000:ℚ) (7708632288418,7711604462107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30112181908143,30267694267971), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30670430542644,30831472321379)⟩,⟨powerIntervalFromScaled (1130320153056866057/1000000000000000000:ℚ) (11965926782194,11969113115868), powerIntervalFromScaled (1233834884871436307/1000000000000000000:ℚ) (13605113912729,13611328770799)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (161765773241/102789888000:ℚ) (26390253660913,26510195294609), powerIntervalFromScaled (81624493463/51394944000:ℚ) (26910775814884,27035550634872)⟩,⟨powerIntervalFromScaled (181846853040932193/250000000000000000:ℚ) (6268597016939,6272935117358), powerIntervalFromScaled (51504760685476023/62500000000000000:ℚ) (7528349376857,7531516045137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108518184801/68526592000:ℚ) (26744645632812,26867872686486), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27236205314346,27364026017687)⟩,⟨powerIntervalFromScaled (190706652338407193/250000000000000000:ℚ) (6721785273159,6725741560023), powerIntervalFromScaled (53557731828069773/62500000000000000:ℚ) (7972723804363,7975399844463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30670430542644,30831472321379), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31234145137223,31400819134824)⟩,⟨powerIntervalFromScaled (288851275084207193/250000000000000000:ℚ) (12356999109075,12360879268481), powerIntervalFromScaled (78787688810176023/62500000000000000:ℚ) (14039736871711,14046805517311)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129)⟩ ![
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (26910775814884,27035550634872), powerIntervalFromScaled (54910733537/34263296000:ℚ) (27436717365540,27566423923050)⟩,⟨powerIntervalFromScaled (748043842787312799/1000000000000000000:ℚ) (6531522997187,6535645271001), powerIntervalFromScaled (423167613790642407/500000000000000000:ℚ) (7828593359350,7831432649464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27236205314346,27364026017687), powerIntervalFromScaled (6492540971/4030976000:ℚ) (27732537000951,27865038405388)⟩,⟨powerIntervalFromScaled (780586792733512799/1000000000000000000:ℚ) (6952655823388,6956400012709), powerIntervalFromScaled (438098337907542407/500000000000000000:ℚ) (8237205854528,8239572349197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31234145137223,31400819134824), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31803332208502,31975741822016)⟩,⟨powerIntervalFromScaled (1180380775021212799/1000000000000000000:ℚ) (12750311393884,12754907906573), powerIntervalFromScaled (643633508738942407/500000000000000000:ℚ) (14476957934253,14484905651679)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (54910733537/34263296000:ℚ) (27436717365540,27566423923050), powerIntervalFromScaled (20776926787/12848736000:ℚ) (27968085179560,28102822650427)⟩,⟨powerIntervalFromScaled (96073082172648093/125000000000000000:ℚ) (6796363867541,6800252904140), powerIntervalFromScaled (217120810776250489/250000000000000000:ℚ) (8131024982847,8133517282449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (27732537000951,27865038405388), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28233646333861,28370916004286)⟩,⟨powerIntervalFromScaled (99770827615285593/125000000000000000:ℚ) (7183612371230,7187133030519), powerIntervalFromScaled (223823144622725489/250000000000000000:ℚ) (8501953306954,8503997360691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31803332208502,31975741822016), powerIntervalFromScaled (296642737/171316480:ℚ) (32377998225779,32556247445607)⟩,⟨powerIntervalFromScaled (150655767709673093/125000000000000000:ℚ) (13145750973332,13151085893689), powerIntervalFromScaled (328456430655750489/250000000000000000:ℚ) (14916660399443,14925511975379)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB4T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB4T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770)⟩ ![
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (27968085179560,28102822650427), powerIntervalFromScaled (167698627981/102789888000:ℚ) (28504886070657,28644754251169)⟩,⟨powerIntervalFromScaled (78900888169807287/100000000000000000:ℚ) (7063001819972,7066640605139), powerIntervalFromScaled (445259565960111971/500000000000000000:ℚ) (8435523986842,8437650107473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28233646333861,28370916004286), powerIntervalFromScaled (112228208213/68526592000:ℚ) (28739538913688,28881664925272)⟩,⟨powerIntervalFromScaled (81556499712817287/100000000000000000:ℚ) (7414537773654,7417823945366), powerIntervalFromScaled (457105099665261971/500000000000000000:ℚ) (8766844178031,8768553407781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32377998225779,32556247445607), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32958149611767,33142343017977)⟩,⟨powerIntervalFromScaled (123000018631997287/100000000000000000:ℚ) (13543207694590,13549302606054), powerIntervalFromScaled (670139004300511971/500000000000000000:ℚ) (15358730024981,15368509750469)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770), powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148)⟩ ![
    ⟨⟨powerIntervalFromScaled (167698627981/102789888000:ℚ) (28504886070657,28644754251169), powerIntervalFromScaled (336880469647/205579776000:ℚ) (28775326035128,28917797186844)⟩,⟨powerIntervalFromScaled (206521243486076047/250000000000000000:ℚ) (7555291560951,7558429565518), powerIntervalFromScaled (442499469601526601/500000000000000000:ℚ) (8358909874762,8361129683179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (28739538913688,28881664925272), powerIntervalFromScaled (225383922279/137053184000:ℚ) (28994280660434,29138868029388)⟩,⟨powerIntervalFromScaled (212387564561851047/250000000000000000:ℚ) (7872267799288,7875058032664), powerIntervalFromScaled (453553011728726601/500000000000000000:ℚ) (8667065790162,8668902550152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32958149611767,33142343017977), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33250284312564,33437489212768)⟩,⟨powerIntervalFromScaled (317852832013826047/250000000000000000:ℚ) (14216452178967,14223873724355), powerIntervalFromScaled (668484070897726601/500000000000000000:ℚ) (15303191617279,15312853686513)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (336880469647/205579776000:ℚ) (28775326035128,28917797186844), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29047126800453,29192226103269)⟩,⟨powerIntervalFromScaled (52272472372337179/62500000000000000:ℚ) (7693573064211,7696561725079), powerIntervalFromScaled (895778826705982663/1000000000000000000:ℚ) (8508729452528,8510765091743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (225383922279/137053184000:ℚ) (28994280660434,29138868029388), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29250220301048,29397291236101)⟩,⟨powerIntervalFromScaled (53640938780499679/62500000000000000:ℚ) (7990904797608,7993559969646), powerIntervalFromScaled (916285339989182663/1000000000000000000:ℚ) (8796058163672,8797729735201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33250284312564,33437489212768), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33543792743311,33734035502009)⟩,⟨powerIntervalFromScaled (80240961606312179/62500000000000000:ℚ) (14420778801553,14428612454175), powerIntervalFromScaled (1349959766579982663/1000000000000000000:ℚ) (15521552655533,15531679032009)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB4T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669)⟩ ![
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29047126800453,29192226103269), powerIntervalFromScaled (339846897017/205579776000:ℚ) (29320289203835,29468041914066)⟩,⟨powerIntervalFromScaled (846604605856776539/1000000000000000000:ℚ) (7832249745488,7835084942415), powerIntervalFromScaled (906529936769007253/1000000000000000000:ℚ) (8658990589870,8660837596987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29250220301048,29397291236101), powerIntervalFromScaled (45447786797/27410636800:ℚ) (29507358524460,29656935297249)⟩,⟨powerIntervalFromScaled (866913955916276539/1000000000000000000:ℚ) (8109476400280,8111993981467), powerIntervalFromScaled (925419275087307253/1000000000000000000:ℚ) (8925013613000,8926517246043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33543792743311,33734035502009), powerIntervalFromScaled (14535494113/8223191040:ℚ) (33838675694063,34031982748450)⟩,⟨powerIntervalFromScaled (1296271200142576539/1000000000000000000:ℚ) (14625561789470,14633812787746), powerIntervalFromScaled (1362924020207407253/1000000000000000000:ℚ) (15740430172030,15751026537129)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (339846897017/205579776000:ℚ) (29320289203835,29468041914066), powerIntervalFromScaled (10039120903/6046464000:ℚ) (29594814079329,29745245529458)⟩,⟨powerIntervalFromScaled (428410001107982757/500000000000000000:ℚ) (7971308087632,7973985750114), powerIntervalFromScaled (917252142779842337/1000000000000000000:ℚ) (8809679451066,8811333415010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45447786797/27410636800:ℚ) (29507358524460,29656935297249), powerIntervalFromScaled (114083219919/68526592000:ℚ) (29765696017174,29917800962054)⟩,⟨powerIntervalFromScaled (437763467139232757/500000000000000000:ℚ) (8227969005437,8230346524880), powerIntervalFromScaled (934507686039442337/1000000000000000000:ℚ) (9053918041406,9055251047608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (33838675694063,34031982748450), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34134933952094,34331331811842)⟩,⟨powerIntervalFromScaled (654329325619382757/500000000000000000:ℚ) (14830788172787,14839461696559), powerIntervalFromScaled (1375860771018242337/1000000000000000000:ℚ) (15959810791887,15970882766396)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457)⟩ ![
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (29594814079329,29745245529458), powerIntervalFromScaled (114271108129/68526592000:ℚ) (29870702257862,30023837856298)⟩,⟨powerIntervalFromScaled (867005632752119567/1000000000000000000:ℚ) (8110734754878,8113250862044), powerIntervalFromScaled (927945319378456797/1000000000000000000:ℚ) (8960782377252,8962238938676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (29765696017174,29917800962054), powerIntervalFromScaled (229093945691/137053184000:ℚ) (30025233463287,30179888977145)⟩,⟨powerIntervalFromScaled (884093826536619567/1000000000000000000:ℚ) (8346369179871,8348604225020), powerIntervalFromScaled (943550431463156797/1000000000000000000:ℚ) (9182757518643,9183917271049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34134933952094,34331331811842), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34432568301919,34632083548957)⟩,⟨powerIntervalFromScaled (1321017620028619567/1000000000000000000:ℚ) (15036445112852,15045546283534), powerIntervalFromScaled (1388769888644356797/1000000000000000000:ℚ) (16179681270506,16191234414759)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (114271108129/68526592000:ℚ) (29870702257862,30023837856298), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30147954567263,30303819798096)⟩,⟨powerIntervalFromScaled (438580692152798461/500000000000000000:ℚ) (8250516587734,8252867168237), powerIntervalFromScaled (938609342434400007/1000000000000000000:ℚ) (9112285881580,9113540732755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (229093945691/137053184000:ℚ) (30025233463287,30179888977145), powerIntervalFromScaled (28752681443/17131648000:ℚ) (30285971544512,30443200086574)⟩,⟨powerIntervalFromScaled (446307252424048461/500000000000000000:ℚ) (8464663655343,8466753871706), powerIntervalFromScaled (952547371282200007/1000000000000000000:ℚ) (9311518277388,9312502210169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34432568301919,34632083548957), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34731579525318,34934238813612)⟩,⟨powerIntervalFromScaled (666673994355648461/500000000000000000:ℚ) (15242519899491,15252053780226), powerIntervalFromScaled (1401651243986000007/1000000000000000000:ℚ) (16400028490834,16412068304845)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB4T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB4T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286)⟩ ![
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30147954567263,30303819798096), powerIntervalFromScaled (345779751757/205579776000:ℚ) (30426571832288,30585192255047)⟩,⟨powerIntervalFromScaled (443643572409806533/500000000000000000:ℚ) (8390640598083,8392821729986), powerIntervalFromScaled (11865551112814137/12500000000000000:ℚ) (9264176644572,9265225529290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (30285971544512,30443200086574), powerIntervalFromScaled (230948957397/137053184000:ℚ) (30547910940190,30707735031839)⟩,⟨powerIntervalFromScaled (450544421272256533/500000000000000000:ℚ) (8582839325020,8584782415880), powerIntervalFromScaled (12018729583804137/12500000000000000:ℚ) (9440186709821,9440992317998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34731579525318,34934238813612), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35031968401350,35237798456689)⟩,⟨powerIntervalFromScaled (672824820312556533/500000000000000000:ℚ) (15448999948285,15458971544096), powerIntervalFromScaled (17681308864866637/12500000000000000:ℚ) (16620839460706,16633371384314)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (345779751757/205579776000:ℚ) (30426571832288,30585192255047), powerIntervalFromScaled (57877160907/34263296000:ℚ) (30706554874640,30867956124051)⟩,⟨powerIntervalFromScaled (897382803321991253/1000000000000000000:ℚ) (8531093964534,8533101775190), powerIntervalFromScaled (959849437414224009/1000000000000000000:ℚ) (9416441509680,9417280223140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (230948957397/137053184000:ℚ) (30547910940190,30707735031839), powerIntervalFromScaled (927505853/548212736:ℚ) (30811052327311,30973494551898)⟩,⟨powerIntervalFromScaled (909516714112191253/1000000000000000000:ℚ) (8700883240065,8702676966193), powerIntervalFromScaled (970403280198924009/1000000000000000000:ℚ) (9568749364325,9569374203496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35031968401350,35237798456689), powerIntervalFromScaled (1483213685/822319104:ℚ) (35333735706380,35542763326163)⟩,⟨powerIntervalFromScaled (1357922460228191253/1000000000000000000:ℚ) (15655872797955,15666287055906), powerIntervalFromScaled (1427330157625424009/1000000000000000000:ℚ) (16842101310305,16855130723310)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379)⟩ ![
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (30706554874640,30867956124051), powerIntervalFromScaled (348746179127/205579776000:ℚ) (30987904512998,31152112298749)⟩,⟨powerIntervalFromScaled (907448249905172549/1000000000000000000:ℚ) (8671864027925,8673694693859), powerIntervalFromScaled (485212633515925611/500000000000000000:ℚ) (9569067479051,9569691867744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (30811052327311,30973494551898), powerIntervalFromScaled (232803969103/137053184000:ℚ) (31075396380532,31240479383194)⟩,⟨powerIntervalFromScaled (917897995172272549/1000000000000000000:ℚ) (8818782606353,8820424785715), powerIntervalFromScaled (489630987738175611/500000000000000000:ℚ) (9697192942331,9697634628386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35333735706380,35542763326163), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35636882214095,35849134267114)⟩,⟨powerIntervalFromScaled (1370166333079172549/1000000000000000000:ℚ) (15863126107832,15873987917178), powerIntervalFromScaled (720063731934175611/500000000000000000:ℚ) (17063801289669,17077333511978)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (348746179127/205579776000:ℚ) (30987904512998,31152112298749), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31270621563040,31437661669540)⟩,⟨powerIntervalFromScaled (1791959718180403/1953125000000000:ℚ) (8812938287055,8814588033839), powerIntervalFromScaled (39238858338143611/40000000000000000:ℚ) (9722041709430,9722447671029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232803969103/137053184000:ℚ) (31075396380532,31240479383194), powerIntervalFromScaled (58432868739/34263296000:ℚ) (31340943772190,31508690259668)⟩,⟨powerIntervalFromScaled (14472383788465099/15625000000000000:ℚ) (8936524781306,8938013288776), powerIntervalFromScaled (39522972698655611/40000000000000000:ℚ) (9825504295255,9825760504099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35636882214095,35849134267114), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35941408695525,36156912121758)⟩,⟨powerIntervalFromScaled (43199410806814573/31250000000000000:ℚ) (16070747655402,16082061847752), powerIntervalFromScaled (58115860147015611/40000000000000000:ℚ) (17285926766319,17299967058086)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB4T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530)⟩ ![
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31270621563040,31437661669540), powerIntervalFromScaled (117237535499/68526592000:ℚ) (31554706837465,31724605123611)⟩,⟨powerIntervalFromScaled (92748807289977743/100000000000000000:ℚ) (8954304394582,8955769496704), powerIntervalFromScaled (99148789338109619/100000000000000000:ℚ) (9875351508261,9875534991500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (31340943772190,31508690259668), powerIntervalFromScaled (234658980809/137053184000:ℚ) (31607695172326,31778127912779)⟩,⟨powerIntervalFromScaled (93452029381477743/100000000000000000:ℚ) (9054097270861,9055430037925), powerIntervalFromScaled (99684017229789619/100000000000000000:ℚ) (9953670421567,9953738888834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35941408695525,36156912121758), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36247315919062,36466097729460)⟩,⟨powerIntervalFromScaled (139456678614827743/100000000000000000:ℚ) (16278725333948,16290496683424), powerIntervalFromScaled (146563715396599619/100000000000000000:ℚ) (17508465222929,17523018784699)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (117237535499/68526592000:ℚ) (31554706837465,31724605123611), powerIntervalFromScaled (176597910091/102789888000:ℚ) (31840161146018,32012943544962)⟩,⟨powerIntervalFromScaled (937462234658733199/1000000000000000000:ℚ) (9095950153086,9097226933825), powerIntervalFromScaled (500987227311643997/500000000000000000:ℚ) (10028941334489,10028984329947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (234658980809/137053184000:ℚ) (31607695172326,31778127912779), powerIntervalFromScaled (117793243331/68526592000:ℚ) (31875651248696,32048793071527)⟩,⟨powerIntervalFromScaled (942761068144833199/1000000000000000000:ℚ) (9171487726545,9172662741003), powerIntervalFromScaled (502779703639893997/500000000000000000:ℚ) (10081556984734,10081678463975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36247315919062,36466097729460), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36554604650481,36776691926763)⟩,⟨powerIntervalFromScaled (1406723142818433199/1000000000000000000:ℚ) (16487047150260,16499280373651), powerIntervalFromScaled (739174646401693997/500000000000000000:ℚ) (17731404255104,17746476227962)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (127/128:ℚ) (9832785501882,9833556734945)⟩ ![
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (31840161146018,32012943544962), powerIntervalFromScaled (354679033867/205579776000:ℚ) (32126985295511,32302677814429)⟩,⟨powerIntervalFromScaled (189481151031757459/200000000000000000:ℚ) (9237863511297,9238948342587), powerIntervalFromScaled (1012431026076997071/1000000000000000000:ℚ) (10182654348560,10182927772223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (31875651248696,32048793071527), powerIntervalFromScaled (2782517559/1612390400:ℚ) (32144812666790,32320686462462)⟩,⟨powerIntervalFromScaled (190190953085317459/200000000000000000:ℚ) (9288683942649,9289699248321), powerIntervalFromScaled (1014231890880297071/1000000000000000000:ℚ) (10209202135155,10209515706669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36554604650481,36776691926763), powerIntervalFromScaled (296642737/161239040:ℚ) (36863275652960,37088695547399)⟩,⟨powerIntervalFromScaled (283770021121017459/200000000000000000:ℚ) (16695701222417,16708400979345), powerIntervalFromScaled (1491032799373997071/1000000000000000000:ℚ) (17954731569198,17970327034912)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832785501882,9833556734945), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (354679033867/205579776000:ℚ) (32126985295511,32302677814429), powerIntervalFromScaled (927505853/535364000:ℚ) (32415180089849,32593808809709)⟩,⟨powerIntervalFromScaled (478659264775437231/500000000000000000:ℚ) (9380032560478,9380921862772), powerIntervalFromScaled (511428746354584371/500000000000000000:ℚ) (10336661822032,10337169572726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1612390400:ℚ) (32144812666790,32320686462462), powerIntervalFromScaled (927505853/535364000:ℚ) (32415180089849,32593808809709)⟩,⟨powerIntervalFromScaled (479550633339387231/500000000000000000:ℚ) (9405673853522,9406527549948), powerIntervalFromScaled (511428746354584371/500000000000000000:ℚ) (10336661822032,10337169572726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (36863275652960,37088695547399), powerIntervalFromScaled (296642737/160609200:ℚ) (37173329687094,37402109422318)⟩,⟨powerIntervalFromScaled (715473782647887231/500000000000000000:ℚ) (16904675777655,16917846670733), powerIntervalFromScaled (751843776985034371/500000000000000000:ℚ) (18178434980231,18194558961401)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB4T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB4T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB4T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB4T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB4T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB4T5Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB4T5Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (1017471559/3212184000:ℚ) (844407354693,854170933291)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10213633125044657/20000000000000000:ℚ) (3730541488003,3735994190977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (372813509801,378560996890)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10403096001242657/20000000000000000:ℚ) (3832518833899,3837967268950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (427811667213,434129093377)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10403096001242657/20000000000000000:ℚ) (3832518833899,3837967268950)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (844407354693,854170933291), powerIntervalFromScaled (536919011/1284873600:ℚ) (1531983217499,1545409309083)⟩,⟨powerIntervalFromScaled (72772716575333547/200000000000000000:ℚ) (2268661542750,2273651946174), powerIntervalFromScaled (632731678407456177/1000000000000000000:ℚ) (5108948571885,5114033497809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (372813509801,378560996890), powerIntervalFromScaled (2782517559/8565824000:ℚ) (891431237711,901511271403)⟩,⟨powerIntervalFromScaled (85650677328933547/200000000000000000:ℚ) (2881365680138,2886681410001), powerIntervalFromScaled (679891062896656177/1000000000000000000:ℚ) (5677275309610,5682038057540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (427811667213,434129093377), powerIntervalFromScaled (296642737/856582400:ℚ) (1022936867857,1033842033751)⟩,⟨powerIntervalFromScaled (83004062081973547/200000000000000000:ℚ) (2751674663079,2756939199923), powerIntervalFromScaled (674391247155456177/1000000000000000000:ℚ) (5610017634230,5614823076454)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1531983217499,1545409309083), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1958407040804,1973315087571)⟩,⟨powerIntervalFromScaled (517906916217088077/1000000000000000000:ℚ) (3808241423675,3813691243355), powerIntervalFromScaled (647186284778896429/1000000000000000000:ℚ) (5281110347535,5286107108019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/8565824000:ℚ) (891431237711,901511271403), powerIntervalFromScaled (6492540971/17131648000:ℚ) (1241719342772,1253826056114)⟩,⟨powerIntervalFromScaled (589855819362788077/1000000000000000000:ℚ) (4609117391983,4614408511303), powerIntervalFromScaled (711241482757696429/1000000000000000000:ℚ) (6065494047614,6069987726749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1022936867857,1033842033751), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1424900139818,1437872293937)⟩,⟨powerIntervalFromScaled (571451195580488077/1000000000000000000:ℚ) (4399648681357,4405002813926), powerIntervalFromScaled (698090919743096429/1000000000000000000:ℚ) (5901652939158,5906264801157)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1958407040804,1973315087571), powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778)⟩,⟨powerIntervalFromScaled (552766000344276459/1000000000000000000:ℚ) (4190188197879,4195590567999), powerIntervalFromScaled (338883256187159753/500000000000000000:ℚ) (5651263762199,5656043162564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/17131648000:ℚ) (1241719342772,1253826056114), powerIntervalFromScaled (927505853/2141456000:ℚ) (1654649957002,1668553196571)⟩,⟨powerIntervalFromScaled (631640660964976459/1000000000000000000:ℚ) (5096027918780,5101119118517), powerIntervalFromScaled (374717641088759753/500000000000000000:ℚ) (6549357303387,6553464363102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1424900139818,1437872293937), powerIntervalFromScaled (296642737/642436800:ℚ) (1898747062939,1913476275765)⟩,⟨powerIntervalFromScaled (607148353045576459/1000000000000000000:ℚ) (4808733610054,4813951548889), powerIntervalFromScaled (365558601236459753/500000000000000000:ℚ) (6315816843141,6320117365510)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2704079361425,2720578136180)⟩,⟨powerIntervalFromScaled (299891058658486957/500000000000000000:ℚ) (4723372142993,4728622907798), powerIntervalFromScaled (331201427624688939/500000000000000000:ℚ) (5464298765925,5469192594498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1654649957002,1668553196571), powerIntervalFromScaled (927505853/2015488000:ℚ) (1885008663708,1899695465974)⟩,⟨powerIntervalFromScaled (340935192168786957/500000000000000000:ℚ) (5701542973901,5706290026729), powerIntervalFromScaled (370530744856938939/500000000000000000:ℚ) (6442263315740,6446460648239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1898747062939,1913476275765), powerIntervalFromScaled (296642737/604646400:ℚ) (2163088723802,2178547386316)⟩,⟨powerIntervalFromScaled (326992596151686957/500000000000000000:ℚ) (5362714760930,5367666811498), powerIntervalFromScaled (358325889560088939/500000000000000000:ℚ) (6133313796911,6137756628581)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2704079361425,2720578136180), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2981346246793,2998175219744)⟩,⟨powerIntervalFromScaled (605026874686186107/1000000000000000000:ℚ) (4784099580525,4789327224528), powerIntervalFromScaled (666607591798736511/1000000000000000000:ℚ) (5515268199942,5520131759240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2015488000:ℚ) (1885008663708,1899695465974), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2131493711133,2146873500297)⟩,⟨powerIntervalFromScaled (690157046630886107/1000000000000000000:ℚ) (5803499459526,5808178908918), powerIntervalFromScaled (748514661570436511/1000000000000000000:ℚ) (6537555824817,6541672960199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2163088723802,2178547386316), powerIntervalFromScaled (889928211/1713164800:ℚ) (2445935713811,2462008114773)⟩,⟨powerIntervalFromScaled (658643585183286107/1000000000000000000:ℚ) (5418857040706,5423777262536), powerIntervalFromScaled (720706655561036511/1000000000000000000:ℚ) (6184300118043,6188703991412)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2981346246793,2998175219744), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3273135551641,3290182383623)⟩,⟨powerIntervalFromScaled (303207245630125717/500000000000000000:ℚ) (4800207648812,4805428967846), powerIntervalFromScaled (666964756744814249/1000000000000000000:ℚ) (5519604660925,5524465612646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2131493711133,2146873500297), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2394244021777,2410216196078)⟩,⟨powerIntervalFromScaled (347205555007375717/500000000000000000:ℚ) (5856063189633,5860706747215), powerIntervalFromScaled (751950010310814249/1000000000000000000:ℚ) (6581628243174,6585707590619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2445935713811,2462008114773), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2747447449577,2764006278097)⟩,⟨powerIntervalFromScaled (329516050906425717/500000000000000000:ℚ) (5423547793642,5428465317040), powerIntervalFromScaled (720505810043014249/1000000000000000000:ℚ) (6181771508551,6186177328718)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (25/64:ℚ) (1325208078169,1337723862780)⟩ ![
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3273135551641,3290182383623), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3424505914760,3441617342546)⟩,⟨powerIntervalFromScaled (77433304558374689/125000000000000000:ℚ) (4952560935517,4957718510251), powerIntervalFromScaled (650934055068860039/1000000000000000000:ℚ) (5326043964596,5331016335708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2394244021777,2410216196078), powerIntervalFromScaled (36172728267/68526592000:ℚ) (2531760291698,2547987908720)⟩,⟨powerIntervalFromScaled (88603672481199689/125000000000000000:ℚ) (6035335089253,6039851020088), powerIntervalFromScaled (738823208055260039/1000000000000000000:ℚ) (6413732900978,6417953839950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2747447449577,2764006278097), powerIntervalFromScaled (3856355581/6852659200:ℚ) (2905250380955,2922001182996)⟩,⟨powerIntervalFromScaled (83928506552749689/125000000000000000:ℚ) (5573886471197,5578714357058), powerIntervalFromScaled (703502865275260039/1000000000000000000:ℚ) (5968906584655,5973470738989)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1325208078169,1337723862780), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3424505914760,3441617342546), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3579542215500,3596687533759)⟩,⟨powerIntervalFromScaled (30858373217113109/50000000000000000:ℚ) (4925615535469,4930784895419), powerIntervalFromScaled (162088515881261227/250000000000000000:ℚ) (5295098339503,5300087567939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36172728267/68526592000:ℚ) (2531760291698,2547987908720), powerIntervalFromScaled (927505853/1713164800:ℚ) (2673392099810,2689846426287)⟩,⟨powerIntervalFromScaled (35392578754473109/50000000000000000:ℚ) (6023123064738,6027647942387), powerIntervalFromScaled (184407156457811227/250000000000000000:ℚ) (6398522589061,6402756036552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/6852659200:ℚ) (2905250380955,2922001182996), powerIntervalFromScaled (296642737/513949440:ℚ) (3067775982538,3084682785500)⟩,⟨powerIntervalFromScaled (33418396958408109/50000000000000000:ℚ) (5536651679830,5541502332084), powerIntervalFromScaled (175069904226386227/250000000000000000:ℚ) (5928822403145,5933415127815)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (23/64:ℚ) (1107714659926,1119109093678)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3579542215500,3596687533759), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3738255796657,3755403454126)⟩,⟨powerIntervalFromScaled (38369693258630591/62500000000000000:ℚ) (4887575751888,4892761377629), powerIntervalFromScaled (322409951982402453/500000000000000000:ℚ) (5252801314941,5257813150870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2673392099810,2689846426287), powerIntervalFromScaled (38027739973/68526592000:ℚ) (2819155106714,2835806261472)⟩,⟨powerIntervalFromScaled (44117175712718091/62500000000000000:ℚ) (5998458891607,6003001726969), powerIntervalFromScaled (367717457766902453/500000000000000000:ℚ) (6370620607014,6374876861068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3067775982538,3084682785500), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3235042225210,3252067728583)⟩,⟨powerIntervalFromScaled (41515541543274341/62500000000000000:ℚ) (5486654940858,5491535579010), powerIntervalFromScaled (347998263630502453/500000000000000000:ℚ) (5875691370889,5880321346440)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1107714659926,1119109093678), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3738255796657,3755403454126), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3900657806153,3917775418066)⟩,⟨powerIntervalFromScaled (304855822404212809/500000000000000000:ℚ) (4838551552857,4843757494315), powerIntervalFromScaled (8004177276977117/12500000000000000:ℚ) (5199271786857,5204311510584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38027739973/68526592000:ℚ) (2819155106714,2835806261472), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2969064643624,2985881618167)⟩,⟨powerIntervalFromScaled (351450512399162809/500000000000000000:ℚ) (5961415592365,5965985116321), powerIntervalFromScaled (9153053139405867/12500000000000000:ℚ) (6330107672196,6334396718590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3235042225210,3252067728583), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3407066701873,3424172301097)⟩,⟨powerIntervalFromScaled (329535978252662809/500000000000000000:ℚ) (5424029052100,5428946298307), powerIntervalFromScaled (8633194241285867/12500000000000000:ℚ) (5809651085903,5814326371102)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3900657806153,3917775418066), powerIntervalFromScaled (574496653/856582400:ℚ) (4236570769918,4253527862066)⟩,⟨powerIntervalFromScaled (587588157671411193/1000000000000000000:ℚ) (4583141199143,4588440911749), powerIntervalFromScaled (645129428284000251/1000000000000000000:ℚ) (5256501401568,5261511279891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2969064643624,2985881618167), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3281383072686,3298434249956)⟩,⟨powerIntervalFromScaled (683097518882411193/1000000000000000000:ℚ) (5716604921996,5721342156573), powerIntervalFromScaled (738288744536900251/1000000000000000000:ℚ) (6406926291057,6411152834195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3407066701873,3424172301097), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3765458939079,3782603813551)⟩,⟨powerIntervalFromScaled (634680562522911193/1000000000000000000:ℚ) (5132054642757,5137128228652), powerIntervalFromScaled (694488538712000251/1000000000000000000:ℚ) (5857021305946,5861664202803)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4236570769918,4253527862066), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4587366654393,4604023978522)⟩,⟨powerIntervalFromScaled (143427668975875363/250000000000000000:ℚ) (4425197100561,4430544324570), powerIntervalFromScaled (315143444344062091/500000000000000000:ℚ) (5080010018173,5085108928287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3281383072686,3298434249956), powerIntervalFromScaled (21332634619/34263296000:ℚ) (3610463984139,3627612281173)⟩,⟨powerIntervalFromScaled (167837961409600363/250000000000000000:ℚ) (5572958239005,5577786696899), powerIntervalFromScaled (362902829205662091/500000000000000000:ℚ) (6248605832664,6252959683890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3765458939079,3782603813551), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4143086491931,4160101129508)⟩,⟨powerIntervalFromScaled (154525740201225363/250000000000000000:ℚ) (4936574493189,4941739086241), powerIntervalFromScaled (338699035886012091/500000000000000000:ℚ) (5646756698878,5651538966646)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4587366654393,4604023978522), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4953128307624,4969340354795)⟩,⟨powerIntervalFromScaled (556068494920011359/1000000000000000000:ℚ) (4226971894024,4232366894064), powerIntervalFromScaled (611705278007950551/1000000000000000000:ℚ) (4861783386253,4866979791624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/34263296000:ℚ) (3610463984139,3627612281173), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3956419551252,3973519527914)⟩,⟨powerIntervalFromScaled (655650577608111359/1000000000000000000:ℚ) (5382764355223,5387705138490), powerIntervalFromScaled (709395545033350551/1000000000000000000:ℚ) (6042409654237,6046920385345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4143086491931,4160101129508), powerIntervalFromScaled (296642737/428291200:ℚ) (4540078081713,4556783303990)⟩,⟨powerIntervalFromScaled (597324200000511359/1000000000000000000:ℚ) (4694997822895,4700258995295), powerIntervalFromScaled (656133294254150551/1000000000000000000:ℚ) (5388580239553,5393517733753)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4953128307624,4969340354795), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6567404623520,6580260784978)⟩,⟨powerIntervalFromScaled (205808355930298207/500000000000000000:ℚ) (2718626467112,2723876527168), powerIntervalFromScaled (309739229937410807/500000000000000000:ℚ) (4952701980444,4957859492916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3956419551252,3973519527914), powerIntervalFromScaled (6492540971/8565824000:ℚ) (5511095502468,5526389382599)⟩,⟨powerIntervalFromScaled (258501926049248207/500000000000000000:ℚ) (3798502068584,3803952379388), powerIntervalFromScaled (359574667756010807/500000000000000000:ℚ) (6164702360778,6169121282555)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4540078081713,4556783303990), powerIntervalFromScaled (2076499159/2569747200:ℚ) (6324102783556,6337595346661)⟩,⟨powerIntervalFromScaled (217941627846148207/500000000000000000:ℚ) (2957001749117,2962343315470), powerIntervalFromScaled (330391741232960807/500000000000000000:ℚ) (5444709114510,5449614389931)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6567404623520,6580260784978), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (271132542385171281/1000000000000000000:ℚ) (1473374865539,1477560263279), powerIntervalFromScaled (235474768824112769/500000000000000000:ℚ) (3312521167723,3317946912190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/8565824000:ℚ) (5511095502468,5526389382599), powerIntervalFromScaled (927505853/1070728000:ℚ) (7343796316998,7354349213650)⟩,⟨powerIntervalFromScaled (379085339969271281/1000000000000000000:ℚ) (2409268018482,2414352653378), powerIntervalFromScaled (288290224876712769/500000000000000000:ℚ) (4457714069761,4463052185083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/2569747200:ℚ) (6324102783556,6337595346661), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (271132542385171281/1000000000000000000:ℚ) (1473374865539,1477560263279), powerIntervalFromScaled (247639860822312769/500000000000000000:ℚ) (3566624138924,3572074999208)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12884759568122,12900029227362)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7343796316998,7354349213650), powerIntervalFromScaled (927505853/856582400:ℚ) (11855822152186,11865257043275)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (225678788970901793/500000000000000000:ℚ) (3112302710755,3117688418254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (296642737/256974720:ℚ) (13596110968786,13615642309477)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12884759568122,12900029227362), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15488970219278,15520671269012)⟩,⟨powerIntervalFromScaled (1409462147680591/62500000000000000:ℚ) (38337894621,38655165682), powerIntervalFromScaled (367129070348450551/1000000000000000000:ℚ) (2298598197197,2303609719579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/856582400:ℚ) (11855822152186,11865257043275), powerIntervalFromScaled (10202564383/8565824000:ℚ) (14538246297627,14563689934459)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (271430936893150551/1000000000000000000:ℚ) (1475754717530,1479943337639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13596110968786,13615642309477), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16672281973936,16712153148517)⟩,⟨powerIntervalFromScaled (5855408401830591/62500000000000000:ℚ) (309850705441,311449392281), powerIntervalFromScaled (486277258298950551/1000000000000000000:ℚ) (3471906753314,3477351493225)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15488970219278,15520671269012), powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503)⟩,⟨powerIntervalFromScaled (82678476431386957/500000000000000000:ℚ) (713180255979,715975273088), powerIntervalFromScaled (143906254512836227/250000000000000000:ℚ) (4446879801314,4452220990689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/8565824000:ℚ) (14538246297627,14563689934459), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17513765983370,17559689411052)⟩,⟨powerIntervalFromScaled (35142280348836957/500000000000000000:ℚ) (203240117294,204416391838), powerIntervalFromScaled (122848399026561227/250000000000000000:ℚ) (3525637577824,3531086252898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16672281973936,16712153148517), powerIntervalFromScaled (296642737/214145600:ℚ) (20084571338423,20150128161102)⟩,⟨powerIntervalFromScaled (141844064164286957/500000000000000000:ℚ) (1574560897396,1578878384813), powerIntervalFromScaled (187609367777811227/250000000000000000:ℚ) (6562212113504,6566308162446)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503), powerIntervalFromScaled (1041916289/755808000:ℚ) (19877495989653,19941411155327)⟩,⟨powerIntervalFromScaled (378103781140076459/1000000000000000000:ℚ) (2400120202958,2405199085001), powerIntervalFromScaled (306184165993709753/500000000000000000:ℚ) (4869517812303,4874711006377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17513765983370,17559689411052), powerIntervalFromScaled (927505853/685265920:ℚ) (19112570646418,19170510540587)⟩,⟨powerIntervalFromScaled (294492578959076459/1000000000000000000:ℚ) (1663329383618,1667754783439), powerIntervalFromScaled (267639135256709753/500000000000000000:ℚ) (3997124332717,4002557443604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20084571338423,20150128161102), powerIntervalFromScaled (296642737/205579776:ℚ) (21918060854138,21998580684659)⟩,⟨powerIntervalFromScaled (551573114464376459/1000000000000000000:ℚ) (4176926844031,4182331754167), powerIntervalFromScaled (409042642460309753/500000000000000000:ℚ) (7448181554689,7451432667425)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19877495989653,19941411155327), powerIntervalFromScaled (122414859/85658240:ℚ) (21470347734382,21547144703041)⟩,⟨powerIntervalFromScaled (447608023939488077/1000000000000000000:ℚ) (3074440012018,3079816038729), powerIntervalFromScaled (699719076832896429/1000000000000000000:ℚ) (5921860335247,5926457981377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/685265920:ℚ) (19112570646418,19170510540587), powerIntervalFromScaled (12057576089/8565824000:ℚ) (20785977355253,20857168920201)⟩,⟨powerIntervalFromScaled (371115489615988077/1000000000000000000:ℚ) (2335313019838,2340349654591), powerIntervalFromScaled (630721498548896429/1000000000000000000:ℚ) (5085150593180,5090247036964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21918060854138,21998580684659), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23837103078051,23934058113539)⟩,⟨powerIntervalFromScaled (651664510387988077/1000000000000000000:ℚ) (5334815812922,5339783357169), powerIntervalFromScaled (938410417882696429/1000000000000000000:ℚ) (9109452368511,9110711026586)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774)⟩ ![
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21470347734382,21547144703041), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22291339742314,22374996473508)⟩,⟨powerIntervalFromScaled (280750102491635397/500000000000000000:ℚ) (4287693305473,4293075103968), powerIntervalFromScaled (699292061227556177/1000000000000000000:ℚ) (5916558427923,5921159813827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (20785977355253,20857168920201), powerIntervalFromScaled (49157810209/34263296000:ℚ) (21650785401151,21729077519576)⟩,⟨powerIntervalFromScaled (246531583535185397/500000000000000000:ℚ) (3543227881896,3548677580785), powerIntervalFromScaled (634700165834356177/1000000000000000000:ℚ) (5132287229267,5137360700229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23837103078051,23934058113539), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24828854304392,24934592326354)⟩,⟨powerIntervalFromScaled (399087869675085397/500000000000000000:ℚ) (7183732787822,7187253327668), powerIntervalFromScaled (955251646512156177/1000000000000000000:ℚ) (9350332287638,9351262702539)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22291339742314,22374996473508), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23128763100145,23219563677560)⟩,⟨powerIntervalFromScaled (74459210787546327/125000000000000000:ℚ) (4675974793307,4681242801197), powerIntervalFromScaled (184586561603088739/250000000000000000:ℚ) (6407658490286,6411884431087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49157810209/34263296000:ℚ) (21650785401151,21729077519576), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22534396959825,22620112121422)⟩,⟨powerIntervalFromScaled (66452281523008827/125000000000000000:ℚ) (3957086370789,3962524149215), powerIntervalFromScaled (169600272699638739/250000000000000000:ℚ) (5659029122764,5663803570313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24828854304392,24934592326354), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25842169167826,25957074045869)⟩,⟨powerIntervalFromScaled (106178142813521327/125000000000000000:ℚ) (7870566723513,7873358874323), powerIntervalFromScaled (253024320810813739/250000000000000000:ℚ) (10177736826666,10178002824908)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23128763100145,23219563677560), powerIntervalFromScaled (12891137837/8565824000:ℚ) (23982657500167,24080889581626)⟩,⟨powerIntervalFromScaled (628941022428214197/1000000000000000000:ℚ) (5064101590155,5069208083938), powerIntervalFromScaled (155304042482932027/200000000000000000:ℚ) (6899574062350,6903368035440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22534396959825,22620112121422), powerIntervalFromScaled (10202564383/6852659200:ℚ) (23436861305075,23530326429517)⟩,⟨powerIntervalFromScaled (569504408396214197/1000000000000000000:ℚ) (4377673767829,4383033666940), powerIntervalFromScaled (144292779440752027/200000000000000000:ℚ) (6193836617094,6198233134465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25842169167826,25957074045869), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26877104174939,27001564898346)⟩,⟨powerIntervalFromScaled (900281629196314197/1000000000000000000:ℚ) (8571560167644,8573517405188), powerIntervalFromScaled (213717548817332027/200000000000000000:ℚ) (11020727818994,11022316918699)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814)⟩ ![
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (23982657500167,24080889581626), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24415793586011,24517850395791)⟩,⟨powerIntervalFromScaled (344065992259222017/500000000000000000:ℚ) (5778530626126,5783226878354), powerIntervalFromScaled (769683675956543001/1000000000000000000:ℚ) (6810628180331,6814504215887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/6852659200:ℚ) (23436861305075,23530326429517), powerIntervalFromScaled (102953149683/68526592000:ℚ) (23895178457090,23992642525683)⟩,⟨powerIntervalFromScaled (316776182504622017/500000000000000000:ℚ) (5118674627156,5123754798529), powerIntervalFromScaled (717162888945743001/1000000000000000000:ℚ) (6139733123317,6144171084437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26877104174939,27001564898346), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27402696645684,27532082743543)⟩,⟨powerIntervalFromScaled (488788325997822017/500000000000000000:ℚ) (9672715188050,9673191973082), powerIntervalFromScaled (1071106910731743001/1000000000000000000:ℚ) (11058813963921,11060465160410)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24415793586011,24517850395791), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24853062055628,24959016828232)⟩,⟨powerIntervalFromScaled (140920774477213547/200000000000000000:ℚ) (5982618358518,5987172648074), powerIntervalFromScaled (787563354887466521/1000000000000000000:ℚ) (7044023251578,7047680348133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (102953149683/68526592000:ℚ) (23895178457090,23992642525683), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24358226932040,24459773308765)⟩,⟨powerIntervalFromScaled (130508471898793547/200000000000000000:ℚ) (5345363755125,5350325466906), powerIntervalFromScaled (737639002940766521/1000000000000000000:ℚ) (6398654668632,6402888007734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27402696645684,27532082743543), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27933714939357,28068125547420)⟩,⟨powerIntervalFromScaled (200658835670673547/200000000000000000:ℚ) (10048300495747,10048372320596), powerIntervalFromScaled (1098474226806266521/1000000000000000000:ℚ) (11475243370802,11477586099662)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24853062055628,24959016828232), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25294467710644,25404394114938)⟩,⟨powerIntervalFromScaled (144168771392962991/200000000000000000:ℚ) (6186027648728,6190430191176), powerIntervalFromScaled (16104284231118657/20000000000000000:ℚ) (7276873251485,7280300514072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24358226932040,24459773308765), powerIntervalFromScaled (104808161389/68526592000:ℚ) (24826012674440,24931725260395)⟩,⟨powerIntervalFromScaled (134272068921202991/200000000000000000:ℚ) (5573061757735,5577890151846), powerIntervalFromScaled (15158946522032657/20000000000000000:ℚ) (6658793991966,6662806126955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27933714939357,28068125547420), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28470165873054,28609700747791)⟩,⟨powerIntervalFromScaled (205781829067542991/200000000000000000:ℚ) (10426385645864,10427031488996), powerIntervalFromScaled (22514897496824657/20000000000000000:ℚ) (11895030222057,11898092789670)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25294467710644,25404394114938), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25740015318697,25853987455264)⟩,⟨powerIntervalFromScaled (736850553282416793/1000000000000000000:ℚ) (6388621776344,6392863337229), powerIntervalFromScaled (411317355053985851/500000000000000000:ℚ) (7509035317747,7512222446432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104808161389/68526592000:ℚ) (24826012674440,24931725260395), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25298541583331,25408504813202)⟩,⟨powerIntervalFromScaled (690005049662016793/1000000000000000000:ℚ) (5801624160729,5806304877640), powerIntervalFromScaled (389043222950885851/500000000000000000:ℚ) (6920003030910,6923777915578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28470165873054,28609700747791), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29012056211723,29156815726237)⟩,⟨powerIntervalFromScaled (1054420369523416793/1000000000000000000:ℚ) (10807316596642,10808561381888), powerIntervalFromScaled (576458768602635851/500000000000000000:ℚ) (12318040149144,12321850354424)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694)⟩ ![
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25740015318697,25853987455264), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26189709613948,26307802012481)⟩,⟨powerIntervalFromScaled (376311302712150657/500000000000000000:ℚ) (6590268063266,6594339951584), powerIntervalFromScaled (839823347174058931/1000000000000000000:ℚ) (7740370506652,7743307790180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25298541583331,25408504813202), powerIntervalFromScaled (21332634619/13705318400:ℚ) (25775819513029,25890118351603)⟩,⟨powerIntervalFromScaled (354237615943850657/500000000000000000:ℚ) (6030911145522,6035430321669), powerIntervalFromScaled (798054981086258931/1000000000000000000:ℚ) (7182138124411,7185660245770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29012056211723,29156815726237), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29559392669020,29709477809018)⟩,⟨powerIntervalFromScaled (539913347363450657/500000000000000000:ℚ) (11190965984590,11192834152807), powerIntervalFromScaled (1179990926827758931/1000000000000000000:ℚ) (12744142136018,12748727271754)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26189709613948,26307802012481), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26643555297587,26765842914317)⟩,⟨powerIntervalFromScaled (384079342693825307/500000000000000000:ℚ) (6790837680431,6794731741907), powerIntervalFromScaled (856778650571341759/1000000000000000000:ℚ) (7970743613866,7973421923119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/13705318400:ℚ) (25775819513029,25890118351603), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26257852273848,26376572212590)⟩,⟨powerIntervalFromScaled (363384837647875307/500000000000000000:ℚ) (6260787255440,6265131520322), powerIntervalFromScaled (817851580398641759/1000000000000000000:ℚ) (7445059750393,7448314125729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29559392669020,29709477809018), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30112181908143,30267694267971)⟩,⟨powerIntervalFromScaled (552563495447425307/500000000000000000:ℚ) (11577209714698,11579725225513), powerIntervalFromScaled (1206963785936741759/1000000000000000000:ℚ) (13173208337519,13178595191861)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247)⟩ ![
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26643555297587,26765842914317), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27101557038328,27228115253487)⟩,⟨powerIntervalFromScaled (783457492001266057/1000000000000000000:ℚ) (6990205471576,6993914081769), powerIntervalFromScaled (873499178082236307/1000000000000000000:ℚ) (8200023010422,8202433791715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26257852273848,26376572212590), powerIntervalFromScaled (108518184801/68526592000:ℚ) (26744645632812,26867872686486)⟩,⟨powerIntervalFromScaled (744887189627366057/1000000000000000000:ℚ) (6491121131383,6495277604361), powerIntervalFromScaled (837474921382136307/1000000000000000000:ℚ) (7708632288418,7711604462107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30112181908143,30267694267971), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30670430542644,30831472321379)⟩,⟨powerIntervalFromScaled (1130320153056866057/1000000000000000000:ℚ) (11965926782194,11969113115868), powerIntervalFromScaled (1233834884871436307/1000000000000000000:ℚ) (13605113912729,13611328770799)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247), powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27101557038328,27228115253487), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27332117880323,27460839794098)⟩,⟨powerIntervalFromScaled (813969585075077441/1000000000000000000:ℚ) (7393265415545,7396573637913), powerIntervalFromScaled (54162817930638523/62500000000000000:ℚ) (8105237327267,8107759871924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108518184801/68526592000:ℚ) (26744645632812,26867872686486), powerIntervalFromScaled (43592775091/27410636800:ℚ) (26989829327126,27115342356423)⟩,⟨powerIntervalFromScaled (778278444523477441/1000000000000000000:ℚ) (6922508663893,6926281201197), powerIntervalFromScaled (52003458945169773/62500000000000000:ℚ) (7635547165661,7638598946028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30670430542644,30831472321379), powerIntervalFromScaled (13942208639/8223191040:ℚ) (30951604186517,31115449187284)⟩,⟨powerIntervalFromScaled (1170856935506677441/1000000000000000000:ℚ) (12599870474119,12604190823351), powerIntervalFromScaled (77004126638051023/62500000000000000:ℚ) (13576546855272,13582706311001)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27332117880323,27460839794098), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27563719472888,27694624088207)⟩,⟨powerIntervalFromScaled (205393458526182193/250000000000000000:ℚ) (7494830792912,7498032922302), powerIntervalFromScaled (43732610644430927/50000000000000000:ℚ) (8215910114976,8218302004391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43592775091/27410636800:ℚ) (26989829327126,27115342356423), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27236205314346,27364026017687)⟩,⟨powerIntervalFromScaled (196836244696257193/250000000000000000:ℚ) (7041157568708,7044817423634), powerIntervalFromScaled (42079620291830927/50000000000000000:ℚ) (7764306173244,7767217016628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (30951604186517,31115449187284), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31234145137223,31400819134824)⟩,⟨powerIntervalFromScaled (295880616181032193/250000000000000000:ℚ) (12800062489945,12804750912411), powerIntervalFromScaled (62263585877515927/50000000000000000:ℚ) (13790277950985,13796854065780)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954)⟩ ![
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27563719472888,27694624088207), powerIntervalFromScaled (165737736973/102789888000:ℚ) (27796362390690,27929468762783)⟩,⟨powerIntervalFromScaled (414559095308656687/500000000000000000:ℚ) (7596031276546,7599125668398), powerIntervalFromScaled (441319855777292407/500000000000000000:ℚ) (8326234400202,8328493850440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27236205314346,27364026017687), powerIntervalFromScaled (219818887161/137053184000:ℚ) (27483774303478,27613924443772)⟩,⟨powerIntervalFromScaled (398183387381556687/500000000000000000:ℚ) (7159856463907,7163400628300), powerIntervalFromScaled (425542639826742407/500000000000000000:ℚ) (7893147503420,7895914157155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31234145137223,31400819134824), powerIntervalFromScaled (23434776223/13705318400:ℚ) (31518054207843,31687583051598)⟩,⟨powerIntervalFromScaled (598080378525406687/500000000000000000:ℚ) (13000819729922,13005881937980), powerIntervalFromScaled (629225570218042407/500000000000000000:ℚ) (14004637577777,14011636522463)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954), powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129)⟩ ![
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (27796362390690,27929468762783), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28030047206455,28165374442701)⟩,⟨powerIntervalFromScaled (836602500367912799/1000000000000000000:ℚ) (7696852383787,7699837458093), powerIntervalFromScaled (445283707024478441/500000000000000000:ℚ) (8436195070396,8438320365830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (219818887161/137053184000:ℚ) (27483774303478,27613924443772), powerIntervalFromScaled (6492540971/4030976000:ℚ) (27732537000951,27865038405388)⟩,⟨powerIntervalFromScaled (805343691646712799/1000000000000000000:ℚ) (7278590244644,7282015771087), powerIntervalFromScaled (430266905158828441/500000000000000000:ℚ) (8022055580075,8024674855195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (31518054207843,31687583051598), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31803332208502,31975741822016)⟩,⟨powerIntervalFromScaled (1208771682083212799/1000000000000000000:ℚ) (13202128059376,13207569705640), powerIntervalFromScaled (635802075990228441/500000000000000000:ℚ) (14219611207015,14227039090797)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129), powerIntervalFromScaled (111/128:ℚ) (7361104271597,7371601327175)⟩ ![
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28030047206455,28165374442701), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28264774490982,28402341750760)⟩,⟨powerIntervalFromScaled (33761064423252097/40000000000000000:ℚ) (7797279826470,7800154067314), powerIntervalFromScaled (224608788284575489/250000000000000000:ℚ) (8545777205948,8547766698806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (27732537000951,27865038405388), powerIntervalFromScaled (221673898867/137053184000:ℚ) (27982494110635,28117368670488)⟩,⟨powerIntervalFromScaled (32571023601236097/40000000000000000:ℚ) (7397344010689,7400648012246), powerIntervalFromScaled (217484461277775489/250000000000000000:ℚ) (8151015028044,8153483799043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31803332208502,31975741822016), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32089979946388,32265296327319)⟩,⟨powerIntervalFromScaled (48854204431440097/40000000000000000:ℚ) (13403973501512,13409800178994), powerIntervalFromScaled (321182652698550489/250000000000000000:ℚ) (14435184466223,14443047336807)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7361104271597,7371601327175), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28264774490982,28402341750760), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28500544813155,28640371307692)⟩,⟨powerIntervalFromScaled (106423796240673093/125000000000000000:ℚ) (7897299507246,7900061462337), powerIntervalFromScaled (906242763165477907/1000000000000000000:ℚ) (8654966076612,8656818186526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221673898867/137053184000:ℚ) (27982494110635,28117368670488), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28233646333861,28370916004286)⟩,⟨powerIntervalFromScaled (102895291486335593/125000000000000000:ℚ) (7516103061210,7519282711178), powerIntervalFromScaled (879297232824877907/1000000000000000000:ℚ) (8280010668136,8282325872722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32089979946388,32265296327319), powerIntervalFromScaled (296642737/171316480:ℚ) (32377998225779,32556247445607)⟩,⟨powerIntervalFromScaled (154238864433248093/125000000000000000:ℚ) (13606342233629,13612559475879), powerIntervalFromScaled (1297830376956977907/1000000000000000000:ℚ) (14651343135423,14659646979138)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (113/128:ℚ) (7649221177540,7658761298142)⟩ ![
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28500544813155,28640371307692), powerIntervalFromScaled (56112114907/34263296000:ℚ) (28737358739960,28879463732183)⟩,⟨powerIntervalFromScaled (429346814242662401/500000000000000000:ℚ) (7996897516045,7999545796250), powerIntervalFromScaled (456995040010811971/500000000000000000:ℚ) (8763747138083,8765460351630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28233646333861,28370916004286), powerIntervalFromScaled (223528910573/137053184000:ℚ) (28485994369442,28625681169280)⟩,⟨powerIntervalFromScaled (416001890277962401/500000000000000000:ℚ) (7634852889800,7637905421448), powerIntervalFromScaled (444305911865661971/500000000000000000:ℚ) (8409027512367,8411186151213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32377998225779,32556247445607), powerIntervalFromScaled (71490899617/41115955200:ℚ) (32667387848064,32848596051863)⟩,⟨powerIntervalFromScaled (623219484873862401/500000000000000000:ℚ) (13809220583495,13815833864743), powerIntervalFromScaled (655451655994811971/500000000000000000:ℚ) (14868073143594,14876823885521)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7649221177540,7658761298142), powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770)⟩ ![
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (28737358739960,28879463732183), powerIntervalFromScaled (84492998329/51394944000:ℚ) (28975216836496,29119619640884)⟩,⟨powerIntervalFromScaled (86593623773807287/100000000000000000:ℚ) (8096060126681,8098593405552), powerIntervalFromScaled (46083847055919587/50000000000000000:ℚ) (8872106028696,8873678898940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (223528910573/137053184000:ℚ) (28485994369442,28625681169280), powerIntervalFromScaled (112228208213/68526592000:ℚ) (28739538913688,28881664925272)⟩,⟨powerIntervalFromScaled (84079980068627287/100000000000000000:ℚ) (7753579179711,7756501886014), powerIntervalFromScaled (44894073477859587/50000000000000000:ℚ) (8538050759396,8540049895893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (32667387848064,32848596051863), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32958149611767,33142343017977)⟩,⟨powerIntervalFromScaled (125893914854847287/100000000000000000:ℚ) (14012595025833,14019609761136), powerIntervalFromScaled (66197463941384587/50000000000000000:ℚ) (15085360565274,15094564069371)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770), powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148)⟩ ![
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (28975216836496,29119619640884), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29214119665989,29360839648427)⟩,⟨powerIntervalFromScaled (218279512632051047/250000000000000000:ℚ) (8194773793585,8197190806890), powerIntervalFromScaled (464651592680676601/500000000000000000:ℚ) (8980028566257,8981459712283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (28739538913688,28881664925272), powerIntervalFromScaled (225383922279/137053184000:ℚ) (28994280660434,29138868029388)⟩,⟨powerIntervalFromScaled (212387564561851047/250000000000000000:ℚ) (7872267799288,7875058032664), powerIntervalFromScaled (453553011728726601/500000000000000000:ℚ) (8667065790162,8668902550152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32958149611767,33142343017977), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33250284312564,33437489212768)⟩,⟨powerIntervalFromScaled (317852832013826047/250000000000000000:ℚ) (14216452178967,14223873724355), powerIntervalFromScaled (668484070897726601/500000000000000000:ℚ) (15303191617279,15312853686513)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29214119665989,29360839648427), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29454067789808,29603124367438)⟩,⟨powerIntervalFromScaled (55014932565218429/62500000000000000:ℚ) (8293025148666,8295324693908), powerIntervalFromScaled (936868653122882663/1000000000000000000:ℚ) (9087500744977,9088788851426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (225383922279/137053184000:ℚ) (28994280660434,29138868029388), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29250220301048,29397291236101)⟩,⟨powerIntervalFromScaled (53640938780499679/62500000000000000:ℚ) (7990904797608,7993559969646), powerIntervalFromScaled (916285339989182663/1000000000000000000:ℚ) (8796058163672,8797729735201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33250284312564,33437489212768), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33543792743311,33734035502009)⟩,⟨powerIntervalFromScaled (80240961606312179/62500000000000000:ℚ) (14420778801553,14428612454175), powerIntervalFromScaled (1349959766579982663/1000000000000000000:ℚ) (15521552655533,15531679032009)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669)⟩ ![
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29454067789808,29603124367438), powerIntervalFromScaled (170934952469/102789888000:ℚ) (29695061767474,29846474408552)⟩,⟨powerIntervalFromScaled (887298704792276539/1000000000000000000:ℚ) (8390800998294,8392981934234), powerIntervalFromScaled (944373186217607253/1000000000000000000:ℚ) (9194508732546,9195652549149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29250220301048,29397291236101), powerIntervalFromScaled (45447786797/27410636800:ℚ) (29507358524460,29656935297249)⟩,⟨powerIntervalFromScaled (866913955916276539/1000000000000000000:ℚ) (8109476400280,8111993981467), powerIntervalFromScaled (925419275087307253/1000000000000000000:ℚ) (8925013613000,8926517246043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33543792743311,33734035502009), powerIntervalFromScaled (14535494113/8223191040:ℚ) (33838675694063,34031982748450)⟩,⟨powerIntervalFromScaled (1296271200142576539/1000000000000000000:ℚ) (14625561789470,14633812787746), powerIntervalFromScaled (1362924020207407253/1000000000000000000:ℚ) (15740430172030,15751026537129)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (29695061767474,29846474408552), powerIntervalFromScaled (85792302203/51394944000:ℚ) (29937102156676,30090890380428)⟩,⟨powerIntervalFromScaled (447148629289932757/500000000000000000:ℚ) (8488088320382,8490149566557), powerIntervalFromScaled (951816627876842337/1000000000000000000:ℚ) (9301038867290,9302037208396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45447786797/27410636800:ℚ) (29507358524460,29656935297249), powerIntervalFromScaled (114083219919/68526592000:ℚ) (29765696017174,29917800962054)⟩,⟨powerIntervalFromScaled (437763467139232757/500000000000000000:ℚ) (8227969005437,8230346524880), powerIntervalFromScaled (934507686039442337/1000000000000000000:ℚ) (9053918041406,9055251047608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (33838675694063,34031982748450), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34134933952094,34331331811842)⟩,⟨powerIntervalFromScaled (654329325619382757/500000000000000000:ℚ) (14830788172787,14839461696559), powerIntervalFromScaled (1375860771018242337/1000000000000000000:ℚ) (15959810791887,15970882766396)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457)⟩ ![
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (29937102156676,30090890380428), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30180189513284,30336372889761)⟩,⟨powerIntervalFromScaled (901234440486819567/1000000000000000000:ℚ) (8584874261592,8586814797833), powerIntervalFromScaled (959198822724756797/1000000000000000000:ℚ) (9407077655455,9407929399553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (29765696017174,29917800962054), powerIntervalFromScaled (229093945691/137053184000:ℚ) (30025233463287,30179888977145)⟩,⟨powerIntervalFromScaled (884093826536619567/1000000000000000000:ℚ) (8346369179871,8348604225020), powerIntervalFromScaled (943550431463156797/1000000000000000000:ℚ) (9182757518643,9183917271049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34134933952094,34331331811842), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34432568301919,34632083548957)⟩,⟨powerIntervalFromScaled (1321017620028619567/1000000000000000000:ℚ) (15036445112852,15045546283534), powerIntervalFromScaled (1388769888644356797/1000000000000000000:ℚ) (16179681270506,16191234414759)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30180189513284,30336372889761), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30424324391360,30582922541296)⟩,⟨powerIntervalFromScaled (454055054923898461/500000000000000000:ℚ) (8681146134646,8682965000591), powerIntervalFromScaled (966519616754400007/1000000000000000000:ℚ) (9512611768568,9513315857817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (229093945691/137053184000:ℚ) (30025233463287,30179888977145), powerIntervalFromScaled (28752681443/17131648000:ℚ) (30285971544512,30443200086574)⟩,⟨powerIntervalFromScaled (446307252424048461/500000000000000000:ℚ) (8464663655343,8466753871706), powerIntervalFromScaled (952547371282200007/1000000000000000000:ℚ) (9311518277388,9312502210169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34432568301919,34632083548957), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34731579525318,34934238813612)⟩,⟨powerIntervalFromScaled (666673994355648461/500000000000000000:ℚ) (15242519899491,15252053780226), powerIntervalFromScaled (1401651243986000007/1000000000000000000:ℚ) (16400028490834,16412068304845)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (241/256:ℚ) (8782551722138,8787856273045)⟩ ![
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30424324391360,30582922541296), powerIntervalFromScaled (115472489499/68526592000:ℚ) (30546784823602,30706597733843)⟩,⟨powerIntervalFromScaled (184748935016197679/200000000000000000:ℚ) (8901326420226,8902861108902), powerIntervalFromScaled (12017307961309137/12500000000000000:ℚ) (9438548346642,9439356241846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (30285971544512,30443200086574), powerIntervalFromScaled (460970408941/274106368000:ℚ) (30416791035678,30575314533483)⟩,⟨powerIntervalFromScaled (181981878079237679/200000000000000000:ℚ) (8706395719815,8708182412671), powerIntervalFromScaled (11853203960859137/12500000000000000:ℚ) (9250035128902,9251103346214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34731579525318,34934238813612), powerIntervalFromScaled (147431440289/82231910400:ℚ) (34881601708169,35085843034781)⟩,⟨powerIntervalFromScaled (270894037695357679/200000000000000000:ℚ) (15597592412231,15607881549545), powerIntervalFromScaled (17491364587481637/12500000000000000:ℚ) (16359894804658,16371845647843)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8782551722138,8787856273045), powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286)⟩ ![
    ⟨⟨powerIntervalFromScaled (115472489499/68526592000:ℚ) (30546784823602,30706597733843), powerIntervalFromScaled (173533560217/102789888000:ℚ) (30669507343172,30830539937844)⟩,⟨powerIntervalFromScaled (463585085226756533/500000000000000000:ℚ) (8949801430512,8951272465346), powerIntervalFromScaled (482482209315309939/500000000000000000:ℚ) (9490161199849,9490896845806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (460970408941/274106368000:ℚ) (30416791035678,30575314533483), powerIntervalFromScaled (230948957397/137053184000:ℚ) (30547910940190,30707735031839)⟩,⟨powerIntervalFromScaled (457085395830556533/500000000000000000:ℚ) (8766289693446,8767999636561), powerIntervalFromScaled (476341964015059939/500000000000000000:ℚ) (9313477020596,9314458258331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147431440289/82231910400:ℚ) (34881601708169,35085843034781), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35031968401350,35237798456689)⟩,⟨powerIntervalFromScaled (680325929455106533/500000000000000000:ℚ) (15701998635939,15712512148955), powerIntervalFromScaled (702845135257559939/500000000000000000:ℚ) (16469314289661,16481508044132)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286), powerIntervalFromScaled (243/256:ℚ) (8940000906155,8944661291429)⟩ ![
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (30669507343172,30830539937844), powerIntervalFromScaled (347716772371/205579776000:ℚ) (30792492018825,30954749228350)⟩,⟨powerIntervalFromScaled (930580225144043099/1000000000000000000:ℚ) (8998141132114,8999548304001), powerIntervalFromScaled (968528747844124009/1000000000000000000:ℚ) (9541640232094,9542303402533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (230948957397/137053184000:ℚ) (30547910940190,30707735031839), powerIntervalFromScaled (462825420647/274106368000:ℚ) (30679331342600,30840461673933)⟩,⟨powerIntervalFromScaled (918420584845843099/1000000000000000000:ℚ) (8826150590368,8827783221251), powerIntervalFromScaled (957099992402424009/1000000000000000000:ℚ) (9376890852158,9377784509949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35031968401350,35237798456689), powerIntervalFromScaled (148024725763/82231910400:ℚ) (35182679701823,35390105185241)⟩,⟨powerIntervalFromScaled (1366826330961843099/1000000000000000000:ℚ) (15806503750915,15817242885697), powerIntervalFromScaled (1412064343533224009/1000000000000000000:ℚ) (16578844109335,16591282102501)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8940000906155,8944661291429), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (347716772371/205579776000:ℚ) (30792492018825,30954749228350), powerIntervalFromScaled (29030535359/17131648000:ℚ) (30915738919205,31079225680293)⟩,⟨powerIntervalFromScaled (933974821975691253/1000000000000000000:ℚ) (9046343992252,9047687099445), powerIntervalFromScaled (194415521168621361/200000000000000000:ℚ) (9592983844845,9593574321211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (462825420647/274106368000:ℚ) (30679331342600,30840461673933), powerIntervalFromScaled (927505853/548212736:ℚ) (30811052327311,30973494551898)⟩,⟨powerIntervalFromScaled (922658754353191253/1000000000000000000:ℚ) (8885976806514,8887531569875), powerIntervalFromScaled (192300898600721361/200000000000000000:ℚ) (9440274966334,9441080451300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148024725763/82231910400:ℚ) (35182679701823,35390105185241), powerIntervalFromScaled (1483213685/822319104:ℚ) (35333735706380,35542763326163)⟩,⟨powerIntervalFromScaled (1372993590275491253/1000000000000000000:ℚ) (15911106210733,15922072206083), powerIntervalFromScaled (283686274086021361/200000000000000000:ℚ) (16688482673962,16701166225778)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (245/256:ℚ) (9098947432130,9102944497817)⟩ ![
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (30915738919205,31079225680293), powerIntervalFromScaled (69803215249/41115955200:ℚ) (31039248112847,31203969368485)⟩,⟨powerIntervalFromScaled (937353943846174727/1000000000000000000:ℚ) (9094408487934,9095687336009), powerIntervalFromScaled (487805487002725611/500000000000000000:ℚ) (9644190449361,9644708020780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (30811052327311,30973494551898), powerIntervalFromScaled (464680432353/274106368000:ℚ) (30943073978584,31106833757712)⟩,⟨powerIntervalFromScaled (926885284656774727/1000000000000000000:ℚ) (8945766747310,8947243095043), powerIntervalFromScaled (482948706464075611/500000000000000000:ℚ) (9503627715328,9504344442054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35333735706380,35542763326163), powerIntervalFromScaled (49539337079/27410636800:ℚ) (35485136511651,35695772984998)⟩,⟨powerIntervalFromScaled (1379153622563674727/1000000000000000000:ℚ) (16015804476385,16026998563851), powerIntervalFromScaled (712395667828375611/500000000000000000:ℚ) (16798228401209,16811158824190)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9098947432130,9102944497817), powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379)⟩ ![
    ⟨⟨powerIntervalFromScaled (69803215249/41115955200:ℚ) (31039248112847,31203969368485), powerIntervalFromScaled (10284286123/6046464000:ℚ) (31163019668176,31328980367621)⟩,⟨powerIntervalFromScaled (940717573725872549/1000000000000000000:ℚ) (9142333105855,9143547507685), powerIntervalFromScaled (97912883378823203/100000000000000000:ℚ) (9695258466613,9695702929868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (464680432353/274106368000:ℚ) (30943073978584,31106833757712), powerIntervalFromScaled (232803969103/137053184000:ℚ) (31075396380532,31240479383194)⟩,⟨powerIntervalFromScaled (931100160299572549/1000000000000000000:ℚ) (9005518827564,9006916218728), powerIntervalFromScaled (97027873534553203/100000000000000000:ℚ) (9566947460695,9567574851216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49539337079/27410636800:ℚ) (35485136511651,35695772984998), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35636882214095,35849134267114)⟩,⟨powerIntervalFromScaled (1385306413606272549/1000000000000000000:ℚ) (16120597016194,16132020420082), powerIntervalFromScaled (143114422373753203/100000000000000000:ℚ) (16908079716061,16921258315289)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379), powerIntervalFromScaled (247/256:ℚ) (9259393142218,9262707589490)⟩ ![
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (31163019668176,31328980367621), powerIntervalFromScaled (116771793373/68526592000:ℚ) (31287053653507,31454258752276)⟩,⟨powerIntervalFromScaled (94406569465840219/100000000000000000:ℚ) (9190116342355,9191266118073), powerIntervalFromScaled (39305246669087611/40000000000000000:ℚ) (9746186327225,9746557486718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232803969103/137053184000:ℚ) (31075396380532,31240479383194), powerIntervalFromScaled (466535444059/274106368000:ℚ) (31208019617125,31374431520010)⟩,⟨powerIntervalFromScaled (93530336589400219/100000000000000000:ℚ) (9065231471383,9066549372186), powerIntervalFromScaled (38985937740023611/40000000000000000:ℚ) (9630232573260,9630770057041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35636882214095,35849134267114), powerIntervalFromScaled (149211296711/82231910400:ℚ) (35788972910009,36002847277697)⟩,⟨powerIntervalFromScaled (139145194925030219/100000000000000000:ℚ) (16225482305745,16237136243129), powerIntervalFromScaled (57499600770771611/40000000000000000:ℚ) (17018035050745,17031463123878)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9259393142218,9262707589490), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (116771793373/68526592000:ℚ) (31287053653507,31454258752276), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31411350137045,31579804596910)⟩,⟨powerIntervalFromScaled (29606196554977073/31250000000000000:ℚ) (9237756703329,9238841680304), powerIntervalFromScaled (493058977218109179/500000000000000000:ℚ) (9796972471403,9797270139131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (466535444059/274106368000:ℚ) (31208019617125,31374431520010), powerIntervalFromScaled (58432868739/34263296000:ℚ) (31340943772190,31508690259668)⟩,⟨powerIntervalFromScaled (29359215191283323/31250000000000000:ℚ) (9124903112078,9126140995856), powerIntervalFromScaled (489503260356009179/500000000000000000:ℚ) (9693481433015,9693928446937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149211296711/82231910400:ℚ) (35788972910009,36002847277697), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35941408695525,36156912121758)⟩,⟨powerIntervalFromScaled (43674694231545823/31250000000000000:ℚ) (16330458827816,16342344508547), powerIntervalFromScaled (721914353460509179/500000000000000000:ℚ) (17128092844662,17141771681943)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (249/256:ℚ) (9421339865836,9423952251853)⟩ ![
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31411350137045,31579804596910), powerIntervalFromScaled (351614683993/205579776000:ℚ) (31535909186888,31705617975864)⟩,⟨powerIntervalFromScaled (950715342215289043/1000000000000000000:ℚ) (9285252704170,9286272716969), powerIntervalFromScaled (98958917860639619/100000000000000000:ℚ) (9847615348866,9847839344387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (31340943772190,31508690259668), powerIntervalFromScaled (93678091153/54821273600:ℚ) (31474168929410,31643255693524)⟩,⟨powerIntervalFromScaled (943674705729789043/1000000000000000000:ℚ) (9184532192070,9185689539270), powerIntervalFromScaled (98335295037239619/100000000000000000:ℚ) (9756692429044,9757048417381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35941408695525,36156912121758), powerIntervalFromScaled (29960916437/16446382080:ℚ) (36094189666608,36311328904127)⟩,⟨powerIntervalFromScaled (1403721198063289043/1000000000000000000:ℚ) (16435525072300,16447643699017), powerIntervalFromScaled (145016027143269619/100000000000000000:ℚ) (17238251544306,17252182428573)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9421339865836,9423952251853), powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530)⟩ ![
    ⟨⟨powerIntervalFromScaled (351614683993/205579776000:ℚ) (31535909186888,31705617975864), powerIntervalFromScaled (11742144531/6852659200:ℚ) (31660730871025,31831698963362)⟩,⟨powerIntervalFromScaled (95401683528457743/100000000000000000:ℚ) (9332602869700,9333557760064), powerIntervalFromScaled (248261205251435029/250000000000000000:ℚ) (9898113418785,9898263569187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (93678091153/54821273600:ℚ) (31474168929410,31643255693524), powerIntervalFromScaled (234658980809/137053184000:ℚ) (31607695172326,31778127912779)⟩,⟨powerIntervalFromScaled (94784280953677743/100000000000000000:ℚ) (9244117162807,9245193460968), powerIntervalFromScaled (246921928986860029/250000000000000000:ℚ) (9819863959427,9820128373833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29960916437/16446382080:ℚ) (36094189666608,36311328904127), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36247315919062,36466097729460)⟩,⟨powerIntervalFromScaled (140984488325657743/100000000000000000:ℚ) (16540679536140,16553032304279), powerIntervalFromScaled (364121174403885029/250000000000000000:ℚ) (17348509603212,17362693809906)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530), powerIntervalFromScaled (251/256:ℚ) (9584789419849,9586680158617)⟩ ![
    ⟨⟨powerIntervalFromScaled (11742144531/6852659200:ℚ) (31660730871025,31831698963362), powerIntervalFromScaled (352913987867/205579776000:ℚ) (31785815257337,31958047633511)⟩,⟨powerIntervalFromScaled (957302752295419527/1000000000000000000:ℚ) (9379805734109,9380695350915), powerIntervalFromScaled (498242431739093997/500000000000000000:ℚ) (9948465149713,9948541289586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (234658980809/137053184000:ℚ) (31607695172326,31778127912779), powerIntervalFromScaled (470245467471/274106368000:ℚ) (31741522584335,31913307008482)⟩,⟨powerIntervalFromScaled (951999182425519527/1000000000000000000:ℚ) (9303656484671,9304651228404), powerIntervalFromScaled (496005400487643997/500000000000000000:ℚ) (9882994431158,9883166730646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36247315919062,36466097729460), powerIntervalFromScaled (50132622553/27410636800:ℚ) (36400787548527,36621218702238)⟩,⟨powerIntervalFromScaled (1415961257099119527/1000000000000000000:ℚ) (16645920723257,16658508821062), powerIntervalFromScaled (731400985175443997/500000000000000000:ℚ) (17458865481879,17473304279053)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9584789419849,9586680158617), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (352913987867/205579776000:ℚ) (31785815257337,31958047633511), powerIntervalFromScaled (88390909951/51394944000:ℚ) (31911162413597,32084664060304)⟩,⟨powerIntervalFromScaled (960573076645933199/1000000000000000000:ℚ) (9426859840884,9427684040119), powerIntervalFromScaled (999909287943448119/1000000000000000000:ℚ) (9998669019529,9998670990931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (470245467471/274106368000:ℚ) (31741522584335,31913307008482), powerIntervalFromScaled (117793243331/68526592000:ℚ) (31875651248696,32048793071527)⟩,⟨powerIntervalFromScaled (956143809345733199/1000000000000000000:ℚ) (9363148626892,9364061317864), powerIntervalFromScaled (996322189065748119/1000000000000000000:ℚ) (9946082260054,9946161910979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50132622553/27410636800:ℚ) (36400787548527,36621218702238), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36554604650481,36776691926763)⟩,⟨powerIntervalFromScaled (1422070305764933199/1000000000000000000:ℚ) (16751247144485,16764071753017), powerIntervalFromScaled (1469112074589348119/1000000000000000000:ℚ) (17569317647697,17584012296026)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (127/128:ℚ) (9832785501882,9833556734945)⟩ ![
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (31911162413597,32084664060304), powerIntervalFromScaled (177431471839/102789888000:ℚ) (32162645306522,32338700479211)⟩,⟨powerIntervalFromScaled (190901176383337459/200000000000000000:ℚ) (9339623318916,9340568523502), powerIntervalFromScaled (1016033292555197071/1000000000000000000:ℚ) (10235779779717,10236133646975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (31875651248696,32048793071527), powerIntervalFromScaled (2782517559/1612390400:ℚ) (32144812666790,32320686462462)⟩,⟨powerIntervalFromScaled (190190953085317459/200000000000000000:ℚ) (9288683942649,9289699248321), powerIntervalFromScaled (1014231890880297071/1000000000000000000:ℚ) (10209202135155,10209515706669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36554604650481,36776691926763), powerIntervalFromScaled (296642737/161239040:ℚ) (36863275652960,37088695547399)⟩,⟨powerIntervalFromScaled (283770021121017459/200000000000000000:ℚ) (16695701222417,16708400979345), powerIntervalFromScaled (1491032799373997071/1000000000000000000:ℚ) (17954731569198,17970327034912)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832785501882,9833556734945), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (177431471839/102789888000:ℚ) (32162645306522,32338700479211), powerIntervalFromScaled (927505853/535364000:ℚ) (32415180089849,32593808809709)⟩,⟨powerIntervalFromScaled (480442265325987231/500000000000000000:ℚ) (9431345015273,9432162960774), powerIntervalFromScaled (511428746354584371/500000000000000000:ℚ) (10336661822032,10337169572726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1612390400:ℚ) (32144812666790,32320686462462), powerIntervalFromScaled (927505853/535364000:ℚ) (32415180089849,32593808809709)⟩,⟨powerIntervalFromScaled (479550633339387231/500000000000000000:ℚ) (9405673853522,9406527549948), powerIntervalFromScaled (511428746354584371/500000000000000000:ℚ) (10336661822032,10337169572726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (36863275652960,37088695547399), powerIntervalFromScaled (296642737/160609200:ℚ) (37173329687094,37402109422318)⟩,⟨powerIntervalFromScaled (715473782647887231/500000000000000000:ℚ) (16904675777655,16917846670733), powerIntervalFromScaled (751843776985034371/500000000000000000:ℚ) (18178434980231,18194558961401)⟩⟩])

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB4T5Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB4T5Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB4T5Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB4T5Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB4T5Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB4T5Pack4Fast.wy smallRowParametersB4T5Pack4Fast.wz smallRowParametersB4T5Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB4T6Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(157/50:ℚ), (63/20:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)]⟩,(5996395273129/8000000000000:ℚ),(5593683273129/8000000000000:ℚ),(-569/10000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (747574441/6424368000:ℚ) (98066725521,100199010786)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10596709566018657/20000000000000000:ℚ) (3937630657056,3943070487342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (321841982500,327027211729)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10403096001242657/20000000000000000:ℚ) (3832518833899,3837967268950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (372813509801,378560996890)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10403096001242657/20000000000000000:ℚ) (3832518833899,3837967268950)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (98066725521,100199010786), powerIntervalFromScaled (371798021/1070728000:ℚ) (1028845150948,1039785449921)⟩,⟨powerIntervalFromScaled (82885193758573547/200000000000000000:ℚ) (2745894576083,2751156623597), powerIntervalFromScaled (431900271951309753/500000000000000000:ℚ) (8066778699793,8069346125027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (321841982500,327027211729), powerIntervalFromScaled (649651937/1606092000:ℚ) (1428424154454,1441411830537)⟩,⟨powerIntervalFromScaled (74852666146253547/200000000000000000:ℚ) (2364435156888,2369491101578), powerIntervalFromScaled (420711509102359753/500000000000000000:ℚ) (7762013310848,7764926691739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (372813509801,378560996890), powerIntervalFromScaled (927505853/2141456000:ℚ) (1654649957002,1668553196571)⟩,⟨powerIntervalFromScaled (70309838825573547/200000000000000000:ℚ) (2156900354486,2161806677758), powerIntervalFromScaled (418162932737309753/500000000000000000:ℚ) (7693118306722,7696107464791)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB4T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1028845150948,1039785449921), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1431952825499,1444956003360)⟩,⟨powerIntervalFromScaled (363672165299486957/500000000000000000:ℚ) (6268052256069,6272390786951), powerIntervalFromScaled (834131012846436511/1000000000000000000:ℚ) (7663512178416,7666533620108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1428424154454,1441411830537), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1840073236737,1854618041758)⟩,⟨powerIntervalFromScaled (343189063379586957/500000000000000000:ℚ) (5756933443373,5761644100688), powerIntervalFromScaled (794173112495836511/1000000000000000000:ℚ) (7130936543961,7134509165490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1654649957002,1668553196571), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2131493711133,2146873500297)⟩,⟨powerIntervalFromScaled (328576290452636957/500000000000000000:ℚ) (5400867414725,5405797929597), powerIntervalFromScaled (771550532241036511/1000000000000000000:ℚ) (6834880182372,6838734012283)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1431952825499,1444956003360), powerIntervalFromScaled (437175413/1007744000:ℚ) (1660377509256,1674301964889)⟩,⟨powerIntervalFromScaled (384001266566825717/500000000000000000:ℚ) (6788812256634,6792708158131), powerIntervalFromScaled (821904098874214249/1000000000000000000:ℚ) (7499251931633,7502449396340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1840073236737,1854618041758), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2066899997724,2082111703910)⟩,⟨powerIntervalFromScaled (363610779615775717/500000000000000000:ℚ) (6266499910560,6270839667699), powerIntervalFromScaled (781092057750414249/1000000000000000000:ℚ) (6959260176801,6962998130054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2131493711133,2146873500297), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2394244021777,2410216196078)⟩,⟨powerIntervalFromScaled (347205555007375717/500000000000000000:ℚ) (5856063189633,5860706747215), powerIntervalFromScaled (751950010310814249/1000000000000000000:ℚ) (6581628243174,6585707590619)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1660377509256,1674301964889), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1906968989157,1921723361100)⟩,⟨powerIntervalFromScaled (96431979326449689/125000000000000000:ℚ) (6833649321240,6837504281224), powerIntervalFromScaled (206191726018861227/250000000000000000:ℚ) (7537610072003,7540766903921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2066899997724,2082111703910), powerIntervalFromScaled (649651937/1284873600:ℚ) (2307882602924,2323675666526)⟩,⟨powerIntervalFromScaled (91407575508624689/125000000000000000:ℚ) (6317634585324,6321933650645), powerIntervalFromScaled (196028663807161227/250000000000000000:ℚ) (6998810428977,7002510843684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2394244021777,2410216196078), powerIntervalFromScaled (927505853/1713164800:ℚ) (2673392099810,2689846426287)⟩,⟨powerIntervalFromScaled (86830441011612189/125000000000000000:ℚ) (5858939321758,5863580895236), powerIntervalFromScaled (187845063205836227/250000000000000000:ℚ) (6574312248307,6578397898841)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB4T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1906968989157,1921723361100), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2171903724099,2187384006976)⟩,⟨powerIntervalFromScaled (48169814803318091/62500000000000000:ℚ) (6824048997866,6827912760802), powerIntervalFromScaled (10293285786352117/12500000000000000:ℚ) (7520129762895,7523305147620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2307882602924,2323675666526), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2563130428366,2579411371391)⟩,⟨powerIntervalFromScaled (45719643775724341/62500000000000000:ℚ) (6320850819084,6325147304470), powerIntervalFromScaled (9792143769143367/12500000000000000:ℚ) (6989079753700,6992789434884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2673392099810,2689846426287), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2969064643624,2985881618167)⟩,⟨powerIntervalFromScaled (43179204733374341/62500000000000000:ℚ) (5812264637749,5816938150850), powerIntervalFromScaled (9335256898035867/12500000000000000:ℚ) (6515856675991,6519992254982)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2171903724099,2187384006976), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2455349042169,2471439143794)⟩,⟨powerIntervalFromScaled (765797029498611193/1000000000000000000:ℚ) (6760225613863,6764147389731), powerIntervalFromScaled (818004836489400251/1000000000000000000:ℚ) (7447106884631,7450359120724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2563130428366,2579411371391), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2832748292897,2849415985000)⟩,⟨powerIntervalFromScaled (727999345378011193/1000000000000000000:ℚ) (6276336461885,6280668439138), powerIntervalFromScaled (778882166062700251/1000000000000000000:ℚ) (6930389272258,6934154417989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2969064643624,2985881618167), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3281383072686,3298434249956)⟩,⟨powerIntervalFromScaled (683097518882411193/1000000000000000000:ℚ) (5716604921996,5721342156573), powerIntervalFromScaled (738288744536900251/1000000000000000000:ℚ) (6406926291057,6411152834195)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2455349042169,2471439143794), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2757464110796,2774036354744)⟩,⟨powerIntervalFromScaled (189177359570325363/250000000000000000:ℚ) (6642842991941,6646869129495), powerIntervalFromScaled (404204530731512091/500000000000000000:ℚ) (7319276765627,7322660976663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2832748292897,2849415985000), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3116836852353,3133782770264)⟩,⟨powerIntervalFromScaled (180183699182325363/250000000000000000:ℚ) (6184654436670,6189058037124), powerIntervalFromScaled (385334568195112091/500000000000000000:ℚ) (6823426702660,6827291035516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3281383072686,3298434249956), powerIntervalFromScaled (21332634619/34263296000:ℚ) (3610463984139,3627612281173)⟩,⟨powerIntervalFromScaled (167837961409600363/250000000000000000:ℚ) (5572958239005,5577786696899), powerIntervalFromScaled (362902829205662091/500000000000000000:ℚ) (6248605832664,6252959683890)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2757464110796,2774036354744), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3078400756608,3095316338256)⟩,⟨powerIntervalFromScaled (743470896573911359/1000000000000000000:ℚ) (6473020023018,6477191697541), powerIntervalFromScaled (794695532367650551/1000000000000000000:ℚ) (7137820430307,7141386293820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3116836852353,3133782770264), powerIntervalFromScaled (649651937/1070728000:ℚ) (3415492943534,3432601410715)⟩,⟨powerIntervalFromScaled (709742389328011359/1000000000000000000:ℚ) (6046744980068,6051252518699), powerIntervalFromScaled (758758258211950551/1000000000000000000:ℚ) (6669249989107,6673252914620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/34263296000:ℚ) (3610463984139,3627612281173), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3956419551252,3973519527914)⟩,⟨powerIntervalFromScaled (655650577608111359/1000000000000000000:ℚ) (5382764355223,5387705138490), powerIntervalFromScaled (709395545033350551/1000000000000000000:ℚ) (6042409654237,6046920385345)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB4T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB4T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3078400756608,3095316338256), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4553179285493,4569871465870)⟩,⟨powerIntervalFromScaled (306327821885698207/500000000000000000:ℚ) (4872870477224,4878062273633), powerIntervalFromScaled (403475607488210807/500000000000000000:ℚ) (7299917825292,7303321736347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3415492943534,3432601410715), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4757611662764,4774077957238)⟩,⟨powerIntervalFromScaled (296117497317298207/500000000000000000:ℚ) (4636421186608,4641703039791), powerIntervalFromScaled (386620998141910807/500000000000000000:ℚ) (6856877386506,6860710965160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3956419551252,3973519527914), powerIntervalFromScaled (6492540971/8565824000:ℚ) (5511095502468,5526389382599)⟩,⟨powerIntervalFromScaled (258501926049248207/500000000000000000:ℚ) (3798502068584,3803952379388), powerIntervalFromScaled (359574667756010807/500000000000000000:ℚ) (6164702360778,6169121282555)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4553179285493,4569871465870), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (479200633273471281/1000000000000000000:ℚ) (3398023992158,3403461305533), powerIntervalFromScaled (336186035725462769/500000000000000000:ℚ) (5585389120188,5590209898448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4757611662764,4774077957238), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (479200633273471281/1000000000000000000:ℚ) (3398023992158,3403461305533), powerIntervalFromScaled (325964416861912769/500000000000000000:ℚ) (5337991135812,5342956927515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/8565824000:ℚ) (5511095502468,5526389382599), powerIntervalFromScaled (927505853/1070728000:ℚ) (7343796316998,7354349213650)⟩,⟨powerIntervalFromScaled (379085339969271281/1000000000000000000:ℚ) (2409268018482,2414352653378), powerIntervalFromScaled (288290224876712769/500000000000000000:ℚ) (4457714069761,4463052185083)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB4T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB4T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB4T6Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10872370963368,10876621148523)⟩,⟨powerIntervalFromScaled (400278851477/10000000000000:ℚ) (88973582405,89598091490), powerIntervalFromScaled (275881437831351793/500000000000000000:ℚ) (4179035530324,4184440040736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (649651937/642436800:ℚ) (10241880418326,10243024325292)⟩,⟨powerIntervalFromScaled (258468918677/2500000000000:ℚ) (358046550126,359816842415), powerIntervalFromScaled (275881437831351793/500000000000000000:ℚ) (4179035530324,4184440040736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7343796316998,7354349213650), powerIntervalFromScaled (927505853/856582400:ℚ) (11855822152186,11865257043275)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (225678788970901793/500000000000000000:ℚ) (3112302710755,3117688418254)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10872370963368,10876621148523), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16698392947222,16738448967131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (488906840160350551/1000000000000000000:ℚ) (3499489308915,3504936221606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10241880418326,10243024325292), powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (179676013616213043/500000000000000000:ℚ) (2227507684703,2232468098522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/856582400:ℚ) (11855822152186,11865257043275), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17513765983370,17559689411052)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (571030884552450551/1000000000000000000:ℚ) (4394901335597,4400256727731)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB4T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16698392947222,16738448967131), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20113404146035,20179190350071)⟩,⟨powerIntervalFromScaled (129697719696388077/1000000000000000000:ℚ) (499361139837,501582910847), powerIntervalFromScaled (318073125730909753/500000000000000000:ℚ) (5149453788637,5154518733661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17956367067406,18005550813366)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (209391148895659753/500000000000000000:ℚ) (2788350352643,2793630267012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17513765983370,17559689411052), powerIntervalFromScaled (12057576089/8565824000:ℚ) (20785977355253,20857168920201)⟩,⟨powerIntervalFromScaled (211235023311188077/1000000000000000000:ℚ) (1021494391083,1024952094893), powerIntervalFromScaled (351972054237409753/500000000000000000:ℚ) (5974400556670,5978960764021)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20113404146035,20179190350071), powerIntervalFromScaled (37104212519/25697472000:ℚ) (21948266706171,22029039268578)⟩,⟨powerIntervalFromScaled (47235015834058827/125000000000000000:ℚ) (2398037365437,2403114930415), powerIntervalFromScaled (664696340734556177/1000000000000000000:ℚ) (5492081506483,5496958922534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17956367067406,18005550813366), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19466773033455,19527462224838)⟩,⟨powerIntervalFromScaled (20272052351196327/125000000000000000:ℚ) (693143384716,695889249793), powerIntervalFromScaled (414538636360556177/1000000000000000000:ℚ) (2746989992575,2752252513240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (20785977355253,20857168920201), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22534396959825,22620112121422)⟩,⟨powerIntervalFromScaled (55642180949283827/125000000000000000:ℚ) (3049573130018,3054942423379), powerIntervalFromScaled (723803626018956177/1000000000000000000:ℚ) (6223332085599,6227705714169)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (21948266706171,22029039268578), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23868689684551,23965921495329)⟩,⟨powerIntervalFromScaled (91570236880413547/200000000000000000:ℚ) (3178222624354,3183623562728), powerIntervalFromScaled (153004680756992027/200000000000000000:ℚ) (6750207366625,6754138167924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19466773033455,19527462224838), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21042323698690,21115602643838)⟩,⟨powerIntervalFromScaled (41940363426093547/200000000000000000:ℚ) (1010633926278,1014070923657), powerIntervalFromScaled (95998303727172027/200000000000000000:ℚ) (3406256001576,3411694259282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22534396959825,22620112121422), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24358226932040,24459773308765)⟩,⟨powerIntervalFromScaled (103292841953493547/200000000000000000:ℚ) (3792685932945,3798136519405), powerIntervalFromScaled (162881717025712027/200000000000000000:ℚ) (7399116862681,7402419028532)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB4T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23868689684551,23965921495329), powerIntervalFromScaled (78658066093/51394944000:ℚ) (24861134098756,24967161171300)⟩,⟨powerIntervalFromScaled (594272750673116793/1000000000000000000:ℚ) (4659847592593,4665121305685), powerIntervalFromScaled (15229818343842657/20000000000000000:ℚ) (6704522789183,6708494468229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21042323698690,21115602643838), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21854632629315,21934622395595)⟩,⟨powerIntervalFromScaled (311636152087016793/1000000000000000000:ℚ) (1807318404851,1811904057754), powerIntervalFromScaled (9164740792432657/20000000000000000:ℚ) (3182153467556,3187555249737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24358226932040,24459773308765), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25298541583331,25408504813202)⟩,⟨powerIntervalFromScaled (643226475422016793/1000000000000000000:ℚ) (5233766437820,5238788283493), powerIntervalFromScaled (16112505627646657/20000000000000000:ℚ) (7282324759406,7285746507609)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (24861134098756,24967161171300), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25875143983080,25990350352895)⟩,⟨powerIntervalFromScaled (317650566934225307/500000000000000000:ℚ) (5139419135752,5144489074890), powerIntervalFromScaled (808078181215458931/1000000000000000000:ℚ) (7314881529856,7318270220222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21854632629315,21934622395595), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22683351654464,22770334414668)⟩,⟨powerIntervalFromScaled (167325493462175307/500000000000000000:ℚ) (2006498736339,2011278269390), powerIntervalFromScaled (486076587392758931/1000000000000000000:ℚ) (3469804705933,3475249266978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25298541583331,25408504813202), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26257852273848,26376572212590)⟩,⟨powerIntervalFromScaled (339520941162975307/500000000000000000:ℚ) (5666873958343,5671643386369), powerIntervalFromScaled (846700367184958931/1000000000000000000:ℚ) (7833549685805,7836383426888)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25875143983080,25990350352895), powerIntervalFromScaled (81624493463/51394944000:ℚ) (26910775814884,27035550634872)⟩,⟨powerIntervalFromScaled (168969111095107193/250000000000000000:ℚ) (5628155059127,5632949104902), powerIntervalFromScaled (854242716220736307/1000000000000000000:ℚ) (7936150991552,7938868823809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22683351654464,22770334414668), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23528520780574,23622782305921)⟩,⟨powerIntervalFromScaled (89174302879707193/250000000000000000:ℚ) (2203403186953,2208345513270), powerIntervalFromScaled (512965883325636307/1000000000000000000:ℚ) (3755050738856,3760502788811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26257852273848,26376572212590), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27236205314346,27364026017687)⟩,⟨powerIntervalFromScaled (178536818364307193/250000000000000000:ℚ) (6101889185490,6106355716335), powerIntervalFromScaled (887090254502236307/1000000000000000000:ℚ) (8387908799689,8390093268369)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (26910775814884,27035550634872), powerIntervalFromScaled (20776926787/12848736000:ℚ) (27968085179560,28102822650427)⟩,⟨powerIntervalFromScaled (89498812789448093/125000000000000000:ℚ) (6125011609934,6129460725992), powerIntervalFromScaled (449987550159492407/500000000000000000:ℚ) (8567278290456,8569240892720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23528520780574,23622782305921), powerIntervalFromScaled (649651937/428291200:ℚ) (24390179425169,24492009039738)⟩,⟨powerIntervalFromScaled (47220624860573093/125000000000000000:ℚ) (2396965433993,2402042320099), powerIntervalFromScaled (269446869625042407/500000000000000000:ℚ) (4036800758378,4042228657883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27236205314346,27364026017687), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28233646333861,28370916004286)⟩,⟨powerIntervalFromScaled (93566681532723093/125000000000000000:ℚ) (6537796635794,6541913565896), powerIntervalFromScaled (463392217852442407/500000000000000000:ℚ) (8944338617101,8945816844760)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB4T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770)⟩ ![
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (27968085179560,28102822650427), powerIntervalFromScaled (167698627981/102789888000:ℚ) (28504886070657,28644754251169)⟩,⟨powerIntervalFromScaled (78900888169807287/100000000000000000:ℚ) (7063001819972,7066640605139), powerIntervalFromScaled (445259565960111971/500000000000000000:ℚ) (8435523986842,8437650107473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24390179425169,24492009039738), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24827204478396,24932927732244)⟩,⟨powerIntervalFromScaled (43121830625897287/100000000000000000:ℚ) (2910683215219,2916009304635), powerIntervalFromScaled (259668240013861971/500000000000000000:ℚ) (3823675194299,3829124160187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28233646333861,28370916004286), powerIntervalFromScaled (112228208213/68526592000:ℚ) (28739538913688,28881664925272)⟩,⟨powerIntervalFromScaled (81556499712817287/100000000000000000:ℚ) (7414537773654,7417823945366), powerIntervalFromScaled (457105099665261971/500000000000000000:ℚ) (8766844178031,8768553407781)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (167698627981/102789888000:ℚ) (28504886070657,28644754251169), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29047126800453,29192226103269)⟩,⟨powerIntervalFromScaled (50582222594393429/62500000000000000:ℚ) (7331322532335,7334694447121), powerIntervalFromScaled (456220915422776601/500000000000000000:ℚ) (8741973393863,8743714569767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24827204478396,24932927732244), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25268366435287,25378056971781)⟩,⟨powerIntervalFromScaled (27596712642762179/62500000000000000:ℚ) (3013553403408,3018912410059), powerIntervalFromScaled (265512458848376601/500000000000000000:ℚ) (3950607820629,3956046298072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (28739538913688,28881664925272), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29250220301048,29397291236101)⟩,⟨powerIntervalFromScaled (52048802863337179/62500000000000000:ℚ) (7645317992264,7648359189657), powerIntervalFromScaled (466474172064376601/500000000000000000:ℚ) (9031759482729,9033122013852)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29047126800453,29192226103269), powerIntervalFromScaled (10039120903/6046464000:ℚ) (29594814079329,29745245529458)⟩,⟨powerIntervalFromScaled (414751880938882757/500000000000000000:ℚ) (7601214954494,7604303773889), powerIntervalFromScaled (934250298308207253/1000000000000000000:ℚ) (9050259319103,9051597205864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25268366435287,25378056971781), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25713670065464,25827401959845)⟩,⟨powerIntervalFromScaled (225813862680582757/500000000000000000:ℚ) (3115036333078,3120422712998), powerIntervalFromScaled (542465941346907253/1000000000000000000:ℚ) (4076124731380,4081546895881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29250220301048,29397291236101), powerIntervalFromScaled (114083219919/68526592000:ℚ) (29765696017174,29917800962054)⟩,⟨powerIntervalFromScaled (424906555968632757/500000000000000000:ℚ) (7875841943966,7878628146835), powerIntervalFromScaled (951505841567807253/1000000000000000000:ℚ) (9296583097037,9297587559168)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (29594814079329,29745245529458), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30147954567263,30303819798096)⟩,⟨powerIntervalFromScaled (424786283226148461/500000000000000000:ℚ) (7872571114329,7875361005755), powerIntervalFromScaled (955943513558256797/1000000000000000000:ℚ) (9360270796914,9361187469946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25713670065464,25827401959845), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26163120105046,26280967861816)⟩,⟨powerIntervalFromScaled (230729082532898461/500000000000000000:ℚ) (3215028504411,3220437062817), powerIntervalFromScaled (553658319930256797/1000000000000000000:ℚ) (4200116894291,4205517322015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (29765696017174,29917800962054), powerIntervalFromScaled (28752681443/17131648000:ℚ) (30285971544512,30443200086574)⟩,⟨powerIntervalFromScaled (433330380118398461/500000000000000000:ℚ) (8106001363972,8108523014272), powerIntervalFromScaled (969881542406056797/1000000000000000000:ℚ) (9561201631297,9561837154097)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB4T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30147954567263,30303819798096), powerIntervalFromScaled (57877160907/34263296000:ℚ) (30706554874640,30867956124051)⟩,⟨powerIntervalFromScaled (869521076819491253/1000000000000000000:ℚ) (8145285941345,8147761462993), powerIntervalFromScaled (12219005949069137/12500000000000000:ℚ) (9671899622303,9672377575210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26163120105046,26280967861816), powerIntervalFromScaled (649651937/411159552:ℚ) (26616721257152,26738759807500)⟩,⟨powerIntervalFromScaled (471037630597791253/1000000000000000000:ℚ) (3313430369536,3318856254073), powerIntervalFromScaled (7057510553380387/12500000000000000:ℚ) (4322478972294,4327852633064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (30285971544512,30443200086574), powerIntervalFromScaled (927505853/548212736:ℚ) (30811052327311,30973494551898)⟩,⟨powerIntervalFromScaled (883322774544391253/1000000000000000000:ℚ) (8335690679874,8337938677246), powerIntervalFromScaled (12350928983877887/12500000000000000:ℚ) (9825504313404,9825760522222)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (30706554874640,30867956124051), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31270621563040,31437661669540)⟩,⟨powerIntervalFromScaled (13896068935508849/15625000000000000:ℚ) (8419257105807,8421403204841), powerIntervalFromScaled (499490102055475611/500000000000000000:ℚ) (9985040205724,9985062348544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26616721257152,26738759807500), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27074478192393,27200782891659)⟩,⟨powerIntervalFromScaled (7505703908183849/15625000000000000:ℚ) (3410146146319,3415584840022), powerIntervalFromScaled (287646163161425611/500000000000000000:ℚ) (4443109162350,4448451412419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (30811052327311,30973494551898), powerIntervalFromScaled (58432868739/34263296000:ℚ) (31340943772190,31508690259668)⟩,⟨powerIntervalFromScaled (28118692410614573/31250000000000000:ℚ) (8564806895646,8566772592854), powerIntervalFromScaled (503041531561875611/500000000000000000:ℚ) (10089249892270,10089382880822)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31270621563040,31437661669540), powerIntervalFromScaled (176597910091/102789888000:ℚ) (31840161146018,32012943544962)⟩,⟨powerIntervalFromScaled (909053707216233199/1000000000000000000:ℚ) (8694384871685,8696186882324), powerIntervalFromScaled (102032173551619619/100000000000000000:ℚ) (10299139097159,10299589439821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27074478192393,27200782891659), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27536395549355,27667042174526)⟩,⟨powerIntervalFromScaled (489439370151533199/1000000000000000000:ℚ) (3505083650661,3510530964673), powerIntervalFromScaled (58573159847259619/100000000000000000:ℚ) (4561909049254,4567215623882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (31340943772190,31508690259668), powerIntervalFromScaled (117793243331/68526592000:ℚ) (31875651248696,32048793071527)⟩,⟨powerIntervalFromScaled (916085928131233199/1000000000000000000:ℚ) (8793249484561,8794924682855), powerIntervalFromScaled (102390668817269619/100000000000000000:ℚ) (10352199898100,10352731480625)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (31840161146018,32012943544962), powerIntervalFromScaled (927505853/535364000:ℚ) (32415180089849,32593808809709)⟩,⟨powerIntervalFromScaled (464318057300787231/500000000000000000:ℚ) (8970571961921,8972015603422), powerIntervalFromScaled (1041544125604997071/1000000000000000000:ℚ) (10614507485909,10615446576807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27536395549355,27667042174526), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (249129777467637231/500000000000000000:ℚ) (3598154145144,3603606211215), powerIntervalFromScaled (595917512865297071/1000000000000000000:ℚ) (4678783472717,4684050478572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (31875651248696,32048793071527), powerIntervalFromScaled (927505853/535364000:ℚ) (32415180089849,32593808809709)⟩,⟨powerIntervalFromScaled (466092562434687231/500000000000000000:ℚ) (9020920290188,9022297234593), powerIntervalFromScaled (1041544125604997071/1000000000000000000:ℚ) (10614507485909,10615446576807)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB4T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB4T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB4T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB4T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB4T6Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB4T6Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (1017471559/3212184000:ℚ) (844407354693,854170933291)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10213633125044657/20000000000000000:ℚ) (3730541488003,3735994190977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (321841982500,327027211729)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10403096001242657/20000000000000000:ℚ) (3832518833899,3837967268950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (927505853/4282912000:ℚ) (372813509801,378560996890)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10403096001242657/20000000000000000:ℚ) (3832518833899,3837967268950)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (844407354693,854170933291), powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778)⟩,⟨powerIntervalFromScaled (54534906701433547/200000000000000000:ℚ) (1485686209951,1489888216163), powerIntervalFromScaled (394583240492709753/500000000000000000:ℚ) (7065071950916,7068708734158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (321841982500,327027211729), powerIntervalFromScaled (649651937/1606092000:ℚ) (1428424154454,1441411830537)⟩,⟨powerIntervalFromScaled (74852666146253547/200000000000000000:ℚ) (2364435156888,2369491101578), powerIntervalFromScaled (420711509102359753/500000000000000000:ℚ) (7762013310848,7764926691739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/4282912000:ℚ) (372813509801,378560996890), powerIntervalFromScaled (927505853/2141456000:ℚ) (1654649957002,1668553196571)⟩,⟨powerIntervalFromScaled (70309838825573547/200000000000000000:ℚ) (2156900354486,2161806677758), powerIntervalFromScaled (418162932737309753/500000000000000000:ℚ) (7693118306722,7696107464791)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB4T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2981346246793,2998175219744)⟩,⟨powerIntervalFromScaled (286011204480286957/500000000000000000:ℚ) (4406103060873,4411455468801), powerIntervalFromScaled (692891897776536511/1000000000000000000:ℚ) (5837274292832,5841930760467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1428424154454,1441411830537), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1840073236737,1854618041758)⟩,⟨powerIntervalFromScaled (343189063379586957/500000000000000000:ℚ) (5756933443373,5761644100688), powerIntervalFromScaled (794173112495836511/1000000000000000000:ℚ) (7130936543961,7134509165490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1654649957002,1668553196571), powerIntervalFromScaled (8347552677/17131648000:ℚ) (2131493711133,2146873500297)⟩,⟨powerIntervalFromScaled (328576290452636957/500000000000000000:ℚ) (5400867414725,5405797929597), powerIntervalFromScaled (771550532241036511/1000000000000000000:ℚ) (6834880182372,6838734012283)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2981346246793,2998175219744), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3273135551641,3290182383623)⟩,⟨powerIntervalFromScaled (303207245630125717/500000000000000000:ℚ) (4800207648812,4805428967846), powerIntervalFromScaled (666964756744814249/1000000000000000000:ℚ) (5519604660925,5524465612646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1840073236737,1854618041758), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2066899997724,2082111703910)⟩,⟨powerIntervalFromScaled (363610779615775717/500000000000000000:ℚ) (6266499910560,6270839667699), powerIntervalFromScaled (781092057750414249/1000000000000000000:ℚ) (6959260176801,6962998130054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8347552677/17131648000:ℚ) (2131493711133,2146873500297), powerIntervalFromScaled (17622611207/34263296000:ℚ) (2394244021777,2410216196078)⟩,⟨powerIntervalFromScaled (347205555007375717/500000000000000000:ℚ) (5856063189633,5860706747215), powerIntervalFromScaled (751950010310814249/1000000000000000000:ℚ) (6581628243174,6585707590619)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3273135551641,3290182383623), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3579542215500,3596687533759)⟩,⟨powerIntervalFromScaled (75494927168212189/125000000000000000:ℚ) (4771719803333,4776952253796), powerIntervalFromScaled (165872774959236227/250000000000000000:ℚ) (5477475908791,5482361979035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2066899997724,2082111703910), powerIntervalFromScaled (649651937/1284873600:ℚ) (2307882602924,2323675666526)⟩,⟨powerIntervalFromScaled (91407575508624689/125000000000000000:ℚ) (6317634585324,6321933650645), powerIntervalFromScaled (196028663807161227/250000000000000000:ℚ) (6998810428977,7002510843684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17622611207/34263296000:ℚ) (2394244021777,2410216196078), powerIntervalFromScaled (927505853/1713164800:ℚ) (2673392099810,2689846426287)⟩,⟨powerIntervalFromScaled (86830441011612189/125000000000000000:ℚ) (5858939321758,5863580895236), powerIntervalFromScaled (187845063205836227/250000000000000000:ℚ) (6574312248307,6578397898841)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB4T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3579542215500,3596687533759), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3900657806153,3917775418066)⟩,⟨powerIntervalFromScaled (37354868484005591/62500000000000000:ℚ) (4699077549560,4704337241125), powerIntervalFromScaled (8202569253423367/12500000000000000:ℚ) (5389450848750,5394387849794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2307882602924,2323675666526), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2563130428366,2579411371391)⟩,⟨powerIntervalFromScaled (45719643775724341/62500000000000000:ℚ) (6320850819084,6325147304470), powerIntervalFromScaled (9792143769143367/12500000000000000:ℚ) (6989079753700,6992789434884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1713164800:ℚ) (2673392099810,2689846426287), powerIntervalFromScaled (19477622913/34263296000:ℚ) (2969064643624,2985881618167)⟩,⟨powerIntervalFromScaled (43179204733374341/62500000000000000:ℚ) (5812264637749,5816938150850), powerIntervalFromScaled (9335256898035867/12500000000000000:ℚ) (6515856675991,6519992254982)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3900657806153,3917775418066), powerIntervalFromScaled (574496653/856582400:ℚ) (4236570769918,4253527862066)⟩,⟨powerIntervalFromScaled (587588157671411193/1000000000000000000:ℚ) (4583141199143,4588440911749), powerIntervalFromScaled (645129428284000251/1000000000000000000:ℚ) (5256501401568,5261511279891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2563130428366,2579411371391), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2832748292897,2849415985000)⟩,⟨powerIntervalFromScaled (727999345378011193/1000000000000000000:ℚ) (6276336461885,6280668439138), powerIntervalFromScaled (778882166062700251/1000000000000000000:ℚ) (6930389272258,6934154417989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19477622913/34263296000:ℚ) (2969064643624,2985881618167), powerIntervalFromScaled (10202564383/17131648000:ℚ) (3281383072686,3298434249956)⟩,⟨powerIntervalFromScaled (683097518882411193/1000000000000000000:ℚ) (5716604921996,5721342156573), powerIntervalFromScaled (738288744536900251/1000000000000000000:ℚ) (6406926291057,6411152834195)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4236570769918,4253527862066), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4587366654393,4604023978522)⟩,⟨powerIntervalFromScaled (143427668975875363/250000000000000000:ℚ) (4425197100561,4430544324570), powerIntervalFromScaled (315143444344062091/500000000000000000:ℚ) (5080010018173,5085108928287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2832748292897,2849415985000), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3116836852353,3133782770264)⟩,⟨powerIntervalFromScaled (180183699182325363/250000000000000000:ℚ) (6184654436670,6189058037124), powerIntervalFromScaled (385334568195112091/500000000000000000:ℚ) (6823426702660,6827291035516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/17131648000:ℚ) (3281383072686,3298434249956), powerIntervalFromScaled (21332634619/34263296000:ℚ) (3610463984139,3627612281173)⟩,⟨powerIntervalFromScaled (167837961409600363/250000000000000000:ℚ) (5572958239005,5577786696899), powerIntervalFromScaled (362902829205662091/500000000000000000:ℚ) (6248605832664,6252959683890)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4587366654393,4604023978522), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4953128307624,4969340354795)⟩,⟨powerIntervalFromScaled (556068494920011359/1000000000000000000:ℚ) (4226971894024,4232366894064), powerIntervalFromScaled (611705278007950551/1000000000000000000:ℚ) (4861783386253,4866979791624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3116836852353,3133782770264), powerIntervalFromScaled (649651937/1070728000:ℚ) (3415492943534,3432601410715)⟩,⟨powerIntervalFromScaled (709742389328011359/1000000000000000000:ℚ) (6046744980068,6051252518699), powerIntervalFromScaled (758758258211950551/1000000000000000000:ℚ) (6669249989107,6673252914620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/34263296000:ℚ) (3610463984139,3627612281173), powerIntervalFromScaled (2782517559/4282912000:ℚ) (3956419551252,3973519527914)⟩,⟨powerIntervalFromScaled (655650577608111359/1000000000000000000:ℚ) (5382764355223,5387705138490), powerIntervalFromScaled (709395545033350551/1000000000000000000:ℚ) (6042409654237,6046920385345)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB4T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB4T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4953128307624,4969340354795), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5729867870134,5744728601627)⟩,⟨powerIntervalFromScaled (247584965097848207/500000000000000000:ℚ) (3565464110331,3570914918401), powerIntervalFromScaled (601535174111497189/1000000000000000000:ℚ) (4743642753921,4748885928893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3415492943534,3432601410715), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4056877750025,4073936768396)⟩,⟨powerIntervalFromScaled (331124556759398207/500000000000000000:ℚ) (5462437980360,5467332900723), powerIntervalFromScaled (755298710520497189/1000000000000000000:ℚ) (6624679696411,6628721709560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/4282912000:ℚ) (3956419551252,3973519527914), powerIntervalFromScaled (12057576089/17131648000:ℚ) (4699383284519,4715918152972)⟩,⟨powerIntervalFromScaled (299025487530598207/500000000000000000:ℚ) (4703382080102,4708640203549), powerIntervalFromScaled (701206049748697189/1000000000000000000:ℚ) (5940334673010,5944919233155)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5729867870134,5744728601627), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6567404623520,6580260784978)⟩,⟨powerIntervalFromScaled (219150646582338609/500000000000000000:ℚ) (2981102039900,2986451232869), powerIntervalFromScaled (270902251811910807/500000000000000000:ℚ) (4068834252532,4074257522866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4056877750025,4073936768396), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4757611662764,4774077957238)⟩,⟨powerIntervalFromScaled (309459787969338609/500000000000000000:ℚ) (4946147143119,4951307542807), powerIntervalFromScaled (354551757817360807/500000000000000000:ℚ) (6038760246561,6043273661475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/17131648000:ℚ) (4699383284519,4715918152972), powerIntervalFromScaled (6492540971/8565824000:ℚ) (5511095502468,5526389382599)⟩,⟨powerIntervalFromScaled (271844216701288609/500000000000000000:ℚ) (4089610180979,4095030249108), powerIntervalFromScaled (322426481092660807/500000000000000000:ℚ) (5253196456845,5258208083900)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6567404623520,6580260784978), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (271132542385171281/1000000000000000000:ℚ) (1473374865539,1477560263279), powerIntervalFromScaled (235474768824112769/500000000000000000:ℚ) (3312521167723,3317946912190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4757611662764,4774077957238), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (479200633273471281/1000000000000000000:ℚ) (3398023992158,3403461305533), powerIntervalFromScaled (325964416861912769/500000000000000000:ℚ) (5337991135812,5342956927515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/8565824000:ℚ) (5511095502468,5526389382599), powerIntervalFromScaled (927505853/1070728000:ℚ) (7343796316998,7354349213650)⟩,⟨powerIntervalFromScaled (379085339969271281/1000000000000000000:ℚ) (2409268018482,2414352653378), powerIntervalFromScaled (288290224876712769/500000000000000000:ℚ) (4457714069761,4463052185083)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB4T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB4T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB4T6Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12884759568122,12900029227362)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (649651937/642436800:ℚ) (10241880418326,10243024325292)⟩,⟨powerIntervalFromScaled (258468918677/2500000000000:ℚ) (358046550126,359816842415), powerIntervalFromScaled (275881437831351793/500000000000000000:ℚ) (4179035530324,4184440040736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7343796316998,7354349213650), powerIntervalFromScaled (927505853/856582400:ℚ) (11855822152186,11865257043275)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (225678788970901793/500000000000000000:ℚ) (3112302710755,3117688418254)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12884759568122,12900029227362), powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (655262306497550551/1000000000000000000:ℚ) (5378087824717,5383031245962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10241880418326,10243024325292), powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (179676013616213043/500000000000000000:ℚ) (2227507684703,2232468098522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/856582400:ℚ) (11855822152186,11865257043275), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17513765983370,17559689411052)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (571030884552450551/1000000000000000000:ℚ) (4394901335597,4400256727731)⟩⟩])

private theorem secondRLChecked : secondRL.check smallRowParametersB4T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503), powerIntervalFromScaled (1041916289/755808000:ℚ) (19877495989653,19941411155327)⟩,⟨powerIntervalFromScaled (378103781140076459/1000000000000000000:ℚ) (2400120202958,2405199085001), powerIntervalFromScaled (306184165993709753/500000000000000000:ℚ) (4869517812303,4874711006377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843), powerIntervalFromScaled (649651937/513949440:ℚ) (16510762436776,16549494467697)⟩,⟨powerIntervalFromScaled (56076402714276459/1000000000000000000:ℚ) (145914338697,146830887281), powerIntervalFromScaled (136588331612209753/500000000000000000:ℚ) (1489702278064,1493909669310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17513765983370,17559689411052), powerIntervalFromScaled (927505853/685265920:ℚ) (19112570646418,19170510540587)⟩,⟨powerIntervalFromScaled (294492578959076459/1000000000000000000:ℚ) (1663329383618,1667754783439), powerIntervalFromScaled (267639135256709753/500000000000000000:ℚ) (3997124332717,4002557443604)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19877495989653,19941411155327), powerIntervalFromScaled (122414859/85658240:ℚ) (21470347734382,21547144703041)⟩,⟨powerIntervalFromScaled (447608023939488077/1000000000000000000:ℚ) (3074440012018,3079816038729), powerIntervalFromScaled (699719076832896429/1000000000000000000:ℚ) (5921860335247,5926457981377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16510762436776,16549494467697), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17956367067406,18005550813366)⟩,⟨powerIntervalFromScaled (110934668651788077/1000000000000000000:ℚ) (397042550916,398944554961), powerIntervalFromScaled (345559687865396429/1000000000000000000:ℚ) (2103195525928,2108058418660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/685265920:ℚ) (19112570646418,19170510540587), powerIntervalFromScaled (12057576089/8565824000:ℚ) (20785977355253,20857168920201)⟩,⟨powerIntervalFromScaled (371115489615988077/1000000000000000000:ℚ) (2335313019838,2340349654591), powerIntervalFromScaled (630721498548896429/1000000000000000000:ℚ) (5085150593180,5090247036964)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB4T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774)⟩ ![
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21470347734382,21547144703041), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22291339742314,22374996473508)⟩,⟨powerIntervalFromScaled (280750102491635397/500000000000000000:ℚ) (4287693305473,4293075103968), powerIntervalFromScaled (699292061227556177/1000000000000000000:ℚ) (5916558427923,5921159813827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17956367067406,18005550813366), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18703448162010,18758250983304)⟩,⟨powerIntervalFromScaled (105051069142835397/500000000000000000:ℚ) (1013466033518,1016908447178), powerIntervalFromScaled (337617512207156177/1000000000000000000:ℚ) (2032650914196,2037453660335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12057576089/8565824000:ℚ) (20785977355253,20857168920201), powerIntervalFromScaled (49157810209/34263296000:ℚ) (21650785401151,21729077519576)⟩,⟨powerIntervalFromScaled (246531583535185397/500000000000000000:ℚ) (3543227881896,3548677580785), powerIntervalFromScaled (634700165834356177/1000000000000000000:ℚ) (5132287229267,5137360700229)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22291339742314,22374996473508), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23128763100145,23219563677560)⟩,⟨powerIntervalFromScaled (74459210787546327/125000000000000000:ℚ) (4675974793307,4681242801197), powerIntervalFromScaled (184586561603088739/250000000000000000:ℚ) (6407658490286,6411884431087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18703448162010,18758250983304), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19466773033455,19527462224838)⟩,⟨powerIntervalFromScaled (29610566033746327/125000000000000000:ℚ) (1208548613989,1212337480424), powerIntervalFromScaled (92284025285038739/250000000000000000:ℚ) (2317059741602,2322083999188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49157810209/34263296000:ℚ) (21650785401151,21729077519576), powerIntervalFromScaled (25042658031/17131648000:ℚ) (22534396959825,22620112121422)⟩,⟨powerIntervalFromScaled (66452281523008827/125000000000000000:ℚ) (3957086370789,3962524149215), powerIntervalFromScaled (169600272699638739/250000000000000000:ℚ) (5659029122764,5663803570313)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23128763100145,23219563677560), powerIntervalFromScaled (12891137837/8565824000:ℚ) (23982657500167,24080889581626)⟩,⟨powerIntervalFromScaled (628941022428214197/1000000000000000000:ℚ) (5064101590155,5069208083938), powerIntervalFromScaled (155304042482932027/200000000000000000:ℚ) (6899574062350,6903368035440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19466773033455,19527462224838), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20246384247862,20313230899300)⟩,⟨powerIntervalFromScaled (262742015759214197/1000000000000000000:ℚ) (1406959651980,1411052788155), powerIntervalFromScaled (79950868836412027/200000000000000000:ℚ) (2604445322383,2609640736762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25042658031/17131648000:ℚ) (22534396959825,22620112121422), powerIntervalFromScaled (10202564383/6852659200:ℚ) (23436861305075,23530326429517)⟩,⟨powerIntervalFromScaled (569504408396214197/1000000000000000000:ℚ) (4377673767829,4383033666940), powerIntervalFromScaled (144292779440752027/200000000000000000:ℚ) (6193836617094,6198233134465)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (23982657500167,24080889581626), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24853062055628,24959016828232)⟩,⟨powerIntervalFromScaled (132258052760333547/200000000000000000:ℚ) (5450837270264,5455738976009), powerIntervalFromScaled (813800319200643001/1000000000000000000:ℚ) (7391009658607,7394320213957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20246384247862,20313230899300), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21042323698690,21115602643838)⟩,⟨powerIntervalFromScaled (57532587714233547/200000000000000000:ℚ) (1607037191944,1611394999061), powerIntervalFromScaled (429458900761243001/1000000000000000000:ℚ) (2893274566386,2898594557392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10202564383/6852659200:ℚ) (23436861305075,23530326429517), powerIntervalFromScaled (6492540971/4282912000:ℚ) (24358226932040,24459773308765)⟩,⟨powerIntervalFromScaled (121342128858493547/200000000000000000:ℚ) (4803647756674,4808867714541), powerIntervalFromScaled (763875967253943001/1000000000000000000:ℚ) (6735357085331,6739301224743)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB4T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB4T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24853062055628,24959016828232), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25294467710644,25404394114938)⟩,⟨powerIntervalFromScaled (144168771392962991/200000000000000000:ℚ) (6186027648728,6190430191176), powerIntervalFromScaled (16104284231118657/20000000000000000:ℚ) (7276873251485,7280300514072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21042323698690,21115602643838), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21446429426117,21523028736951)⟩,⟨powerIntervalFromScaled (67954004254202991/200000000000000000:ℚ) (2051694311220,2056513646331), powerIntervalFromScaled (8341553475144657/20000000000000000:ℚ) (2771712779299,2776985806961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4282912000:ℚ) (24358226932040,24459773308765), powerIntervalFromScaled (104808161389/68526592000:ℚ) (24826012674440,24931725260395)⟩,⟨powerIntervalFromScaled (134272068921202991/200000000000000000:ℚ) (5573061757735,5577890151846), powerIntervalFromScaled (15158946522032657/20000000000000000:ℚ) (6658793991966,6662806126955)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25294467710644,25404394114938), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25740015318697,25853987455264)⟩,⟨powerIntervalFromScaled (736850553282416793/1000000000000000000:ℚ) (6388621776344,6392863337229), powerIntervalFromScaled (411317355053985851/500000000000000000:ℚ) (7509035317747,7512222446432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21446429426117,21523028736951), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21854632629315,21934622395595)⟩,⟨powerIntervalFromScaled (352046724829716793/1000000000000000000:ℚ) (2161380821478,2166290677778), powerIntervalFromScaled (215349102070535851/500000000000000000:ℚ) (2905533540240,2910857841788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104808161389/68526592000:ℚ) (24826012674440,24931725260395), powerIntervalFromScaled (52867833621/34263296000:ℚ) (25298541583331,25408504813202)⟩,⟨powerIntervalFromScaled (690005049662016793/1000000000000000000:ℚ) (5801624160729,5806304877640), powerIntervalFromScaled (389043222950885851/500000000000000000:ℚ) (6920003030910,6923777915578)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694)⟩ ![
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25740015318697,25853987455264), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26189709613948,26307802012481)⟩,⟨powerIntervalFromScaled (376311302712150657/500000000000000000:ℚ) (6590268063266,6594339951584), powerIntervalFromScaled (839823347174058931/1000000000000000000:ℚ) (7740370506652,7743307790180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21854632629315,21934622395595), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22266938365647,22350389131305)⟩,⟨powerIntervalFromScaled (182042168243050657/500000000000000000:ℚ) (2270681379902,2275673226565), powerIntervalFromScaled (444082059056458931/1000000000000000000:ℚ) (3038970040663,3044336371741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52867833621/34263296000:ℚ) (25298541583331,25408504813202), powerIntervalFromScaled (21332634619/13705318400:ℚ) (25775819513029,25890118351603)⟩,⟨powerIntervalFromScaled (354237615943850657/500000000000000000:ℚ) (6030911145522,6035430321669), powerIntervalFromScaled (798054981086258931/1000000000000000000:ℚ) (7182138124411,7185660245770)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26189709613948,26307802012481), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26643555297587,26765842914317)⟩,⟨powerIntervalFromScaled (384079342693825307/500000000000000000:ℚ) (6790837680431,6794731741907), powerIntervalFromScaled (856778650571341759/1000000000000000000:ℚ) (7970743613866,7973421923119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22266938365647,22350389131305), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22683351654464,22770334414668)⟩,⟨powerIntervalFromScaled (187940780278775307/500000000000000000:ℚ) (2379450815475,2384516508403), powerIntervalFromScaled (457227800606441759/1000000000000000000:ℚ) (3171875264152,3177274824772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21332634619/13705318400:ℚ) (25775819513029,25890118351603), powerIntervalFromScaled (26897669737/17131648000:ℚ) (26257852273848,26376572212590)⟩,⟨powerIntervalFromScaled (363384837647875307/500000000000000000:ℚ) (6260787255440,6265131520322), powerIntervalFromScaled (817851580398641759/1000000000000000000:ℚ) (7445059750393,7448314125729)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB4T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247)⟩ ![
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26643555297587,26765842914317), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27101557038328,27228115253487)⟩,⟨powerIntervalFromScaled (783457492001266057/1000000000000000000:ℚ) (6990205471576,6993914081769), powerIntervalFromScaled (873499178082236307/1000000000000000000:ℚ) (8200023010422,8202433791715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22683351654464,22770334414668), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23103877477721,23194463675989)⟩,⟨powerIntervalFromScaled (387437127688966057/1000000000000000000:ℚ) (2487550507964,2492682287476), powerIntervalFromScaled (470134020332436307/1000000000000000000:ℚ) (3304108038724,3309532469525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26897669737/17131648000:ℚ) (26257852273848,26376572212590), powerIntervalFromScaled (108518184801/68526592000:ℚ) (26744645632812,26867872686486)⟩,⟨powerIntervalFromScaled (744887189627366057/1000000000000000000:ℚ) (6491121131383,6495277604361), powerIntervalFromScaled (837474921382136307/1000000000000000000:ℚ) (7708632288418,7711604462107)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27101557038328,27228115253487), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27563719472888,27694624088207)⟩,⟨powerIntervalFromScaled (199629437476307193/250000000000000000:ℚ) (7188249792123,7191765849376), powerIntervalFromScaled (55623969768819773/62500000000000000:ℚ) (8428080492264,8430215760495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23103877477721,23194463675989), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23528520780574,23622782305921)⟩,⟨powerIntervalFromScaled (99687448461132193/250000000000000000:ℚ) (2594847903404,2600038391017), powerIntervalFromScaled (30174958629532273/62500000000000000:ℚ) (3435532648029,3440974025886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (108518184801/68526592000:ℚ) (26744645632812,26867872686486), powerIntervalFromScaled (54722845327/34263296000:ℚ) (27236205314346,27364026017687)⟩,⟨powerIntervalFromScaled (190706652338407193/250000000000000000:ℚ) (6721785273159,6725741560023), powerIntervalFromScaled (53557731828069773/62500000000000000:ℚ) (7972723804363,7975399844463)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129)⟩ ![
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27563719472888,27694624088207), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28030047206455,28165374442701)⟩,⟨powerIntervalFromScaled (813338208587712799/1000000000000000000:ℚ) (7384852361608,7388169279862), powerIntervalFromScaled (453115139773192407/500000000000000000:ℚ) (8654791141977,8656643473633)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23528520780574,23622782305921), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23957286471961,24055295656097)⟩,⟨powerIntervalFromScaled (409818339356312799/1000000000000000000:ℚ) (2701216090371,2706458284817), powerIntervalFromScaled (247611200442992407/500000000000000000:ℚ) (3566018487339,3571469320432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54722845327/34263296000:ℚ) (27236205314346,27364026017687), powerIntervalFromScaled (6492540971/4030976000:ℚ) (27732537000951,27865038405388)⟩,⟨powerIntervalFromScaled (780586792733512799/1000000000000000000:ℚ) (6952655823388,6956400012709), powerIntervalFromScaled (438098337907542407/500000000000000000:ℚ) (8237205854528,8239572349197)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28030047206455,28165374442701), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28500544813155,28640371307692)⟩,⟨powerIntervalFromScaled (103489705184085593/125000000000000000:ℚ) (7579898128185,7583009829670), powerIntervalFromScaled (230559527207875489/250000000000000000:ℚ) (8880033201428,8881595727483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23957286471961,24055295656097), powerIntervalFromScaled (649651937/428291200:ℚ) (24390179425169,24492009039738)⟩,⟨powerIntervalFromScaled (52580196002910593/125000000000000000:ℚ) (2806533427595,2811820700181), powerIntervalFromScaled (126850470509025489/250000000000000000:ℚ) (3695439757890,3700892980298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6492540971/4030976000:ℚ) (27732537000951,27865038405388), powerIntervalFromScaled (2782517559/1713164800:ℚ) (28233646333861,28370916004286)⟩,⟨powerIntervalFromScaled (99770827615285593/125000000000000000:ℚ) (7183612371230,7187133030519), powerIntervalFromScaled (223823144622725489/250000000000000000:ℚ) (8501953306954,8503997360691)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB4T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB4T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770)⟩ ![
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28500544813155,28640371307692), powerIntervalFromScaled (84492998329/51394944000:ℚ) (28975216836496,29119619640884)⟩,⟨powerIntervalFromScaled (84225484505757287/100000000000000000:ℚ) (7773275144022,7776176051840), powerIntervalFromScaled (469002835445861971/500000000000000000:ℚ) (9103687954285,9104954352977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24390179425169,24492009039738), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24827204478396,24932927732244)⟩,⟨powerIntervalFromScaled (43121830625897287/100000000000000000:ℚ) (2910683215219,2916009304635), powerIntervalFromScaled (259668240013861971/500000000000000000:ℚ) (3823675194299,3829124160187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/1713164800:ℚ) (28233646333861,28370916004286), powerIntervalFromScaled (112228208213/68526592000:ℚ) (28739538913688,28881664925272)⟩,⟨powerIntervalFromScaled (81556499712817287/100000000000000000:ℚ) (7414537773654,7417823945366), powerIntervalFromScaled (457105099665261971/500000000000000000:ℚ) (8766844178031,8768553407781)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (28975216836496,29119619640884), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29454067789808,29603124367438)⟩,⟨powerIntervalFromScaled (53521789880887179/62500000000000000:ℚ) (7964874450467,7967559481070), powerIntervalFromScaled (476765828631226601/500000000000000000:ℚ) (9325639617429,9326604106942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24827204478396,24932927732244), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25268366435287,25378056971781)⟩,⟨powerIntervalFromScaled (27596712642762179/62500000000000000:ℚ) (3013553403408,3018912410059), powerIntervalFromScaled (265512458848376601/500000000000000000:ℚ) (3950607820629,3956046298072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112228208213/68526592000:ℚ) (28739538913688,28881664925272), powerIntervalFromScaled (56577857033/34263296000:ℚ) (29250220301048,29397291236101)⟩,⟨powerIntervalFromScaled (52048802863337179/62500000000000000:ℚ) (7645317992264,7648359189657), powerIntervalFromScaled (466474172064376601/500000000000000000:ℚ) (9031759482729,9033122013852)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29454067789808,29603124367438), powerIntervalFromScaled (85792302203/51394944000:ℚ) (29937102156676,30090890380428)⟩,⟨powerIntervalFromScaled (435098930406632757/500000000000000000:ℚ) (8154589972064,8157054527645), powerIntervalFromScaled (968814783405207253/1000000000000000000:ℚ) (9545775240442,9546432571494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25268366435287,25378056971781), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25713670065464,25827401959845)⟩,⟨powerIntervalFromScaled (225813862680582757/500000000000000000:ℚ) (3115036333078,3120422712998), powerIntervalFromScaled (542465941346907253/1000000000000000000:ℚ) (4076124731380,4081546895881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56577857033/34263296000:ℚ) (29250220301048,29397291236101), powerIntervalFromScaled (114083219919/68526592000:ℚ) (29765696017174,29917800962054)⟩,⟨powerIntervalFromScaled (424906555968632757/500000000000000000:ℚ) (7875841943966,7878628146835), powerIntervalFromScaled (951505841567807253/1000000000000000000:ℚ) (9296583097037,9297587559168)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (29937102156676,30090890380428), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30424324391360,30582922541296)⟩,⟨powerIntervalFromScaled (441900687093498461/500000000000000000:ℚ) (8342318418561,8344558379362), powerIntervalFromScaled (983853787878256797/1000000000000000000:ℚ) (9763984612416,9764330060762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25713670065464,25827401959845), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26163120105046,26280967861816)⟩,⟨powerIntervalFromScaled (230729082532898461/500000000000000000:ℚ) (3215028504411,3220437062817), powerIntervalFromScaled (553658319930256797/1000000000000000000:ℚ) (4200116894291,4205517322015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114083219919/68526592000:ℚ) (29765696017174,29917800962054), powerIntervalFromScaled (28752681443/17131648000:ℚ) (30285971544512,30443200086574)⟩,⟨powerIntervalFromScaled (433330380118398461/500000000000000000:ℚ) (8106001363972,8108523014272), powerIntervalFromScaled (969881542406056797/1000000000000000000:ℚ) (9561201631297,9561837154097)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB4T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30424324391360,30582922541296), powerIntervalFromScaled (29030535359/17131648000:ℚ) (30915738919205,31079225680293)⟩,⟨powerIntervalFromScaled (897158059229191253/1000000000000000000:ℚ) (8527959194199,8529970910738), powerIntervalFromScaled (12483092894371637/12500000000000000:ℚ) (9980160175461,9980189534314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26163120105046,26280967861816), powerIntervalFromScaled (649651937/411159552:ℚ) (26616721257152,26738759807500)⟩,⟨powerIntervalFromScaled (471037630597791253/1000000000000000000:ℚ) (3313430369536,3318856254073), powerIntervalFromScaled (7057510553380387/12500000000000000:ℚ) (4322478972294,4327852633064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28752681443/17131648000:ℚ) (30285971544512,30443200086574), powerIntervalFromScaled (927505853/548212736:ℚ) (30811052327311,30973494551898)⟩,⟨powerIntervalFromScaled (883322774544391253/1000000000000000000:ℚ) (8335690679874,8337938677246), powerIntervalFromScaled (12350928983877887/12500000000000000:ℚ) (9825504313404,9825760522222)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (30915738919205,31079225680293), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31411350137045,31579804596910)⟩,⟨powerIntervalFromScaled (28445838010283323/31250000000000000:ℚ) (8711414313598,8713194598834), powerIntervalFromScaled (506597248423975611/500000000000000000:ℚ) (10193906516641,10194196944262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26616721257152,26738759807500), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27074478192393,27200782891659)⟩,⟨powerIntervalFromScaled (7505703908183849/15625000000000000:ℚ) (3410146146319,3415584840022), powerIntervalFromScaled (287646163161425611/500000000000000000:ℚ) (4443109162350,4448451412419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/548212736:ℚ) (30811052327311,30973494551898), powerIntervalFromScaled (58432868739/34263296000:ℚ) (31340943772190,31508690259668)⟩,⟨powerIntervalFromScaled (28118692410614573/31250000000000000:ℚ) (8564806895646,8566772592854), powerIntervalFromScaled (503041531561875611/500000000000000000:ℚ) (10089249892270,10089382880822)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31411350137045,31579804596910), powerIntervalFromScaled (88390909951/51394944000:ℚ) (31911162413597,32084664060304)⟩,⟨powerIntervalFromScaled (923126564616733199/1000000000000000000:ℚ) (8892588323675,8894134445100), powerIntervalFromScaled (102749378705039619/100000000000000000:ℚ) (10405379022267,10405992431239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27074478192393,27200782891659), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27536395549355,27667042174526)⟩,⟨powerIntervalFromScaled (489439370151533199/1000000000000000000:ℚ) (3505083650661,3510530964673), powerIntervalFromScaled (58573159847259619/100000000000000000:ℚ) (4561909049254,4567215623882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58432868739/34263296000:ℚ) (31340943772190,31508690259668), powerIntervalFromScaled (117793243331/68526592000:ℚ) (31875651248696,32048793071527)⟩,⟨powerIntervalFromScaled (916085928131233199/1000000000000000000:ℚ) (8793249484561,8794924682855), powerIntervalFromScaled (102390668817269619/100000000000000000:ℚ) (10352199898100,10352731480625)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (31911162413597,32084664060304), powerIntervalFromScaled (927505853/535364000:ℚ) (32415180089849,32593808809709)⟩,⟨powerIntervalFromScaled (467868120679737231/500000000000000000:ℚ) (9071388231078,9072697902757), powerIntervalFromScaled (1041544125604997071/1000000000000000000:ℚ) (10614507485909,10615446576807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27536395549355,27667042174526), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (249129777467637231/500000000000000000:ℚ) (3598154145144,3603606211215), powerIntervalFromScaled (595917512865297071/1000000000000000000:ℚ) (4678783472717,4684050478572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117793243331/68526592000:ℚ) (31875651248696,32048793071527), powerIntervalFromScaled (927505853/535364000:ℚ) (32415180089849,32593808809709)⟩,⟨powerIntervalFromScaled (466092562434687231/500000000000000000:ℚ) (9020920290188,9022297234593), powerIntervalFromScaled (1041544125604997071/1000000000000000000:ℚ) (10614507485909,10615446576807)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB4T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB4T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB4T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB4T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB4T6Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB4T6Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB4T6Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB4T6Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB4T6Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB4T6Pack4Fast.wy smallRowParametersB4T6Pack4Fast.wz smallRowParametersB4T6Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((157/50:ℚ)):ℝ)≤p → p≤(((63/20:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6204660273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3324364273129/8000000000000:ℚ)):ℝ)*|v|^p+(((208669/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((157/50:ℚ)):ℝ)≤p → p≤(((63/20:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5755441273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4880785273129/8000000000000:ℚ)):ℝ)*|v|^p+(((74997/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((157/50:ℚ)):ℝ)≤p → p≤(((63/20:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(927505853/1070728000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5996395273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5593683273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-569/10000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB4T4Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB4T5Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB4T6Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
