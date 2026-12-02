-- Prove2me | solution 1 for Hlawka310.small_row_band_8_packet_14_15_16
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:47:40.101826+00:00
-- url     : https://prove2.me/submissions/f017d23d-a24f-42fe-b116-3703d87a138c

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

def smallRowParametersB8T14Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)],![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(6744637273129/8000000000000:ℚ),(3299237273129/8000000000000:ℚ),(70307/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (559686231/2141456000:ℚ) (529353359349,536504438021)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (920780911050002759/1000000000000000000:ℚ) (8865724801221,8867257580472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1070728000:ℚ) (211099578811,214851361151), powerIntervalFromScaled (409375663/1284873600:ℚ) (816851171972,826247808014)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (902040259647502759/1000000000000000000:ℚ) (8603741491864,8605599621392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (232871063/803046000:ℚ) (664662955422,672942137495)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (920780911050002759/1000000000000000000:ℚ) (8865724801221,8867257580472)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB8T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (559686231/2141456000:ℚ) (529353359349,536504438021), powerIntervalFromScaled (663312269/2055797760:ℚ) (839721814559,849274450797)⟩,⟨powerIntervalFromScaled (99238589931049271/125000000000000000:ℚ) (7141571191664,7145024291043), powerIntervalFromScaled (445141073229815701/500000000000000000:ℚ) (8440636869709,8442691797482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (409375663/1284873600:ℚ) (816851171972,826247808014), powerIntervalFromScaled (6508454567/17131648000:ℚ) (1200871201088,1212549962396)⟩,⟨powerIntervalFromScaled (94697646036061771/125000000000000000:ℚ) (6669932681158,6673812442927), powerIntervalFromScaled (430766182598665701/500000000000000000:ℚ) (8045993351334,8048505569966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (664662955422,672942137495), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1034246746945,1045017580251)⟩,⟨powerIntervalFromScaled (96791800812874271/125000000000000000:ℚ) (6886179731799,6889869611254), powerIntervalFromScaled (438375593426165701/500000000000000000:ℚ) (8254159542637,8256433925747)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (663312269/2055797760:ℚ) (839721814559,849274450797), powerIntervalFromScaled (12105316877/34263296000:ℚ) (1024334931110,1035048052904)⟩,⟨powerIntervalFromScaled (167636272303847449/200000000000000000:ℚ) (7729865618609,7732724179608), powerIntervalFromScaled (55430080685167401/62500000000000000:ℚ) (8393644707862,8395755500311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6508454567/17131648000:ℚ) (1200871201088,1212549962396), powerIntervalFromScaled (42201064583/102789888000:ℚ) (1423268706377,1435995802447)⟩,⟨powerIntervalFromScaled (159617317312987449/200000000000000000:ℚ) (7196458485198,7199858970329), powerIntervalFromScaled (53172897019361151/62500000000000000:ℚ) (7899747272248,7902421972651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1034246746945,1045017580251), powerIntervalFromScaled (497627963/1284873600:ℚ) (1252613741438,1264552102479)⟩,⟨powerIntervalFromScaled (163046191312347449/200000000000000000:ℚ) (7423072785040,7426249732317), powerIntervalFromScaled (54214299857754901/62500000000000000:ℚ) (8126447490772,8128868693377)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (12105316877/34263296000:ℚ) (1024334931110,1035048052904), powerIntervalFromScaled (9866571953/25697472000:ℚ) (1229034828126,1240856131803)⟩,⟨powerIntervalFromScaled (211337178690996751/250000000000000000:ℚ) (7826473598644,7829228251472), powerIntervalFromScaled (436346495329061/488281250000000:ℚ) (8487082763143,8489082106935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42201064583/102789888000:ℚ) (1423268706377,1435995802447), powerIntervalFromScaled (11337850441/25697472000:ℚ) (1666334959720,1680025612368)⟩,⟨powerIntervalFromScaled (200357941676871751/250000000000000000:ℚ) (7240501388928,7243859220605), powerIntervalFromScaled (26679507653350529/31250000000000000:ℚ) (7940114678447,7942744914991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1252613741438,1264552102479), powerIntervalFromScaled (674132563/1606092000:ℚ) (1493877554261,1506902845995)⟩,⟨powerIntervalFromScaled (204686010836196751/250000000000000000:ℚ) (7469780783991,7472910413709), powerIntervalFromScaled (3401600552348113/3906250000000000:ℚ) (8172692328016,8175060697044)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB8T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (9866571953/25697472000:ℚ) (1229034828126,1240856131803), powerIntervalFromScaled (42616624993/102789888000:ℚ) (1454141823464,1467001233567)⟩,⟨powerIntervalFromScaled (169614736775458207/200000000000000000:ℚ) (7863302029968,7866016619946), powerIntervalFromScaled (896003460655657037/1000000000000000000:ℚ) (8519878407195,8521838283204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11337850441/25697472000:ℚ) (1666334959720,1680025612368), powerIntervalFromScaled (3233449263/6852659200:ℚ) (1930354836269,1944908072222)⟩,⟨powerIntervalFromScaled (160056600002358207/200000000000000000:ℚ) (7225367110759,7228739642722), powerIntervalFromScaled (852273447496257037/1000000000000000000:ℚ) (7920168909704,7922821152982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1493877554261,1506902845995), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1758391088591,1772402832515)⟩,⟨powerIntervalFromScaled (163506704796498207/200000000000000000:ℚ) (7453676006330,7456821998456), powerIntervalFromScaled (869519188042157037/1000000000000000000:ℚ) (8155030291577,8157418883456)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (42616624993/102789888000:ℚ) (1454141823464,1467001233567), powerIntervalFromScaled (7627827029/17131648000:ℚ) (1699956112710,1713766671096)⟩,⟨powerIntervalFromScaled (846362422369833409/1000000000000000000:ℚ) (7840167681897,7842907466941), powerIntervalFromScaled (893985866460116351/1000000000000000000:ℚ) (8491907683031,8493901231679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3233449263/6852659200:ℚ) (1930354836269,1944908072222), powerIntervalFromScaled (25826038063/51394944000:ℚ) (2215597585391,2230896947630)⟩,⟨powerIntervalFromScaled (794649394716433409/1000000000000000000:ℚ) (7151292272891,7154736097733), powerIntervalFromScaled (846364565179616351/1000000000000000000:ℚ) (7840196636891,7842936390462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1758391088591,1772402832515), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2046485767029,2061364570645)⟩,⟨powerIntervalFromScaled (811602632414933409/1000000000000000000:ℚ) (7374929485434,7378154763051), powerIntervalFromScaled (863560939947416351/1000000000000000000:ℚ) (8073643921518,8076124989213)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (7627827029/17131648000:ℚ) (1699956112710,1713766671096), powerIntervalFromScaled (9783459871/20557977600:ℚ) (1966760394162,1981419046073)⟩,⟨powerIntervalFromScaled (420112601615820491/500000000000000000:ℚ) (7757375869005,7760205016369), powerIntervalFromScaled (887596914051127123/1000000000000000000:ℚ) (8403526151870,8405625228435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25826038063/51394944000:ℚ) (2215597585391,2230896947630), powerIntervalFromScaled (3223671371/6046464000:ℚ) (2522318626355,2538232812642)⟩,⟨powerIntervalFromScaled (392271913287370491/500000000000000000:ℚ) (7019019997337,7022588381694), powerIntervalFromScaled (836032766783027123/1000000000000000000:ℚ) (7700978545024,7703867840576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2046485767029,2061364570645), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2358474252600,2374082667771)⟩,⟨powerIntervalFromScaled (400479420530920491/500000000000000000:ℚ) (7234269685299,7237633575480), powerIntervalFromScaled (852943948619227123/1000000000000000000:ℚ) (7929259748727,7931901970748)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (9783459871/20557977600:ℚ) (1966760394162,1981419046073), powerIntervalFromScaled (6508454567/12848736000:ℚ) (2254821997337,2270210292397)⟩,⟨powerIntervalFromScaled (51854789874264127/62500000000000000:ℚ) (7615722157658,7618701253666), powerIntervalFromScaled (876853998921885881/1000000000000000000:ℚ) (8255571504298,8257844248276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3223671371/6046464000:ℚ) (2522318626355,2538232812642), powerIntervalFromScaled (2414697937/4282912000:ℚ) (2850761042498,2867144482365)⟩,⟨powerIntervalFromScaled (48123951186964127/62500000000000000:ℚ) (6829807196921,6833547527420), powerIntervalFromScaled (821298175702585881/1000000000000000000:ℚ) (7503796857414,7506891763327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2358474252600,2374082667771), powerIntervalFromScaled (882523/1606092:ℚ) (2694652669069,2710835959806)⟩,⟨powerIntervalFromScaled (49100879452957877/62500000000000000:ℚ) (7032991682777,7036547077880), powerIntervalFromScaled (837682613078085881/1000000000000000000:ℚ) (7723157096722,7726022809114)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB8T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (6508454567/12848736000:ℚ) (2254821997337,2270210292397), powerIntervalFromScaled (1077816421/1713164800:ℚ) (3624540703066,3641375992953)⟩,⟨powerIntervalFromScaled (708636394152231759/1000000000000000000:ℚ) (6050766003730,6055132625765), powerIntervalFromScaled (890338567201674121/1000000000000000000:ℚ) (8441417172724,8443471169694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/4282912000:ℚ) (2850761042498,2867144482365), powerIntervalFromScaled (17638524803/25697472000:ℚ) (4386239790248,4402776621616)⟩,⟨powerIntervalFromScaled (632496331285931759/1000000000000000000:ℚ) (5126255137794,5131176101047), powerIntervalFromScaled (830744662685574121/1000000000000000000:ℚ) (7630026975358,7632991099286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2694652669069,2710835959806), powerIntervalFromScaled (1090913437/1606092000:ℚ) (4286704236330,4303316824065)⟩,⟨powerIntervalFromScaled (642442311041031759/1000000000000000000:ℚ) (5244265333217,5249128030684), powerIntervalFromScaled (846355500028474121/1000000000000000000:ℚ) (7840074143096,7842814029812)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1077816421/1713164800:ℚ) (3624540703066,3641375992953), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5352746157913,5368043474920)⟩,⟨powerIntervalFromScaled (1130404339112847/1953125000000000:ℚ) (4503607723576,4508769284951), powerIntervalFromScaled (382617964846812769/500000000000000000:ℚ) (6768469388450,6772263855201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17638524803/25697472000:ℚ) (4386239790248,4402776621616), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (344533010487712769/500000000000000000:ℚ) (5808561031896,5813093849407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/1606092000:ℚ) (4286704236330,4303316824065), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (349509788183612769/500000000000000000:ℚ) (5931358479549,5935808810388)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T14Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5352746157913,5368043474920), powerIntervalFromScaled (1595946611/1284873600:ℚ) (16042215185457,16077033513239)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (105158652460075729/125000000000000000:ℚ) (7771440256425,7774254312221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17698183461991,17744590456872)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (93490281421613229/125000000000000000:ℚ) (6546247818485,6550231684043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (93490281421613229/125000000000000000:ℚ) (6546247818485,6550231684043)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB8T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (16042215185457,16077033513239), powerIntervalFromScaled (11689756467/8565824000:ℚ) (19696051474318,19757388229815)⟩,⟨powerIntervalFromScaled (35880829038558537/500000000000000000:ℚ) (214324833165,215510747153), powerIntervalFromScaled (600913946513902759/1000000000000000000:ℚ) (4757184863538,4762262455331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17698183461991,17744590456872), powerIntervalFromScaled (36540547889/25697472000:ℚ) (21542125134815,21618093498740)⟩,⟨powerIntervalFromScaled (118679242865258537/500000000000000000:ℚ) (1227137381373,1230839592955), powerIntervalFromScaled (786984473406402759/1000000000000000000:ℚ) (7050894574133,7054433267013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22741500694215,22827371409908)⟩,⟨powerIntervalFromScaled (161733600507058537/500000000000000000:ℚ) (1927443879048,1932005894811), powerIntervalFromScaled (907912264523202759/1000000000000000000:ℚ) (8685562654517,8687320384940)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (11689756467/8565824000:ℚ) (19696051474318,19757388229815), powerIntervalFromScaled (19109803291/12848736000:ℚ) (23758710596344,23853209665055)⟩,⟨powerIntervalFromScaled (119800347957160057/500000000000000000:ℚ) (1244083635472,1247812398741), powerIntervalFromScaled (854759075315497333/1000000000000000000:ℚ) (7953886184770,7956501184868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36540547889/25697472000:ℚ) (21542125134815,21618093498740), powerIntervalFromScaled (3969088507/2569747200:ℚ) (25797928362799,25910323554761)⟩,⟨powerIntervalFromScaled (212104030982010057/500000000000000000:ℚ) (2862487238304,2867633394819), powerIntervalFromScaled (1060470464286097333/1000000000000000000:ℚ) (10892856019659,10894195694799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22741500694215,22827371409908), powerIntervalFromScaled (79676453/50190375:ℚ) (27387148864129,27514011720655)⟩,⟨powerIntervalFromScaled (272072808952010057/500000000000000000:ℚ) (4116077535948,4121327396074), powerIntervalFromScaled (1220839280875497333/1000000000000000000:ℚ) (13372991949315,13378582383812)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (19109803291/12848736000:ℚ) (23758710596344,23853209665055), powerIntervalFromScaled (5305970023/3426329600:ℚ) (25945361460968,26059080173680)⟩,⟨powerIntervalFromScaled (33189991070048183/62500000000000000:ℚ) (3972268902274,3977538452175), powerIntervalFromScaled (877633826529501391/1000000000000000000:ℚ) (8266283679139,8268543976187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3969088507/2569747200:ℚ) (25797928362799,25910323554761), powerIntervalFromScaled (82532107321/51394944000:ℚ) (28082226041480,28215552328989)⟩,⟨powerIntervalFromScaled (45935102110391933/62500000000000000:ℚ) (6381432599019,6385549965197), powerIntervalFromScaled (1093281042060401391/1000000000000000000:ℚ) (11387216523324,11389343883861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (27387148864129,27514011720655), powerIntervalFromScaled (5307683429/3212184000:ℚ) (29886015844033,30036482237187)⟩,⟨powerIntervalFromScaled (55867730243704433/62500000000000000:ℚ) (8490491854582,8492487104170), powerIntervalFromScaled (1275374032880201391/1000000000000000000:ℚ) (14251937325344,14259200358498)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (5305970023/3426329600:ℚ) (25945361460968,26059080173680), powerIntervalFromScaled (41369943763/25697472000:ℚ) (28236578647070,28371351117638)⟩,⟨powerIntervalFromScaled (623963165199093181/1000000000000000000:ℚ) (5025683898380,5030651443091), powerIntervalFromScaled (496895715906139859/500000000000000000:ℚ) (9909563755917,9909693026558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82532107321/51394944000:ℚ) (28082226041480,28215552328989), powerIntervalFromScaled (14280407417/8565824000:ℚ) (30471775744080,30627918163130)⟩,⟨powerIntervalFromScaled (837649623250293181/1000000000000000000:ℚ) (7722713424622,7725579609681), powerIntervalFromScaled (609724068180739859/500000000000000000:ℚ) (13350801000046,13356350260917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (29886015844033,30036482237187), powerIntervalFromScaled (2758036933/1606092000:ℚ) (32503389777367,32679616582891)⟩,⟨powerIntervalFromScaled (1018028603505593181/1000000000000000000:ℚ) (10263685847768,10264069985699), powerIntervalFromScaled (712308989168789859/500000000000000000:ℚ) (16744814779461,16757232040502)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (41369943763/25697472000:ℚ) (28236578647070,28371351117638), powerIntervalFromScaled (56210037411/34263296000:ℚ) (29421629684793,29567633904324)⟩,⟨powerIntervalFromScaled (786074680290156541/1000000000000000000:ℚ) (7039007468069,7042557258124), powerIntervalFromScaled (246828792948782311/250000000000000000:ℚ) (9815504006625,9815766471712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14280407417/8565824000:ℚ) (30471775744080,30627918163130), powerIntervalFromScaled (34903045237/20557977600:ℚ) (31706243522455,31874517565024)⟩,⟨powerIntervalFromScaled (1009594389991156541/1000000000000000000:ℚ) (10140059500754,10140262309415), powerIntervalFromScaled (304500884466282311/250000000000000000:ℚ) (13327769606690,13333276190750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (32503389777367,32679616582891), powerIntervalFromScaled (11240538169/6424368000:ℚ) (33856775513262,34046710732608)⟩,⟨powerIntervalFromScaled (1212755793319856541/1000000000000000000:ℚ) (13244209221483,13249561451576), powerIntervalFromScaled (358805713655882311/250000000000000000:ℚ) (16926688766932,16939504041563)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (56210037411/34263296000:ℚ) (29421629684793,29567633904324), powerIntervalFromScaled (85890224707/51394944000:ℚ) (30633095513650,30790810327109)⟩,⟨powerIntervalFromScaled (83478649494512663/100000000000000000:ℚ) (7684238467302,7687145502452), powerIntervalFromScaled (1042393107088653797/1000000000000000000:ℚ) (10623438465520,10624362379787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34903045237/20557977600:ℚ) (31706243522455,31874517565024), powerIntervalFromScaled (88832781683/51394944000:ℚ) (32967289709802,33148186471662)⟩,⟨powerIntervalFromScaled (106324787871132663/100000000000000000:ℚ) (10934436540844,10935841243291), powerIntervalFromScaled (1278130721543953797/1000000000000000000:ℚ) (14296830963747,14304181566290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (33856775513262,34046710732608), powerIntervalFromScaled (5724464303/3212184000:ℚ) (35240095170988,35444301079301)⟩,⟨powerIntervalFromScaled (127830107779202663/100000000000000000:ℚ) (14299606726594,14306962750206), powerIntervalFromScaled (1507742182307853797/1000000000000000000:ℚ) (18186745027040,18202393578571)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (85890224707/51394944000:ℚ) (30633095513650,30790810327109), powerIntervalFromScaled (34986157319/20557977600:ℚ) (31871064291317,32040975136938)⟩,⟨powerIntervalFromScaled (220834916335029879/250000000000000000:ℚ) (8344795207756,8346963672881), powerIntervalFromScaled (548676555667598209/500000000000000000:ℚ) (11449048964618,11451277048473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88832781683/51394944000:ℚ) (32967289709802,33148186471662), powerIntervalFromScaled (60271966849/34263296000:ℚ) (34255000040094,34449017060353)⟩,⟨powerIntervalFromScaled (279189771238829879/250000000000000000:ℚ) (11745156463108,11747873519863), powerIntervalFromScaled (669078651838348209/500000000000000000:ℚ) (15285265945074,15294594958399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (35240095170988,35444301079301), powerIntervalFromScaled (11657319043/6424368000:ℚ) (36653447895377,36872494251376)⟩,⟨powerIntervalFromScaled (336009907768479879/250000000000000000:ℚ) (15383236798674,15392767023826), powerIntervalFromScaled (790252511389498209/500000000000000000:ℚ) (19479161348894,19497846685691)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (34986157319/20557977600:ℚ) (31871064291317,32040975136938), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (465863214565737231/500000000000000000:ℚ) (9019875261956,9021211395943), powerIntervalFromScaled (1152186314853371391/1000000000000000000:ℚ) (12291794060711,12295441854382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60271966849/34263296000:ℚ) (34255000040094,34449017060353), powerIntervalFromScaled (5748944929/3212184000:ℚ) (35569459009537,35777100193725)⟩,⟨powerIntervalFromScaled (585060002004587231/500000000000000000:ℚ) (12571463523052,12575601140381), powerIntervalFromScaled (1398074165486271391/1000000000000000000:ℚ) (16292298618097,16303738012190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (36653447895377,36872494251376), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (704982394768737231/500000000000000000:ℚ) (16494528143293,16506402337246), powerIntervalFromScaled (1653503677756771391/1000000000000000000:ℚ) (20803363190339,20825288225145)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T14Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T14Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (5357254913/12848736000:ℚ) (1472242579383,1485178162650)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (487468587992301391/1000000000000000000:ℚ) (3505927170913,3511207654456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1070728000:ℚ) (211099578811,214851361151), powerIntervalFromScaled (120138137/321218400:ℚ) (1160401409977,1171870017902)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (505995851280401391/1000000000000000000:ℚ) (3701984111932,3707270214134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (461763727/1070728000:ℚ) (1585192592513,1598580929523)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (487468587992301391/1000000000000000000:ℚ) (3505927170913,3511207654456)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (5357254913/12848736000:ℚ) (1472242579383,1485178162650), powerIntervalFromScaled (772306339/1511616000:ℚ) (2297642105801,2313123922701)⟩,⟨powerIntervalFromScaled (147031578106210057/500000000000000000:ℚ) (1677281796567,1681587357343), powerIntervalFromScaled (577593850871697333/1000000000000000000:ℚ) (4490297461614,4495462874215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1160401409977,1171870017902), powerIntervalFromScaled (1017471559/2141456000:ℚ) (1959840550083,1974479404188)⟩,⟨powerIntervalFromScaled (163963804031860057/500000000000000000:ℚ) (1966336265933,1970933796508), powerIntervalFromScaled (608777967812297333/1000000000000000000:ℚ) (4848270857931,4853313495455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1585192592513,1598580929523), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2514396308795,2530296856662)⟩,⟨powerIntervalFromScaled (136172931408160057/500000000000000000:ℚ) (1499691310652,1503782638507), powerIntervalFromScaled (566298849558697333/1000000000000000000:ℚ) (4362785699232,4367985111448)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (772306339/1511616000:ℚ) (2297642105801,2313123922701), powerIntervalFromScaled (28673113463/51394944000:ℚ) (2785827741511,2802132803394)⟩,⟨powerIntervalFromScaled (221353429596008537/500000000000000000:ℚ) (3046381265277,3051585185495), powerIntervalFromScaled (57806716667323311/100000000000000000:ℚ) (4495665996588,4500829862648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/2141456000:ℚ) (1959840550083,1974479404188), powerIntervalFromScaled (6754481291/12848736000:ℚ) (2445694449477,2461471898227)⟩,⟨powerIntervalFromScaled (238386474854358537/500000000000000000:ℚ) (3394283588276,3399553890764), powerIntervalFromScaled (61184732224503311/100000000000000000:ℚ) (4883969120600,4888997386359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2514396308795,2530296856662), powerIntervalFromScaled (499341369/856582400:ℚ) (3067087724042,3083684328928)⟩,⟨powerIntervalFromScaled (207275853319308537/500000000000000000:ℚ) (2767936331028,2773046247623), powerIntervalFromScaled (55639174637383311/100000000000000000:ℚ) (4251897879635,4257122514576)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (28673113463/51394944000:ℚ) (2785827741511,2802132803394), powerIntervalFromScaled (51813019/85658240:ℚ) (3325498493672,3342258665322)⟩,⟨powerIntervalFromScaled (471759854360295661/1000000000000000000:ℚ) (3342348306443,3347612085964), powerIntervalFromScaled (601972349381302759/1000000000000000000:ℚ) (4769412280749,4774485324693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6754481291/12848736000:ℚ) (2445694449477,2461471898227), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868)⟩,⟨powerIntervalFromScaled (505282468705695661/1000000000000000000:ℚ) (3694373138166,3699659305654), powerIntervalFromScaled (635985678584702759/1000000000000000000:ℚ) (5167560426186,5172461434547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3067087724042,3083684328928), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3679904705512,3696741251515)⟩,⟨powerIntervalFromScaled (436311595740995661/1000000000000000000:ℚ) (2982400126314,2987585808589), powerIntervalFromScaled (573846351128202759/1000000000000000000:ℚ) (4447863138995,4453040450721)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (51813019/85658240:ℚ) (3325498493672,3342258665322), powerIntervalFromScaled (64590320737/102789888000:ℚ) (3614892075461,3631726752942)⟩,⟨powerIntervalFromScaled (64457936154236771/125000000000000000:ℚ) (3805610676072,3810893672929), powerIntervalFromScaled (145144744496539257/250000000000000000:ℚ) (4524189682067,4529345177091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868), powerIntervalFromScaled (15457918393/25697472000:ℚ) (3285343113771,3302084076399)⟩,⟨powerIntervalFromScaled (68578469611024271/125000000000000000:ℚ) (4165627443591,4170868835573), powerIntervalFromScaled (153519628239764257/250000000000000000:ℚ) (4909970717054,4914988278932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3679904705512,3696741251515), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4009162317155,4025929636012)⟩,⟨powerIntervalFromScaled (59530400115861771/125000000000000000:ℚ) (3388783541321,3394053207349), powerIntervalFromScaled (136284589200539257/250000000000000000:ℚ) (4127036151843,4132284212522)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (64590320737/102789888000:ℚ) (3614892075461,3631726752942), powerIntervalFromScaled (33502509337/51394944000:ℚ) (3917452127598,3934251586041)⟩,⟨powerIntervalFromScaled (259035897496149461/500000000000000000:ℚ) (3831564705220,3836846285482), powerIntervalFromScaled (290864137424215701/500000000000000000:ℚ) (4537259797205,4542411370110)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15457918393/25697472000:ℚ) (3285343113771,3302084076399), powerIntervalFromScaled (536919011/856582400:ℚ) (3595305508041,3612138580335)⟩,⟨powerIntervalFromScaled (275141547781449461/500000000000000000:ℚ) (4183974247272,4189212288561), powerIntervalFromScaled (307341585508715701/500000000000000000:ℚ) (4917024685692,4922039309590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4009162317155,4025929636012), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4353805912764,4370368572967)⟩,⟨powerIntervalFromScaled (237230048149849461/500000000000000000:ℚ) (3370291317753,3375558749751), powerIntervalFromScaled (271150625339515701/500000000000000000:ℚ) (4095742334746,4100995422923)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (33502509337/51394944000:ℚ) (3917452127598,3934251586041), powerIntervalFromScaled (23139905537/34263296000:ℚ) (4233270804996,4249919725996)⟩,⟨powerIntervalFromScaled (103338838842007449/200000000000000000:ℚ) (3816711672251,3821994094209), powerIntervalFromScaled (36194266228673651/62500000000000000:ℚ) (4507481580292,4512642010179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/856582400:ℚ) (3595305508041,3612138580335), powerIntervalFromScaled (16757222267/25697472000:ℚ) (3920509104211,3937307647981)⟩,⟨powerIntervalFromScaled (109591080402307449/200000000000000000:ℚ) (4158182700449,4163425419012), powerIntervalFromScaled (38207682600904901/62500000000000000:ℚ) (4877864224412,4882894974566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4353805912764,4370368572967), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4713945991409,4730161804944)⟩,⟨powerIntervalFromScaled (93733997263047449/200000000000000000:ℚ) (3310463218762,3315722420537), powerIntervalFromScaled (33467055071386151/62500000000000000:ℚ) (4020732060032,4025995796365)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (23139905537/34263296000:ℚ) (4233270804996,4249919725996), powerIntervalFromScaled (17958603637/25697472000:ℚ) (4562437609590,4578815211910)⟩,⟨powerIntervalFromScaled (127888201688321751/250000000000000000:ℚ) (3761438721960,3766723544460), powerIntervalFromScaled (8949125547583077/15625000000000000:ℚ) (4435405345958,4440586040903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16757222267/25697472000:ℚ) (3920509104211,3937307647981), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4261068858820,4277699259538)⟩,⟨powerIntervalFromScaled (135416100497621751/250000000000000000:ℚ) (4088728074251,4093982242300), powerIntervalFromScaled (18875631410119279/31250000000000000:ℚ) (4793098559163,4798162665362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4713945991409,4730161804944), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5089689791066,5105409975575)⟩,⟨powerIntervalFromScaled (114723332596696751/250000000000000000:ℚ) (3210211508368,3215453423471), powerIntervalFromScaled (16396141137625529/31250000000000000:ℚ) (3903026920201,3908303300723)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (17958603637/25697472000:ℚ) (4562437609590,4578815211910), powerIntervalFromScaled (14849822497/20557977600:ℚ) (4905039555190,4921019718188)⟩,⟨powerIntervalFromScaled (100534367083038207/200000000000000000:ℚ) (3666562715313,3671848929565), powerIntervalFromScaled (562663182509257037/1000000000000000000:ℚ) (4321988323954,4327197492001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4261068858820,4277699259538), powerIntervalFromScaled (6018842047/8565824000:ℚ) (4617096171757,4633418013795)⟩,⟨powerIntervalFromScaled (106286401170898207/200000000000000000:ℚ) (3976548535060,3981817605605), powerIntervalFromScaled (592800057586257037/1000000000000000000:ℚ) (4663776220689,4668887057567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5089689791066,5105409975575), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5481141496183,5496210827861)⟩,⟨powerIntervalFromScaled (89030544889578207/200000000000000000:ℚ) (3070963455928,3076173867878), powerIntervalFromScaled (509937964361657037/1000000000000000000:ℚ) (3744130615647,3749415950877)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (14849822497/20557977600:ℚ) (4905039555190,4921019718188), powerIntervalFromScaled (12777301737/17131648000:ℚ) (5261161316967,5276612697365)⟩,⟨powerIntervalFromScaled (490077819742933409/1000000000000000000:ℚ) (3533334824928,3538617020974), powerIntervalFromScaled (548896093287516351/1000000000000000000:ℚ) (4168599804739,4173840661738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/8565824000:ℚ) (4617096171757,4633418013795), powerIntervalFromScaled (9353089039/12848736000:ℚ) (4988699123188,5004565354587)⟩,⟨powerIntervalFromScaled (517282554020733409/1000000000000000000:ℚ) (3823053037726,3828335110464), powerIntervalFromScaled (577690431630816351/1000000000000000000:ℚ) (4491392754954,4496557852776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5481141496183,5496210827861), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5888402425433,5902659383473)⟩,⟨powerIntervalFromScaled (427473151132133409/1000000000000000000:ℚ) (2894682744508,2899840209614), powerIntervalFromScaled (491285899188216351/1000000000000000000:ℚ) (3546047332745,3551330219317)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (12777301737/17131648000:ℚ) (5261161316967,5276612697365), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6014292100486,6028271543084)⟩,⟨powerIntervalFromScaled (217769976765270491/500000000000000000:ℚ) (2974709184943,2979892542991), powerIntervalFromScaled (547413906641385881/1000000000000000000:ℚ) (4152189962802,4157433735313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9353089039/12848736000:ℚ) (4988699123188,5004565354587), powerIntervalFromScaled (1557/2000:ℚ) (5779048922779,5793536999354)⟩,⟨powerIntervalFromScaled (229506703951770491/500000000000000000:ℚ) (3211436915175,3216679068440), powerIntervalFromScaled (574660126019285881/1000000000000000000:ℚ) (4457067039173,4462241819173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5888402425433,5902659383473), powerIntervalFromScaled (536919011/642436800:ℚ) (6750743909362,6762867046268)⟩,⟨powerIntervalFromScaled (181040201606070491/500000000000000000:ℚ) (2272071541331,2276911367775), powerIntervalFromScaled (484689795794785881/1000000000000000000:ℚ) (3476812346263,3482090673552)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6014292100486,6028271543084), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (263130394975812769/500000000000000000:ℚ) (3920230198747,3925505045649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5779048922779,5793536999354), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (274892553861162769/500000000000000000:ℚ) (4178452175724,4183691237687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6750743909362,6762867046268), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (226307804532012769/500000000000000000:ℚ) (3146351883240,3151580451129)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14046739977331,14068652261360)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (34896903267/125000000000:ℚ) (1554862386085,1559023348297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14424495273099,14448755601159)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3171855601159/10000000000000:ℚ) (1873087606498,1877598091466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15989954069519,16024419112136)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (593439889017/1250000000000:ℚ) (3373315494098,3378583301389)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14046739977331,14068652261360), powerIntervalFromScaled (32446791259/25697472000:ℚ) (16626213391762,16665032454004)⟩,⟨powerIntervalFromScaled (28813560993418207/200000000000000000:ℚ) (592363746241,594772567920), powerIntervalFromScaled (484653283738485881/1000000000000000000:ℚ) (3476430299267,3481708595940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14424495273099,14448755601159), powerIntervalFromScaled (8249630173/6424368000:ℚ) (17248719974966,17291907845739)⟩,⟨powerIntervalFromScaled (36368666908778207/200000000000000000:ℚ) (831972615950,834948451596), powerIntervalFromScaled (547340822911985881/1000000000000000000:ℚ) (4151381352228,4156625265999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15989954069519,16024419112136), powerIntervalFromScaled (574496653/428291200:ℚ) (18969479158864,19025272689412)⟩,⟨powerIntervalFromScaled (67677842837178207/200000000000000000:ℚ) (2058507845377,2063185166903), powerIntervalFromScaled (720677307279285881/1000000000000000000:ℚ) (6201323037472,6205579302372)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (32446791259/25697472000:ℚ) (16626213391762,16665032454004), powerIntervalFromScaled (263954041/201548800:ℚ) (18004574186616,18053205909882)⟩,⟨powerIntervalFromScaled (69785501197167449/200000000000000000:ℚ) (2152686135530,2157438858918), powerIntervalFromScaled (533214557161247/976562500000000:ℚ) (4136684430866,4141930872675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8249630173/6424368000:ℚ) (17248719974966,17291907845739), powerIntervalFromScaled (17148912283/12848736000:ℚ) (18763768117033,18818015374544)⟩,⟨powerIntervalFromScaled (82235632861247449/200000000000000000:ℚ) (2735140274359,2740236544885), powerIntervalFromScaled (9726447703114327/15625000000000000:ℚ) (5008415957205,5013391210915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18969479158864,19025272689412), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20562999904365,20631112630006)⟩,⟨powerIntervalFromScaled (116650816539207449/200000000000000000:ℚ) (4554630004659,4559776281445), powerIntervalFromScaled (6279706082386851/7812500000000000:ℚ) (7271764165494,7275091487303)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (263954041/201548800:ℚ) (18004574186616,18053205909882), powerIntervalFromScaled (137031258847/102789888000:ℚ) (18716083537644,18769973847250)⟩,⟨powerIntervalFromScaled (228287186128999461/500000000000000000:ℚ) (3186575108829,3191812298347), powerIntervalFromScaled (282417433559765701/500000000000000000:ℚ) (4346343231731,4351546641990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17148912283/12848736000:ℚ) (18763768117033,18818015374544), powerIntervalFromScaled (34947476503/25697472000:ℚ) (19547238669254,19607429848971)⟩,⟨powerIntervalFromScaled (266246882649849461/500000000000000000:ℚ) (3988143094033,3993410832679), powerIntervalFromScaled (324290233645815701/500000000000000000:ℚ) (5317515415678,5322340024401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20562999904365,20631112630006), powerIntervalFromScaled (12139584997/8565824000:ℚ) (21385904920967,21460605866086)⟩,⟨powerIntervalFromScaled (356208472016449461/500000000000000000:ℚ) (6097911811252,6102244447636), powerIntervalFromScaled (416949034501565701/500000000000000000:ℚ) (7672312016121,7675231657926)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (137031258847/102789888000:ℚ) (18716083537644,18769973847250), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19442542783739,19501931139934)⟩,⟨powerIntervalFromScaled (61883064786561771/125000000000000000:ℚ) (3585901923871,3591186552167), powerIntervalFromScaled (151985485336689257/250000000000000000:ℚ) (4838561695801,4843608176994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34947476503/25697472000:ℚ) (19547238669254,19607429848971), powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814)⟩,⟨powerIntervalFromScaled (72272503931686771/125000000000000000:ℚ) (4496946451377,4502109947211), powerIntervalFromScaled (174799763033689257/250000000000000000:ℚ) (5933580084593,5938028889288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12139584997/8565824000:ℚ) (21385904920967,21460605866086), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22226315485872,22307895928718)⟩,⟨powerIntervalFromScaled (95255832078099271/125000000000000000:ℚ) (6727359926101,6731190229826), powerIntervalFromScaled (222134605056289257/250000000000000000:ℚ) (8416532195202,8418615825818)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19442542783739,19501931139934), powerIntervalFromScaled (47286884907/34263296000:ℚ) (20183999007044,20249128286176)⟩,⟨powerIntervalFromScaled (532549181847304321/1000000000000000000:ℚ) (3988748541774,3994016209541), powerIntervalFromScaled (650087952150002759/1000000000000000000:ℚ) (5335553891469,5340368897511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814), powerIntervalFromScaled (36246780377/25697472000:ℚ) (21166365731530,21239294477041)⟩,⟨powerIntervalFromScaled (623103434002304321/1000000000000000000:ℚ) (5015585971379,5020558034508), powerIntervalFromScaled (749104571236502759/1000000000000000000:ℚ) (6561348584884,6565319918767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22226315485872,22307895928718), powerIntervalFromScaled (443741869/302323200:ℚ) (23084287403507,23173042707969)⟩,⟨powerIntervalFromScaled (810926452060604321/1000000000000000000:ℚ) (7365968318008,7369202541928), powerIntervalFromScaled (942479394329302759/1000000000000000000:ℚ) (9172125038416,9173263242968)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (47286884907/34263296000:ℚ) (20183999007044,20249128286176), powerIntervalFromScaled (72137676329/51394944000:ℚ) (20940498625784,21011615080749)⟩,⟨powerIntervalFromScaled (569005621596895661/1000000000000000000:ℚ) (4393237707944,4398429480953), powerIntervalFromScaled (691247201558533969/1000000000000000000:ℚ) (5835401184507,5839916288121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36246780377/25697472000:ℚ) (21166365731530,21239294477041), powerIntervalFromScaled (18448216157/12848736000:ℚ) (22002136797061,22081867534061)⟩,⟨powerIntervalFromScaled (667242294045495661/1000000000000000000:ℚ) (5542168152899,5546866998752), powerIntervalFromScaled (798272446889733969/1000000000000000000:ℚ) (7198903318915,7202301446456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (23084287403507,23173042707969), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23959875681933,24056105249583)⟩,⟨powerIntervalFromScaled (859034461243195661/1000000000000000000:ℚ) (8011986581392,8014536924872), powerIntervalFromScaled (995696218441933969/1000000000000000000:ℚ) (9937282085820,9937371860826)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (37/64:ℚ) (3011810428243,3028359400294)⟩ ![
    ⟨⟨powerIntervalFromScaled (72137676329/51394944000:ℚ) (20940498625784,21011615080749), powerIntervalFromScaled (96988467751/68526592000:ℚ) (21324404037643,21398607469990)⟩,⟨powerIntervalFromScaled (312427400683322957/500000000000000000:ℚ) (5036163307592,5041126132395), powerIntervalFromScaled (69231212425233311/100000000000000000:ℚ) (5848519540958,5853025922250)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18448216157/12848736000:ℚ) (22002136797061,22081867534061), powerIntervalFromScaled (14888503313/10278988800:ℚ) (22426598857342,22509840693482)⟩,⟨powerIntervalFromScaled (365509309247172957/500000000000000000:ℚ) (6331553642282,6335710213783), powerIntervalFromScaled (80343544660153311/100000000000000000:ℚ) (7266922428777,7270254488358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23959875681933,24056105249583), powerIntervalFromScaled (77385073541/51394944000:ℚ) (24404292934830,24504373158661)⟩,⟨powerIntervalFromScaled (463396253490772957/500000000000000000:ℚ) (8950285278230,8951710657841), powerIntervalFromScaled (100288869311943311/100000000000000000:ℚ) (10042105047015,10042165720700)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3011810428243,3028359400294), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (96988467751/68526592000:ℚ) (21324404037643,21398607469990), powerIntervalFromScaled (29338010119/20557977600:ℚ) (21712087414689,21789440636486)⟩,⟨powerIntervalFromScaled (642802865981256299/1000000000000000000:ℚ) (5248559199261,5253419704311), powerIntervalFromScaled (711615213466065133/1000000000000000000:ℚ) (6087904121493,6092244015912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14888503313/10278988800:ℚ) (22426598857342,22509840693482), powerIntervalFromScaled (12515361417/8565824000:ℚ) (22855454521430,22942281536990)⟩,⟨powerIntervalFromScaled (753022347951156299/1000000000000000000:ℚ) (6611465129209,6615394516158), powerIntervalFromScaled (826899303516465133/1000000000000000000:ℚ) (7578562879282,7581580687624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (24404292934830,24504373158661), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24853134557636,24957141781125)⟩,⟨powerIntervalFromScaled (950791755699956299/1000000000000000000:ℚ) (9290366389652,9291348373350), powerIntervalFromScaled (1028385327929965133/1000000000000000000:ℚ) (10416132561458,10416743250921)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145)⟩ ![
    ⟨⟨powerIntervalFromScaled (29338010119/20557977600:ℚ) (21712087414689,21789440636486), powerIntervalFromScaled (295794799127/205579776000:ℚ) (22103554381413,22184120616153)⟩,⟨powerIntervalFromScaled (132096788925064699/200000000000000000:ℚ) (5460473157051,5465219277173), powerIntervalFromScaled (73065643577595211/100000000000000000:ℚ) (6326978223565,6331138363224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12515361417/8565824000:ℚ) (22855454521430,22942281536990), powerIntervalFromScaled (75741820439/51394944000:ℚ) (23288710666485,23379197446526)⟩,⟨powerIntervalFromScaled (154964131059884699/200000000000000000:ℚ) (6892488455409,6896172647530), powerIntervalFromScaled (85016411881325211/100000000000000000:ℚ) (7891591447197,7894275095194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24853134557636,24957141781125), powerIntervalFromScaled (5245625161/3426329600:ℚ) (25306407213227,25414418271667)⟩,⟨powerIntervalFromScaled (194917731784004699/200000000000000000:ℚ) (9631491233635,9632010523152), powerIntervalFromScaled (105368620132735211/100000000000000000:ℚ) (10791498284695,10792680407153)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (295794799127/205579776000:ℚ) (22103554381413,22184120616153), powerIntervalFromScaled (12425395711/8565824000:ℚ) (22498810524471,22582653404803)⟩,⟨powerIntervalFromScaled (338947788836358537/500000000000000000:ℚ) (5671716887196,5676337234250), powerIntervalFromScaled (374716553047317029/500000000000000000:ℚ) (6565546623468,6569514464661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75741820439/51394944000:ℚ) (23288710666485,23379197446526), powerIntervalFromScaled (9548934047/6424368000:ℚ) (23726374121048,23820595752481)⟩,⟨powerIntervalFromScaled (398205603089958537/500000000000000000:ℚ) (7174432079583,7177853751341), powerIntervalFromScaled (436613670431217029/500000000000000000:ℚ) (8205811018915,8208141319902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (25306407213227,25414418271667), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25764117519149,25876209736893)⟩,⟨powerIntervalFromScaled (499090430427058537/500000000000000000:ℚ) (9973475008938,9973513046090), powerIntervalFromScaled (539394369651817029/500000000000000000:ℚ) (11168011658200,11169785854308)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191)⟩ ![
    ⟨⟨powerIntervalFromScaled (12425395711/8565824000:ℚ) (22498810524471,22582653404803), powerIntervalFromScaled (300624195001/205579776000:ℚ) (22897861393245,22985044958728)⟩,⟨powerIntervalFromScaled (695035364613761121/1000000000000000000:ℚ) (5882108146272,5886592002455), powerIntervalFromScaled (767942604682797333/1000000000000000000:ℚ) (6803419921693,6807183638666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9548934047/6424368000:ℚ) (23726374121048,23820595752481), powerIntervalFromScaled (25680374771/17131648000:ℚ) (24168451665802,24266483734490)⟩,⟨powerIntervalFromScaled (817791724271461121/1000000000000000000:ℚ) (7457110191807,7460252698994), powerIntervalFromScaled (896086482258997333/1000000000000000000:ℚ) (8521029988701,8522988475550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25764117519149,25876209736893), powerIntervalFromScaled (79983681289/51394944000:ℚ) (26226272048294,26342523236038)⟩,⟨powerIntervalFromScaled (1021566064081561121/1000000000000000000:ℚ) (10315676556237,10316137593725), powerIntervalFromScaled (1103690432413797333/1000000000000000000:ℚ) (11545486686500,11547872823831)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191), powerIntervalFromScaled (83/128:ℚ) (3872497880873,3889309527998)⟩ ![
    ⟨⟨powerIntervalFromScaled (300624195001/205579776000:ℚ) (22897861393245,22985044958728), powerIntervalFromScaled (201221029313/137053184000:ℚ) (23098811573901,23187689623347)⟩,⟨powerIntervalFromScaled (361751296580846769/500000000000000000:ℚ) (6236817988484,6241047467074), powerIntervalFromScaled (382910608414187959/500000000000000000:ℚ) (6776022238953,6779810082526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25680374771/17131648000:ℚ) (24168451665802,24266483734490), powerIntervalFromScaled (154731900563/102789888000:ℚ) (24391147828059,24491113615215)⟩,⟨powerIntervalFromScaled (425280810208696769/500000000000000000:ℚ) (7896974366886,7899652110745), powerIntervalFromScaled (448081808007587959/500000000000000000:ℚ) (8522099944529,8524057140483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (26226272048294,26342523236038), powerIntervalFromScaled (32123402903/20557977600:ℚ) (26459017938557,26577377941562)⟩,⟨powerIntervalFromScaled (528171829333296769/500000000000000000:ℚ) (10831165636599,10832409256272), powerIntervalFromScaled (552395024324937959/500000000000000000:ℚ) (11562245815267,11564659538036)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3872497880873,3889309527998), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (201221029313/137053184000:ℚ) (23098811573901,23187689623347), powerIntervalFromScaled (151519446469/102789888000:ℚ) (23300712500392,23391301195281)⟩,⟨powerIntervalFromScaled (731995979342259881/1000000000000000000:ℚ) (6343905734900,6348052649891), powerIntervalFromScaled (774742405999932663/1000000000000000000:ℚ) (6891473105153,6895158213175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154731900563/102789888000:ℚ) (24391147828059,24491113615215), powerIntervalFromScaled (310763105/205579776:ℚ) (24614950034306,24716868622214)⟩,⟨powerIntervalFromScaled (861229604758059881/1000000000000000000:ℚ) (8041869121905,8044385975195), powerIntervalFromScaled (907299148693232663/1000000000000000000:ℚ) (8677008049723,8678776329046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32123402903/20557977600:ℚ) (26459017938557,26577377941562), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26692877329565,26813365781668)⟩,⟨powerIntervalFromScaled (1068016615807859881/1000000000000000000:ℚ) (11005944758984,11007461824419), powerIntervalFromScaled (1116948864638632663/1000000000000000000:ℚ) (11748063914397,11750785826087)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (85/128:ℚ) (4079788164994,4096524194815)⟩ ![
    ⟨⟨powerIntervalFromScaled (151519446469/102789888000:ℚ) (23300712500392,23391301195281), powerIntervalFromScaled (608492483813/411159552000:ℚ) (23503564856151,23595880408208)⟩,⟨powerIntervalFromScaled (148084062622821453/200000000000000000:ℚ) (6450687405911,6454749410580), powerIntervalFromScaled (783595157384760869/1000000000000000000:ℚ) (7006642746197,7010222604162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310763105/205579776:ℚ) (24614950034306,24716868622214), powerIntervalFromScaled (52010401479/34263296000:ℚ) (24839859118994,24943749651510)⟩,⟨powerIntervalFromScaled (174368813301101453/200000000000000000:ℚ) (8186856390512,8189208502273), powerIntervalFromScaled (918382081714960869/1000000000000000000:ℚ) (8832052855334,8833628079701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26692877329565,26813365781668), powerIntervalFromScaled (9524489317/6046464000:ℚ) (26927851030661,27050487625749)⟩,⟨powerIntervalFromScaled (215927359206281453/200000000000000000:ℚ) (11180802197456,11182596831527), powerIntervalFromScaled (1129055879138860869/1000000000000000000:ℚ) (11934010403465,11937044954947)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4079788164994,4096524194815), powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707)⟩ ![
    ⟨⟨powerIntervalFromScaled (608492483813/411159552000:ℚ) (23503564856151,23595880408208), powerIntervalFromScaled (814542909/548212736:ℚ) (23707369322379,23801427993441)⟩,⟨powerIntervalFromScaled (748775312817473317/1000000000000000000:ℚ) (6557142147859,6561116977553), powerIntervalFromScaled (396189583882945807/500000000000000000:ℚ) (7121509573319,7124981752734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52010401479/34263296000:ℚ) (24839859118994,24943749651510), powerIntervalFromScaled (78340428187/51394944000:ℚ) (25065875913718,25171757596099)⟩,⟨powerIntervalFromScaled (882404739101773317/1000000000000000000:ℚ) (8331914774652,8334098378439), powerIntervalFromScaled (464706064015845807/500000000000000000:ℚ) (8987212342003,8988590460775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (26927851030661,27050487625749), powerIntervalFromScaled (81282985163/51394944000:ℚ) (27163939848524,27288744340362)⟩,⟨powerIntervalFromScaled (1091203930268473317/1000000000000000000:ℚ) (11355717019453,11357793253943), powerIntervalFromScaled (570555401228995807/500000000000000000:ℚ) (12120063687578,12123415235436)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707), powerIntervalFromScaled (87/128:ℚ) (4292964821674,4309572952744)⟩ ![
    ⟨⟨powerIntervalFromScaled (814542909/548212736:ℚ) (23707369322379,23801427993441), powerIntervalFromScaled (613321879687/411159552000:ℚ) (23912126578066,24007944679946)⟩,⟨powerIntervalFromScaled (94632587491238983/125000000000000000:ℚ) (6663249414460,6667134886092), powerIntervalFromScaled (400547068651823523/500000000000000000:ℚ) (7236052300804,7239414458700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78340428187/51394944000:ℚ) (25065875913718,25171757596099), powerIntervalFromScaled (9254735783/6046464000:ℚ) (25293001247236,25400893345968)⟩,⟨powerIntervalFromScaled (111613919882976483/125000000000000000:ℚ) (8477023161390,8479034574976), powerIntervalFromScaled (470194501952923523/500000000000000000:ℚ) (9142464771011,9143641820971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (27163939848524,27288744340362), powerIntervalFromScaled (54405207421/34263296000:ℚ) (27401144587179,27528136789255)⟩,⟨powerIntervalFromScaled (137839719068051483/125000000000000000:ℚ) (11530668534132,11533030310048), powerIntervalFromScaled (576556674117273523/500000000000000000:ℚ) (12306202411149,12309875217964)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4292964821674,4309572952744), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (613321879687/411159552000:ℚ) (23912126578066,24007944679946), powerIntervalFromScaled (76967072203/51394944000:ℚ) (24117837300003,24215431194360)⟩,⟨powerIntervalFromScaled (765276198997574001/1000000000000000000:ℚ) (6768988959695,6772782971215), powerIntervalFromScaled (404869884730322347/500000000000000000:ℚ) (7350249939123,7353499817564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9254735783/6046464000:ℚ) (25293001247236,25400893345968), powerIntervalFromScaled (6582506677/4282912000:ℚ) (25521235945497,25631157788120)⟩,⟨powerIntervalFromScaled (903363665914574001/1000000000000000000:ℚ) (8622160715485,8623996340559), powerIntervalFromScaled (475656214418322347/500000000000000000:ℚ) (9297788677133,9298760782208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (27401144587179,27528136789255), powerIntervalFromScaled (819326371/513949440:ℚ) (27639466048024,27768665833382)⟩,⟨powerIntervalFromScaled (1114177999908874001/1000000000000000000:ℚ) (11705636286990,11708287454886), powerIntervalFromScaled (582531616681422347/500000000000000000:ℚ) (12492405452658,12496403687295)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (89/128:ℚ) (4512053921102,4528480277668)⟩ ![
    ⟨⟨powerIntervalFromScaled (76967072203/51394944000:ℚ) (24117837300003,24215431194360), powerIntervalFromScaled (206050425187/137053184000:ℚ) (24324502162802,24423888261006)⟩,⟨powerIntervalFromScaled (193355384391989327/250000000000000000:ℚ) (6874340831016,6878041360891), powerIntervalFromScaled (204578942732330251/250000000000000000:ℚ) (7464081788403,7467217213984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6582506677/4282912000:ℚ) (25521235945497,25631157788120), powerIntervalFromScaled (31725962437/20557977600:ℚ) (25750580831655,25862551806598)⟩,⟨powerIntervalFromScaled (228440350529339327/250000000000000000:ℚ) (8767306872318,8768963194174), powerIntervalFromScaled (240545531372130251/250000000000000000:ℚ) (9453162861810,9453926232794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27639466048024,27768665833382), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27878905029843,28010332330927)⟩,⟨powerIntervalFromScaled (281396103092514327/250000000000000000:ℚ) (11880600054716,11883544375017), powerIntervalFromScaled (294240044480355251/250000000000000000:ℚ) (12678651919650,12682979657550)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4512053921102,4528480277668), powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939)⟩ ![
    ⟨⟨powerIntervalFromScaled (206050425187/137053184000:ℚ) (24324502162802,24423888261006), powerIntervalFromScaled (18251940397/12092928000:ℚ) (24532121838907,24633316601909)⟩,⟨powerIntervalFromScaled (781496446125484909/1000000000000000000:ℚ) (6979285362899,6982890469569), powerIntervalFromScaled (413410925781074281/500000000000000000:ℚ) (7577527432199,7580546315528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31725962437/20557977600:ℚ) (25750580831655,25862551806598), powerIntervalFromScaled (79639732061/51394944000:ℚ) (25981036726094,26095076282504)⟩,⟨powerIntervalFromScaled (924104313010784909/1000000000000000000:ℚ) (8912441331127,8913914918344), powerIntervalFromScaled (486498909810824281/500000000000000000:ℚ) (9608566386637,9609117320899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27878905029843,28010332330927), powerIntervalFromScaled (27527429679/17131648000:ℚ) (28119462328830,28253137137323)⟩,⟨powerIntervalFromScaled (1136936732829584909/1000000000000000000:ℚ) (12055539840239,12058780983576), powerIntervalFromScaled (594401952551774281/500000000000000000:ℚ) (12864921143918,12869582367400)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939), powerIntervalFromScaled (91/128:ℚ) (4737081052374,4753270188278)⟩ ![
    ⟨⟨powerIntervalFromScaled (18251940397/12092928000:ℚ) (24532121838907,24633316601909), powerIntervalFromScaled (124596134287/82231910400:ℚ) (24740696998612,24843716936813)⟩,⟨powerIntervalFromScaled (394750329014389109/500000000000000000:ℚ) (7083803170673,7087310992005), powerIntervalFromScaled (208814431075911213/250000000000000000:ℚ) (7690566731538,7693467066718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79639732061/51394944000:ℚ) (25981036726094,26095076282504), powerIntervalFromScaled (53309705353/34263296000:ℚ) (26212604446448,26328732094021)⟩,⟨powerIntervalFromScaled (467196073373739109/500000000000000000:ℚ) (9057544048566,9058831552680), powerIntervalFromScaled (245939810006111213/250000000000000000:ℚ) (9763978567130,9764313448312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (28119462328830,28253137137323), powerIntervalFromScaled (165814230011/102789888000:ℚ) (28361138738602,28497081105270)⟩,⟨powerIntervalFromScaled (574117353510539109/500000000000000000:ℚ) (12230435867991,12233977415536), powerIntervalFromScaled (300148535287336213/250000000000000000:ℚ) (13051192676874,13056191275443)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4737081052374,4753270188278), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (124596134287/82231910400:ℚ) (24740696998612,24843716936813), powerIntervalFromScaled (52116280781/34263296000:ℚ) (24950228310076,25055089983199)⟩,⟨powerIntervalFromScaled (199358477362354767/250000000000000000:ℚ) (7187875144632,7191283897372), powerIntervalFromScaled (421811552562368197/500000000000000000:ℚ) (7803179819242,7805959683342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53309705353/34263296000:ℚ) (26212604446448,26328732094021), powerIntervalFromScaled (40144691999/25697472000:ℚ) (26445284807620,26563520116438)⟩,⟨powerIntervalFromScaled (236156163558254767/250000000000000000:ℚ) (9202595232527,9203693387703), powerIntervalFromScaled (497233059224318197/500000000000000000:ℚ) (9919378966769,9919494264488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (28361138738602,28497081105270), powerIntervalFromScaled (41615970487/25697472000:ℚ) (28603935050223,28742165084757)⟩,⟨powerIntervalFromScaled (289869520862104767/250000000000000000:ℚ) (12405268579321,12409114023130), powerIntervalFromScaled (606165307640268197/500000000000000000:ℚ) (13237446285101,13242786055757)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (93/128:ℚ) (4968071342901,4983966264607)⟩ ![
    ⟨⟨powerIntervalFromScaled (52116280781/34263296000:ℚ) (24950228310076,25055089983199), powerIntervalFromScaled (627810067309/411159552000:ℚ) (25160716439337,25267436456297)⟩,⟨powerIntervalFromScaled (805295939314133217/1000000000000000000:ℚ) (7291482444442,7294790423646), powerIntervalFromScaled (851917712959342107/1000000000000000000:ℚ) (7915347094504,7918004647021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40144691999/25697472000:ℚ) (26445284807620,26563520116438), powerIntervalFromScaled (161228419933/102789888000:ℚ) (26679078621804,26799441222166)⟩,⟨powerIntervalFromScaled (954801589068533217/1000000000000000000:ℚ) (9347575336261,9348480958949), powerIntervalFromScaled (1005118189546242107/1000000000000000000:ℚ) (10074639660837,10074747391312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (28603935050223,28742165084757), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28847852052219,28988389923079)⟩,⟨powerIntervalFromScaled (1170666613328833217/1000000000000000000:ℚ) (12580018628133,12584171371496), powerIntervalFromScaled (1224013059637542107/1000000000000000000:ℚ) (13423661946084,13429346593641)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4968071342901,4983966264607), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (627810067309/411159552000:ℚ) (25160716439337,25267436456297), powerIntervalFromScaled (315112382623/205579776000:ℚ) (25372162050329,25480757069105)⟩,⟨powerIntervalFromScaled (406543244623436927/500000000000000000:ℚ) (7394606493756,7397812072227), powerIntervalFromScaled (860141269642897131/1000000000000000000:ℚ) (8027049217702,8029582700013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161228419933/102789888000:ℚ) (26679078621804,26799441222166), powerIntervalFromScaled (5395935729/3426329600:ℚ) (26913986698503,27036496280764)⟩,⟨powerIntervalFromScaled (482461353746786927/500000000000000000:ℚ) (9492465052732,9493175041324), powerIntervalFromScaled (1015715190808797131/1000000000000000000:ℚ) (10229729765280,10230063883327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28847852052219,28988389923079), powerIntervalFromScaled (83881592911/51394944000:ℚ) (29092890530595,29235756464856)⟩,⟨powerIntervalFromScaled (590900025267536927/500000000000000000:ℚ) (12754666876652,12759130234440), powerIntervalFromScaled (1235641209217997131/1000000000000000000:ℚ) (13609819844091,13615852981499)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428)⟩ ![
    ⟨⟨powerIntervalFromScaled (315112382623/205579776000:ℚ) (25372162050329,25480757069105), powerIntervalFromScaled (210879821061/137053184000:ℚ) (25584565804895,25695052532400)⟩,⟨powerIntervalFromScaled (205201325878562467/250000000000000000:ℚ) (7497228975106,7500330602813), powerIntervalFromScaled (868293499852106491/1000000000000000000:ℚ) (8138267105432,8140674840243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5395935729/3426329600:ℚ) (26913986698503,27036496280764), powerIntervalFromScaled (162527723807/102789888000:ℚ) (27150009844550,27274686158957)⟩,⟨powerIntervalFromScaled (243746942082912467/250000000000000000:ℚ) (9637245309221,9637756643699), powerIntervalFromScaled (1026256862507806491/1000000000000000000:ℚ) (10384744936999,10385308716984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (29092890530595,29235756464856), powerIntervalFromScaled (168412837759/102789888000:ℚ) (29339051268856,29484265552054)⟩,⟨powerIntervalFromScaled (298219537885212467/250000000000000000:ℚ) (12929194391367,12933971590392), powerIntervalFromScaled (1247214801817506491/1000000000000000000:ℚ) (13795900366216,13802285514888)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (210879821061/137053184000:ℚ) (25584565804895,25695052532400), powerIntervalFromScaled (3969088507/2569747200:ℚ) (25797928362799,25910323554761)⟩,⟨powerIntervalFromScaled (414226064486010057/500000000000000000:ℚ) (7599331824997,7602328028498), powerIntervalFromScaled (876374131047928603/1000000000000000000:ℚ) (8248981925770,8251262316556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (162527723807/102789888000:ℚ) (27150009844550,27274686158957), powerIntervalFromScaled (79676453/50190375:ℚ) (27387148864129,27514011720655)⟩,⟨powerIntervalFromScaled (492498266468760057/500000000000000000:ℚ) (9781897262166,9782207003748), powerIntervalFromScaled (1036742947637328603/1000000000000000000:ℚ) (10539665761435,10540462393040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (29339051268856,29484265552054), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29586335048022,29733918024001)⟩,⟨powerIntervalFromScaled (601950337684060057/500000000000000000:ℚ) (13103582439137,13108676618510), powerIntervalFromScaled (1258733577971928603/1000000000000000000:ℚ) (13981884098564,13988624688707)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601)⟩ ![
    ⟨⟨powerIntervalFromScaled (3969088507/2569747200:ℚ) (25797928362799,25910323554761), powerIntervalFromScaled (637468859057/411159552000:ℚ) (26012250381748,26126570842577)⟩,⟨powerIntervalFromScaled (836026715012389831/1000000000000000000:ℚ) (7700897229216,7703786611066), powerIntervalFromScaled (884382893419201391/1000000000000000000:ℚ) (8359175093731,8361326624169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (27387148864129,27514011720655), powerIntervalFromScaled (54609009227/34263296000:ℚ) (27625404558789,27754473826978)⟩,⟨powerIntervalFromScaled (994948765145389831/1000000000000000000:ℚ) (9926402292204,9926507582978), powerIntervalFromScaled (1047173191859301391/1000000000000000000:ℚ) (10694473045497,10695505634051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29586335048022,29733918024001), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29834742646648,29984714717408)⟩,⟨powerIntervalFromScaled (1214867383534689831/1000000000000000000:ℚ) (13277812483413,13283226694910), powerIntervalFromScaled (1270197280902301391/1000000000000000000:ℚ) (14167751822589,14174851193545)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (637468859057/411159552000:ℚ) (26012250381748,26126570842577), powerIntervalFromScaled (106647259499/68526592000:ℚ) (26227532517398,26343795100065)⟩,⟨powerIntervalFromScaled (843528813514675209/1000000000000000000:ℚ) (7801907618356,7804688856512), powerIntervalFromScaled (22307987995692987/25000000000000000:ℚ) (8468828266905,8470849500302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54609009227/34263296000:ℚ) (27625404558789,27754473826978), powerIntervalFromScaled (82238339809/51394944000:ℚ) (27864777727470,27996073336272)⟩,⟨powerIntervalFromScaled (1004844231218775209/1000000000000000000:ℚ) (10070640061979,10070741999425), powerIntervalFromScaled (26438683586210487/25000000000000000:ℚ) (10849147812932,10850419379758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29834742646648,29984714717408), powerIntervalFromScaled (17036179357/10278988800:ℚ) (30084274840838,30236656466383)⟩,⟨powerIntervalFromScaled (1225778040004675209/1000000000000000000:ℚ) (13451866180627,13457603389058), powerIntervalFromScaled (32040141411487987/25000000000000000:ℚ) (14353484511537,14360945912119)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464)⟩ ![
    ⟨⟨powerIntervalFromScaled (106647259499/68526592000:ℚ) (26227532517398,26343795100065), powerIntervalFromScaled (642298254931/411159552000:ℚ) (26443775423372,26561997029284)⟩,⟨powerIntervalFromScaled (26592443087366287/31250000000000000:ℚ) (7902345663512,7905017510736), powerIntervalFromScaled (90018374575618169/100000000000000000:ℚ) (8577923341306,8579812920017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82238339809/51394944000:ℚ) (27864777727470,27996073336272), powerIntervalFromScaled (33025266311/20557977600:ℚ) (28105269166516,28238811104132)⟩,⟨powerIntervalFromScaled (31708834368841287/31250000000000000:ℚ) (10214586335885,10214898198816), powerIntervalFromScaled (106786515324098169/100000000000000000:ℚ) (11003671299924,11005184782683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (30084274840838,30236656466383), powerIntervalFromScaled (57003815169/34263296000:ℚ) (30334932404264,30489744102455)⟩,⟨powerIntervalFromScaled (38644762848116287/31250000000000000:ℚ) (13625725376698,13631788460277), powerIntervalFromScaled (129295845307328169/100000000000000000:ℚ) (14539063327053,14546889915895)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (642298254931/411159552000:ℚ) (26443775423372,26561997029284), powerIntervalFromScaled (161178238217/102789888000:ℚ) (26660979751275,26781177330153)⟩,⟨powerIntervalFromScaled (429157283781267077/500000000000000000:ℚ) (8002194272174,8004755555420), powerIntervalFromScaled (226993827314191017/250000000000000000:ℚ) (8686442447373,8688199092216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33025266311/20557977600:ℚ) (28105269166516,28238811104132), powerIntervalFromScaled (13814665291/8565824000:ℚ) (28346879669696,28482687983419)⟩,⟨powerIntervalFromScaled (512231970938467077/500000000000000000:ℚ) (10358328509970,10358852915900), powerIntervalFromScaled (269531593645841017/250000000000000000:ℚ) (11158024950834,11159783203879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (30334932404264,30489744102455), powerIntervalFromScaled (42915274361/25697472000:ℚ) (30586716108183,30743978454586)⟩,⟨powerIntervalFromScaled (623715132825867077/500000000000000000:ℚ) (13799372103661,13805763854383), powerIntervalFromScaled (326063855425016017/250000000000000000:ℚ) (14724469615882,14732664461785)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328)⟩ ![
    ⟨⟨powerIntervalFromScaled (161178238217/102789888000:ℚ) (26660979751275,26781177330153), powerIntervalFromScaled (43141843387/27410636800:ℚ) (26879146150705,27001336700459)⟩,⟨powerIntervalFromScaled (108199717358316471/125000000000000000:ℚ) (8101436584286,8103886204093), powerIntervalFromScaled (915693950900835531/1000000000000000000:ℚ) (8794367946132,8795990455796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13814665291/8565824000:ℚ) (28346879669696,28482687983419), powerIntervalFromScaled (166425635429/102789888000:ℚ) (28589610028224,28727704824278)⟩,⟨powerIntervalFromScaled (129273466338578971/125000000000000000:ℚ) (10501848895467,10502588382535), powerIntervalFromScaled (1088330763282735531/1000000000000000000:ℚ) (11312190414121,11314196208852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (30586716108183,30743978454586), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30839626721453,30999360349192)⟩,⟨powerIntervalFromScaled (157271421819666471/125000000000000000:ℚ) (13972788576427,13979511700448), powerIntervalFromScaled (1315496315774135531/1000000000000000000:ℚ) (14909684906691,14918250988981)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (43141843387/27410636800:ℚ) (26879146150705,27001336700459), powerIntervalFromScaled (324771174371/205579776000:ℚ) (27098275269270,27222475835879)⟩,⟨powerIntervalFromScaled (218201863514601909/250000000000000000:ℚ) (8200055968465,8202392898338), powerIntervalFromScaled (923339413731426737/1000000000000000000:ℚ) (8901682425537,8903169675983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166425635429/102789888000:ℚ) (28589610028224,28727704824278), powerIntervalFromScaled (83537643683/51394944000:ℚ) (28833461030774,28973862474165)⟩,⟨powerIntervalFromScaled (260963460452576909/250000000000000000:ℚ) (10645130005536,10646087032887), powerIntervalFromScaled (1098478077560026737/1000000000000000000:ℚ) (11466149538436,11468405563663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30839626721453,30999360349192), powerIntervalFromScaled (1695690209/1007744000:ℚ) (31093665010550,31255890610161)⟩,⟨powerIntervalFromScaled (317213877783301909/250000000000000000:ℚ) (14145957189648,14153014307667), powerIntervalFromScaled (1326680891159626737/1000000000000000000:ℚ) (15094690907017,15103631115900)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158)⟩ ![
    ⟨⟨powerIntervalFromScaled (324771174371/205579776000:ℚ) (27098275269270,27222475835879), powerIntervalFromScaled (651957046679/411159552000:ℚ) (27318367752596,27444595429987)⟩,⟨powerIntervalFromScaled (439971738372418249/500000000000000000:ℚ) (8298036018383,8300259304171), powerIntervalFromScaled (930911443215890491/1000000000000000000:ℚ) (9008368696938,9009719640801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83537643683/51394944000:ℚ) (28833461030774,28973862474165), powerIntervalFromScaled (55908313101/34263296000:ℚ) (29078433463500,29221161777856)⟩,⟨powerIntervalFromScaled (526731026447618249/500000000000000000:ℚ) (10788154551376,10789331499553), powerIntervalFromScaled (1108568078002790491/1000000000000000000:ℚ) (11619884368840,11622393231147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (31093665010550,31255890610161), powerIntervalFromScaled (34722010651/20557977600:ℚ) (31348831739582,31513570058865)⟩,⟨powerIntervalFromScaled (639741225436418249/500000000000000000:ℚ) (14318860514695,14326254162339), powerIntervalFromScaled (1337808906103690491/1000000000000000000:ℚ) (15279469500301,15288786637223)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (651957046679/411159552000:ℚ) (27318367752596,27444595429987), powerIntervalFromScaled (27265489359/17131648000:ℚ) (27539424244347,27667696174274)⟩,⟨powerIntervalFromScaled (55437848296623183/62500000000000000:ℚ) (8395360549289,8397469308556), powerIntervalFromScaled (23460244679999373/25000000000000000:ℚ) (9114409791698,9115623457671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55908313101/34263296000:ℚ) (29078433463500,29221161777856), powerIntervalFromScaled (247609693/151161600:ℚ) (29324528110053,29469603577473)⟩,⟨powerIntervalFromScaled (66438258989773183/62500000000000000:ℚ) (10930905438509,10932304609844), powerIntervalFromScaled (27965013187996873/25000000000000000:ℚ) (11773377143178,11776141367297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (31348831739582,31513570058865), powerIntervalFromScaled (21782463149/12848736000:ℚ) (31605127670310,31772399514185)⟩,⟨powerIntervalFromScaled (80628248215285683/62500000000000000:ℚ) (14491481296738,14499213924951), powerIntervalFromScaled (33722003029776873/25000000000000000:ℚ) (15464002743030,15473699521046)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496)⟩ ![
    ⟨⟨powerIntervalFromScaled (27265489359/17131648000:ℚ) (27539424244347,27667696174274), powerIntervalFromScaled (656786442553/411159552000:ℚ) (27761445386233,27891778758160)⟩,⟨powerIntervalFromScaled (111749188756795447/125000000000000000:ℚ) (8492013594676,8494007016071), powerIntervalFromScaled (472917097932239859/500000000000000000:ℚ) (9219788957960,9220864450185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (247609693/151161600:ℚ) (29324528110053,29469603577473), powerIntervalFromScaled (169024243177/102789888000:ℚ) (29571745751599,29719188712498)⟩,⟨powerIntervalFromScaled (134062987078120447/125000000000000000:ℚ) (11073365763183,11074989382196), powerIntervalFromScaled (564287595649139859/500000000000000000:ℚ) (11926610288603,11929632317784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (31605127670310,31772399514185), powerIntervalFromScaled (58303119043/34263296000:ℚ) (31862553562160,32032379792521)⟩,⟨powerIntervalFromScaled (162570481581332947/125000000000000000:ℚ) (14663802451927,14671876427365), powerIntervalFromScaled (679947149650289859/500000000000000000:ℚ) (15648272861986,15658351906126)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (656786442553/411159552000:ℚ) (27761445386233,27891778758160), powerIntervalFromScaled (65920114049/41115955200:ℚ) (27984431818028,28116843869006)⟩,⟨powerIntervalFromScaled (450453529397697933/500000000000000000:ℚ) (8587979403090,8589856745708), powerIntervalFromScaled (953184421681010239/1000000000000000000:ℚ) (9324489657511,9325426154959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (169024243177/102789888000:ℚ) (29571745751599,29719188712498), powerIntervalFromScaled (28278982519/17131648000:ℚ) (29820087166838,29969918019796)⟩,⟨powerIntervalFromScaled (540968547665997933/500000000000000000:ℚ) (11215518808940,11217369022736), powerIntervalFromScaled (1138491836760010239/1000000000000000000:ℚ) (12079566418206,12082848614601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (31862553562160,32032379792521), powerIntervalFromScaled (87779504533/51394944000:ℚ) (32121110172240,32293511707812)⟩,⟨powerIntervalFromScaled (655508938194047933/500000000000000000:ℚ) (14835807064677,14844224670101), powerIntervalFromScaled (1370851205561610239/1000000000000000000:ℚ) (15832262251570,15842726099213)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680)⟩ ![
    ⟨⟨powerIntervalFromScaled (65920114049/41115955200:ℚ) (27984431818028,28116843869006), powerIntervalFromScaled (12972859577/8061952000:ℚ) (28208384177576,28342892192128)⟩,⟨powerIntervalFromScaled (1418353111231297/1562500000000000:ℚ) (8683242435051,8685003027790), powerIntervalFromScaled (240115054842603127/250000000000000000:ℚ) (9428495562798,9429292318642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28278982519/17131648000:ℚ) (29820087166838,29969918019796), powerIntervalFromScaled (170323547051/102789888000:ℚ) (30069553132017,30221792333628)⟩,⟨powerIntervalFromScaled (3410348518965719/3125000000000000:ℚ) (11357348043282,11359426921958), powerIntervalFromScaled (287087558380103127/250000000000000000:ℚ) (12232228327783,12235772972824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (32121110172240,32293511707812), powerIntervalFromScaled (176208661003/102789888000:ℚ) (32380798255355,32555796071553)⟩,⟨powerIntervalFromScaled (1032354552038461/781250000000000:ℚ) (15007478385024,15016241819699), powerIntervalFromScaled (345437651828228127/250000000000000000:ℚ) (16015953471229,16026804572475)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (12972859577/8061952000:ℚ) (28208384177576,28342892192128), powerIntervalFromScaled (166007634091/102789888000:ℚ) (28433303100812,28569924410814)⟩,⟨powerIntervalFromScaled (22862752037671059/25000000000000000:ℚ) (8777787360105,8779430601023), powerIntervalFromScaled (483830672931317961/500000000000000000:ℚ) (9531790554054,9532446895042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170323547051/102789888000:ℚ) (30069553132017,30221792333628), powerIntervalFromScaled (42743299747/25697472000:ℚ) (30320144420952,30474812485674)⟩,⟨powerIntervalFromScaled (27515674423773559/25000000000000000:ℚ) (11498837114479,11501146651530), powerIntervalFromScaled (579075076674317961/500000000000000000:ℚ) (12384578992731,12388388287519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (32380798255355,32555796071553), powerIntervalFromScaled (2947638549/1713164800:ℚ) (32641618564023,32819233692809)⟩,⟨powerIntervalFromScaled (33293787232118559/25000000000000000:ℚ) (15178799826092,15187911206183), powerIntervalFromScaled (696296137031067961/500000000000000000:ℚ) (16199329242964,16210569961017)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (166007634091/102789888000:ℚ) (28433303100812,28569924410814), powerIntervalFromScaled (111476655373/68526592000:ℚ) (28886043172590,29026943257956)⟩,⟨powerIntervalFromScaled (905224230985390071/1000000000000000000:ℚ) (8648077076094,8649880941242), powerIntervalFromScaled (498843882709217129/500000000000000000:ℚ) (9966288968432,9966337293048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42743299747/25697472000:ℚ) (30320144420952,30474812485674), powerIntervalFromScaled (86136251431/51394944000:ℚ) (30824706053281,30984293618313)⟩,⟨powerIntervalFromScaled (1093908362999390071/1000000000000000000:ℚ) (11396735253101,11398878087956), powerIntervalFromScaled (596711400727067129/500000000000000000:ℚ) (12937794118157,12942586869611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (32641618564023,32819233692809), powerIntervalFromScaled (89078808407/51394944000:ℚ) (33166658856753,33349571932079)⟩,⟨powerIntervalFromScaled (1326055777306490071/1000000000000000000:ℚ) (15084331933669,15093251107495), powerIntervalFromScaled (714975316415367129/500000000000000000:ℚ) (16836192998028,16848809877519)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (111476655373/68526592000:ℚ) (28886043172590,29026943257956), powerIntervalFromScaled (42105583007/25697472000:ℚ) (29342657083044,29487905836624)⟩,⟨powerIntervalFromScaled (918031336361293181/1000000000000000000:ℚ) (8827132881828,8828714292661), powerIntervalFromScaled (1011911759122762883/1000000000000000000:ℚ) (10173980044025,10174232390771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86136251431/51394944000:ℚ) (30824706053281,30984293618313), powerIntervalFromScaled (3616079307/2141456000:ℚ) (31333778206315,31498368020148)⟩,⟨powerIntervalFromScaled (1111897624430393181/1000000000000000000:ℚ) (11670755175339,11673348348368), powerIntervalFromScaled (1212957977475162883/1000000000000000000:ℚ) (13247425568436,13252783725788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (33166658856753,33349571932079), powerIntervalFromScaled (11216057543/6424368000:ℚ) (33696237025416,33884532850183)⟩,⟨powerIntervalFromScaled (1346092904777593181/1000000000000000000:ℚ) (15417480481990,15427081248909), powerIntervalFromScaled (1451574460478662883/1000000000000000000:ℚ) (17208323058646,17221760208995)⟩⟩])

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (42105583007/25697472000:ℚ) (29342657083044,29487905836624), powerIntervalFromScaled (339259361993/205579776000:ℚ) (29803149852048,29952817541370)⟩,⟨powerIntervalFromScaled (930534427749028271/1000000000000000000:ℚ) (9003047280687,9004405066515), powerIntervalFromScaled (256458383874932311/250000000000000000:ℚ) (10378505844855,10379060316648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3616079307/2141456000:ℚ) (31333778206315,31498368020148), powerIntervalFromScaled (17487111061/10278988800:ℚ) (31847366984671,32017042253404)⟩,⟨powerIntervalFromScaled (1129646540076128271/1000000000000000000:ℚ) (11943105507225,11946155458281), powerIntervalFromScaled (308064001675782311/250000000000000000:ℚ) (13555542404811,13561473553081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (33696237025416,33884532850183), powerIntervalFromScaled (30126037427/17131648000:ℚ) (34230359009376,34424122833838)⟩,⟨powerIntervalFromScaled (1365892421986228271/1000000000000000000:ℚ) (15748910385857,15759199523843), powerIntervalFromScaled (368241016186632311/250000000000000000:ℚ) (17578921264136,17593186836025)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (339259361993/205579776000:ℚ) (29803149852048,29952817541370), powerIntervalFromScaled (11389135331/6852659200:ℚ) (30267526470055,30421683735511)⟩,⟨powerIntervalFromScaled (942731800787956541/1000000000000000000:ℚ) (9175708443182,9176841945305), powerIntervalFromScaled (519725620025120263/500000000000000000:ℚ) (10579794609336,10580652092763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17487111061/10278988800:ℚ) (31847366984671,32017042253404), powerIntervalFromScaled (44042603621/25697472000:ℚ) (32365478455607,32540322840633)⟩,⟨powerIntervalFromScaled (1147153514050256541/1000000000000000000:ℚ) (12213664532141,12217177115981), powerIntervalFromScaled (625657575281220263/500000000000000000:ℚ) (13862015642984,13868526736076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (34230359009376,34424122833838), powerIntervalFromScaled (45513882109/25697472000:ℚ) (34769030712835,34968348232415)⟩,⟨powerIntervalFromScaled (1385452716520756541/1000000000000000000:ℚ) (16078497287971,16089480937232), powerIntervalFromScaled (747058844870320263/500000000000000000:ℚ) (17947855887267,17962957347591)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (11389135331/6852659200:ℚ) (30267526470055,30421683735511), powerIntervalFromScaled (344088757867/205579776000:ℚ) (30735791898472,30894509751530)⟩,⟨powerIntervalFromScaled (954621779693598077/1000000000000000000:ℚ) (9345007602218,9345916663035), powerIntervalFromScaled (1052763049530753797/1000000000000000000:ℚ) (10777729257813,10778890082887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44042603621/25697472000:ℚ) (32365478455607,32540322840633), powerIntervalFromScaled (29578286393/17131648000:ℚ) (32888118649528,33068216265249)⟩,⟨powerIntervalFromScaled (1164416978248798077/1000000000000000000:ℚ) (12482313106783,12486293599970), powerIntervalFromScaled (1270133700902653797/1000000000000000000:ℚ) (14166718842649,14173816209890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (34769030712835,34968348232415), powerIntervalFromScaled (18335483231/10278988800:ℚ) (35312258005298,35517215358422)⟩,⟨powerIntervalFromScaled (1404772203971598077/1000000000000000000:ℚ) (16406119179753,16417802849470), powerIntervalFromScaled (1515033610219953797/1000000000000000000:ℚ) (18314997536650,18330941674879)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (344088757867/205579776000:ℚ) (30735791898472,30894509751530), powerIntervalFromScaled (86625863951/51394944000:ℚ) (31207951070040,31371300891474)⟩,⟨powerIntervalFromScaled (96620271631302663/100000000000000000:ℚ) (9510838986730,9511523938733), powerIntervalFromScaled (532883585454908497/500000000000000000:ℚ) (10972195652463,10973659603277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29578286393/17131648000:ℚ) (32888118649528,33068216265249), powerIntervalFromScaled (22346127779/12848736000:ℚ) (33415293560476,33600728972050)⟩,⟨powerIntervalFromScaled (118143539141862663/100000000000000000:ℚ) (12748934586544,12753387694432), powerIntervalFromScaled (644354989483708497/500000000000000000:ℚ) (14469528035494,14477217388264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (35312258005298,35517215358422), powerIntervalFromScaled (7693922341/4282912000:ℚ) (35860046722019,36070730487983)⟩,⟨powerIntervalFromScaled (142384932699562663/100000000000000000:ℚ) (16731656340256,16744044915394), powerIntervalFromScaled (767855065280358497/500000000000000000:ℚ) (18680219097141,18697012031762)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (86625863951/51394944000:ℚ) (31207951070040,31371300891474), powerIntervalFromScaled (116306051247/68526592000:ℚ) (31684008889194,31852062427332)⟩,⟨powerIntervalFromScaled (488736494613556227/500000000000000000:ℚ) (9673099760392,9673561415042), powerIntervalFromScaled (539230920187298209/500000000000000000:ℚ) (11163082537291,11164848862802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22346127779/12848736000:ℚ) (33415293560476,33600728972050), powerIntervalFromScaled (90034163053/51394944000:ℚ) (33947009146616,34137867367726)⟩,⟨powerIntervalFromScaled (599103619135356227/500000000000000000:ℚ) (13013414755879,13018344619672), powerIntervalFromScaled (653521167206998209/500000000000000000:ℚ) (14770321657894,14778608096342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (35860046722019,36070730487983), powerIntervalFromScaled (92976720029/51394944000:ℚ) (36412402664440,36628899861296)⟩,⟨powerIntervalFromScaled (721341277212506227/500000000000000000:ℚ) (17054991278764,17068089026948), powerIntervalFromScaled (778072791885498209/500000000000000000:ℚ) (19043395673752,19061042858797)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (116306051247/68526592000:ℚ) (31684008889194,31852062427332), powerIntervalFromScaled (10333319167/6046464000:ℚ) (32163970232421,32336799601422)⟩,⟨powerIntervalFromScaled (247107750723629879/250000000000000000:ℚ) (9831689964988,9831929601477), powerIntervalFromScaled (1090845322388148127/1000000000000000000:ℚ) (11350281482552,11352348907482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90034163053/51394944000:ℚ) (33947009146616,34137867367726), powerIntervalFromScaled (3022793833/1713164800:ℚ) (34483271330708,34679637821360)⟩,⟨powerIntervalFromScaled (303682757159179879/250000000000000000:ℚ) (13275641763249,13281051967136), powerIntervalFromScaled (1325129144381948127/1000000000000000000:ℚ) (15068980487925,15077868507772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (36412402664440,36628899861296), powerIntervalFromScaled (46813185983/25697472000:ℚ) (36969331600629,37191729683094)⟩,⟨powerIntervalFromScaled (365317595104779879/250000000000000000:ℚ) (17376008680810,17389819259266), powerIntervalFromScaled (1576338330555348127/1000000000000000000:ℚ) (19404404538882,19422910770523)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (10333319167/6046464000:ℚ) (32163970232421,32336799601422), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (480508511620937231/500000000000000000:ℚ) (9436469882218,9437255855684), powerIntervalFromScaled (1152186314853371391/1000000000000000000:ℚ) (12291794060711,12295441854382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3022793833/1713164800:ℚ) (34483271330708,34679637821360), powerIntervalFromScaled (5748944929/3212184000:ℚ) (35569459009537,35777100193725)⟩,⟨powerIntervalFromScaled (596473566535287231/500000000000000000:ℚ) (12930283473176,12935062641327), powerIntervalFromScaled (1398074165486271391/1000000000000000000:ℚ) (16292298618097,16303738012190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (36969331600629,37191729683094), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (720776580031337231/500000000000000000:ℚ) (17035546846586,17048601695803), powerIntervalFromScaled (1653503677756771391/1000000000000000000:ℚ) (20803363190339,20825288225145)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T14Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T14Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T14Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T14Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T14Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T14Pack4Fast.wy smallRowParametersB8T14Pack4Fast.wz smallRowParametersB8T14Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB8T15Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(6678395273129/8000000000000:ℚ),(4109443273129/8000000000000:ℚ),(27069/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (559686231/2141456000:ℚ) (529353359349,536504438021)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (920780911050002759/1000000000000000000:ℚ) (8865724801221,8867257580472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (889431979325002759/1000000000000000000:ℚ) (8428881742221,8430950679861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1070728000:ℚ) (211099578811,214851361151), powerIntervalFromScaled (409375663/1284873600:ℚ) (816851171972,826247808014)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (902040259647502759/1000000000000000000:ℚ) (8603741491864,8605599621392)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB8T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (559686231/2141456000:ℚ) (529353359349,536504438021), powerIntervalFromScaled (663312269/2055797760:ℚ) (839721814559,849274450797)⟩,⟨powerIntervalFromScaled (99238589931049271/125000000000000000:ℚ) (7141571191664,7145024291043), powerIntervalFromScaled (445141073229815701/500000000000000000:ℚ) (8440636869709,8442691797482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1381099788763,1393641183897)⟩,⟨powerIntervalFromScaled (92434005767299271/125000000000000000:ℚ) (6438639784663,6442711497035), powerIntervalFromScaled (422297590631815701/500000000000000000:ℚ) (7816299062812,7819064739971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (409375663/1284873600:ℚ) (816851171972,826247808014), powerIntervalFromScaled (6508454567/17131648000:ℚ) (1200871201088,1212549962396)⟩,⟨powerIntervalFromScaled (94697646036061771/125000000000000000:ℚ) (6669932681158,6673812442927), powerIntervalFromScaled (430766182598665701/500000000000000000:ℚ) (8045993351334,8048505569966)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (663312269/2055797760:ℚ) (839721814559,849274450797), powerIntervalFromScaled (12105316877/34263296000:ℚ) (1024334931110,1035048052904)⟩,⟨powerIntervalFromScaled (167636272303847449/200000000000000000:ℚ) (7729865618609,7732724179608), powerIntervalFromScaled (55430080685167401/62500000000000000:ℚ) (8393644707862,8395755500311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1381099788763,1393641183897), powerIntervalFromScaled (437175413/1007744000:ℚ) (1605828133424,1619295120584)⟩,⟨powerIntervalFromScaled (155951330950247449/200000000000000000:ℚ) (6956632147737,6960258045126), powerIntervalFromScaled (52046468346392401/62500000000000000:ℚ) (7656821415134,7659757391311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6508454567/17131648000:ℚ) (1200871201088,1212549962396), powerIntervalFromScaled (42201064583/102789888000:ℚ) (1423268706377,1435995802447)⟩,⟨powerIntervalFromScaled (159617317312987449/200000000000000000:ℚ) (7196458485198,7199858970329), powerIntervalFromScaled (53172897019361151/62500000000000000:ℚ) (7899747272248,7902421972651)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (12105316877/34263296000:ℚ) (1024334931110,1035048052904), powerIntervalFromScaled (9866571953/25697472000:ℚ) (1229034828126,1240856131803)⟩,⟨powerIntervalFromScaled (211337178690996751/250000000000000000:ℚ) (7826473598644,7829228251472), powerIntervalFromScaled (436346495329061/488281250000000:ℚ) (8487082763143,8489082106935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1605828133424,1619295120584), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1849075630585,1863382076972)⟩,⟨powerIntervalFromScaled (195774030061771751/250000000000000000:ℚ) (7000134585387,7003720463785), powerIntervalFromScaled (13054504721914327/15625000000000000:ℚ) (7693663820236,7696560873690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42201064583/102789888000:ℚ) (1423268706377,1435995802447), powerIntervalFromScaled (11337850441/25697472000:ℚ) (1666334959720,1680025612368)⟩,⟨powerIntervalFromScaled (200357941676871751/250000000000000000:ℚ) (7240501388928,7243859220605), powerIntervalFromScaled (26679507653350529/31250000000000000:ℚ) (7940114678447,7942744914991)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB8T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (9866571953/25697472000:ℚ) (1229034828126,1240856131803), powerIntervalFromScaled (42616624993/102789888000:ℚ) (1454141823464,1467001233567)⟩,⟨powerIntervalFromScaled (169614736775458207/200000000000000000:ℚ) (7863302029968,7866016619946), powerIntervalFromScaled (896003460655657037/1000000000000000000:ℚ) (8519878407195,8521838283204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1849075630585,1863382076972), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2111070418082,2126117110476)⟩,⟨powerIntervalFromScaled (156432419237278207/200000000000000000:ℚ) (6987958682955,6991555801461), powerIntervalFromScaled (833999380409757037/1000000000000000000:ℚ) (7673671751385,7676589957247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11337850441/25697472000:ℚ) (1666334959720,1680025612368), powerIntervalFromScaled (3233449263/6852659200:ℚ) (1930354836269,1944908072222)⟩,⟨powerIntervalFromScaled (160056600002358207/200000000000000000:ℚ) (7225367110759,7228739642722), powerIntervalFromScaled (852273447496257037/1000000000000000000:ℚ) (7920168909704,7922821152982)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (42616624993/102789888000:ℚ) (1454141823464,1467001233567), powerIntervalFromScaled (7627827029/17131648000:ℚ) (1699956112710,1713766671096)⟩,⟨powerIntervalFromScaled (846362422369833409/1000000000000000000:ℚ) (7840167681897,7842907466941), powerIntervalFromScaled (893985866460116351/1000000000000000000:ℚ) (8491907683031,8493901231679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2111070418082,2126117110476), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2392029370833,2407704533511)⟩,⟨powerIntervalFromScaled (776968636128333409/1000000000000000000:ℚ) (6920378666278,6924037616126), powerIntervalFromScaled (828293006998316351/1000000000000000000:ℚ) (7597202756468,7600201178477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3233449263/6852659200:ℚ) (1930354836269,1944908072222), powerIntervalFromScaled (25826038063/51394944000:ℚ) (2215597585391,2230896947630)⟩,⟨powerIntervalFromScaled (794649394716433409/1000000000000000000:ℚ) (7151292272891,7154736097733), powerIntervalFromScaled (846364565179616351/1000000000000000000:ℚ) (7840196636891,7842936390462)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (7627827029/17131648000:ℚ) (1699956112710,1713766671096), powerIntervalFromScaled (9783459871/20557977600:ℚ) (1966760394162,1981419046073)⟩,⟨powerIntervalFromScaled (420112601615820491/500000000000000000:ℚ) (7757375869005,7760205016369), powerIntervalFromScaled (887596914051127123/1000000000000000000:ℚ) (8403526151870,8405625228435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2392029370833,2407704533511), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2692159272997,2708339037602)⟩,⟨powerIntervalFromScaled (383766602039370491/500000000000000000:ℚ) (6798129814049,6801898201880), powerIntervalFromScaled (818389588238827123/1000000000000000000:ℚ) (7465063973391,7468198400537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25826038063/51394944000:ℚ) (2215597585391,2230896947630), powerIntervalFromScaled (3223671371/6046464000:ℚ) (2522318626355,2538232812642)⟩,⟨powerIntervalFromScaled (392271913287370491/500000000000000000:ℚ) (7019019997337,7022588381694), powerIntervalFromScaled (836032766783027123/1000000000000000000:ℚ) (7700978545024,7703867840576)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (9783459871/20557977600:ℚ) (1966760394162,1981419046073), powerIntervalFromScaled (6508454567/12848736000:ℚ) (2254821997337,2270210292397)⟩,⟨powerIntervalFromScaled (51854789874264127/62500000000000000:ℚ) (7615722157658,7618701253666), powerIntervalFromScaled (876853998921885881/1000000000000000000:ℚ) (8255571504298,8257844248276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2692159272997,2708339037602), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3011657810895,3028206645054)⟩,⟨powerIntervalFromScaled (47117312670157877/62500000000000000:ℚ) (6622413870885,6626334021184), powerIntervalFromScaled (804314111038385881/1000000000000000000:ℚ) (7278518266043,7281838971058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3223671371/6046464000:ℚ) (2522318626355,2538232812642), powerIntervalFromScaled (2414697937/4282912000:ℚ) (2850761042498,2867144482365)⟩,⟨powerIntervalFromScaled (48123951186964127/62500000000000000:ℚ) (6829807196921,6833547527420), powerIntervalFromScaled (821298175702585881/1000000000000000000:ℚ) (7503796857414,7506891763327)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB8T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (6508454567/12848736000:ℚ) (2254821997337,2270210292397), powerIntervalFromScaled (29184155449/51394944000:ℚ) (2895719859858,2912153596476)⟩,⟨powerIntervalFromScaled (781558633799931759/1000000000000000000:ℚ) (6980095515476,6983699876645), powerIntervalFromScaled (873363333479829659/1000000000000000000:ℚ) (8207675232450,8210003384923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3011657810895,3028206645054), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3709511026742,3726346680002)⟩,⟨powerIntervalFromScaled (700139325447331759/1000000000000000000:ℚ) (5945223345065,5949664131846), powerIntervalFromScaled (797679752124029659/1000000000000000000:ℚ) (7191107837386,7194513478070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/4282912000:ℚ) (2850761042498,2867144482365), powerIntervalFromScaled (1285068497/2055797760:ℚ) (3573728010302,3590558750045)⟩,⟨powerIntervalFromScaled (713718118443031759/1000000000000000000:ℚ) (6114164861158,6118485659886), powerIntervalFromScaled (813769428963729659/1000000000000000000:ℚ) (7403668304005,7406864785198)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (29184155449/51394944000:ℚ) (2895719859858,2912153596476), powerIntervalFromScaled (1077816421/1713164800:ℚ) (3624540703066,3641375992953)⟩,⟨powerIntervalFromScaled (73422102030205459/100000000000000000:ℚ) (6372054488582,6376179268875), powerIntervalFromScaled (826248780949574121/1000000000000000000:ℚ) (7569867493697,7572894323157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3709511026742,3726346680002), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4487018049371,4503467679385)⟩,⟨powerIntervalFromScaled (64801185165885459/100000000000000000:ℚ) (5310716385581,5315544590956), powerIntervalFromScaled (744869664261174121/1000000000000000000:ℚ) (6507310356100,6511326303837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1285068497/2055797760:ℚ) (3573728010302,3590558750045), powerIntervalFromScaled (17638524803/25697472000:ℚ) (4386239790248,4402776621616)⟩,⟨powerIntervalFromScaled (65808095743575459/100000000000000000:ℚ) (5431517908003,5436280363926), powerIntervalFromScaled (758447965905174121/1000000000000000000:ℚ) (6681067792024,6684938019154)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1077816421/1713164800:ℚ) (3624540703066,3641375992953), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5352746157913,5368043474920)⟩,⟨powerIntervalFromScaled (1130404339112847/1953125000000000:ℚ) (4503607723576,4508769284951), powerIntervalFromScaled (382617964846812769/500000000000000000:ℚ) (6768469388450,6772263855201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4487018049371,4503467679385), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (339494097531562769/500000000000000000:ℚ) (5685056737297,5689668758394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17638524803/25697472000:ℚ) (4386239790248,4402776621616), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (344533010487712769/500000000000000000:ℚ) (5808561031896,5813093849407)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T15Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5352746157913,5368043474920), powerIntervalFromScaled (1595946611/1284873600:ℚ) (16042215185457,16077033513239)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (105158652460075729/125000000000000000:ℚ) (7771440256425,7774254312221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (93490281421613229/125000000000000000:ℚ) (6546247818485,6550231684043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17698183461991,17744590456872)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (93490281421613229/125000000000000000:ℚ) (6546247818485,6550231684043)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB8T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (16042215185457,16077033513239), powerIntervalFromScaled (11689756467/8565824000:ℚ) (19696051474318,19757388229815)⟩,⟨powerIntervalFromScaled (35880829038558537/500000000000000000:ℚ) (214324833165,215510747153), powerIntervalFromScaled (600913946513902759/1000000000000000000:ℚ) (4757184863538,4762262455331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20377842806566,20444493927130)⟩,⟨powerIntervalFromScaled (76729793086858537/500000000000000000:ℚ) (649526366766,652081374648), powerIntervalFromScaled (669624516245402759/1000000000000000000:ℚ) (5571055275181,5575736990083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17698183461991,17744590456872), powerIntervalFromScaled (36540547889/25697472000:ℚ) (21542125134815,21618093498740)⟩,⟨powerIntervalFromScaled (118679242865258537/500000000000000000:ℚ) (1227137381373,1230839592955), powerIntervalFromScaled (786984473406402759/1000000000000000000:ℚ) (7050894574133,7054433267013)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (11689756467/8565824000:ℚ) (19696051474318,19757388229815), powerIntervalFromScaled (19109803291/12848736000:ℚ) (23758710596344,23853209665055)⟩,⟨powerIntervalFromScaled (119800347957160057/500000000000000000:ℚ) (1244083635472,1247812398741), powerIntervalFromScaled (854759075315497333/1000000000000000000:ℚ) (7953886184770,7956501184868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20377842806566,20444493927130), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24259999896971,24358825754219)⟩,⟨powerIntervalFromScaled (153889914569560057/500000000000000000:ℚ) (1792618736566,1797048752548), powerIntervalFromScaled (905320684231897333/1000000000000000000:ℚ) (8649421268602,8651223483431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36540547889/25697472000:ℚ) (21542125134815,21618093498740), powerIntervalFromScaled (3969088507/2569747200:ℚ) (25797928362799,25910323554761)⟩,⟨powerIntervalFromScaled (212104030982010057/500000000000000000:ℚ) (2862487238304,2867633394819), powerIntervalFromScaled (1060470464286097333/1000000000000000000:ℚ) (10892856019659,10894195694799)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (19109803291/12848736000:ℚ) (23758710596344,23853209665055), powerIntervalFromScaled (5305970023/3426329600:ℚ) (25945361460968,26059080173680)⟩,⟨powerIntervalFromScaled (33189991070048183/62500000000000000:ℚ) (3972268902274,3977538452175), powerIntervalFromScaled (877633826529501391/1000000000000000000:ℚ) (8266283679139,8268543976187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24259999896971,24358825754219), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26339056273624,26456328164347)⟩,⟨powerIntervalFromScaled (36323049198966933/62500000000000000:ℚ) (4530895670924,4536049160356), powerIntervalFromScaled (917358625596201391/1000000000000000000:ℚ) (8817699049438,8819292311546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3969088507/2569747200:ℚ) (25797928362799,25910323554761), powerIntervalFromScaled (82532107321/51394944000:ℚ) (28082226041480,28215552328989)⟩,⟨powerIntervalFromScaled (45935102110391933/62500000000000000:ℚ) (6381432599019,6385549965197), powerIntervalFromScaled (1093281042060401391/1000000000000000000:ℚ) (11387216523324,11389343883861)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (5305970023/3426329600:ℚ) (25945361460968,26059080173680), powerIntervalFromScaled (41369943763/25697472000:ℚ) (28236578647070,28371351117638)⟩,⟨powerIntervalFromScaled (623963165199093181/1000000000000000000:ℚ) (5025683898380,5030651443091), powerIntervalFromScaled (496895715906139859/500000000000000000:ℚ) (9909563755917,9909693026558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26339056273624,26456328164347), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28510942208294,28648294916586)⟩,⟨powerIntervalFromScaled (663332646464693181/1000000000000000000:ℚ) (5494861773726,5499588206531), powerIntervalFromScaled (510742905853539859/500000000000000000:ℚ) (10314496159694,10314955447061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82532107321/51394944000:ℚ) (28082226041480,28215552328989), powerIntervalFromScaled (14280407417/8565824000:ℚ) (30471775744080,30627918163130)⟩,⟨powerIntervalFromScaled (837649623250293181/1000000000000000000:ℚ) (7722713424622,7725579609681), powerIntervalFromScaled (609724068180739859/500000000000000000:ℚ) (13350801000046,13356350260917)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (41369943763/25697472000:ℚ) (28236578647070,28371351117638), powerIntervalFromScaled (56210037411/34263296000:ℚ) (29421629684793,29567633904324)⟩,⟨powerIntervalFromScaled (786074680290156541/1000000000000000000:ℚ) (7039007468069,7042557258124), powerIntervalFromScaled (246828792948782311/250000000000000000:ℚ) (9815504006625,9815766471712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28510942208294,28648294916586), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29631887405484,29779907766783)⟩,⟨powerIntervalFromScaled (813511036412556541/1000000000000000000:ℚ) (7400239327039,7403439252502), powerIntervalFromScaled (252135639510257311/250000000000000000:ℚ) (10124675008495,10124855403236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14280407417/8565824000:ℚ) (30471775744080,30627918163130), powerIntervalFromScaled (34903045237/20557977600:ℚ) (31706243522455,31874517565024)⟩,⟨powerIntervalFromScaled (1009594389991156541/1000000000000000000:ℚ) (10140059500754,10140262309415), powerIntervalFromScaled (304500884466282311/250000000000000000:ℚ) (13327769606690,13333276190750)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (56210037411/34263296000:ℚ) (29421629684793,29567633904324), powerIntervalFromScaled (85890224707/51394944000:ℚ) (30633095513650,30790810327109)⟩,⟨powerIntervalFromScaled (83478649494512663/100000000000000000:ℚ) (7684238467302,7687145502452), powerIntervalFromScaled (1042393107088653797/1000000000000000000:ℚ) (10623438465520,10624362379787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29631887405484,29779907766783), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30776267125557,30935380738688)⟩,⟨powerIntervalFromScaled (85581226701422663/100000000000000000:ℚ) (7968186196503,7970785339237), powerIntervalFromScaled (1056850148246553797/1000000000000000000:ℚ) (10838731083476,10839986455818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34903045237/20557977600:ℚ) (31706243522455,31874517565024), powerIntervalFromScaled (88832781683/51394944000:ℚ) (32967289709802,33148186471662)⟩,⟨powerIntervalFromScaled (106324787871132663/100000000000000000:ℚ) (10934436540844,10935841243291), powerIntervalFromScaled (1278130721543953797/1000000000000000000:ℚ) (14296830963747,14304181566290)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB8T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (85890224707/51394944000:ℚ) (30633095513650,30790810327109), powerIntervalFromScaled (34986157319/20557977600:ℚ) (31871064291317,32040975136938)⟩,⟨powerIntervalFromScaled (220834916335029879/250000000000000000:ℚ) (8344795207756,8346963672881), powerIntervalFromScaled (548676555667598209/500000000000000000:ℚ) (11449048964618,11451277048473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30776267125557,30935380738688), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31944154807420,32114792765809)⟩,⟨powerIntervalFromScaled (224414206632704879/250000000000000000:ℚ) (8542821238437,8544753396316), powerIntervalFromScaled (552367437111148209/500000000000000000:ℚ) (11561404726376,11563817063883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88832781683/51394944000:ℚ) (32967289709802,33148186471662), powerIntervalFromScaled (60271966849/34263296000:ℚ) (34255000040094,34449017060353)⟩,⟨powerIntervalFromScaled (279189771238829879/250000000000000000:ℚ) (11745156463108,11747873519863), powerIntervalFromScaled (669078651838348209/500000000000000000:ℚ) (15285265945074,15294594958399)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (34986157319/20557977600:ℚ) (31871064291317,32040975136938), powerIntervalFromScaled (353011910371/205579776000:ℚ) (32500014474183,32676207413321)⟩,⟨powerIntervalFromScaled (484892296363300849/500000000000000000:ℚ) (9562314497215,9562929037207), powerIntervalFromScaled (1087984887445871391/1000000000000000000:ℚ) (11306954155623,11308951492676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31944154807420,32114792765809), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32536936801013,32713500291663)⟩,⟨powerIntervalFromScaled (488546822168450849/500000000000000000:ℚ) (9667624218513,9668093472405), powerIntervalFromScaled (1091714175280071391/1000000000000000000:ℚ) (11363452375947,11365541153854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60271966849/34263296000:ℚ) (34255000040094,34449017060353), powerIntervalFromScaled (14591285531/8223191040:ℚ) (34908880711181,35109646430255)⟩,⟨powerIntervalFromScaled (604089083802150849/500000000000000000:ℚ) (13171453886905,13176672340649), powerIntervalFromScaled (1331328789139271391/1000000000000000000:ℚ) (15171782660366,15180879734000)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (353011910371/205579776000:ℚ) (32500014474183,32676207413321), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (497310723709037231/500000000000000000:ℚ) (9921639095292,9921751173522), powerIntervalFromScaled (1114671917934688829/1000000000000000000:ℚ) (11713195661135,11715859417331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32536936801013,32713500291663), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (499156840050537231/500000000000000000:ℚ) (9975410905546,9975446170018), powerIntervalFromScaled (1114671917934688829/1000000000000000000:ℚ) (11713195661135,11715859417331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14591285531/8223191040:ℚ) (34908880711181,35109646430255), powerIntervalFromScaled (5748944929/3212184000:ℚ) (35569459009537,35777100193725)⟩,⟨powerIntervalFromScaled (617754035558937231/500000000000000000:ℚ) (13607683858926,13613712976843), powerIntervalFromScaled (1360559768567588829/1000000000000000000:ℚ) (15659428241329,15669530527916)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB8T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T15Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T15Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (5357254913/12848736000:ℚ) (1472242579383,1485178162650)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (487468587992301391/1000000000000000000:ℚ) (3505927170913,3511207654456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (1017471559/3212184000:ℚ) (806456379686,815781144807)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (518419255448101391/1000000000000000000:ℚ) (3835313822437,3840595177163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1070728000:ℚ) (211099578811,214851361151), powerIntervalFromScaled (120138137/321218400:ℚ) (1160401409977,1171870017902)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (505995851280401391/1000000000000000000:ℚ) (3701984111932,3707270214134)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (5357254913/12848736000:ℚ) (1472242579383,1485178162650), powerIntervalFromScaled (772306339/1511616000:ℚ) (2297642105801,2313123922701)⟩,⟨powerIntervalFromScaled (147031578106210057/500000000000000000:ℚ) (1677281796567,1681587357343), powerIntervalFromScaled (577593850871697333/1000000000000000000:ℚ) (4490297461614,4495462874215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (806456379686,815781144807), powerIntervalFromScaled (536919011/1284873600:ℚ) (1479435183520,1492400751315)⟩,⟨powerIntervalFromScaled (188067736675510057/500000000000000000:ℚ) (2401862259462,2406786564629), powerIntervalFromScaled (644172470841397333/1000000000000000000:ℚ) (5264879956737,5269732082558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1160401409977,1171870017902), powerIntervalFromScaled (1017471559/2141456000:ℚ) (1959840550083,1974479404188)⟩,⟨powerIntervalFromScaled (163963804031860057/500000000000000000:ℚ) (1966336265933,1970933796508), powerIntervalFromScaled (608777967812297333/1000000000000000000:ℚ) (4848270857931,4853313495455)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (772306339/1511616000:ℚ) (2297642105801,2313123922701), powerIntervalFromScaled (28673113463/51394944000:ℚ) (2785827741511,2802132803394)⟩,⟨powerIntervalFromScaled (221353429596008537/500000000000000000:ℚ) (3046381265277,3051585185495), powerIntervalFromScaled (57806716667323311/100000000000000000:ℚ) (4495665996588,4500829862648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1479435183520,1492400751315), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1899892653606,1914355269366)⟩,⟨powerIntervalFromScaled (265742306297408537/500000000000000000:ℚ) (3977122757896,3982391763620), powerIntervalFromScaled (65988785890133311/100000000000000000:ℚ) (5453285994987,5458036190525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/2141456000:ℚ) (1959840550083,1974479404188), powerIntervalFromScaled (6754481291/12848736000:ℚ) (2445694449477,2461471898227)⟩,⟨powerIntervalFromScaled (238386474854358537/500000000000000000:ℚ) (3394283588276,3399553890764), powerIntervalFromScaled (61184732224503311/100000000000000000:ℚ) (4883969120600,4888997386359)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (28673113463/51394944000:ℚ) (2785827741511,2802132803394), powerIntervalFromScaled (51813019/85658240:ℚ) (3325498493672,3342258665322)⟩,⟨powerIntervalFromScaled (471759854360295661/1000000000000000000:ℚ) (3342348306443,3347612085964), powerIntervalFromScaled (601972349381302759/1000000000000000000:ℚ) (4769412280749,4774485324693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1899892653606,1914355269366), powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813)⟩,⟨powerIntervalFromScaled (566618410411195661/1000000000000000000:ℚ) (4366377387190,4371575914224), powerIntervalFromScaled (690565858171802759/1000000000000000000:ℚ) (5827012848970,5831533507766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6754481291/12848736000:ℚ) (2445694449477,2461471898227), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868)⟩,⟨powerIntervalFromScaled (505282468705695661/1000000000000000000:ℚ) (3694373138166,3699659305654), powerIntervalFromScaled (635985678584702759/1000000000000000000:ℚ) (5167560426186,5172461434547)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (51813019/85658240:ℚ) (3325498493672,3342258665322), powerIntervalFromScaled (64590320737/102789888000:ℚ) (3614892075461,3631726752942)⟩,⟨powerIntervalFromScaled (64457936154236771/125000000000000000:ℚ) (3805610676072,3810893672929), powerIntervalFromScaled (145144744496539257/250000000000000000:ℚ) (4524189682067,4529345177091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2639078770774,2655180948404)⟩,⟨powerIntervalFromScaled (76664758710961771/125000000000000000:ℚ) (4901103873356,4906125107641), powerIntervalFromScaled (168831568467514257/250000000000000000:ℚ) (5640386924527,5645026648684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868), powerIntervalFromScaled (15457918393/25697472000:ℚ) (3285343113771,3302084076399)⟩,⟨powerIntervalFromScaled (68578469611024271/125000000000000000:ℚ) (4165627443591,4170868835573), powerIntervalFromScaled (153519628239764257/250000000000000000:ℚ) (4909970717054,4914988278932)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (64590320737/102789888000:ℚ) (3614892075461,3631726752942), powerIntervalFromScaled (33502509337/51394944000:ℚ) (3917452127598,3934251586041)⟩,⟨powerIntervalFromScaled (259035897496149461/500000000000000000:ℚ) (3831564705220,3836846285482), powerIntervalFromScaled (290864137424215701/500000000000000000:ℚ) (4537259797205,4542411370110)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2639078770774,2655180948404), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2914969689979,2931423983444)⟩,⟨powerIntervalFromScaled (309177277625999461/500000000000000000:ℚ) (4959923513857,4964919958375), powerIntervalFromScaled (339654802658565701/500000000000000000:ℚ) (5688982735342,5693592297499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15457918393/25697472000:ℚ) (3285343113771,3302084076399), powerIntervalFromScaled (536919011/856582400:ℚ) (3595305508041,3612138580335)⟩,⟨powerIntervalFromScaled (275141547781449461/500000000000000000:ℚ) (4183974247272,4189212288561), powerIntervalFromScaled (307341585508715701/500000000000000000:ℚ) (4917024685692,4922039309590)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (33502509337/51394944000:ℚ) (3917452127598,3934251586041), powerIntervalFromScaled (23139905537/34263296000:ℚ) (4233270804996,4249919725996)⟩,⟨powerIntervalFromScaled (103338838842007449/200000000000000000:ℚ) (3816711672251,3821994094209), powerIntervalFromScaled (36194266228673651/62500000000000000:ℚ) (4507481580292,4512642010179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2914969689979,2931423983444), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3205826876451,3222523157819)⟩,⟨powerIntervalFromScaled (123886770205547449/200000000000000000:ℚ) (4972556973271,4977547962348), powerIntervalFromScaled (42459781463792401/62500000000000000:ℚ) (5689555662810,5694164865805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/856582400:ℚ) (3595305508041,3612138580335), powerIntervalFromScaled (16757222267/25697472000:ℚ) (3920509104211,3937307647981)⟩,⟨powerIntervalFromScaled (109591080402307449/200000000000000000:ℚ) (4158182700449,4163425419012), powerIntervalFromScaled (38207682600904901/62500000000000000:ℚ) (4877864224412,4882894974566)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646)⟩ ![
    ⟨⟨powerIntervalFromScaled (23139905537/34263296000:ℚ) (4233270804996,4249919725996), powerIntervalFromScaled (141254131159/205579776000:ℚ) (4396180196537,4412708892376)⟩,⟨powerIntervalFromScaled (132040859676671751/250000000000000000:ℚ) (3940922059512,3946194918246), powerIntervalFromScaled (560435279181656399/1000000000000000000:ℚ) (4297047707143,4302262567249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3205826876451,3222523157819), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3356906749788,3373680400897)⟩,⟨powerIntervalFromScaled (158016571963646751/250000000000000000:ℚ) (5121171701181,5126095087347), powerIntervalFromScaled (663179672036156399/1000000000000000000:ℚ) (5493013391035,5497740889902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16757222267/25697472000:ℚ) (3920509104211,3937307647981), powerIntervalFromScaled (11388032157/17131648000:ℚ) (4088862418759,4105594021867)⟩,⟨powerIntervalFromScaled (139718731439396751/250000000000000000:ℚ) (4279607133844,4284825850917), powerIntervalFromScaled (591711449260156399/1000000000000000000:ℚ) (4651288340442,4656403419542)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (141254131159/205579776000:ℚ) (4396180196537,4412708892376), powerIntervalFromScaled (17958603637/25697472000:ℚ) (4562437609590,4578815211910)⟩,⟨powerIntervalFromScaled (262260764715645613/500000000000000000:ℚ) (3901345228752,3906621753359), powerIntervalFromScaled (17389159246600529/31250000000000000:ℚ) (4252581783260,4257806275253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3356906749788,3373680400897), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3511774368614,3528595091930)⟩,⟨powerIntervalFromScaled (314771770714645613/500000000000000000:ℚ) (5091382908571,5096320347133), powerIntervalFromScaled (10318444383845577/15625000000000000:ℚ) (5459224967882,5463971796753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11388032157/17131648000:ℚ) (4088862418759,4105594021867), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4261068858820,4277699259538)⟩,⟨powerIntervalFromScaled (277316562334245613/500000000000000000:ℚ) (4232308076669,4237536739080), powerIntervalFromScaled (18349527302156779/31250000000000000:ℚ) (4599475194383,4604607359229)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081)⟩ ![
    ⟨⟨powerIntervalFromScaled (17958603637/25697472000:ℚ) (4562437609590,4578815211910), powerIntervalFromScaled (2864382883/4030976000:ℚ) (4732053844409,4748248821226)⟩,⟨powerIntervalFromScaled (103989785022278207/200000000000000000:ℚ) (3851832744958,3857113043351), powerIntervalFromScaled (137885154203005681/250000000000000000:ℚ) (4197928811055,4203164226450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3511774368614,3528595091930), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3670444583941,3687281186332)⟩,⟨powerIntervalFromScaled (125209137720158207/200000000000000000:ℚ) (5050170519324,5055126986441), powerIntervalFromScaled (164151735227405681/250000000000000000:ℚ) (5413780440521,5418552794122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4261068858820,4277699259538), powerIntervalFromScaled (7092680069/10278988800:ℚ) (4437142240288,4453636332136)⟩,⟨powerIntervalFromScaled (109882034804078207/200000000000000000:ℚ) (4174296136601,4179535959838), powerIntervalFromScaled (145419372972255681/250000000000000000:ℚ) (4536682029303,4541833776730)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (2864382883/4030976000:ℚ) (4732053844409,4748248821226), powerIntervalFromScaled (14849822497/20557977600:ℚ) (4905039555190,4921019718188)⟩,⟨powerIntervalFromScaled (514449004681619711/1000000000000000000:ℚ) (3792543376890,3797826990887), powerIntervalFromScaled (545701559027357037/1000000000000000000:ℚ) (4133257283595,4138504304143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3670444583941,3687281186332), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3832932003536,3849752408141)⟩,⟨powerIntervalFromScaled (621575735686319711/1000000000000000000:ℚ) (4997658238733,5002638251876), powerIntervalFromScaled (651862485074157037/1000000000000000000:ℚ) (5356812447535,5361616024377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7092680069/10278988800:ℚ) (4437142240288,4453636332136), powerIntervalFromScaled (6018842047/8565824000:ℚ) (4617096171757,4633418013795)⟩,⟨powerIntervalFromScaled (543209175120919711/1000000000000000000:ℚ) (4105748761913,4111000279720), powerIntervalFromScaled (575192719439457037/1000000000000000000:ℚ) (4463093978475,4468267085854)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (14849822497/20557977600:ℚ) (4905039555190,4921019718188), powerIntervalFromScaled (12777301737/17131648000:ℚ) (5261161316967,5276612697365)⟩,⟨powerIntervalFromScaled (490077819742933409/1000000000000000000:ℚ) (3533334824928,3538617020974), powerIntervalFromScaled (548896093287516351/1000000000000000000:ℚ) (4168599804739,4173840661738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3832932003536,3849752408141), powerIntervalFromScaled (574496653/856582400:ℚ) (4169415722282,4186104022902)⟩,⟨powerIntervalFromScaled (599128687189233409/1000000000000000000:ℚ) (4736582668562,4741667821007), powerIntervalFromScaled (656106848452916351/1000000000000000000:ℚ) (5407766761870,5412542452244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/8565824000:ℚ) (4617096171757,4633418013795), powerIntervalFromScaled (9353089039/12848736000:ℚ) (4988699123188,5004565354587)⟩,⟨powerIntervalFromScaled (517282554020733409/1000000000000000000:ℚ) (3823053037726,3828335110464), powerIntervalFromScaled (577690431630816351/1000000000000000000:ℚ) (4491392754954,4496557852776)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (12777301737/17131648000:ℚ) (5261161316967,5276612697365), powerIntervalFromScaled (79078508359/102789888000:ℚ) (5630885367423,5645671509985)⟩,⟨powerIntervalFromScaled (236899978420220491/500000000000000000:ℚ) (3363453218175,3368719787206), powerIntervalFromScaled (531476393625427123/1000000000000000000:ℚ) (3977033042961,3982302058820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4169415722282,4186104022902), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4521337842143,4537755407079)⟩,⟨powerIntervalFromScaled (292295783565520491/500000000000000000:ℚ) (4569873443095,4575014993853), powerIntervalFromScaled (640650953093927123/1000000000000000000:ℚ) (5222948359565,5227821866546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9353089039/12848736000:ℚ) (4988699123188,5004565354587), powerIntervalFromScaled (3871166003/5139494400:ℚ) (5375982686849,5391239774579)⟩,⟨powerIntervalFromScaled (249621565190520491/500000000000000000:ℚ) (3630138138296,3635423955283), powerIntervalFromScaled (558722613003327123/1000000000000000000:ℚ) (4277905880365,4283124968212)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (79078508359/102789888000:ℚ) (5630885367423,5645671509985), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6014292100486,6028271543084)⟩,⟨powerIntervalFromScaled (28366907057470377/62500000000000000:ℚ) (3159085002022,3164316378631), powerIntervalFromScaled (510441501595785881/1000000000000000000:ℚ) (3749524904412,3754810092142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4521337842143,4537755407079), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972)⟩,⟨powerIntervalFromScaled (35388549083170377/62500000000000000:ℚ) (4361863492516,4367063131327), powerIntervalFromScaled (621396254123785881/1000000000000000000:ℚ) (4995553325470,5000534265984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3871166003/5139494400:ℚ) (5375982686849,5391239774579), powerIntervalFromScaled (1557/2000:ℚ) (5779048922779,5793536999354)⟩,⟨powerIntervalFromScaled (29833997955782877/62500000000000000:ℚ) (3400215243257,3405486217806), powerIntervalFromScaled (535931769653185881/1000000000000000000:ℚ) (4025759313748,4031022398833)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6014292100486,6028271543084), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (263130394975812769/500000000000000000:ℚ) (3920230198747,3925505045649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (232067106874731759/1000000000000000000:ℚ) (1187437190180,1191075872656), powerIntervalFromScaled (319404634979762769/500000000000000000:ℚ) (5201061008528,5205945484323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5779048922779,5793536999354), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (274892553861162769/500000000000000000:ℚ) (4178452175724,4183691237687)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14046739977331,14068652261360)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (34896903267/125000000000:ℚ) (1554862386085,1559023348297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12945946866823,12961289038801)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14424495273099,14448755601159)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3171855601159/10000000000000:ℚ) (1873087606498,1877598091466)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14046739977331,14068652261360), powerIntervalFromScaled (32446791259/25697472000:ℚ) (16626213391762,16665032454004)⟩,⟨powerIntervalFromScaled (28813560993418207/200000000000000000:ℚ) (592363746241,594772567920), powerIntervalFromScaled (484653283738485881/1000000000000000000:ℚ) (3476430299267,3481708595940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12945946866823,12961289038801), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15616164242106,15648125617994)⟩,⟨powerIntervalFromScaled (6797698783258207/200000000000000000:ℚ) (72049499276,72561662917), powerIntervalFromScaled (382962600137485881/1000000000000000000:ℚ) (2465719590323,2470681725309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14424495273099,14448755601159), powerIntervalFromScaled (8249630173/6424368000:ℚ) (17248719974966,17291907845739)⟩,⟨powerIntervalFromScaled (36368666908778207/200000000000000000:ℚ) (831972615950,834948451596), powerIntervalFromScaled (547340822911985881/1000000000000000000:ℚ) (4151381352228,4156625265999)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (32446791259/25697472000:ℚ) (16626213391762,16665032454004), powerIntervalFromScaled (263954041/201548800:ℚ) (18004574186616,18053205909882)⟩,⟨powerIntervalFromScaled (69785501197167449/200000000000000000:ℚ) (2152686135530,2157438858918), powerIntervalFromScaled (533214557161247/976562500000000:ℚ) (4136684430866,4141930872675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15616164242106,15648125617994), powerIntervalFromScaled (5471091013/4282912000:ℚ) (17053355220677,17095160649288)⟩,⟨powerIntervalFromScaled (49584518204047449/200000000000000000:ℚ) (1307613668418,1311439052488), powerIntervalFromScaled (7034487194901827/15625000000000000:ℚ) (3121959664895,3127182645312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8249630173/6424368000:ℚ) (17248719974966,17291907845739), powerIntervalFromScaled (17148912283/12848736000:ℚ) (18763768117033,18818015374544)⟩,⟨powerIntervalFromScaled (82235632861247449/200000000000000000:ℚ) (2735140274359,2740236544885), powerIntervalFromScaled (9726447703114327/15625000000000000:ℚ) (5008415957205,5013391210915)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (263954041/201548800:ℚ) (18004574186616,18053205909882), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19442542783739,19501931139934)⟩,⟨powerIntervalFromScaled (52989197898711771/125000000000000000:ℚ) (2859589093350,2864734206467), powerIntervalFromScaled (319015298193965701/500000000000000000:ℚ) (5191815616347,5196704685777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5471091013/4282912000:ℚ) (17053355220677,17095160649288), powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773)⟩,⟨powerIntervalFromScaled (41098960824474271/125000000000000000:ℚ) (1973898775059,1978503082304), powerIntervalFromScaled (274518293785915701/500000000000000000:ℚ) (4170156325224,4175396900856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17148912283/12848736000:ℚ) (18763768117033,18818015374544), powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814)⟩,⟨powerIntervalFromScaled (62479122028924271/125000000000000000:ℚ) (3636396171364,3641682093796), powerIntervalFromScaled (364643853587965701/500000000000000000:ℚ) (6309696605804,6313870179744)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19442542783739,19501931139934), powerIntervalFromScaled (47286884907/34263296000:ℚ) (20183999007044,20249128286176)⟩,⟨powerIntervalFromScaled (532549181847304321/1000000000000000000:ℚ) (3988748541774,3994016209541), powerIntervalFromScaled (650087952150002759/1000000000000000000:ℚ) (5335553891469,5340368897511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773), powerIntervalFromScaled (11591833963/8565824000:ℚ) (19338151174685,19396741635169)⟩,⟨powerIntervalFromScaled (444221964956104321/1000000000000000000:ℚ) (3061601527546,3066809500617), powerIntervalFromScaled (564849287049302759/1000000000000000000:ℚ) (4346505091470,4351708462807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814), powerIntervalFromScaled (36246780377/25697472000:ℚ) (21166365731530,21239294477041)⟩,⟨powerIntervalFromScaled (623103434002304321/1000000000000000000:ℚ) (5015585971379,5020558034508), powerIntervalFromScaled (749104571236502759/1000000000000000000:ℚ) (6561348584884,6565319918767)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (47286884907/34263296000:ℚ) (20183999007044,20249128286176), powerIntervalFromScaled (72137676329/51394944000:ℚ) (20940498625784,21011615080749)⟩,⟨powerIntervalFromScaled (569005621596895661/1000000000000000000:ℚ) (4393237707944,4398429480953), powerIntervalFromScaled (691247201558533969/1000000000000000000:ℚ) (5835401184507,5839916288121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11591833963/8565824000:ℚ) (19338151174685,19396741635169), powerIntervalFromScaled (1041916289/755808000:ℚ) (20134392395264,20199133599405)⟩,⟨powerIntervalFromScaled (484420838360995661/1000000000000000000:ℚ) (3473998396948,3479276497326), powerIntervalFromScaled (609999053424133969/1000000000000000000:ℚ) (4862462882859,4867499851841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36246780377/25697472000:ℚ) (21166365731530,21239294477041), powerIntervalFromScaled (18448216157/12848736000:ℚ) (22002136797061,22081867534061)⟩,⟨powerIntervalFromScaled (667242294045495661/1000000000000000000:ℚ) (5542168152899,5546866998752), powerIntervalFromScaled (798272446889733969/1000000000000000000:ℚ) (7198903318915,7202301446456)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (72137676329/51394944000:ℚ) (20940498625784,21011615080749), powerIntervalFromScaled (29338010119/20557977600:ℚ) (21712087414689,21789440636486)⟩,⟨powerIntervalFromScaled (604412324795356299/1000000000000000000:ℚ) (4797638171854,4802700545870), powerIntervalFromScaled (73139544090193311/100000000000000000:ℚ) (6336315106631,6340467959848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20134392395264,20199133599405), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20948052214729,21019229096055)⟩,⟨powerIntervalFromScaled (523801701743356299/1000000000000000000:ℚ) (3893537701945,3898814881846), powerIntervalFromScaled (65437428685883311/100000000000000000:ℚ) (5386948740432,5391735907789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18448216157/12848736000:ℚ) (22002136797061,22081867534061), powerIntervalFromScaled (12515361417/8565824000:ℚ) (22855454521430,22942281536990)⟩,⟨powerIntervalFromScaled (710576141923056299/1000000000000000000:ℚ) (6074941490749,6079290751166), powerIntervalFromScaled (84667953095233311/100000000000000000:ℚ) (7844453018275,7847188143642)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (29338010119/20557977600:ℚ) (21712087414689,21789440636486), powerIntervalFromScaled (12425395711/8565824000:ℚ) (22498810524471,22582653404803)⟩,⟨powerIntervalFromScaled (319374440500158537/500000000000000000:ℚ) (5200343809829,5205228642814), powerIntervalFromScaled (77050971464095211/100000000000000000:ℚ) (6836620546829,6840354815022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20948052214729,21019229096055), powerIntervalFromScaled (122414859/85658240:ℚ) (21779187706350,21857089360128)⟩,⟨powerIntervalFromScaled (281172680502158537/500000000000000000:ℚ) (4318427645772,4323637639124), powerIntervalFromScaled (69795331017345211/100000000000000000:ℚ) (5918165311588,5922624680934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12515361417/8565824000:ℚ) (22855454521430,22942281536990), powerIntervalFromScaled (9548934047/6424368000:ℚ) (23726374121048,23820595752481)⟩,⟨powerIntervalFromScaled (376542795837208537/500000000000000000:ℚ) (6612275131539,6616203836039), powerIntervalFromScaled (89430394940875211/100000000000000000:ℚ) (8496315474742,8498303725816)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191)⟩ ![
    ⟨⟨powerIntervalFromScaled (12425395711/8565824000:ℚ) (22498810524471,22582653404803), powerIntervalFromScaled (300624195001/205579776000:ℚ) (22897861393245,22985044958728)⟩,⟨powerIntervalFromScaled (695035364613761121/1000000000000000000:ℚ) (5882108146272,5886592002455), powerIntervalFromScaled (767942604682797333/1000000000000000000:ℚ) (6803419921693,6807183638666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21779187706350,21857089360128), powerIntervalFromScaled (74098567337/51394944000:ℚ) (22201326435076,22282700172599)⟩,⟨powerIntervalFromScaled (623073082801661121/1000000000000000000:ℚ) (5015229599699,5020201821757), powerIntervalFromScaled (697708126069897333/1000000000000000000:ℚ) (5915132896413,5919594337274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9548934047/6424368000:ℚ) (23726374121048,23820595752481), powerIntervalFromScaled (25680374771/17131648000:ℚ) (24168451665802,24266483734490)⟩,⟨powerIntervalFromScaled (817791724271461121/1000000000000000000:ℚ) (7457110191807,7460252698994), powerIntervalFromScaled (896086482258997333/1000000000000000000:ℚ) (8521029988701,8522988475550)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (300624195001/205579776000:ℚ) (22897861393245,22985044958728), powerIntervalFromScaled (151519446469/102789888000:ℚ) (23300712500392,23391301195281)⟩,⟨powerIntervalFromScaled (711900961276659881/1000000000000000000:ℚ) (6091470407018,6095807717708), powerIntervalFromScaled (393091187010887959/500000000000000000:ℚ) (7040414235536,7043962713808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74098567337/51394944000:ℚ) (22201326435076,22282700172599), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22627855106644,22712774739741)⟩,⟨powerIntervalFromScaled (642247465459759881/1000000000000000000:ℚ) (5241945367882,5246809247808), powerIntervalFromScaled (359164864233887959/500000000000000000:ℚ) (6171878174944,6176156439307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25680374771/17131648000:ℚ) (24168451665802,24266483734490), powerIntervalFromScaled (310763105/205579776:ℚ) (24614950034306,24716868622214)⟩,⟨powerIntervalFromScaled (838959988532359881/1000000000000000000:ℚ) (7740342367718,7743189743631), powerIntervalFromScaled (459369558357537959/500000000000000000:ℚ) (8837061940274,8838630862087)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707)⟩ ![
    ⟨⟨powerIntervalFromScaled (151519446469/102789888000:ℚ) (23300712500392,23391301195281), powerIntervalFromScaled (814542909/548212736:ℚ) (23707369322379,23801427993441)⟩,⟨powerIntervalFromScaled (728490077241573317/1000000000000000000:ℚ) (6299632558342,6303813924532), powerIntervalFromScaled (804149915908060869/1000000000000000000:ℚ) (7276350922024,7279673751303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22627855106644,22712774739741), powerIntervalFromScaled (25132623737/17131648000:ℚ) (23058780624267,23147320471118)⟩,⟨powerIntervalFromScaled (661204337866773317/1000000000000000000:ℚ) (5469163099024,5473904273466), powerIntervalFromScaled (738739163675760869/1000000000000000000:ℚ) (6429333451987,6433412641055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310763105/205579776:ℚ) (24614950034306,24716868622214), powerIntervalFromScaled (78340428187/51394944000:ℚ) (25065875913718,25171757596099)⟩,⟨powerIntervalFromScaled (859913830632973317/1000000000000000000:ℚ) (8023953257409,8026490208661), powerIntervalFromScaled (941182876173860869/1000000000000000000:ℚ) (9153725359281,9154887677717)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (814542909/548212736:ℚ) (23707369322379,23801427993441), powerIntervalFromScaled (76967072203/51394944000:ℚ) (24117837300003,24215431194360)⟩,⟨powerIntervalFromScaled (744800473428874001/1000000000000000000:ℚ) (6506428635148,6510445305508), powerIntervalFromScaled (410921394372523523/500000000000000000:ℚ) (7511056327385,7514143794115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (23058780624267,23147320471118), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23494109842131,23586344724312)⟩,⟨powerIntervalFromScaled (679941603617674001/1000000000000000000:ℚ) (5696705024208,5701309738383), powerIntervalFromScaled (379467070870123523/500000000000000000:ℚ) (6687315891299,6691180756718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78340428187/51394944000:ℚ) (25065875913718,25171757596099), powerIntervalFromScaled (6582506677/4282912000:ℚ) (25521235945497,25631157788120)⟩,⟨powerIntervalFromScaled (880651132562774001/1000000000000000000:ℚ) (8307772304647,8309984206654), powerIntervalFromScaled (481707724060523523/500000000000000000:ℚ) (9470843372822,9471582758102)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (89/128:ℚ) (4512053921102,4528480277668)⟩ ![
    ⟨⟨powerIntervalFromScaled (76967072203/51394944000:ℚ) (24117837300003,24215431194360), powerIntervalFromScaled (206050425187/137053184000:ℚ) (24324502162802,24423888261006)⟩,⟨powerIntervalFromScaled (193355384391989327/250000000000000000:ℚ) (6874340831016,6878041360891), powerIntervalFromScaled (204578942732330251/250000000000000000:ℚ) (7464081788403,7467217213984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23494109842131,23586344724312), powerIntervalFromScaled (2994994083/2015488000:ℚ) (23713427967371,23807538581821)⟩,⟨powerIntervalFromScaled (177762197945189327/250000000000000000:ℚ) (6080836817471,6085181823203), powerIntervalFromScaled (189170200752705251/250000000000000000:ℚ) (6658372537778,6662262169910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6582506677/4282912000:ℚ) (25521235945497,25631157788120), powerIntervalFromScaled (31725962437/20557977600:ℚ) (25750580831655,25862551806598)⟩,⟨powerIntervalFromScaled (228440350529339327/250000000000000000:ℚ) (8767306872318,8768963194174), powerIntervalFromScaled (240545531372130251/250000000000000000:ℚ) (9453162861810,9453926232794)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4512053921102,4528480277668), powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939)⟩ ![
    ⟨⟨powerIntervalFromScaled (206050425187/137053184000:ℚ) (24324502162802,24423888261006), powerIntervalFromScaled (18251940397/12092928000:ℚ) (24532121838907,24633316601909)⟩,⟨powerIntervalFromScaled (781496446125484909/1000000000000000000:ℚ) (6979285362899,6982890469569), powerIntervalFromScaled (413410925781074281/500000000000000000:ℚ) (7577527432199,7580546315528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2994994083/2015488000:ℚ) (23713427967371,23807538581821), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23933849566164,24029854805732)⟩,⟨powerIntervalFromScaled (720389026582384909/1000000000000000000:ℚ) (6197704860144,6201963839162), powerIntervalFromScaled (383237835972224281/500000000000000000:ℚ) (6784470805401,6788251226023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31725962437/20557977600:ℚ) (25750580831655,25862551806598), powerIntervalFromScaled (79639732061/51394944000:ℚ) (25981036726094,26095076282504)⟩,⟨powerIntervalFromScaled (924104313010784909/1000000000000000000:ℚ) (8912441331127,8913914918344), powerIntervalFromScaled (486498909810824281/500000000000000000:ℚ) (9608566386637,9609117320899)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939), powerIntervalFromScaled (91/128:ℚ) (4737081052374,4753270188278)⟩ ![
    ⟨⟨powerIntervalFromScaled (18251940397/12092928000:ℚ) (24532121838907,24633316601909), powerIntervalFromScaled (124596134287/82231910400:ℚ) (24740696998612,24843716936813)⟩,⟨powerIntervalFromScaled (394750329014389109/500000000000000000:ℚ) (7083803170673,7087310992005), powerIntervalFromScaled (208814431075911213/250000000000000000:ℚ) (7690566731538,7693467066718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23933849566164,24029854805732), powerIntervalFromScaled (154044002107/102789888000:ℚ) (24155375481835,24253294301481)⟩,⟨powerIntervalFromScaled (364836715377239109/500000000000000000:ℚ) (6314565261613,6318735057650), powerIntervalFromScaled (194053865192611213/250000000000000000:ℚ) (6910595115274,6914262938204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79639732061/51394944000:ℚ) (25981036726094,26095076282504), powerIntervalFromScaled (53309705353/34263296000:ℚ) (26212604446448,26328732094021)⟩,⟨powerIntervalFromScaled (467196073373739109/500000000000000000:ℚ) (9057544048566,9058831552680), powerIntervalFromScaled (245939810006111213/250000000000000000:ℚ) (9763978567130,9764313448312)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4737081052374,4753270188278), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (124596134287/82231910400:ℚ) (24740696998612,24843716936813), powerIntervalFromScaled (52116280781/34263296000:ℚ) (24950228310076,25055089983199)⟩,⟨powerIntervalFromScaled (199358477362354767/250000000000000000:ℚ) (7187875144632,7191283897372), powerIntervalFromScaled (421811552562368197/500000000000000000:ℚ) (7803179819242,7805959683342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154044002107/102789888000:ℚ) (24155375481835,24253294301481), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24378006554782,24477857971402)⟩,⟨powerIntervalFromScaled (184725439442929767/250000000000000000:ℚ) (6431397748826,6435475281107), powerIntervalFromScaled (392949951972518197/500000000000000000:ℚ) (7036724610851,7040276528766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53309705353/34263296000:ℚ) (26212604446448,26328732094021), powerIntervalFromScaled (40144691999/25697472000:ℚ) (26445284807620,26563520116438)⟩,⟨powerIntervalFromScaled (236156163558254767/250000000000000000:ℚ) (9202595232527,9203693387703), powerIntervalFromScaled (497233059224318197/500000000000000000:ℚ) (9919378966769,9919494264488)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (93/128:ℚ) (4968071342901,4983966264607)⟩ ![
    ⟨⟨powerIntervalFromScaled (52116280781/34263296000:ℚ) (24950228310076,25055089983199), powerIntervalFromScaled (627810067309/411159552000:ℚ) (25160716439337,25267436456297)⟩,⟨powerIntervalFromScaled (805295939314133217/1000000000000000000:ℚ) (7291482444442,7294790423646), powerIntervalFromScaled (851917712959342107/1000000000000000000:ℚ) (7915347094504,7918004647021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24378006554782,24477857971402), powerIntervalFromScaled (155343305981/102789888000:ℚ) (24601743622505,24703546714750)⟩,⟨powerIntervalFromScaled (748073763784733217/1000000000000000000:ℚ) (6548182346410,6552164609350), powerIntervalFromScaled (795528738804642107/1000000000000000000:ℚ) (7162838727030,7166271511183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40144691999/25697472000:ℚ) (26445284807620,26563520116438), powerIntervalFromScaled (161228419933/102789888000:ℚ) (26679078621804,26799441222166)⟩,⟨powerIntervalFromScaled (954801589068533217/1000000000000000000:ℚ) (9347575336261,9348480958949), powerIntervalFromScaled (1005118189546242107/1000000000000000000:ℚ) (10074639660837,10074747391312)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4968071342901,4983966264607), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (627810067309/411159552000:ℚ) (25160716439337,25267436456297), powerIntervalFromScaled (315112382623/205579776000:ℚ) (25372162050329,25480757069105)⟩,⟨powerIntervalFromScaled (406543244623436927/500000000000000000:ℚ) (7394606493756,7397812072227), powerIntervalFromScaled (860141269642897131/1000000000000000000:ℚ) (8027049217702,8029582700013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155343305981/102789888000:ℚ) (24601743622505,24703546714750), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24826587519622,24930361427730)⟩,⟨powerIntervalFromScaled (378594603781836927/500000000000000000:ℚ) (6664899368430,6668783431314), powerIntervalFromScaled (805101705505397131/1000000000000000000:ℚ) (7288917182304,7292227682230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161228419933/102789888000:ℚ) (26679078621804,26799441222166), powerIntervalFromScaled (5395935729/3426329600:ℚ) (26913986698503,27036496280764)⟩,⟨powerIntervalFromScaled (482461353746786927/500000000000000000:ℚ) (9492465052732,9493175041324), powerIntervalFromScaled (1015715190808797131/1000000000000000000:ℚ) (10229729765280,10230063883327)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428)⟩ ![
    ⟨⟨powerIntervalFromScaled (315112382623/205579776000:ℚ) (25372162050329,25480757069105), powerIntervalFromScaled (210879821061/137053184000:ℚ) (25584565804895,25695052532400)⟩,⟨powerIntervalFromScaled (205201325878562467/250000000000000000:ℚ) (7497228975106,7500330602813), powerIntervalFromScaled (868293499852106491/1000000000000000000:ℚ) (8138267105432,8140674840243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24826587519622,24930361427730), powerIntervalFromScaled (10442840657/6852659200:ℚ) (25052539077895,25158303003512)⟩,⟨powerIntervalFromScaled (191561962610887467/250000000000000000:ℚ) (6781529410545,6785312417204), powerIntervalFromScaled (814618546963306491/1000000000000000000:ℚ) (7414939971268,7418125114476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5395935729/3426329600:ℚ) (26913986698503,27036496280764), powerIntervalFromScaled (162527723807/102789888000:ℚ) (27150009844550,27274686158957)⟩,⟨powerIntervalFromScaled (243746942082912467/250000000000000000:ℚ) (9637245309221,9637756643699), powerIntervalFromScaled (1026256862507806491/1000000000000000000:ℚ) (10384744936999,10385308716984)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (210879821061/137053184000:ℚ) (25584565804895,25695052532400), powerIntervalFromScaled (3969088507/2569747200:ℚ) (25797928362799,25910323554761)⟩,⟨powerIntervalFromScaled (414226064486010057/500000000000000000:ℚ) (7599331824997,7602328028498), powerIntervalFromScaled (876374131047928603/1000000000000000000:ℚ) (8248981925770,8251262316556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (25052539077895,25158303003512), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25279599126250,25387372332262)⟩,⟨powerIntervalFromScaled (387624728136010057/500000000000000000:ℚ) (6898053342566,6901732511047), powerIntervalFromScaled (824079008798028603/1000000000000000000:ℚ) (7540887357506,7543944149171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (162527723807/102789888000:ℚ) (27150009844550,27274686158957), powerIntervalFromScaled (79676453/50190375:ℚ) (27387148864129,27514011720655)⟩,⟨powerIntervalFromScaled (492498266468760057/500000000000000000:ℚ) (9781897262166,9782207003748), powerIntervalFromScaled (1036742947637328603/1000000000000000000:ℚ) (10539665761435,10540462393040)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601)⟩ ![
    ⟨⟨powerIntervalFromScaled (3969088507/2569747200:ℚ) (25797928362799,25910323554761), powerIntervalFromScaled (637468859057/411159552000:ℚ) (26012250381748,26126570842577)⟩,⟨powerIntervalFromScaled (836026715012389831/1000000000000000000:ℚ) (7700897229216,7703786611066), powerIntervalFromScaled (884382893419201391/1000000000000000000:ℚ) (8359175093731,8361326624169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25279599126250,25387372332262), powerIntervalFromScaled (157941913729/102789888000:ℚ) (25507768490800,25617570301157)⟩,⟨powerIntervalFromScaled (784193791357489831/1000000000000000000:ℚ) (7014452301356,7018024923578), powerIntervalFromScaled (833482839277201391/1000000000000000000:ℚ) (7666739866814,7669665389454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (27387148864129,27514011720655), powerIntervalFromScaled (54609009227/34263296000:ℚ) (27625404558789,27754473826978)⟩,⟨powerIntervalFromScaled (994948765145389831/1000000000000000000:ℚ) (9926402292204,9926507582978), powerIntervalFromScaled (1047173191859301391/1000000000000000000:ℚ) (10694473045497,10695505634051)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (637468859057/411159552000:ℚ) (26012250381748,26126570842577), powerIntervalFromScaled (106647259499/68526592000:ℚ) (26227532517398,26343795100065)⟩,⟨powerIntervalFromScaled (843528813514675209/1000000000000000000:ℚ) (7801907618356,7804688856512), powerIntervalFromScaled (22307987995692987/25000000000000000:ℚ) (8468828266905,8470849500302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (25507768490800,25617570301157), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25737047994862,25848897794414)⟩,⟨powerIntervalFromScaled (793080624419875209/1000000000000000000:ℚ) (7130707684083,7134171125487), powerIntervalFromScaled (21070744731565487/25000000000000000:ℚ) (7792478280728,7795269693875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54609009227/34263296000:ℚ) (27625404558789,27754473826978), powerIntervalFromScaled (82238339809/51394944000:ℚ) (27864777727470,27996073336272)⟩,⟨powerIntervalFromScaled (1004844231218775209/1000000000000000000:ℚ) (10070640061979,10070741999425), powerIntervalFromScaled (26438683586210487/25000000000000000:ℚ) (10849147812932,10850419379758)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464)⟩ ![
    ⟨⟨powerIntervalFromScaled (106647259499/68526592000:ℚ) (26227532517398,26343795100065), powerIntervalFromScaled (642298254931/411159552000:ℚ) (26443775423372,26561997029284)⟩,⟨powerIntervalFromScaled (26592443087366287/31250000000000000:ℚ) (7902345663512,7905017510736), powerIntervalFromScaled (90018374575618169/100000000000000000:ℚ) (8577923341306,8579812920017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25737047994862,25848897794414), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25967438458985,26081355693308)⟩,⟨powerIntervalFromScaled (25059678954441287/31250000000000000:ℚ) (7246801141775,7250152840970), powerIntervalFromScaled (85211961215858169/100000000000000000:ℚ) (7918083630363,7920738170233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82238339809/51394944000:ℚ) (27864777727470,27996073336272), powerIntervalFromScaled (33025266311/20557977600:ℚ) (28105269166516,28238811104132)⟩,⟨powerIntervalFromScaled (31708834368841287/31250000000000000:ℚ) (10214586335885,10214898198816), powerIntervalFromScaled (106786515324098169/100000000000000000:ℚ) (11003671299924,11005184782683)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (642298254931/411159552000:ℚ) (26443775423372,26561997029284), powerIntervalFromScaled (161178238217/102789888000:ℚ) (26660979751275,26781177330153)⟩,⟨powerIntervalFromScaled (429157283781267077/500000000000000000:ℚ) (8002194272174,8004755555420), powerIntervalFromScaled (226993827314191017/250000000000000000:ℚ) (8686442447373,8688199092216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25967438458985,26081355693308), powerIntervalFromScaled (7994543477/5139494400:ℚ) (26198940700962,26314944876192)⟩,⟨powerIntervalFromScaled (405340435561917077/500000000000000000:ℚ) (7362714573191,7365952041590), powerIntervalFromScaled (215338015965166017/250000000000000000:ℚ) (8043537190525,8046052169666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33025266311/20557977600:ℚ) (28105269166516,28238811104132), powerIntervalFromScaled (13814665291/8565824000:ℚ) (28346879669696,28482687983419)⟩,⟨powerIntervalFromScaled (512231970938467077/500000000000000000:ℚ) (10358328509970,10358852915900), powerIntervalFromScaled (269531593645841017/250000000000000000:ℚ) (11158024950834,11159783203879)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328)⟩ ![
    ⟨⟨powerIntervalFromScaled (161178238217/102789888000:ℚ) (26660979751275,26781177330153), powerIntervalFromScaled (43141843387/27410636800:ℚ) (26879146150705,27001336700459)⟩,⟨powerIntervalFromScaled (108199717358316471/125000000000000000:ℚ) (8101436584286,8103886204093), powerIntervalFromScaled (915693950900835531/1000000000000000000:ℚ) (8794367946132,8795990455796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (26198940700962,26314944876192), powerIntervalFromScaled (53513507159/34263296000:ℚ) (26431555535857,26549666218526)⟩,⟨powerIntervalFromScaled (102424229229403971/125000000000000000:ℚ) (7478430118954,7481550940407), powerIntervalFromScaled (870526902707535531/1000000000000000000:ℚ) (8168820474093,8171193281044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13814665291/8565824000:ℚ) (28346879669696,28482687983419), powerIntervalFromScaled (166425635429/102789888000:ℚ) (28589610028224,28727704824278)⟩,⟨powerIntervalFromScaled (129273466338578971/125000000000000000:ℚ) (10501848895467,10502588382535), powerIntervalFromScaled (1088330763282735531/1000000000000000000:ℚ) (11312190414121,11314196208852)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (43141843387/27410636800:ℚ) (26879146150705,27001336700459), powerIntervalFromScaled (324771174371/205579776000:ℚ) (27098275269270,27222475835879)⟩,⟨powerIntervalFromScaled (218201863514601909/250000000000000000:ℚ) (8200055968465,8202392898338), powerIntervalFromScaled (923339413731426737/1000000000000000000:ℚ) (8901682425537,8903169675983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (26431555535857,26549666218526), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26665283776022,26785520592890)⟩,⟨powerIntervalFromScaled (207012098143401909/250000000000000000:ℚ) (7593930155965,7596931986382), powerIntervalFromScaled (879643889432526737/1000000000000000000:ℚ) (8293915226644,8296143325576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166425635429/102789888000:ℚ) (28589610028224,28727704824278), powerIntervalFromScaled (83537643683/51394944000:ℚ) (28833461030774,28973862474165)⟩,⟨powerIntervalFromScaled (260963460452576909/250000000000000000:ℚ) (10645130005536,10646087032887), powerIntervalFromScaled (1098478077560026737/1000000000000000000:ℚ) (11466149538436,11468405563663)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158)⟩ ![
    ⟨⟨powerIntervalFromScaled (324771174371/205579776000:ℚ) (27098275269270,27222475835879), powerIntervalFromScaled (651957046679/411159552000:ℚ) (27318367752596,27444595429987)⟩,⟨powerIntervalFromScaled (439971738372418249/500000000000000000:ℚ) (8298036018383,8300259304171), powerIntervalFromScaled (930911443215890491/1000000000000000000:ℚ) (9008368696938,9009719640801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26665283776022,26785520592890), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26900126231120,27022508869009)⟩,⟨powerIntervalFromScaled (418322163710018249/500000000000000000:ℚ) (7709197292058,7712077859027), powerIntervalFromScaled (888702787118090491/1000000000000000000:ℚ) (8418803421326,8420884351681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83537643683/51394944000:ℚ) (28833461030774,28973862474165), powerIntervalFromScaled (55908313101/34263296000:ℚ) (29078433463500,29221161777856)⟩,⟨powerIntervalFromScaled (526731026447618249/500000000000000000:ℚ) (10788154551376,10789331499553), powerIntervalFromScaled (1108568078002790491/1000000000000000000:ℚ) (11619884368840,11622393231147)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (651957046679/411159552000:ℚ) (27318367752596,27444595429987), powerIntervalFromScaled (27265489359/17131648000:ℚ) (27539424244347,27667696174274)⟩,⟨powerIntervalFromScaled (55437848296623183/62500000000000000:ℚ) (8395360549289,8397469308556), powerIntervalFromScaled (23460244679999373/25000000000000000:ℚ) (9114409791698,9115623457671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26900126231120,27022508869009), powerIntervalFromScaled (6770394887/4282912000:ℚ) (27136083708140,27260631913774)⟩,⟨powerIntervalFromScaled (52823838787398183/62500000000000000:ℚ) (7824214360896,7826971463297), powerIntervalFromScaled (22442584028749373/25000000000000000:ℚ) (8543467253932,8545398630054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55908313101/34263296000:ℚ) (29078433463500,29221161777856), powerIntervalFromScaled (247609693/151161600:ℚ) (29324528110053,29469603577473)⟩,⟨powerIntervalFromScaled (66438258989773183/62500000000000000:ℚ) (10930905438509,10932304609844), powerIntervalFromScaled (27965013187996873/25000000000000000:ℚ) (11773377143178,11776141367297)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496)⟩ ![
    ⟨⟨powerIntervalFromScaled (27265489359/17131648000:ℚ) (27539424244347,27667696174274), powerIntervalFromScaled (656786442553/411159552000:ℚ) (27761445386233,27891778758160)⟩,⟨powerIntervalFromScaled (111749188756795447/125000000000000000:ℚ) (8492013594676,8494007016071), powerIntervalFromScaled (472917097932239859/500000000000000000:ℚ) (9219788957960,9220864450185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (27136083708140,27260631913774), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27373157011420,27499890591263)⟩,⟨powerIntervalFromScaled (106707432054207947/125000000000000000:ℚ) (7938964417074,7941595924688), powerIntervalFromScaled (453322689587389859/500000000000000000:ℚ) (8667889138213,8669668648979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (247609693/151161600:ℚ) (29324528110053,29469603577473), powerIntervalFromScaled (169024243177/102789888000:ℚ) (29571745751599,29719188712498)⟩,⟨powerIntervalFromScaled (134062987078120447/125000000000000000:ℚ) (11073365763183,11074989382196), powerIntervalFromScaled (564287595649139859/500000000000000000:ℚ) (11926610288603,11929632317784)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (656786442553/411159552000:ℚ) (27761445386233,27891778758160), powerIntervalFromScaled (65920114049/41115955200:ℚ) (27984431818028,28116843869006)⟩,⟨powerIntervalFromScaled (450453529397697933/500000000000000000:ℚ) (8587979403090,8589856745708), powerIntervalFromScaled (953184421681010239/1000000000000000000:ℚ) (9324489657511,9325426154959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27373157011420,27499890591263), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27611346942665,27740285762757)⟩,⟨powerIntervalFromScaled (431039110657047933/500000000000000000:ℚ) (8053430731460,8055934584572), powerIntervalFromScaled (915528611056110239/1000000000000000000:ℚ) (8792051701360,8793677109797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (169024243177/102789888000:ℚ) (29571745751599,29719188712498), powerIntervalFromScaled (28278982519/17131648000:ℚ) (29820087166838,29969918019796)⟩,⟨powerIntervalFromScaled (540968547665997933/500000000000000000:ℚ) (11215518808940,11217369022736), powerIntervalFromScaled (1138491836760010239/1000000000000000000:ℚ) (12079566418206,12082848614601)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680)⟩ ![
    ⟨⟨powerIntervalFromScaled (65920114049/41115955200:ℚ) (27984431818028,28116843869006), powerIntervalFromScaled (12972859577/8061952000:ℚ) (28208384177576,28342892192128)⟩,⟨powerIntervalFromScaled (1418353111231297/1562500000000000:ℚ) (8683242435051,8685003027790), powerIntervalFromScaled (240115054842603127/250000000000000000:ℚ) (9428495562798,9429292318642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27611346942665,27740285762757), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27850654300967,27981818286766)⟩,⟨powerIntervalFromScaled (5440234397823313/6250000000000000:ℚ) (8167596786707,8169970995702), powerIntervalFromScaled (231088207208553127/250000000000000000:ℚ) (8915937779699,8917406922603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28278982519/17131648000:ℚ) (29820087166838,29969918019796), powerIntervalFromScaled (170323547051/102789888000:ℚ) (30069553132017,30221792333628)⟩,⟨powerIntervalFromScaled (3410348518965719/3125000000000000:ℚ) (11357348043282,11359426921958), powerIntervalFromScaled (287087558380103127/250000000000000000:ℚ) (12232228327783,12235772972824)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (12972859577/8061952000:ℚ) (28208384177576,28342892192128), powerIntervalFromScaled (166007634091/102789888000:ℚ) (28433303100812,28569924410814)⟩,⟨powerIntervalFromScaled (22862752037671059/25000000000000000:ℚ) (8777787360105,8779430601023), powerIntervalFromScaled (483830672931317961/500000000000000000:ℚ) (9531790554054,9532446895042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27850654300967,27981818286766), powerIntervalFromScaled (41272021259/25697472000:ℚ) (28091079882823,28224489019046)⟩,⟨powerIntervalFromScaled (21968427346148559/25000000000000000:ℚ) (8281446272972,8283688917931), powerIntervalFromScaled (466558903342917961/500000000000000000:ℚ) (9039530414553,9040841202102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170323547051/102789888000:ℚ) (30069553132017,30221792333628), powerIntervalFromScaled (42743299747/25697472000:ℚ) (30320144420952,30474812485674)⟩,⟨powerIntervalFromScaled (27515674423773559/25000000000000000:ℚ) (11498837114479,11501146651530), powerIntervalFromScaled (579075076674317961/500000000000000000:ℚ) (12384578992731,12388388287519)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410)⟩ ![
    ⟨⟨powerIntervalFromScaled (166007634091/102789888000:ℚ) (28433303100812,28569924410814), powerIntervalFromScaled (666445234301/411159552000:ℚ) (28659189221768,28797941206335)⟩,⟨powerIntervalFromScaled (92119910604555571/100000000000000000:ℚ) (8871599053994,8873124409658), powerIntervalFromScaled (487393780128167129/500000000000000000:ℚ) (9634358716527,9634874042350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (28091079882823,28224489019046), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28332624482154,28468298812618)⟩,⟨powerIntervalFromScaled (88697678424665571/100000000000000000:ℚ) (8394963083802,8397072314090), powerIntervalFromScaled (470911660442317129/500000000000000000:ℚ) (9162812848271,9163963263629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42743299747/25697472000:ℚ) (30320144420952,30474812485674), powerIntervalFromScaled (2288304679/1370531840:ℚ) (30571861805040,30728979305047)⟩,⟨powerIntervalFromScaled (110988323805955571/100000000000000000:ℚ) (11639969848488,11642511961215), powerIntervalFromScaled (583945685063767129/500000000000000000:ℚ) (12536601565030,12540677630723)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7033543810936,7044854561410), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (666445234301/411159552000:ℚ) (28659189221768,28797941206335), powerIntervalFromScaled (111476655373/68526592000:ℚ) (28886043172590,29026943257956)⟩,⟨powerIntervalFromScaled (927812843080990071/1000000000000000000:ℚ) (8964662595937,8966069600764), powerIntervalFromScaled (122729827972519777/125000000000000000:ℚ) (9736184337820,9736558120471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28332624482154,28468298812618), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28575288890322,28713248517788)⟩,⟨powerIntervalFromScaled (895156369119590071/1000000000000000000:ℚ) (8508131312197,8510105346047), powerIntervalFromScaled (118808643720419777/125000000000000000:ℚ) (9285768520423,9286756619346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2288304679/1370531840:ℚ) (30571861805040,30728979305047), powerIntervalFromScaled (86136251431/51394944000:ℚ) (30824706053281,30984293618313)⟩,⟨powerIntervalFromScaled (1119080101408190071/1000000000000000000:ℚ) (11780730245983,11783506775911), powerIntervalFromScaled (147196707476982277/125000000000000000:ℚ) (12688279370354,12692624248563)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714)⟩ ![
    ⟨⟨powerIntervalFromScaled (111476655373/68526592000:ℚ) (28886043172590,29026943257956), powerIntervalFromScaled (26850985207/16446382080:ℚ) (29113865583546,29256931242953)⟩,⟨powerIntervalFromScaled (467175536419168967/500000000000000000:ℚ) (9056963266014,9058251521618), powerIntervalFromScaled (988814299755662883/1000000000000000000:ℚ) (9837251905344,9837483688475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28575288890322,28713248517788), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28819073896151,28959338982167)⟩,⟨powerIntervalFromScaled (451637822305768967/500000000000000000:ℚ) (8620935246826,8622772370921), powerIntervalFromScaled (959055073677062883/1000000000000000000:ℚ) (9408381064148,9409204974578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86136251431/51394944000:ℚ) (30824706053281,30984293618313), powerIntervalFromScaled (172922154799/102789888000:ℚ) (31078677932290,31240756249506)⟩,⟨powerIntervalFromScaled (564108680453718967/500000000000000000:ℚ) (11921102479503,11924115192792), powerIntervalFromScaled (1187196800410962883/1000000000000000000:ℚ) (12839595905281,12844211558466)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (26850985207/16446382080:ℚ) (29113865583546,29256931242953), powerIntervalFromScaled (42105583007/25697472000:ℚ) (29342657083044,29487905836624)⟩,⟨powerIntervalFromScaled (940813577456893181/1000000000000000000:ℚ) (9148486542651,9149655717176), powerIntervalFromScaled (497857176780315059/500000000000000000:ℚ) (9937546103861,9937635502135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28819073896151,28959338982167), powerIntervalFromScaled (10480418299/6424368000:ℚ) (29063980285942,29206571050691)⟩,⟨powerIntervalFromScaled (911334408717393181/1000000000000000000:ℚ) (8733359368405,8735057937455), powerIntervalFromScaled (483790437483665059/500000000000000000:ℚ) (9530634302649,9531292224312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (172922154799/102789888000:ℚ) (31078677932290,31240756249506), powerIntervalFromScaled (3616079307/2141456000:ℚ) (31333778206315,31498368020148)⟩,⟨powerIntervalFromScaled (1137294812331293181/1000000000000000000:ℚ) (12061070890678,12064321478548), powerIntervalFromScaled (598380285956515059/500000000000000000:ℚ) (12990534834601,12995423146468)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343)⟩ ![
    ⟨⟨powerIntervalFromScaled (42105583007/25697472000:ℚ) (29342657083044,29487905836624), powerIntervalFromScaled (225368008683/137053184000:ℚ) (29572418297639,29719867712303)⟩,⟨powerIntervalFromScaled (947200140957118233/1000000000000000000:ℚ) (9239218100210,9240267927663), powerIntervalFromScaled (250634638148257311/250000000000000000:ℚ) (10036998511552,10037051813114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (29063980285942,29206571050691), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29310008843495,29454945565636)⟩,⟨powerIntervalFromScaled (919332461246918233/1000000000000000000:ℚ) (8845388346203,8846946782519), powerIntervalFromScaled (244011584481582311/250000000000000000:ℚ) (9652512245808,9653002449803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3616079307/2141456000:ℚ) (31333778206315,31498368020148), powerIntervalFromScaled (174221458673/102789888000:ℚ) (31590007637255,31757129749266)⟩,⟨powerIntervalFromScaled (1146312253284218233/1000000000000000000:ℚ) (12200619987576,12204110066725), powerIntervalFromScaled (301566189072332311/250000000000000000:ℚ) (13141079988709,13146242764621)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (225368008683/137053184000:ℚ) (29572418297639,29719867712303), powerIntervalFromScaled (339259361993/205579776000:ℚ) (29803149852048,29952817541370)⟩,⟨powerIntervalFromScaled (953510549208528271/1000000000000000000:ℚ) (9329143806666,9330074086250), powerIntervalFromScaled (40371466649450771/40000000000000000:ℚ) (10135557858887,10135754105551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29310008843495,29454945565636), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29557160350120,29704463366640)⟩,⟨powerIntervalFromScaled (927269603794128271/1000000000000000000:ℚ) (8957007034714,8958423827772), powerIntervalFromScaled (39378049950530771/40000000000000000:ℚ) (9773999086958,9774319915340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (174221458673/102789888000:ℚ) (31590007637255,31757129749266), powerIntervalFromScaled (17487111061/10278988800:ℚ) (31847366984671,32017042253404)⟩,⟨powerIntervalFromScaled (1155269483170128271/1000000000000000000:ℚ) (12339734442136,12343465555168), powerIntervalFromScaled (48628365497586771/40000000000000000:ℚ) (13291215361095,13296654328470)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650)⟩ ![
    ⟨⟨powerIntervalFromScaled (339259361993/205579776000:ℚ) (29803149852048,29952817541370), powerIntervalFromScaled (680933421923/411159552000:ℚ) (30034852369162,30186755993268)⟩,⟨powerIntervalFromScaled (19194891797960743/20000000000000000:ℚ) (9418249721377,9419060316810), powerIntervalFromScaled (507979232912970263/500000000000000000:ℚ) (10233298876162,10233638244155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29557160350120,29704463366640), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29805435584662,29955125290720)⟩,⟨powerIntervalFromScaled (18702912794104743/20000000000000000:ℚ) (9068200470420,9069474176436), powerIntervalFromScaled (496397697785570263/500000000000000000:ℚ) (9895079199763,9895229065130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17487111061/10278988800:ℚ) (31847366984671,32017042253404), powerIntervalFromScaled (58506920849/34263296000:ℚ) (32105857005809,32278106346647)⟩,⟨powerIntervalFromScaled (23283326063206743/20000000000000000:ℚ) (12478399087680,12482372703531), powerIntervalFromScaled (612546750581920263/500000000000000000:ℚ) (13440925105930,13446641914659)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (680933421923/411159552000:ℚ) (30034852369162,30186755993268), powerIntervalFromScaled (11389135331/6852659200:ℚ) (30267526470055,30421683735511)⟩,⟨powerIntervalFromScaled (965902052499356541/1000000000000000000:ℚ) (9506522092934,9507212931778), powerIntervalFromScaled (255638431154055017/250000000000000000:ℚ) (10330207083159,10330689680329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29805435584662,29955125290720), powerIntervalFromScaled (14190441711/8565824000:ℚ) (30054835323513,30206932172292)⟩,⟨powerIntervalFromScaled (942960374049356541/1000000000000000000:ℚ) (9178953868718,9180083110203), powerIntervalFromScaled (250269642073580017/250000000000000000:ℚ) (10015714520291,10015737135230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58506920849/34263296000:ℚ) (32105857005809,32278106346647), powerIntervalFromScaled (44042603621/25697472000:ℚ) (32365478455607,32540322840633)⟩,⟨powerIntervalFromScaled (1173002516164056541/1000000000000000000:ℚ) (12616598916526,12620816430895), powerIntervalFromScaled (308604408782105017/250000000000000000:ℚ) (13590193535721,13596189758574)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (11389135331/6852659200:ℚ) (30267526470055,30421683735511), powerIntervalFromScaled (344088757867/205579776000:ℚ) (30735791898472,30894509751530)⟩,⟨powerIntervalFromScaled (954621779693598077/1000000000000000000:ℚ) (9345007602218,9345916663035), powerIntervalFromScaled (1052763049530753797/1000000000000000000:ℚ) (10777729257813,10778890082887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (30054835323513,30206932172292), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30557011407553,30713984132666)⟩,⟨powerIntervalFromScaled (933352665039398077/1000000000000000000:ℚ) (9042849443961,9044155945380), powerIntervalFromScaled (1034710487644353797/1000000000000000000:ℚ) (10509582160034,10510333316801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44042603621/25697472000:ℚ) (32365478455607,32540322840633), powerIntervalFromScaled (29578286393/17131648000:ℚ) (32888118649528,33068216265249)⟩,⟨powerIntervalFromScaled (1164416978248798077/1000000000000000000:ℚ) (12482313106783,12486293599970), powerIntervalFromScaled (1270133700902653797/1000000000000000000:ℚ) (14166718842649,14173816209890)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (344088757867/205579776000:ℚ) (30735791898472,30894509751530), powerIntervalFromScaled (86625863951/51394944000:ℚ) (31207951070040,31371300891474)⟩,⟨powerIntervalFromScaled (96620271631302663/100000000000000000:ℚ) (9510838986730,9511523938733), powerIntervalFromScaled (532883585454908497/500000000000000000:ℚ) (10972195652463,10973659603277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30557011407553,30713984132666), powerIntervalFromScaled (4322097707/2569747200:ℚ) (31063694764992,31225625871712)⟩,⟨powerIntervalFromScaled (94832466722112663/100000000000000000:ℚ) (9255222961327,9256251603269), powerIntervalFromScaled (525599834466808497/500000000000000000:ℚ) (10754423640478,10755548475096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29578286393/17131648000:ℚ) (32888118649528,33068216265249), powerIntervalFromScaled (22346127779/12848736000:ℚ) (33415293560476,33600728972050)⟩,⟨powerIntervalFromScaled (118143539141862663/100000000000000000:ℚ) (12748934586544,12753387694432), powerIntervalFromScaled (644354989483708497/500000000000000000:ℚ) (14469528035494,14477217388264)⟩⟩])

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (86625863951/51394944000:ℚ) (31207951070040,31371300891474), powerIntervalFromScaled (116306051247/68526592000:ℚ) (31684008889194,31852062427332)⟩,⟨powerIntervalFromScaled (488736494613556227/500000000000000000:ℚ) (9673099760392,9673561415042), powerIntervalFromScaled (539230920187298209/500000000000000000:ℚ) (11163082537291,11164848862802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (31063694764992,31225625871712), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31574891520434,31741863972876)⟩,⟨powerIntervalFromScaled (481523679361156227/500000000000000000:ℚ) (9465565475671,9466312026003), powerIntervalFromScaled (533720997464498209/500000000000000000:ℚ) (10997320457426,10998823935669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22346127779/12848736000:ℚ) (33415293560476,33600728972050), powerIntervalFromScaled (90034163053/51394944000:ℚ) (33947009146616,34137867367726)⟩,⟨powerIntervalFromScaled (599103619135356227/500000000000000000:ℚ) (13013414755879,13018344619672), powerIntervalFromScaled (653521167206998209/500000000000000000:ℚ) (14770321657894,14778608096342)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (116306051247/68526592000:ℚ) (31684008889194,31852062427332), powerIntervalFromScaled (10333319167/6046464000:ℚ) (32163970232421,32336799601422)⟩,⟨powerIntervalFromScaled (247107750723629879/250000000000000000:ℚ) (9831689964988,9831929601477), powerIntervalFromScaled (1090845322388148127/1000000000000000000:ℚ) (11350281482552,11352348907482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31574891520434,31741863972876), powerIntervalFromScaled (43870629007/25697472000:ℚ) (32090607760853,32262704979646)⟩,⟨powerIntervalFromScaled (244379816504629879/250000000000000000:ℚ) (9673767795802,9674228523014), powerIntervalFromScaled (1083435860210548127/1000000000000000000:ℚ) (11238156635612,11240043174944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90034163053/51394944000:ℚ) (33947009146616,34137867367726), powerIntervalFromScaled (3022793833/1713164800:ℚ) (34483271330708,34679637821360)⟩,⟨powerIntervalFromScaled (303682757159179879/250000000000000000:ℚ) (13275641763249,13281051967136), powerIntervalFromScaled (1325129144381948127/1000000000000000000:ℚ) (15068980487925,15077868507772)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (10333319167/6046464000:ℚ) (32163970232421,32336799601422), powerIntervalFromScaled (70749509923/41115955200:ℚ) (32647839948615,32825517626753)⟩,⟨powerIntervalFromScaled (499537593418500849/500000000000000000:ℚ) (9986512468120,9986531822026), powerIntervalFromScaled (1102915908789071391/1000000000000000000:ℚ) (11533686833202,11536053569054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (32090607760853,32262704979646), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32610849536103,32788155396093)⟩,⟨powerIntervalFromScaled (495869469840100849/500000000000000000:ℚ) (9879723292293,9879894958107), powerIntervalFromScaled (1099179685723071391/1000000000000000000:ℚ) (11476818710705,11479092187369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3022793833/1713164800:ℚ) (34483271330708,34679637821360), powerIntervalFromScaled (91333466927/51394944000:ℚ) (35024086000571,35226046664917)⟩,⟨powerIntervalFromScaled (615502648332850849/500000000000000000:ℚ) (13535506060300,13541399638661), powerIntervalFromScaled (1342968812605471391/1000000000000000000:ℚ) (15365387586360,15374881085782)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (70749509923/41115955200:ℚ) (32647839948615,32825517626753), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (504701997430637231/500000000000000000:ℚ) (10137274166768,10137472914937), powerIntervalFromScaled (1114671917934688829/1000000000000000000:ℚ) (11713195661135,11715859417331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32610849536103,32788155396093), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (502852476805037231/500000000000000000:ℚ) (10083207678221,10083327826330), powerIntervalFromScaled (1114671917934688829/1000000000000000000:ℚ) (11713195661135,11715859417331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91333466927/51394944000:ℚ) (35024086000571,35226046664917), powerIntervalFromScaled (5748944929/3212184000:ℚ) (35569459009537,35777100193725)⟩,⟨powerIntervalFromScaled (623514300028437231/500000000000000000:ℚ) (13792900344900,13799279789577), powerIntervalFromScaled (1360559768567588829/1000000000000000000:ℚ) (15659428241329,15669530527916)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T15Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T15Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T15Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T15Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T15Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T15Pack4Fast.wy smallRowParametersB8T15Pack4Fast.wz smallRowParametersB8T15Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB8T16Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(2414697937/3212184000:ℚ)],![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(7049303273129/8000000000000:ℚ),(4211279273129/8000000000000:ℚ),(-1487/250000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (747574441/3212184000:ℚ) (410591851483,416621603309)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (920780911050002759/1000000000000000000:ℚ) (8865724801221,8867257580472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (889431979325002759/1000000000000000000:ℚ) (8428881742221,8430950679861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (559686231/2141456000:ℚ) (529353359349,536504438021)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (920780911050002759/1000000000000000000:ℚ) (8865724801221,8867257580472)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB8T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (410591851483,416621603309), powerIntervalFromScaled (7463809213/25697472000:ℚ) (666996539179,675293981672)⟩,⟨powerIntervalFromScaled (101413345795111771/125000000000000000:ℚ) (7371008060776,7374237255236), powerIntervalFromScaled (451079148623115701/500000000000000000:ℚ) (8605383840893,8607239966107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1381099788763,1393641183897)⟩,⟨powerIntervalFromScaled (92434005767299271/125000000000000000:ℚ) (6438639784663,6442711497035), powerIntervalFromScaled (422297590631815701/500000000000000000:ℚ) (7816299062812,7819064739971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/2141456000:ℚ) (529353359349,536504438021), powerIntervalFromScaled (663312269/2055797760:ℚ) (839721814559,849274450797)⟩,⟨powerIntervalFromScaled (99238589931049271/125000000000000000:ℚ) (7141571191664,7145024291043), powerIntervalFromScaled (445141073229815701/500000000000000000:ℚ) (8440636869709,8442691797482)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (666996539179,675293981672), powerIntervalFromScaled (1491170483/4282912000:ℚ) (992009982862,1002531809067)⟩,⟨powerIntervalFromScaled (168286597180587449/200000000000000000:ℚ) (7773647147306,7776458831717), powerIntervalFromScaled (29042858175844279/31250000000000000:ℚ) (8986638729362,8988017583934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1381099788763,1393641183897), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1849075630585,1863382076972)⟩,⟨powerIntervalFromScaled (151069591822487449/200000000000000000:ℚ) (6641271213463,6645175394347), powerIntervalFromScaled (26811285520894279/31250000000000000:ℚ) (7997388128810,7999954775092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (663312269/2055797760:ℚ) (839721814559,849274450797), powerIntervalFromScaled (9866571953/25697472000:ℚ) (1229034828126,1240856131803)⟩,⟨powerIntervalFromScaled (163520110725867449/200000000000000000:ℚ) (7454567484402,7457712572093), powerIntervalFromScaled (28503091690281779/31250000000000000:ℚ) (8744048677468,8745733964201)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB8T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (992009982862,1002531809067), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1181012753473,1192589188509)⟩,⟨powerIntervalFromScaled (175102977676618207/200000000000000000:ℚ) (8237186881580,8239480940947), powerIntervalFromScaled (919705945182057037/1000000000000000000:ℚ) (8850630712030,8852182540832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1849075630585,1863382076972), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2111070418082,2126117110476)⟩,⟨powerIntervalFromScaled (156432419237278207/200000000000000000:ℚ) (6987958682955,6991555801461), powerIntervalFromScaled (833999380409757037/1000000000000000000:ℚ) (7673671751385,7676589957247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9866571953/25697472000:ℚ) (1229034828126,1240856131803), powerIntervalFromScaled (42616624993/102789888000:ℚ) (1454141823464,1467001233567)⟩,⟨powerIntervalFromScaled (169614736775458207/200000000000000000:ℚ) (7863302029968,7866016619946), powerIntervalFromScaled (896003460655657037/1000000000000000000:ℚ) (8519878407195,8521838283204)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1181012753473,1192589188509), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1388047185101,1400619576316)⟩,⟨powerIntervalFromScaled (877677131847833409/1000000000000000000:ℚ) (8266878674703,8269138279817), powerIntervalFromScaled (921298773459216351/1000000000000000000:ℚ) (8872999231156,8874522816522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2111070418082,2126117110476), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2392029370833,2407704533511)⟩,⟨powerIntervalFromScaled (776968636128333409/1000000000000000000:ℚ) (6920378666278,6924037616126), powerIntervalFromScaled (828293006998316351/1000000000000000000:ℚ) (7597202756468,7600201178477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42616624993/102789888000:ℚ) (1454141823464,1467001233567), powerIntervalFromScaled (7627827029/17131648000:ℚ) (1699956112710,1713766671096)⟩,⟨powerIntervalFromScaled (846362422369833409/1000000000000000000:ℚ) (7840167681897,7842907466941), powerIntervalFromScaled (893985866460116351/1000000000000000000:ℚ) (8491907683031,8493901231679)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1388047185101,1400619576316), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1613367934420,1626863354712)⟩,⟨powerIntervalFromScaled (437840386183870491/500000000000000000:ℚ) (8239463600101,8241755022999), powerIntervalFromScaled (918787806812027123/1000000000000000000:ℚ) (8837745115699,8839313177609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2392029370833,2407704533511), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2692159272997,2708339037602)⟩,⟨powerIntervalFromScaled (383766602039370491/500000000000000000:ℚ) (6798129814049,6801898201880), powerIntervalFromScaled (818389588238827123/1000000000000000000:ℚ) (7465063973391,7468198400537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7627827029/17131648000:ℚ) (1699956112710,1713766671096), powerIntervalFromScaled (9783459871/20557977600:ℚ) (1966760394162,1981419046073)⟩,⟨powerIntervalFromScaled (420112601615820491/500000000000000000:ℚ) (7757375869005,7760205016369), powerIntervalFromScaled (887596914051127123/1000000000000000000:ℚ) (8403526151870,8405625228435)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1613367934420,1626863354712), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1857215368432,1871547255358)⟩,⟨powerIntervalFromScaled (54346433855757877/62500000000000000:ℚ) (8155355266694,8157743486975), powerIntervalFromScaled (912193244896085881/1000000000000000000:ℚ) (8745367580921,8747051227512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2692159272997,2708339037602), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3011657810895,3028206645054)⟩,⟨powerIntervalFromScaled (47117312670157877/62500000000000000:ℚ) (6622413870885,6626334021184), powerIntervalFromScaled (804314111038385881/1000000000000000000:ℚ) (7278518266043,7281838971058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9783459871/20557977600:ℚ) (1966760394162,1981419046073), powerIntervalFromScaled (6508454567/12848736000:ℚ) (2254821997337,2270210292397)⟩,⟨powerIntervalFromScaled (51854789874264127/62500000000000000:ℚ) (7615722157658,7618701253666), powerIntervalFromScaled (876853998921885881/1000000000000000000:ℚ) (8255571504298,8257844248276)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB8T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1857215368432,1871547255358), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2401390088138,2417083485569)⟩,⟨powerIntervalFromScaled (831065644890631759/1000000000000000000:ℚ) (7634327768739,7637287383733), powerIntervalFromScaled (913123996370329659/1000000000000000000:ℚ) (8758387167092,8760054607685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3011657810895,3028206645054), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3709511026742,3726346680002)⟩,⟨powerIntervalFromScaled (700139325447331759/1000000000000000000:ℚ) (5945223345065,5949664131846), powerIntervalFromScaled (797679752124029659/1000000000000000000:ℚ) (7191107837386,7194513478070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6508454567/12848736000:ℚ) (2254821997337,2270210292397), powerIntervalFromScaled (29184155449/51394944000:ℚ) (2895719859858,2912153596476)⟩,⟨powerIntervalFromScaled (781558633799931759/1000000000000000000:ℚ) (6980095515476,6983699876645), powerIntervalFromScaled (873363333479829659/1000000000000000000:ℚ) (8207675232450,8210003384923)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2401390088138,2417083485569), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3022265536330,3038823870605)⟩,⟨powerIntervalFromScaled (79447623253685459/100000000000000000:ℚ) (7149019212712,7152465207898), powerIntervalFromScaled (875681758121574121/1000000000000000000:ℚ) (8239477129931,8241768537158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3709511026742,3726346680002), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4487018049371,4503467679385)⟩,⟨powerIntervalFromScaled (64801185165885459/100000000000000000:ℚ) (5310716385581,5315544590956), powerIntervalFromScaled (744869664261174121/1000000000000000000:ℚ) (6507310356100,6511326303837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29184155449/51394944000:ℚ) (2895719859858,2912153596476), powerIntervalFromScaled (1077816421/1713164800:ℚ) (3624540703066,3641375992953)⟩,⟨powerIntervalFromScaled (73422102030205459/100000000000000000:ℚ) (6372054488582,6376179268875), powerIntervalFromScaled (826248780949574121/1000000000000000000:ℚ) (7569867493697,7572894323157)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3022265536330,3038823870605), powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030)⟩,⟨powerIntervalFromScaled (10373572684605901/15625000000000000:ℚ) (5501823372939,5506545782609), powerIntervalFromScaled (412731723183612769/500000000000000000:ℚ) (7559374290297,7562411986963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4487018049371,4503467679385), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (339494097531562769/500000000000000000:ℚ) (5685056737297,5689668758394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1077816421/1713164800:ℚ) (3624540703066,3641375992953), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5352746157913,5368043474920)⟩,⟨powerIntervalFromScaled (1130404339112847/1953125000000000:ℚ) (4503607723576,4508769284951), powerIntervalFromScaled (382617964846812769/500000000000000000:ℚ) (6768469388450,6772263855201)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T16Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8437433549077,8443982108598)⟩,⟨powerIntervalFromScaled (1416458945701/5000000000000:ℚ) (1588419368468,1592621301592), powerIntervalFromScaled (732587035729768241/1000000000000000000:ℚ) (6351379302684,6355520358295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10889381675370,10893638510286)⟩,⟨powerIntervalFromScaled (191630744857/5000000000000:ℚ) (85846448246,86434939231), powerIntervalFromScaled (553984422453468241/1000000000000000000:ℚ) (4225089178203,4230319291957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5352746157913,5368043474920), powerIntervalFromScaled (4269709643/4282912000:ℚ) (9932615608741,9932922265746)⟩,⟨powerIntervalFromScaled (671988867127/5000000000000:ℚ) (535268793104,537523662162), powerIntervalFromScaled (647331390761168241/1000000000000000000:ℚ) (5302583599838,5307416091006)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8437433549077,8443982108598), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66600060070525729/125000000000000000:ℚ) (3991494442494,3996761787140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10889381675370,10893638510286), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (508113659957885881/1000000000000000000:ℚ) (3724607692253,3729893467916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4269709643/4282912000:ℚ) (9932615608741,9932922265746), powerIntervalFromScaled (1595946611/1284873600:ℚ) (16042215185457,16077033513239)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (425853389661985881/1000000000000000000:ℚ) (2878696886020,2883848800785)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB8T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16886072419189,16926702331692)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (317845356701602759/1000000000000000000:ℚ) (1878773941578,1883289922364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20377842806566,20444493927130)⟩,⟨powerIntervalFromScaled (76729793086858537/500000000000000000:ℚ) (649526366766,652081374648), powerIntervalFromScaled (669624516245402759/1000000000000000000:ℚ) (5571055275181,5575736990083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (16042215185457,16077033513239), powerIntervalFromScaled (11689756467/8565824000:ℚ) (19696051474318,19757388229815)⟩,⟨powerIntervalFromScaled (35880829038558537/500000000000000000:ℚ) (214324833165,215510747153), powerIntervalFromScaled (600913946513902759/1000000000000000000:ℚ) (4757184863538,4762262455331)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16886072419189,16926702331692), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20407623847694,20474509532685)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (516889062078497333/1000000000000000000:ℚ) (3818811599239,3824093907228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20377842806566,20444493927130), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24259999896971,24358825754219)⟩,⟨powerIntervalFromScaled (153889914569560057/500000000000000000:ℚ) (1792618736566,1797048752548), powerIntervalFromScaled (905320684231897333/1000000000000000000:ℚ) (8649421268602,8651223483431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11689756467/8565824000:ℚ) (19696051474318,19757388229815), powerIntervalFromScaled (19109803291/12848736000:ℚ) (23758710596344,23853209665055)⟩,⟨powerIntervalFromScaled (119800347957160057/500000000000000000:ℚ) (1244083635472,1247812398741), powerIntervalFromScaled (854759075315497333/1000000000000000000:ℚ) (7953886184770,7956501184868)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20407623847694,20474509532685), powerIntervalFromScaled (37128082913/25697472000:ℚ) (22304394081631,22386621214429)⟩,⟨powerIntervalFromScaled (12245698890985683/62500000000000000:ℚ) (927642037195,930814575091), powerIntervalFromScaled (510387930604401391/1000000000000000000:ℚ) (3748950893537,3754236097492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24259999896971,24358825754219), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26339056273624,26456328164347)⟩,⟨powerIntervalFromScaled (36323049198966933/62500000000000000:ℚ) (4530895670924,4536049160356), powerIntervalFromScaled (917358625596201391/1000000000000000000:ℚ) (8817699049438,8819292311546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19109803291/12848736000:ℚ) (23758710596344,23853209665055), powerIntervalFromScaled (5305970023/3426329600:ℚ) (25945361460968,26059080173680)⟩,⟨powerIntervalFromScaled (33189991070048183/62500000000000000:ℚ) (3972268902274,3977538452175), powerIntervalFromScaled (877633826529501391/1000000000000000000:ℚ) (8266283679139,8268543976187)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (22304394081631,22386621214429), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24292727903141,24391837923762)⟩,⟨powerIntervalFromScaled (259866427265393181/1000000000000000000:ℚ) (1400512384098,1404471118817), powerIntervalFromScaled (297920056212339859/500000000000000000:ℚ) (4698705655870,4703804372495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26339056273624,26456328164347), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28510942208294,28648294916586)⟩,⟨powerIntervalFromScaled (663332646464693181/1000000000000000000:ℚ) (5494861773726,5499588206531), powerIntervalFromScaled (510742905853539859/500000000000000000:ℚ) (10314496159694,10314955447061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5305970023/3426329600:ℚ) (25945361460968,26059080173680), powerIntervalFromScaled (41369943763/25697472000:ℚ) (28236578647070,28371351117638)⟩,⟨powerIntervalFromScaled (623963165199093181/1000000000000000000:ℚ) (5025683898380,5030651443091), powerIntervalFromScaled (496895715906139859/500000000000000000:ℚ) (9909563755917,9909693026558)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24292727903141,24391837923762), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26373273328993,26490855328218)⟩,⟨powerIntervalFromScaled (32189631677992663/100000000000000000:ℚ) (1913804899943,1918354195219), powerIntervalFromScaled (169909328546132311/250000000000000000:ℚ) (5692986547791,5697593598268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28510942208294,28648294916586), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30776267125557,30935380738688)⟩,⟨powerIntervalFromScaled (74371774729522663/100000000000000000:ℚ) (6492636004462,6496663956380), powerIntervalFromScaled (281022463807882311/250000000000000000:ℚ) (11857628642848,11860534261632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41369943763/25697472000:ℚ) (28236578647070,28371351117638), powerIntervalFromScaled (85890224707/51394944000:ℚ) (30633095513650,30790810327109)⟩,⟨powerIntervalFromScaled (71628139117282663/100000000000000000:ℚ) (6146222625094,6150519893480), powerIntervalFromScaled (277408203518407311/250000000000000000:ℚ) (11636144467623,11638680243789)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26373273328993,26490855328218), powerIntervalFromScaled (81672234251/51394944000:ℚ) (27448322362559,27575750815490)⟩,⟨powerIntervalFromScaled (114339361718604879/250000000000000000:ℚ) (3194550594794,3199789406891), powerIntervalFromScaled (325415339595198209/500000000000000000:ℚ) (5344448380834,5349258619711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30776267125557,30935380738688), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31944154807420,32114792765809)⟩,⟨powerIntervalFromScaled (224414206632704879/250000000000000000:ℚ) (8542821238437,8544753396316), powerIntervalFromScaled (552367437111148209/500000000000000000:ℚ) (11561404726376,11563817063883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85890224707/51394944000:ℚ) (30633095513650,30790810327109), powerIntervalFromScaled (34986157319/20557977600:ℚ) (31871064291317,32040975136938)⟩,⟨powerIntervalFromScaled (220834916335029879/250000000000000000:ℚ) (8344795207756,8346963672881), powerIntervalFromScaled (548676555667598209/500000000000000000:ℚ) (11449048964618,11451277048473)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (27448322362559,27575750815490), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (244726118127837231/500000000000000000:ℚ) (3526757512811,3532039325820), powerIntervalFromScaled (688798922721871391/1000000000000000000:ℚ) (5805276974174,5809811946885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31944154807420,32114792765809), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (469517740370887231/500000000000000000:ℚ) (9123275934523,9124478042198), powerIntervalFromScaled (1152186314853371391/1000000000000000000:ℚ) (12291794060711,12295441854382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34986157319/20557977600:ℚ) (31871064291317,32040975136938), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (465863214565737231/500000000000000000:ℚ) (9019875261956,9021211395943), powerIntervalFromScaled (1152186314853371391/1000000000000000000:ℚ) (12291794060711,12295441854382)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T16Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T16Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1363814134157,1376277711349)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (487468587992301391/1000000000000000000:ℚ) (3505927170913,3511207654456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (1017471559/3212184000:ℚ) (806456379686,815781144807)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (518419255448101391/1000000000000000000:ℚ) (3835313822437,3840595177163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (5357254913/12848736000:ℚ) (1472242579383,1485178162650)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (487468587992301391/1000000000000000000:ℚ) (3505927170913,3511207654456)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1363814134157,1376277711349), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2091461892492,2106458581406)⟩,⟨powerIntervalFromScaled (157364845170960057/500000000000000000:ℚ) (1851969856980,1856459713958), powerIntervalFromScaled (588436695394297333/1000000000000000000:ℚ) (4613785824458,4618913353621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (806456379686,815781144807), powerIntervalFromScaled (536919011/1284873600:ℚ) (1479435183520,1492400751315)⟩,⟨powerIntervalFromScaled (188067736675510057/500000000000000000:ℚ) (2401862259462,2406786564629), powerIntervalFromScaled (644172470841397333/1000000000000000000:ℚ) (5264879956737,5269732082558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5357254913/12848736000:ℚ) (1472242579383,1485178162650), powerIntervalFromScaled (772306339/1511616000:ℚ) (2297642105801,2313123922701)⟩,⟨powerIntervalFromScaled (147031578106210057/500000000000000000:ℚ) (1677281796567,1681587357343), powerIntervalFromScaled (577593850871697333/1000000000000000000:ℚ) (4490297461614,4495462874215)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2091461892492,2106458581406), powerIntervalFromScaled (13692872393/25697472000:ℚ) (2519202676286,2535111512005)⟩,⟨powerIntervalFromScaled (234704494165458537/500000000000000000:ℚ) (3318080410102,3323340745416), powerIntervalFromScaled (59868518800413311/100000000000000000:ℚ) (4731468974890,4736555984069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1479435183520,1492400751315), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1899892653606,1914355269366)⟩,⟨powerIntervalFromScaled (265742306297408537/500000000000000000:ℚ) (3977122757896,3982391763620), powerIntervalFromScaled (65988785890133311/100000000000000000:ℚ) (5453285994987,5458036190525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (772306339/1511616000:ℚ) (2297642105801,2313123922701), powerIntervalFromScaled (28673113463/51394944000:ℚ) (2785827741511,2802132803394)⟩,⟨powerIntervalFromScaled (221353429596008537/500000000000000000:ℚ) (3046381265277,3051585185495), powerIntervalFromScaled (57806716667323311/100000000000000000:ℚ) (4495665996588,4500829862648)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (13692872393/25697472000:ℚ) (2519202676286,2535111512005), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868)⟩,⟨powerIntervalFromScaled (505282468705695661/1000000000000000000:ℚ) (3694373138166,3699659305654), powerIntervalFromScaled (628634855903802759/1000000000000000000:ℚ) (5080666472264,5085608905032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1899892653606,1914355269366), powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813)⟩,⟨powerIntervalFromScaled (566618410411195661/1000000000000000000:ℚ) (4366377387190,4371575914224), powerIntervalFromScaled (690565858171802759/1000000000000000000:ℚ) (5827012848970,5831533507766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28673113463/51394944000:ℚ) (2785827741511,2802132803394), powerIntervalFromScaled (51813019/85658240:ℚ) (3325498493672,3342258665322)⟩,⟨powerIntervalFromScaled (471759854360295661/1000000000000000000:ℚ) (3342348306443,3347612085964), powerIntervalFromScaled (601972349381302759/1000000000000000000:ℚ) (4769412280749,4774485324693)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3242694058690,3259412163280)⟩,⟨powerIntervalFromScaled (69111868525011771/125000000000000000:ℚ) (4212973996871,4218206506544), powerIntervalFromScaled (153519628239764257/250000000000000000:ℚ) (4909970717054,4914988278932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2639078770774,2655180948404)⟩,⟨powerIntervalFromScaled (76664758710961771/125000000000000000:ℚ) (4901103873356,4906125107641), powerIntervalFromScaled (168831568467514257/250000000000000000:ℚ) (5640386924527,5645026648684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/85658240:ℚ) (3325498493672,3342258665322), powerIntervalFromScaled (64590320737/102789888000:ℚ) (3614892075461,3631726752942)⟩,⟨powerIntervalFromScaled (64457936154236771/125000000000000000:ℚ) (3805610676072,3810893672929), powerIntervalFromScaled (145144744496539257/250000000000000000:ℚ) (4524189682067,4529345177091)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3242694058690,3259412163280), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3506016809074,3522836349372)⟩,⟨powerIntervalFromScaled (279606659329599461/500000000000000000:ℚ) (4283387566010,4288605455691), powerIntervalFromScaled (309474038262765701/500000000000000000:ℚ) (4966869595965,4971863046700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2639078770774,2655180948404), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2914969689979,2931423983444)⟩,⟨powerIntervalFromScaled (309177277625999461/500000000000000000:ℚ) (4959923513857,4964919958375), powerIntervalFromScaled (339654802658565701/500000000000000000:ℚ) (5688982735342,5693592297499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64590320737/102789888000:ℚ) (3614892075461,3631726752942), powerIntervalFromScaled (33502509337/51394944000:ℚ) (3917452127598,3934251586041)⟩,⟨powerIntervalFromScaled (259035897496149461/500000000000000000:ℚ) (3831564705220,3836846285482), powerIntervalFromScaled (290864137424215701/500000000000000000:ℚ) (4537259797205,4542411370110)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3506016809074,3522836349372), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3780547068088,3797376195641)⟩,⟨powerIntervalFromScaled (112389709449107449/200000000000000000:ℚ) (4313983282228,4319194299795), powerIntervalFromScaled (38765736969448651/62500000000000000:ℚ) (4982137924768,4987124745830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2914969689979,2931423983444), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3205826876451,3222523157819)⟩,⟨powerIntervalFromScaled (123886770205547449/200000000000000000:ℚ) (4972556973271,4977547962348), powerIntervalFromScaled (42459781463792401/62500000000000000:ℚ) (5689555662810,5694164865805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33502509337/51394944000:ℚ) (3917452127598,3934251586041), powerIntervalFromScaled (23139905537/34263296000:ℚ) (4233270804996,4249919725996)⟩,⟨powerIntervalFromScaled (103338838842007449/200000000000000000:ℚ) (3816711672251,3821994094209), powerIntervalFromScaled (36194266228673651/62500000000000000:ℚ) (4507481580292,4512642010179)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3780547068088,3797376195641), powerIntervalFromScaled (13408164853/20557977600:ℚ) (3922038078427,3938836160631)⟩,⟨powerIntervalFromScaled (143887677970296751/250000000000000000:ℚ) (4467146535356,4472318511481), powerIntervalFromScaled (605707652872456399/1000000000000000000:ℚ) (4812643929363,4817700533783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3205826876451,3222523157819), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3356906749788,3373680400897)⟩,⟨powerIntervalFromScaled (158016571963646751/250000000000000000:ℚ) (5121171701181,5126095087347), powerIntervalFromScaled (663179672036156399/1000000000000000000:ℚ) (5493013391035,5497740889902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23139905537/34263296000:ℚ) (4233270804996,4249919725996), powerIntervalFromScaled (141254131159/205579776000:ℚ) (4396180196537,4412708892376)⟩,⟨powerIntervalFromScaled (132040859676671751/250000000000000000:ℚ) (3940922059512,3946194918246), powerIntervalFromScaled (560435279181656399/1000000000000000000:ℚ) (4297047707143,4302262567249)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (3922038078427,3938836160631), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4066358390767,4083100802957)⟩,⟨powerIntervalFromScaled (287046485163295613/500000000000000000:ℚ) (4450651802429,4455828349959), powerIntervalFromScaled (18870853365694279/31250000000000000:ℚ) (4791328815097,4796393594907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3356906749788,3373680400897), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3511774368614,3528595091930)⟩,⟨powerIntervalFromScaled (314771770714645613/500000000000000000:ℚ) (5091382908571,5096320347133), powerIntervalFromScaled (10318444383845577/15625000000000000:ℚ) (5459224967882,5463971796753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (141254131159/205579776000:ℚ) (4396180196537,4412708892376), powerIntervalFromScaled (17958603637/25697472000:ℚ) (4562437609590,4578815211910)⟩,⟨powerIntervalFromScaled (262260764715645613/500000000000000000:ℚ) (3901345228752,3906621753359), powerIntervalFromScaled (17389159246600529/31250000000000000:ℚ) (4252581783260,4257806275253)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4066358390767,4083100802957), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4213516889563,4230178465530)⟩,⟨powerIntervalFromScaled (114351192136198207/200000000000000000:ℚ) (4424247995617,4429431677979), powerIntervalFromScaled (150287134673580681/250000000000000000:ℚ) (4759894186546,4764970774523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3511774368614,3528595091930), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3670444583941,3687281186332)⟩,⟨powerIntervalFromScaled (125209137720158207/200000000000000000:ℚ) (5050170519324,5055126986441), powerIntervalFromScaled (164151735227405681/250000000000000000:ℚ) (5413780440521,5418552794122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17958603637/25697472000:ℚ) (4562437609590,4578815211910), powerIntervalFromScaled (2864382883/4030976000:ℚ) (4732053844409,4748248821226)⟩,⟨powerIntervalFromScaled (103989785022278207/200000000000000000:ℚ) (3851832744958,3857113043351), powerIntervalFromScaled (137885154203005681/250000000000000000:ℚ) (4197928811055,4203164226450)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4213516889563,4230178465530), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4363522342262,4380077380038)⟩,⟨powerIntervalFromScaled (568543238496619711/1000000000000000000:ℚ) (4388031041440,4393224142129), powerIntervalFromScaled (597555254511957037/1000000000000000000:ℚ) (4718448318177,4723540019198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3670444583941,3687281186332), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3832932003536,3849752408141)⟩,⟨powerIntervalFromScaled (621575735686319711/1000000000000000000:ℚ) (4997658238733,5002638251876), powerIntervalFromScaled (651862485074157037/1000000000000000000:ℚ) (5356812447535,5361616024377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2864382883/4030976000:ℚ) (4732053844409,4748248821226), powerIntervalFromScaled (14849822497/20557977600:ℚ) (4905039555190,4921019718188)⟩,⟨powerIntervalFromScaled (514449004681619711/1000000000000000000:ℚ) (3792543376890,3797826990887), powerIntervalFromScaled (545701559027357037/1000000000000000000:ℚ) (4133257283595,4138504304143)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4363522342262,4380077380038), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4672108614277,4688371354763)⟩,⟨powerIntervalFromScaled (548901954003133409/1000000000000000000:ℚ) (4168664731301,4173905576579), powerIntervalFromScaled (603047814580316351/1000000000000000000:ℚ) (4781846919560,4786915292436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3832932003536,3849752408141), powerIntervalFromScaled (574496653/856582400:ℚ) (4169415722282,4186104022902)⟩,⟨powerIntervalFromScaled (599128687189233409/1000000000000000000:ℚ) (4736582668562,4741667821007), powerIntervalFromScaled (656106848452916351/1000000000000000000:ℚ) (5407766761870,5412542452244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14849822497/20557977600:ℚ) (4905039555190,4921019718188), powerIntervalFromScaled (12777301737/17131648000:ℚ) (5261161316967,5276612697365)⟩,⟨powerIntervalFromScaled (490077819742933409/1000000000000000000:ℚ) (3533334824928,3538617020974), powerIntervalFromScaled (548896093287516351/1000000000000000000:ℚ) (4168599804739,4173840661738)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4672108614277,4688371354763), powerIntervalFromScaled (37424291353/51394944000:ℚ) (4992185131255,5008046475652)⟩,⟨powerIntervalFromScaled (268781230136870491/500000000000000000:ℚ) (4043639964211,4048900660013), powerIntervalFromScaled (590381663894427123/1000000000000000000:ℚ) (4636048112561,4641168303655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4169415722282,4186104022902), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4521337842143,4537755407079)⟩,⟨powerIntervalFromScaled (292295783565520491/500000000000000000:ℚ) (4569873443095,4575014993853), powerIntervalFromScaled (640650953093927123/1000000000000000000:ℚ) (5222948359565,5227821866546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12777301737/17131648000:ℚ) (5261161316967,5276612697365), powerIntervalFromScaled (79078508359/102789888000:ℚ) (5630885367423,5645671509985)⟩,⟨powerIntervalFromScaled (236899978420220491/500000000000000000:ℚ) (3363453218175,3368719787206), powerIntervalFromScaled (531476393625427123/1000000000000000000:ℚ) (3977033042961,3982302058820)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (4992185131255,5008046475652), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5323818147507,5339164904658)⟩,⟨powerIntervalFromScaled (32673823547632877/62500000000000000:ℚ) (3882477130485,3887755200221), powerIntervalFromScaled (574311525212585881/1000000000000000000:ℚ) (4453123586063,4458299454136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4521337842143,4537755407079), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972)⟩,⟨powerIntervalFromScaled (35388549083170377/62500000000000000:ℚ) (4361863492516,4367063131327), powerIntervalFromScaled (621396254123785881/1000000000000000000:ℚ) (4995553325470,5000534265984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79078508359/102789888000:ℚ) (5630885367423,5645671509985), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6014292100486,6028271543084)⟩,⟨powerIntervalFromScaled (28366907057470377/62500000000000000:ℚ) (3159085002022,3164316378631), powerIntervalFromScaled (510441501595785881/1000000000000000000:ℚ) (3749524904412,3754810092142)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5323818147507,5339164904658), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (232067106874731759/1000000000000000000:ℚ) (1187437190180,1191075872656), powerIntervalFromScaled (297654092624762769/500000000000000000:ℚ) (4692588037799,4697688904194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4888807300407,4904808818972), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (232067106874731759/1000000000000000000:ℚ) (1187437190180,1191075872656), powerIntervalFromScaled (319404634979762769/500000000000000000:ℚ) (5201061008528,5205945484323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6014292100486,6028271543084), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (263130394975812769/500000000000000000:ℚ) (3920230198747,3925505045649)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12239023791606,12250372290700)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12945946866823,12961289038801)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14046739977331,14068652261360)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (34896903267/125000000000:ℚ) (1554862386085,1559023348297)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12239023791606,12250372290700), powerIntervalFromScaled (894817157/755808000:ℚ) (14449198035868,14473613514701)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (265511389808185881/1000000000000000000:ℚ) (1445110702704,1449130269719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12945946866823,12961289038801), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15616164242106,15648125617994)⟩,⟨powerIntervalFromScaled (6797698783258207/200000000000000000:ℚ) (72049499276,72561662917), powerIntervalFromScaled (382962600137485881/1000000000000000000:ℚ) (2465719590323,2470681725309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14046739977331,14068652261360), powerIntervalFromScaled (32446791259/25697472000:ℚ) (16626213391762,16665032454004)⟩,⟨powerIntervalFromScaled (28813560993418207/200000000000000000:ℚ) (592363746241,594772567920), powerIntervalFromScaled (484653283738485881/1000000000000000000:ℚ) (3476430299267,3481708595940)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14449198035868,14473613514701), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15629054792571,15661101827909)⟩,⟨powerIntervalFromScaled (26245194079287449/200000000000000000:ℚ) (516941878172,519145513153), powerIntervalFromScaled (9587540572994279/31250000000000000:ℚ) (1784311130037,1788732546598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15616164242106,15648125617994), powerIntervalFromScaled (5471091013/4282912000:ℚ) (17053355220677,17095160649288)⟩,⟨powerIntervalFromScaled (49584518204047449/200000000000000000:ℚ) (1307613668418,1311439052488), powerIntervalFromScaled (7034487194901827/15625000000000000:ℚ) (3121959664895,3127182645312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32446791259/25697472000:ℚ) (16626213391762,16665032454004), powerIntervalFromScaled (263954041/201548800:ℚ) (18004574186616,18053205909882)⟩,⟨powerIntervalFromScaled (69785501197167449/200000000000000000:ℚ) (2152686135530,2157438858918), powerIntervalFromScaled (533214557161247/976562500000000:ℚ) (4136684430866,4141930872675)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15629054792571,15661101827909), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198)⟩,⟨powerIntervalFromScaled (23295205473149271/125000000000000000:ℚ) (862298626057,865338445931), powerIntervalFromScaled (188900552007165701/500000000000000000:ℚ) (2417393053415,2422326781250)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5471091013/4282912000:ℚ) (17053355220677,17095160649288), powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773)⟩,⟨powerIntervalFromScaled (41098960824474271/125000000000000000:ℚ) (1973898775059,1978503082304), powerIntervalFromScaled (274518293785915701/500000000000000000:ℚ) (4170156325224,4175396900856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263954041/201548800:ℚ) (18004574186616,18053205909882), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19442542783739,19501931139934)⟩,⟨powerIntervalFromScaled (52989197898711771/125000000000000000:ℚ) (2859589093350,2864734206467), powerIntervalFromScaled (319015298193965701/500000000000000000:ℚ) (5191815616347,5196704685777)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17493219368479,17538151757389)⟩,⟨powerIntervalFromScaled (274214350115704321/1000000000000000000:ℚ) (1514723556766,1518834142419), powerIntervalFromScaled (378990299271302759/1000000000000000000:ℚ) (2428500675295,2433441054235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773), powerIntervalFromScaled (11591833963/8565824000:ℚ) (19338151174685,19396741635169)⟩,⟨powerIntervalFromScaled (444221964956104321/1000000000000000000:ℚ) (3061601527546,3066809500617), powerIntervalFromScaled (564849287049302759/1000000000000000000:ℚ) (4346505091470,4351708462807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19442542783739,19501931139934), powerIntervalFromScaled (47286884907/34263296000:ℚ) (20183999007044,20249128286176)⟩,⟨powerIntervalFromScaled (532549181847304321/1000000000000000000:ℚ) (3988748541774,3994016209541), powerIntervalFromScaled (650087952150002759/1000000000000000000:ℚ) (5335553891469,5340368897511)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17493219368479,17538151757389), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18139932654785,18189554924292)⟩,⟨powerIntervalFromScaled (299927657740395661/1000000000000000000:ℚ) (1726298269499,1730658071067), powerIntervalFromScaled (409041185912833969/1000000000000000000:ℚ) (2714429237810,2719516600115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11591833963/8565824000:ℚ) (19338151174685,19396741635169), powerIntervalFromScaled (1041916289/755808000:ℚ) (20134392395264,20199133599405)⟩,⟨powerIntervalFromScaled (484420838360995661/1000000000000000000:ℚ) (3473998396948,3479276497326), powerIntervalFromScaled (609999053424133969/1000000000000000000:ℚ) (4862462882859,4867499851841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47286884907/34263296000:ℚ) (20183999007044,20249128286176), powerIntervalFromScaled (72137676329/51394944000:ℚ) (20940498625784,21011615080749)⟩,⟨powerIntervalFromScaled (569005621596895661/1000000000000000000:ℚ) (4393237707944,4398429480953), powerIntervalFromScaled (691247201558533969/1000000000000000000:ℚ) (5835401184507,5839916288121)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18139932654785,18189554924292), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18799372416582,18853886559073)⟩,⟨powerIntervalFromScaled (324355727695456299/1000000000000000000:ℚ) (1935171858940,1939741020630), powerIntervalFromScaled (43784003316063311/100000000000000000:ℚ) (2997652450235,3002842657616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20134392395264,20199133599405), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20948052214729,21019229096055)⟩,⟨powerIntervalFromScaled (523801701743356299/1000000000000000000:ℚ) (3893537701945,3898814881846), powerIntervalFromScaled (65437428685883311/100000000000000000:ℚ) (5386948740432,5391735907789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72137676329/51394944000:ℚ) (20940498625784,21011615080749), powerIntervalFromScaled (29338010119/20557977600:ℚ) (21712087414689,21789440636486)⟩,⟨powerIntervalFromScaled (604412324795356299/1000000000000000000:ℚ) (4797638171854,4802700545870), powerIntervalFromScaled (73139544090193311/100000000000000000:ℚ) (6336315106631,6340467959848)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18799372416582,18853886559073), powerIntervalFromScaled (138426044297/102789888000:ℚ) (19133876488768,19190913166241)⟩,⟨powerIntervalFromScaled (73842488962924699/200000000000000000:ℚ) (2337648640625,2342532444723), powerIntervalFromScaled (43133569078475211/100000000000000000:ℚ) (2932915302557,2938085529125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20948052214729,21019229096055), powerIntervalFromScaled (72799263463/51394944000:ℚ) (21361431967447,21435934839957)⟩,⟨powerIntervalFromScaled (116816084925864699/200000000000000000:ℚ) (4564046012215,4569189378322), powerIntervalFromScaled (65583785815635211/100000000000000000:ℚ) (5404532987022,5409310467734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29338010119/20557977600:ℚ) (21712087414689,21789440636486), powerIntervalFromScaled (295794799127/205579776000:ℚ) (22103554381413,22184120616153)⟩,⟨powerIntervalFromScaled (132096788925064699/200000000000000000:ℚ) (5460473157051,5465219277173), powerIntervalFromScaled (73065643577595211/100000000000000000:ℚ) (6326978223565,6331138363224)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (19133876488768,19190913166241), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19471576232680,19531186961120)⟩,⟨powerIntervalFromScaled (190463894204108537/500000000000000000:ℚ) (2446631956557,2451583035610), powerIntervalFromScaled (222143230863167029/500000000000000000:ℚ) (3062249970376,3067458113697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72799263463/51394944000:ℚ) (21361431967447,21435934839957), powerIntervalFromScaled (122414859/85658240:ℚ) (21779187706350,21857089360128)⟩,⟨powerIntervalFromScaled (301841668138058537/500000000000000000:ℚ) (4789199670729,4794265259702), powerIntervalFromScaled (338438350813567029/500000000000000000:ℚ) (5659286234197,5663914299218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (295794799127/205579776000:ℚ) (22103554381413,22184120616153), powerIntervalFromScaled (12425395711/8565824000:ℚ) (22498810524471,22582653404803)⟩,⟨powerIntervalFromScaled (338947788836358537/500000000000000000:ℚ) (5671716887196,5676337234250), powerIntervalFromScaled (374716553047317029/500000000000000000:ℚ) (6565546623468,6569514464661)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19471576232680,19531186961120), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19812476268072,19874712898928)⟩,⟨powerIntervalFromScaled (392311935434661121/1000000000000000000:ℚ) (2554018047766,2559028589841), powerIntervalFromScaled (456909398702797333/1000000000000000000:ℚ) (3189986530621,3195224417683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21779187706350,21857089360128), powerIntervalFromScaled (74098567337/51394944000:ℚ) (22201326435076,22282700172599)⟩,⟨powerIntervalFromScaled (623073082801661121/1000000000000000000:ℚ) (5015229599699,5020201821757), powerIntervalFromScaled (697708126069897333/1000000000000000000:ℚ) (5915132896413,5919594337274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12425395711/8565824000:ℚ) (22498810524471,22582653404803), powerIntervalFromScaled (300624195001/205579776000:ℚ) (22897861393245,22985044958728)⟩,⟨powerIntervalFromScaled (695035364613761121/1000000000000000000:ℚ) (5882108146272,5886592002455), powerIntervalFromScaled (767942604682797333/1000000000000000000:ℚ) (6803419921693,6807183638666)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19812476268072,19874712898928), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20156581184517,20221495902899)⟩,⟨powerIntervalFromScaled (403362448759359881/1000000000000000000:ℚ) (2659633685904,2664696380115), powerIntervalFromScaled (234600922391787959/500000000000000000:ℚ) (3315944742895,3321204762929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74098567337/51394944000:ℚ) (22201326435076,22282700172599), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22627855106644,22712774739741)⟩,⟨powerIntervalFromScaled (642247465459759881/1000000000000000000:ℚ) (5241945367882,5246809247808), powerIntervalFromScaled (359164864233887959/500000000000000000:ℚ) (6171878174944,6176156439307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (300624195001/205579776000:ℚ) (22897861393245,22985044958728), powerIntervalFromScaled (151519446469/102789888000:ℚ) (23300712500392,23391301195281)⟩,⟨powerIntervalFromScaled (711900961276659881/1000000000000000000:ℚ) (6091470407018,6095807717708), powerIntervalFromScaled (393091187010887959/500000000000000000:ℚ) (7040414235536,7043962713808)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20156581184517,20221495902899), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20503895541838,20571540864748)⟩,⟨powerIntervalFromScaled (414076945654073317/1000000000000000000:ℚ) (2763313490391,2768421517423), powerIntervalFromScaled (481161203038760869/1000000000000000000:ℚ) (3439951711182,3445226805952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22627855106644,22712774739741), powerIntervalFromScaled (25132623737/17131648000:ℚ) (23058780624267,23147320471118)⟩,⟨powerIntervalFromScaled (661204337866773317/1000000000000000000:ℚ) (5469163099024,5473904273466), powerIntervalFromScaled (738739163675760869/1000000000000000000:ℚ) (6429333451987,6433412641055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151519446469/102789888000:ℚ) (23300712500392,23391301195281), powerIntervalFromScaled (814542909/548212736:ℚ) (23707369322379,23801427993441)⟩,⟨powerIntervalFromScaled (728490077241573317/1000000000000000000:ℚ) (6299632558342,6303813924532), powerIntervalFromScaled (804149915908060869/1000000000000000000:ℚ) (7276350922024,7279673751303)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20503895541838,20571540864748), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20854423870536,20924852645111)⟩,⟨powerIntervalFromScaled (424453095374774001/1000000000000000000:ℚ) (2864899464890,2870046486647), powerIntervalFromScaled (246392466910073523/500000000000000000:ℚ) (3561841479885,3567125133235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (23058780624267,23147320471118), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23494109842131,23586344724312)⟩,⟨powerIntervalFromScaled (679941603617674001/1000000000000000000:ℚ) (5696705024208,5701309738383), powerIntervalFromScaled (379467070870123523/500000000000000000:ℚ) (6687315891299,6691180756718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (814542909/548212736:ℚ) (23707369322379,23801427993441), powerIntervalFromScaled (76967072203/51394944000:ℚ) (24117837300003,24215431194360)⟩,⟨powerIntervalFromScaled (744800473428874001/1000000000000000000:ℚ) (6506428635148,6510445305508), powerIntervalFromScaled (410921394372523523/500000000000000000:ℚ) (7511056327385,7514143794115)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (89/128:ℚ) (4512053921102,4528480277668)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20854423870536,20924852645111), powerIntervalFromScaled (289121423287/205579776000:ℚ) (21030894682018,21102735102796)⟩,⟨powerIntervalFromScaled (111770048655314327/250000000000000000:ℚ) (3090379227432,3095594566870), powerIntervalFromScaled (121550113777080251/250000000000000000:ℚ) (3492630824621,3497910366681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23494109842131,23586344724312), powerIntervalFromScaled (2994994083/2015488000:ℚ) (23713427967371,23807538581821)⟩,⟨powerIntervalFromScaled (177762197945189327/250000000000000000:ℚ) (6080836817471,6085181823203), powerIntervalFromScaled (189170200752705251/250000000000000000:ℚ) (6658372537778,6662262169910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76967072203/51394944000:ℚ) (24117837300003,24215431194360), powerIntervalFromScaled (206050425187/137053184000:ℚ) (24324502162802,24423888261006)⟩,⟨powerIntervalFromScaled (193355384391989327/250000000000000000:ℚ) (6874340831016,6878041360891), powerIntervalFromScaled (204578942732330251/250000000000000000:ℚ) (7464081788403,7467217213984)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4512053921102,4528480277668), powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939)⟩ ![
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (21030894682018,21102735102796), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21208170672205,21281436073989)⟩,⟨powerIntervalFromScaled (452135698047084909/1000000000000000000:ℚ) (3141486652277,3146714127449), powerIntervalFromScaled (245816899385074281/500000000000000000:ℚ) (3549710909414,3554993982828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2994994083/2015488000:ℚ) (23713427967371,23807538581821), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23933849566164,24029854805732)⟩,⟨powerIntervalFromScaled (720389026582384909/1000000000000000000:ℚ) (6197704860144,6201963839162), powerIntervalFromScaled (383237835972224281/500000000000000000:ℚ) (6784470805401,6788251226023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (206050425187/137053184000:ℚ) (24324502162802,24423888261006), powerIntervalFromScaled (18251940397/12092928000:ℚ) (24532121838907,24633316601909)⟩,⟨powerIntervalFromScaled (781496446125484909/1000000000000000000:ℚ) (6979285362899,6982890469569), powerIntervalFromScaled (413410925781074281/500000000000000000:ℚ) (7577527432199,7580546315528)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939), powerIntervalFromScaled (91/128:ℚ) (4737081052374,4753270188278)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21208170672205,21281436073989), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21386252399346,21460956157725)⟩,⟨powerIntervalFromScaled (228552770679289109/500000000000000000:ℚ) (3191984294655,3197222587773), powerIntervalFromScaled (124245411598711213/250000000000000000:ℚ) (3606176120727,3611461390511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23933849566164,24029854805732), powerIntervalFromScaled (154044002107/102789888000:ℚ) (24155375481835,24253294301481)⟩,⟨powerIntervalFromScaled (364836715377239109/500000000000000000:ℚ) (6314565261613,6318735057650), powerIntervalFromScaled (194053865192611213/250000000000000000:ℚ) (6910595115274,6914262938204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18251940397/12092928000:ℚ) (24532121838907,24633316601909), powerIntervalFromScaled (124596134287/82231910400:ℚ) (24740696998612,24843716936813)⟩,⟨powerIntervalFromScaled (394750329014389109/500000000000000000:ℚ) (7083803170673,7087310992005), powerIntervalFromScaled (208814431075911213/250000000000000000:ℚ) (7690566731538,7693467066718)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4737081052374,4753270188278), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21386252399346,21460956157725), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21565140419934,21641295951173)⟩,⟨powerIntervalFromScaled (115497362380704767/250000000000000000:ℚ) (3241854745864,3247102596378), powerIntervalFromScaled (251121850961068197/500000000000000000:ℚ) (3662008227585,3667294420693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154044002107/102789888000:ℚ) (24155375481835,24253294301481), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24378006554782,24477857971402)⟩,⟨powerIntervalFromScaled (184725439442929767/250000000000000000:ℚ) (6431397748826,6435475281107), powerIntervalFromScaled (392949951972518197/500000000000000000:ℚ) (7036724610851,7040276528766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124596134287/82231910400:ℚ) (24740696998612,24843716936813), powerIntervalFromScaled (52116280781/34263296000:ℚ) (24950228310076,25055089983199)⟩,⟨powerIntervalFromScaled (199358477362354767/250000000000000000:ℚ) (7187875144632,7191283897372), powerIntervalFromScaled (421811552562368197/500000000000000000:ℚ) (7803179819242,7805959683342)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (93/128:ℚ) (4968071342901,4983966264607)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21565140419934,21641295951173), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21744835288718,21822456049657)⟩,⟨powerIntervalFromScaled (466787150299933217/1000000000000000000:ℚ) (3291080972635,3296337176432), powerIntervalFromScaled (507419672295342107/1000000000000000000:ℚ) (3717189365823,3722475270360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24378006554782,24477857971402), powerIntervalFromScaled (155343305981/102789888000:ℚ) (24601743622505,24703546714750)⟩,⟨powerIntervalFromScaled (748073763784733217/1000000000000000000:ℚ) (6548182346410,6552164609350), powerIntervalFromScaled (795528738804642107/1000000000000000000:ℚ) (7162838727030,7166271511183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52116280781/34263296000:ℚ) (24950228310076,25055089983199), powerIntervalFromScaled (627810067309/411159552000:ℚ) (25160716439337,25267436456297)⟩,⟨powerIntervalFromScaled (805295939314133217/1000000000000000000:ℚ) (7291482444442,7294790423646), powerIntervalFromScaled (851917712959342107/1000000000000000000:ℚ) (7915347094504,7918004647021)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4968071342901,4983966264607), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21744835288718,21822456049657), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21925337558712,22004437046664)⟩,⟨powerIntervalFromScaled (235749187092486927/500000000000000000:ℚ) (3339646309209,3344909717802), powerIntervalFromScaled (512509267398797131/1000000000000000000:ℚ) (3771702030589,3776986495008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155343305981/102789888000:ℚ) (24601743622505,24703546714750), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24826587519622,24930361427730)⟩,⟨powerIntervalFromScaled (378594603781836927/500000000000000000:ℚ) (6664899368430,6668783431314), powerIntervalFromScaled (805101705505397131/1000000000000000000:ℚ) (7288917182304,7292227682230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (627810067309/411159552000:ℚ) (25160716439337,25267436456297), powerIntervalFromScaled (315112382623/205579776000:ℚ) (25372162050329,25480757069105)⟩,⟨powerIntervalFromScaled (406543244623436927/500000000000000000:ℚ) (7394606493756,7397812072227), powerIntervalFromScaled (860141269642897131/1000000000000000000:ℚ) (8027049217702,8029582700013)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21925337558712,22004437046664), powerIntervalFromScaled (59162757533/41115955200:ℚ) (22106647781213,22187239533854)⟩,⟨powerIntervalFromScaled (119030713588137467/250000000000000000:ℚ) (3387534449897,3392803969596), powerIntervalFromScaled (517512199997506491/1000000000000000000:ℚ) (3825529069278,3830811001559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24826587519622,24930361427730), powerIntervalFromScaled (10442840657/6852659200:ℚ) (25052539077895,25158303003512)⟩,⟨powerIntervalFromScaled (191561962610887467/250000000000000000:ℚ) (6781529410545,6785312417204), powerIntervalFromScaled (814618546963306491/1000000000000000000:ℚ) (7414939971268,7418125114476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (315112382623/205579776000:ℚ) (25372162050329,25480757069105), powerIntervalFromScaled (210879821061/137053184000:ℚ) (25584565804895,25695052532400)⟩,⟨powerIntervalFromScaled (205201325878562467/250000000000000000:ℚ) (7497228975106,7500330602813), powerIntervalFromScaled (868293499852106491/1000000000000000000:ℚ) (8138267105432,8140674840243)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (22106647781213,22187239533854), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22288766505808,22370864101080)⟩,⟨powerIntervalFromScaled (240330163301910057/500000000000000000:ℚ) (3434729442069,3440004033137), powerIntervalFromScaled (522428185679828603/1000000000000000000:ℚ) (3878653674867,3883932041687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (25052539077895,25158303003512), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25279599126250,25387372332262)⟩,⟨powerIntervalFromScaled (387624728136010057/500000000000000000:ℚ) (6898053342566,6901732511047), powerIntervalFromScaled (824079008798028603/1000000000000000000:ℚ) (7540887357506,7543944149171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (210879821061/137053184000:ℚ) (25584565804895,25695052532400), powerIntervalFromScaled (3969088507/2569747200:ℚ) (25797928362799,25910323554761)⟩,⟨powerIntervalFromScaled (414226064486010057/500000000000000000:ℚ) (7599331824997,7602328028498), powerIntervalFromScaled (876374131047928603/1000000000000000000:ℚ) (8248981925770,8251262316556)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22288766505808,22370864101080), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22471694280388,22555311336395)⟩,⟨powerIntervalFromScaled (485110529313289831/1000000000000000000:ℚ) (3481215679529,3486494355329), powerIntervalFromScaled (527256942801001391/1000000000000000000:ℚ) (3931059379623,3936333205514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25279599126250,25387372332262), powerIntervalFromScaled (157941913729/102789888000:ℚ) (25507768490800,25617570301157)⟩,⟨powerIntervalFromScaled (784193791357489831/1000000000000000000:ℚ) (7014452301356,7018024923578), powerIntervalFromScaled (833482839277201391/1000000000000000000:ℚ) (7666739866814,7669665389454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3969088507/2569747200:ℚ) (25797928362799,25910323554761), powerIntervalFromScaled (637468859057/411159552000:ℚ) (26012250381748,26126570842577)⟩,⟨powerIntervalFromScaled (836026715012389831/1000000000000000000:ℚ) (7700897229216,7703786611066), powerIntervalFromScaled (884382893419201391/1000000000000000000:ℚ) (8359175093731,8361326624169)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22471694280388,22555311336395), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22655431651160,22740581826065)⟩,⟨powerIntervalFromScaled (489473203378675209/1000000000000000000:ℚ) (3526977896283,3532259722411), powerIntervalFromScaled (13299954810692987/25000000000000000:ℚ) (3982730049146,3987998415635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (25507768490800,25617570301157), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25737047994862,25848897794414)⟩,⟨powerIntervalFromScaled (793080624419875209/1000000000000000000:ℚ) (7130707684083,7134171125487), powerIntervalFromScaled (21070744731565487/25000000000000000:ℚ) (7792478280728,7795269693875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (637468859057/411159552000:ℚ) (26012250381748,26126570842577), powerIntervalFromScaled (106647259499/68526592000:ℚ) (26227532517398,26343795100065)⟩,⟨powerIntervalFromScaled (843528813514675209/1000000000000000000:ℚ) (7801907618356,7804688856512), powerIntervalFromScaled (22307987995692987/25000000000000000:ℚ) (8468828266905,8470849500302)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22655431651160,22740581826065), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22839979162654,22926676154581)⟩,⟨powerIntervalFromScaled (15429627880372537/31250000000000000:ℚ) (3572001160661,3577285254066), powerIntervalFromScaled (53665165828588169/100000000000000000:ℚ) (4033649876762,4038911921505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25737047994862,25848897794414), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25967438458985,26081355693308)⟩,⟨powerIntervalFromScaled (25059678954441287/31250000000000000:ℚ) (7246801141775,7250152840970), powerIntervalFromScaled (85211961215858169/100000000000000000:ℚ) (7918083630363,7920738170233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (106647259499/68526592000:ℚ) (26227532517398,26343795100065), powerIntervalFromScaled (642298254931/411159552000:ℚ) (26443775423372,26561997029284)⟩,⟨powerIntervalFromScaled (26592443087366287/31250000000000000:ℚ) (7902345663512,7905017510736), powerIntervalFromScaled (90018374575618169/100000000000000000:ℚ) (8577923341306,8579812920017)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22839979162654,22926676154581), powerIntervalFromScaled (15069537899/10278988800:ℚ) (23025337357741,23113594904672)⟩,⟨powerIntervalFromScaled (248967470745367077/500000000000000000:ℚ) (3616270869765,3621556397859), powerIntervalFromScaled (135304266677166017/250000000000000000:ℚ) (4083803378212,4089058294116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25967438458985,26081355693308), powerIntervalFromScaled (7994543477/5139494400:ℚ) (26198940700962,26314944876192)⟩,⟨powerIntervalFromScaled (405340435561917077/500000000000000000:ℚ) (7362714573191,7365952041590), powerIntervalFromScaled (215338015965166017/250000000000000000:ℚ) (8043537190525,8046052169666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (642298254931/411159552000:ℚ) (26443775423372,26561997029284), powerIntervalFromScaled (161178238217/102789888000:ℚ) (26660979751275,26781177330153)⟩,⟨powerIntervalFromScaled (429157283781267077/500000000000000000:ℚ) (8002194272174,8004755555420), powerIntervalFromScaled (226993827314191017/250000000000000000:ℚ) (8686442447373,8688199092216)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (23025337357741,23113594904672), powerIntervalFromScaled (302506152043/205579776000:ℚ) (23211506777640,23301338657318)⟩,⟨powerIntervalFromScaled (62754187439141471/125000000000000000:ℚ) (3659772744246,3665058924000), powerIntervalFromScaled (545694146586735531/1000000000000000000:ℚ) (4133175386641,4138422420970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (26198940700962,26314944876192), powerIntervalFromScaled (53513507159/34263296000:ℚ) (26431555535857,26549666218526)⟩,⟨powerIntervalFromScaled (102424229229403971/125000000000000000:ℚ) (7478430118954,7481550940407), powerIntervalFromScaled (870526902707535531/1000000000000000000:ℚ) (8168820474093,8171193281044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161178238217/102789888000:ℚ) (26660979751275,26781177330153), powerIntervalFromScaled (43141843387/27410636800:ℚ) (26879146150705,27001336700459)⟩,⟨powerIntervalFromScaled (108199717358316471/125000000000000000:ℚ) (8101436584286,8103886204093), powerIntervalFromScaled (915693950900835531/1000000000000000000:ℚ) (8794367946132,8795990455796)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (23211506777640,23301338657318), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23398487961930,23489907991756)⟩,⟨powerIntervalFromScaled (126510879187976909/250000000000000000:ℚ) (3702492823364,3707778920401), powerIntervalFromScaled (550082629319126737/1000000000000000000:ℚ) (4181751047858,4186989501332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (26431555535857,26549666218526), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26665283776022,26785520592890)⟩,⟨powerIntervalFromScaled (207012098143401909/250000000000000000:ℚ) (7593930155965,7596931986382), powerIntervalFromScaled (879643889432526737/1000000000000000000:ℚ) (8293915226644,8296143325576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43141843387/27410636800:ℚ) (26879146150705,27001336700459), powerIntervalFromScaled (324771174371/205579776000:ℚ) (27098275269270,27222475835879)⟩,⟨powerIntervalFromScaled (218201863514601909/250000000000000000:ℚ) (8200055968465,8202392898338), powerIntervalFromScaled (923339413731426737/1000000000000000000:ℚ) (8901682425537,8903169675983)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23398487961930,23489907991756), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23586281448560,23679303485500)⟩,⟨powerIntervalFromScaled (254982373005418249/500000000000000000:ℚ) (3744417460340,3749702788007), powerIntervalFromScaled (554382248767190491/1000000000000000000:ℚ) (4229515815866,4234745041753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26665283776022,26785520592890), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26900126231120,27022508869009)⟩,⟨powerIntervalFromScaled (418322163710018249/500000000000000000:ℚ) (7709197292058,7712077859027), powerIntervalFromScaled (888702787118090491/1000000000000000000:ℚ) (8418803421326,8420884351681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324771174371/205579776000:ℚ) (27098275269270,27222475835879), powerIntervalFromScaled (651957046679/411159552000:ℚ) (27318367752596,27444595429987)⟩,⟨powerIntervalFromScaled (439971738372418249/500000000000000000:ℚ) (8298036018383,8300259304171), powerIntervalFromScaled (930911443215890491/1000000000000000000:ℚ) (9008368696938,9009719640801)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23586281448560,23679303485500), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23774887773863,23869525714345)⟩,⟨powerIntervalFromScaled (32112308896398183/62500000000000000:ℚ) (3785533317969,3790817236408), powerIntervalFromScaled (13964818530176873/25000000000000000:ℚ) (4276455448624,4281674851815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26900126231120,27022508869009), powerIntervalFromScaled (6770394887/4282912000:ℚ) (27136083708140,27260631913774)⟩,⟨powerIntervalFromScaled (52823838787398183/62500000000000000:ℚ) (7824214360896,7826971463297), powerIntervalFromScaled (22442584028749373/25000000000000000:ℚ) (8543467253932,8545398630054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (651957046679/411159552000:ℚ) (27318367752596,27444595429987), powerIntervalFromScaled (27265489359/17131648000:ℚ) (27539424244347,27667696174274)⟩,⟨powerIntervalFromScaled (55437848296623183/62500000000000000:ℚ) (8395360549289,8397469308556), powerIntervalFromScaled (23460244679999373/25000000000000000:ℚ) (9114409791698,9115623457671)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23774887773863,23869525714345), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23964307472563,24060575252384)⟩,⟨powerIntervalFromScaled (64692482875745447/125000000000000000:ℚ) (3825827364484,3831109279688), powerIntervalFromScaled (281356922643439859/500000000000000000:ℚ) (4322556004070,4327765040150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (27136083708140,27260631913774), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27373157011420,27499890591263)⟩,⟨powerIntervalFromScaled (106707432054207947/125000000000000000:ℚ) (7938964417074,7941595924688), powerIntervalFromScaled (453322689587389859/500000000000000000:ℚ) (8667889138213,8669668648979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27265489359/17131648000:ℚ) (27539424244347,27667696174274), powerIntervalFromScaled (656786442553/411159552000:ℚ) (27761445386233,27891778758160)⟩,⟨powerIntervalFromScaled (111749188756795447/125000000000000000:ℚ) (8492013594676,8494007016071), powerIntervalFromScaled (472917097932239859/500000000000000000:ℚ) (9219788957960,9220864450185)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23964307472563,24060575252384), powerIntervalFromScaled (154041561179/102789888000:ℚ) (24154541077787,24252452672013)⟩,⟨powerIntervalFromScaled (260596633714197933/500000000000000000:ℚ) (3865286869666,3870566232531), powerIntervalFromScaled (566745301981710239/1000000000000000000:ℚ) (4367803836333,4373002010637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27373157011420,27499890591263), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27611346942665,27740285762757)⟩,⟨powerIntervalFromScaled (431039110657047933/500000000000000000:ℚ) (8053430731460,8055934584572), powerIntervalFromScaled (915528611056110239/1000000000000000000:ℚ) (8792051701360,8793677109797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (656786442553/411159552000:ℚ) (27761445386233,27891778758160), powerIntervalFromScaled (65920114049/41115955200:ℚ) (27984431818028,28116843869006)⟩,⟨powerIntervalFromScaled (450453529397697933/500000000000000000:ℚ) (8587979403090,8589856745708), powerIntervalFromScaled (953184421681010239/1000000000000000000:ℚ) (9324489657511,9325426154959)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (24154541077787,24252452672013), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24537452132401,24638693437239)⟩,⟨powerIntervalFromScaled (12728144288198559/25000000000000000:ℚ) (3735434912607,3740720462110), powerIntervalFromScaled (147510085970378127/250000000000000000:ℚ) (4632138894862,4637260385636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27611346942665,27740285762757), powerIntervalFromScaled (41272021259/25697472000:ℚ) (28091079882823,28224489019046)⟩,⟨powerIntervalFromScaled (21370158950393559/25000000000000000:ℚ) (7954528005970,7957142295139), powerIntervalFromScaled (237154975515553127/250000000000000000:ℚ) (9259426345456,9260449416828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65920114049/41115955200:ℚ) (27984431818028,28116843869006), powerIntervalFromScaled (166007634091/102789888000:ℚ) (28433303100812,28569924410814)⟩,⟨powerIntervalFromScaled (22302871138801059/25000000000000000:ℚ) (8465994827221,8468019453238), powerIntervalFromScaled (245790860309753127/250000000000000000:ℚ) (9755353789721,9755700754503)⟩⟩])

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24537452132401,24638693437239), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24923625171194,25028252555760)⟩,⟨powerIntervalFromScaled (515639134144290071/1000000000000000000:ℚ) (3805348487579,3810631497452), powerIntervalFromScaled (298909347599417129/500000000000000000:ℚ) (4721483037413,4726573649513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (28091079882823,28224489019046), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28575288890322,28713248517788)⟩,⟨powerIntervalFromScaled (871001909186490071/1000000000000000000:ℚ) (8175323292966,8177688644879), powerIntervalFromScaled (483159145700817129/500000000000000000:ℚ) (9512498563516,9513181251648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166007634091/102789888000:ℚ) (28433303100812,28569924410814), powerIntervalFromScaled (111476655373/68526592000:ℚ) (28886043172590,29026943257956)⟩,⟨powerIntervalFromScaled (905224230985390071/1000000000000000000:ℚ) (8648077076094,8649880941242), powerIntervalFromScaled (498843882709217129/500000000000000000:ℚ) (9966288968432,9966337293048)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24923625171194,25028252555760), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25313064402768,25421134546922)⟩,⟨powerIntervalFromScaled (521789536221693181/1000000000000000000:ℚ) (3871739095502,3877017985843), powerIntervalFromScaled (605234630152562883/1000000000000000000:ℚ) (4807162478937,4812221198728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28575288890322,28713248517788), powerIntervalFromScaled (10480418299/6424368000:ℚ) (29063980285942,29206571050691)⟩,⟨powerIntervalFromScaled (886955908134493181/1000000000000000000:ℚ) (8394674863584,8396784435414), powerIntervalFromScaled (983778280529462883/1000000000000000000:ℚ) (9764254236815,9764588731595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (111476655373/68526592000:ℚ) (28886043172590,29026943257956), powerIntervalFromScaled (42105583007/25697472000:ℚ) (29342657083044,29487905836624)⟩,⟨powerIntervalFromScaled (918031336361293181/1000000000000000000:ℚ) (8827132881828,8828714292661), powerIntervalFromScaled (1011911759122762883/1000000000000000000:ℚ) (10173980044025,10174232390771)⟩⟩])

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25313064402768,25421134546922), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25705774011169,25817343904017)⟩,⟨powerIntervalFromScaled (527575159721428271/1000000000000000000:ℚ) (3934520696008,3939794186516), powerIntervalFromScaled (153071542941107311/250000000000000000:ℚ) (4889079904627,4894106082124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (29063980285942,29206571050691), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29557160350120,29704463366640)⟩,⟨powerIntervalFromScaled (902666748038828271/1000000000000000000:ℚ) (8612459439432,8614306924486), powerIntervalFromScaled (250249529506682311/250000000000000000:ℚ) (10014542109341,10014563035824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42105583007/25697472000:ℚ) (29342657083044,29487905836624), powerIntervalFromScaled (339259361993/205579776000:ℚ) (29803149852048,29952817541370)⟩,⟨powerIntervalFromScaled (930534427749028271/1000000000000000000:ℚ) (9003047280687,9004405066515), powerIntervalFromScaled (256458383874932311/250000000000000000:ℚ) (10378505844855,10379060316648)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25705774011169,25817343904017), powerIntervalFromScaled (4694662691/3023232000:ℚ) (26101758156196,26216885094616)⟩,⟨powerIntervalFromScaled (532994216700056541/1000000000000000000:ℚ) (3993611771741,3998878865380), powerIntervalFromScaled (309485687980370263/500000000000000000:ℚ) (4967142335634,4972135668534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29557160350120,29704463366640), powerIntervalFromScaled (14190441711/8565824000:ℚ) (30054835323513,30206932172292)⟩,⟨powerIntervalFromScaled (918132850595156541/1000000000000000000:ℚ) (8828556753141,8830136373977), powerIntervalFromScaled (508988041864170263/500000000000000000:ℚ) (10262914575531,10263297575522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (339259361993/205579776000:ℚ) (29803149852048,29952817541370), powerIntervalFromScaled (11389135331/6852659200:ℚ) (30267526470055,30421683735511)⟩,⟨powerIntervalFromScaled (942731800787956541/1000000000000000000:ℚ) (9175708443182,9176841945305), powerIntervalFromScaled (519725620025120263/500000000000000000:ℚ) (10579794609336,10580652092763)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (26101758156196,26216885094616), powerIntervalFromScaled (160733925557/102789888000:ℚ) (26501020973711,26619762560898)⟩,⟨powerIntervalFromScaled (538044948307698077/1000000000000000000:ℚ) (4048935258491,4054195224907), powerIntervalFromScaled (625288330467553797/1000000000000000000:ℚ) (5041261059195,5046221576661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (30054835323513,30206932172292), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30557011407553,30713984132666)⟩,⟨powerIntervalFromScaled (933352665039398077/1000000000000000000:ℚ) (9042849443961,9044155945380), powerIntervalFromScaled (1034710487644353797/1000000000000000000:ℚ) (10509582160034,10510333316801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11389135331/6852659200:ℚ) (30267526470055,30421683735511), powerIntervalFromScaled (344088757867/205579776000:ℚ) (30735791898472,30894509751530)⟩,⟨powerIntervalFromScaled (954621779693598077/1000000000000000000:ℚ) (9345007602218,9345916663035), powerIntervalFromScaled (1052763049530753797/1000000000000000000:ℚ) (10777729257813,10778890082887)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (26501020973711,26619762560898), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26903566575949,27025980719967)⟩,⟨powerIntervalFromScaled (54272562383692663/100000000000000000:ℚ) (4100418485285,4105670843969), powerIntervalFromScaled (315617576879558497/500000000000000000:ℚ) (5111351567417,5116279613627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30557011407553,30713984132666), powerIntervalFromScaled (4322097707/2569747200:ℚ) (31063694764992,31225625871712)⟩,⟨powerIntervalFromScaled (94832466722112663/100000000000000000:ℚ) (9255222961327,9256251603269), powerIntervalFromScaled (525599834466808497/500000000000000000:ℚ) (10754423640478,10755548475096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (344088757867/205579776000:ℚ) (30735791898472,30894509751530), powerIntervalFromScaled (86625863951/51394944000:ℚ) (31207951070040,31371300891474)⟩,⟨powerIntervalFromScaled (96620271631302663/100000000000000000:ℚ) (9510838986730,9511523938733), powerIntervalFromScaled (532883585454908497/500000000000000000:ℚ) (10972195652463,10973659603277)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26903566575949,27025980719967), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27718522467141,27848456661402)⟩,⟨powerIntervalFromScaled (127596692892504879/250000000000000000:ℚ) (3748938474839,3754223679144), powerIntervalFromScaled (339050631890798209/500000000000000000:ℚ) (5674227371744,5678846155336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (31063694764992,31225625871712), powerIntervalFromScaled (43870629007/25697472000:ℚ) (32090607760853,32262704979646)⟩,⟨powerIntervalFromScaled (231599897618579879/250000000000000000:ℚ) (8944750719114,8946183163286), powerIntervalFromScaled (559763047802998209/500000000000000000:ℚ) (11787569777056,11790357759238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86625863951/51394944000:ℚ) (31207951070040,31371300891474), powerIntervalFromScaled (10333319167/6046464000:ℚ) (32163970232421,32336799601422)⟩,⟨powerIntervalFromScaled (235206305244779879/250000000000000000:ℚ) (9148651701525,9149820659970), powerIntervalFromScaled (563467778891798209/500000000000000000:ℚ) (11901379212810,11904358596300)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27718522467141,27848456661402), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (258236123356937231/500000000000000000:ℚ) (3814320373400,3819602923121), powerIntervalFromScaled (688798922721871391/1000000000000000000:ℚ) (5805276974174,5809811946885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (32090607760853,32262704979646), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (476840388042537231/500000000000000000:ℚ) (9331573395730,9332500428102), powerIntervalFromScaled (1152186314853371391/1000000000000000000:ℚ) (12291794060711,12295441854382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10333319167/6046464000:ℚ) (32163970232421,32336799601422), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (480508511620937231/500000000000000000:ℚ) (9436469882218,9437255855684), powerIntervalFromScaled (1152186314853371391/1000000000000000000:ℚ) (12291794060711,12295441854382)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T16Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T16Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T16Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T16Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T16Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T16Pack4Fast.wy smallRowParametersB8T16Pack4Fast.wz smallRowParametersB8T16Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6744637273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3299237273129/8000000000000:ℚ)):ℝ)*|v|^p+(((70307/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6678395273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4109443273129/8000000000000:ℚ)):ℝ)*|v|^p+(((27069/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(2414697937/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7049303273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4211279273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-1487/250000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB8T14Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB8T15Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB8T16Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
