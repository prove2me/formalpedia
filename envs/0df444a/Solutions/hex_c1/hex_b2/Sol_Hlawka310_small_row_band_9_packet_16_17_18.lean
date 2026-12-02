-- Prove2me | solution 1 for Hlawka310.small_row_band_9_packet_16_17_18
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T16:00:22.580483+00:00
-- url     : https://prove2.me/submissions/9ac83214-89ab-4080-9e17-8f525c4fda13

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

def smallRowParametersB9T16Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)],![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(6740032273129/8000000000000:ℚ),(3295048273129/8000000000000:ℚ),(144383/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (2444473/151161600:ℚ) (1146136337,1194397388)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (71058540064109049/125000000000000000:ℚ) (4392380924948,4397533091888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1070728000:ℚ) (207413310933,211099578814), powerIntervalFromScaled (943419449/12848736000:ℚ) (31978473037,32824587591)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68742632153096549/125000000000000000:ℚ) (4185419960400,4190617555048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (12240313/401523000:ℚ) (4623603787,4787841779)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (71058540064109049/125000000000000000:ℚ) (4392380924948,4397533091888)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (2444473/151161600:ℚ) (1146136337,1194397388), powerIntervalFromScaled (559686231/2141456000:ℚ) (522297597556,529353359352)⟩,⟨powerIntervalFromScaled (118542618306490771/250000000000000000:ℚ) (3372557755467,3377785055509), powerIntervalFromScaled (882147595185596209/1000000000000000000:ℚ) (8330560974004,8332729413410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (943419449/12848736000:ℚ) (31978473037,32824587591), powerIntervalFromScaled (409375663/1284873600:ℚ) (807561400688,816851171975)⟩,⟨powerIntervalFromScaled (111355172990915771/250000000000000000:ℚ) (3078871546668,3084043994693), powerIntervalFromScaled (879064361515596209/1000000000000000000:ℚ) (8288183107811,8290400762868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (4623603787,4787841779), powerIntervalFromScaled (232871063/803046000:ℚ) (656485631821,664662955425)⟩,⟨powerIntervalFromScaled (115159878404665771/250000000000000000:ℚ) (3233291323972,3238497361767), powerIntervalFromScaled (881799848440596209/1000000000000000000:ℚ) (8325777939177,8327951948762)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB9T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (559686231/2141456000:ℚ) (522297597556,529353359352), powerIntervalFromScaled (663312269/2055797760:ℚ) (830276626345,839721814562)⟩,⟨powerIntervalFromScaled (199145735518966113/250000000000000000:ℚ) (7180108438393,7183498464537), powerIntervalFromScaled (223126607836662687/250000000000000000:ℚ) (8473434199304,8475434460581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (409375663/1284873600:ℚ) (807561400688,816851171975), powerIntervalFromScaled (6508454567/17131648000:ℚ) (1189304924604,1200871201091)⟩,⟨powerIntervalFromScaled (190117000855741113/250000000000000000:ℚ) (6710888264929,6714703345941), powerIntervalFromScaled (215995012758362687/250000000000000000:ℚ) (8081834959829,8084287821658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (656485631821,664662955425), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1023586926943,1034246746948)⟩,⟨powerIntervalFromScaled (194282612209316113/250000000000000000:ℚ) (6926138179436,6929763879747), powerIntervalFromScaled (219771906980037687/250000000000000000:ℚ) (8288502641852,8290719926969)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (663312269/2055797760:ℚ) (830276626345,839721814562), powerIntervalFromScaled (12105316877/34263296000:ℚ) (1013732694004,1024334931113)⟩,⟨powerIntervalFromScaled (168156797856578619/200000000000000000:ℚ) (7767723591500,7770520031911), powerIntervalFromScaled (889232228198796449/1000000000000000000:ℚ) (8428192787297,8430246676609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6508454567/17131648000:ℚ) (1189304924604,1200871201091), powerIntervalFromScaled (42201064583/102789888000:ℚ) (1410654409370,1423268706380)⟩,⟨powerIntervalFromScaled (160178122351238619/200000000000000000:ℚ) (7236735535922,7240071254552), powerIntervalFromScaled (853329398372896449/1000000000000000000:ℚ) (7937123719703,7939737068787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1023586926943,1034246746948), powerIntervalFromScaled (497627963/1284873600:ℚ) (1240788087868,1252613741441)⟩,⟨powerIntervalFromScaled (163591221650018619/200000000000000000:ℚ) (7462437122353,7465550165388), powerIntervalFromScaled (869901198138996449/1000000000000000000:ℚ) (8162639701527,8165001340581)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (12105316877/34263296000:ℚ) (1013732694004,1024334931113), powerIntervalFromScaled (9866571953/25697472000:ℚ) (1217326142842,1229034828129)⟩,⟨powerIntervalFromScaled (847949989605340109/1000000000000000000:ℚ) (7864345517912,7867038164267), powerIntervalFromScaled (111997811534290071/125000000000000000:ℚ) (8521547792152,8523490643613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42201064583/102789888000:ℚ) (1410654409370,1423268706380), powerIntervalFromScaled (11337850441/25697472000:ℚ) (1652755873213,1666334959723)⟩,⟨powerIntervalFromScaled (804219976445940109/1000000000000000000:ℚ) (7280597605780,7283890825263), powerIntervalFromScaled (107036290092215071/125000000000000000:ℚ) (7977271702349,7979840900140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1240788087868,1252613741441), powerIntervalFromScaled (674132563/1606092000:ℚ) (1480964849897,1493877554264)⟩,⟨powerIntervalFromScaled (821465716991840109/1000000000000000000:ℚ) (7509122498127,7512188258984), powerIntervalFromScaled (109159619110990071/125000000000000000:ℚ) (8208820612149,8211129604259)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (9866571953/25697472000:ℚ) (1217326142842,1229034828129), powerIntervalFromScaled (42616624993/102789888000:ℚ) (1441395136124,1454141823467)⟩,⟨powerIntervalFromScaled (850656933197878621/1000000000000000000:ℚ) (7900941580027,7903594471519), powerIntervalFromScaled (898329778701062577/1000000000000000000:ℚ) (8554085816376,8555989623733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11337850441/25697472000:ℚ) (1652755873213,1666334959723), powerIntervalFromScaled (3233449263/6852659200:ℚ) (1915910498359,1930354836272)⟩,⟨powerIntervalFromScaled (803035631917378621/1000000000000000000:ℚ) (7264985168226,7268293558257), powerIntervalFromScaled (854786805663962577/1000000000000000000:ℚ) (7956877181123,7959468843083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1480964849897,1493877554264), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1744490114616,1758391088594)⟩,⟨powerIntervalFromScaled (820232006685178621/1000000000000000000:ℚ) (7492701084989,7495783524419), powerIntervalFromScaled (871965907995562577/1000000000000000000:ℚ) (8190875591089,8193205084838)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (42616624993/102789888000:ℚ) (1441395136124,1454141823467), powerIntervalFromScaled (7627827029/17131648000:ℚ) (1686256848079,1699956112713)⟩,⟨powerIntervalFromScaled (84891133219661873/100000000000000000:ℚ) (7877336125808,7880014687959), powerIntervalFromScaled (89628153110423903/100000000000000000:ℚ) (8525690899665,8527628789401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3233449263/6852659200:ℚ) (1915910498359,1930354836272), powerIntervalFromScaled (25826038063/51394944000:ℚ) (2200403145296,2215597585394)⟩,⟨powerIntervalFromScaled (79734718492851873/100000000000000000:ℚ) (7190144725037,7193525172216), powerIntervalFromScaled (84882999488073903/100000000000000000:ℚ) (7876236755634,7878916510885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1744490114616,1758391088594), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2031714357713,2046485767032)⟩,⟨powerIntervalFromScaled (81425836676471873/100000000000000000:ℚ) (7413348035562,7416510346753), powerIntervalFromScaled (86597203325503903/100000000000000000:ℚ) (8108991018703,8111413351003)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (7627827029/17131648000:ℚ) (1686256848079,1699956112713), powerIntervalFromScaled (9783459871/20557977600:ℚ) (1952210187803,1966760394165)⟩,⟨powerIntervalFromScaled (210681002347419511/250000000000000000:ℚ) (7793844649352,7796613197614), powerIntervalFromScaled (222462604731265939/250000000000000000:ℚ) (8436728842953,8438772640237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25826038063/51394944000:ℚ) (2200403145296,2215597585394), powerIntervalFromScaled (3223671371/6046464000:ℚ) (2506504218674,2522318626358)⟩,⟨powerIntervalFromScaled (196792046542594511/250000000000000000:ℚ) (7056832127600,7060338174946), powerIntervalFromScaled (209608947300840939/250000000000000000:ℚ) (7736143466553,7738973461330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2031714357713,2046485767032), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2342968455014,2358474252603)⟩,⟨powerIntervalFromScaled (200888155886469511/250000000000000000:ℚ) (7271799037823,7275100812709), powerIntervalFromScaled (213826166990415939/250000000000000000:ℚ) (7963899907820,7966483842773)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (9783459871/20557977600:ℚ) (1952210187803,1966760394165), powerIntervalFromScaled (6508454567/12848736000:ℚ) (2239538009632,2254821997340)⟩,⟨powerIntervalFromScaled (52006895349236801/62500000000000000:ℚ) (7651275477531,7654194734562), powerIntervalFromScaled (879054655754615623/1000000000000000000:ℚ) (8288049812851,8290267622225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3223671371/6046464000:ℚ) (2506504218674,2522318626358), powerIntervalFromScaled (2414697937/4282912000:ℚ) (2834471220902,2850761042501)⟩,⟨powerIntervalFromScaled (48282276316980551/62500000000000000:ℚ) (6866319852784,6869999150739), powerIntervalFromScaled (823625252667515623/1000000000000000000:ℚ) (7537894306490,7540930721795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2342968455014,2358474252603), powerIntervalFromScaled (882523/1606092:ℚ) (2678565990192,2694652669072)⟩,⟨powerIntervalFromScaled (49257953650911801/62500000000000000:ℚ) (7069359526532,7072853922796), powerIntervalFromScaled (839978829033515623/1000000000000000000:ℚ) (7756890728661,7759698699785)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (6508454567/12848736000:ℚ) (2239538009632,2254821997340), powerIntervalFromScaled (1077816421/1713164800:ℚ) (3607783248316,3624540703069)⟩,⟨powerIntervalFromScaled (355537984015423787/500000000000000000:ℚ) (6085520600299,6089828925236), powerIntervalFromScaled (111513903907057871/125000000000000000:ℚ) (8467969480754,8469976238064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/4282912000:ℚ) (2834471220902,2850761042501), powerIntervalFromScaled (17638524803/25697472000:ℚ) (4369765071232,4386239790251)⟩,⟨powerIntervalFromScaled (317453029656323787/500000000000000000:ℚ) (5159676493836,5164543729344), powerIntervalFromScaled (104077238766182871/125000000000000000:ℚ) (7658074842536,7660986997327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2678565990192,2694652669072), powerIntervalFromScaled (1090913437/1606092000:ℚ) (4270155780076,4286704236333)⟩,⟨powerIntervalFromScaled (322429807352223787/500000000000000000:ℚ) (5277922128730,5282730344784), powerIntervalFromScaled (106026054150057871/125000000000000000:ℚ) (7867837201702,7870526065429)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1077816421/1713164800:ℚ) (3607783248316,3624540703069), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5337492433683,5352746157916)⟩,⟨powerIntervalFromScaled (290273075571717907/500000000000000000:ℚ) (4528972146720,4534086679506), powerIntervalFromScaled (383455837584312769/500000000000000000:ℚ) (6793876610289,6797619823982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17638524803/25697472000:ℚ) (4369765071232,4386239790251), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (345356746438512769/500000000000000000:ℚ) (5833349583259,5837831410629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/1606092000:ℚ) (4270155780076,4286704236333), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (350337210996312769/500000000000000000:ℚ) (5956288774500,5960687913977)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T16Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5337492433683,5352746157916), powerIntervalFromScaled (1595946611/1284873600:ℚ) (16077033513236,16111927411377)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (210268908274908887/250000000000000000:ℚ) (7771648622234,7774440879457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17744590456869,17791119137072)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (186883600823033887/250000000000000000:ℚ) (6545284512194,6549238619816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (186883600823033887/250000000000000000:ℚ) (6545284512194,6549238619816)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB9T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (16077033513236,16111927411377), powerIntervalFromScaled (11689756467/8565824000:ℚ) (19757388229812,19818915998091)⟩,⟨powerIntervalFromScaled (38570730066629513/500000000000000000:ℚ) (239441882044,240718576864), powerIntervalFromScaled (608773808628396209/1000000000000000000:ℚ) (4853265196976,4858267184931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17744590456869,17791119137072), powerIntervalFromScaled (36540547889/25697472000:ℚ) (21618093498737,21694329765307)⟩,⟨powerIntervalFromScaled (121948577248279513/500000000000000000:ℚ) (1280537958354,1284293662999), powerIntervalFromScaled (796315185349996209/1000000000000000000:ℚ) (7176593209364,7179986585839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22827371409905,22913566368924)⟩,⟨powerIntervalFromScaled (165318606993329513/500000000000000000:ℚ) (1994700232286,1999287486547), powerIntervalFromScaled (918238845711696209/1000000000000000000:ℚ) (8831621303202,8833184989466)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (11689756467/8565824000:ℚ) (19757388229812,19818915998091), powerIntervalFromScaled (19109803291/12848736000:ℚ) (23853209665052,23948084599026)⟩,⟨powerIntervalFromScaled (61866158035590771/250000000000000000:ℚ) (1307911919738,1311708375447), powerIntervalFromScaled (433067819198397427/500000000000000000:ℚ) (8111222664172,8113642481837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36540547889/25697472000:ℚ) (21618093498737,21694329765307), powerIntervalFromScaled (3969088507/2569747200:ℚ) (25910323554758,26023208424767)⟩,⟨powerIntervalFromScaled (108383789758715771/250000000000000000:ℚ) (2959933854305,2965072931764), powerIntervalFromScaled (536824010485447427/500000000000000000:ℚ) (11088941107250,11090576771085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22827371409905,22913566368924), powerIntervalFromScaled (79676453/50190375:ℚ) (27514011720652,27641462231791)⟩,⟨powerIntervalFromScaled (138615737537915771/250000000000000000:ℚ) (4235643007845,4240830891522), powerIntervalFromScaled (617736700836647427/500000000000000000:ℚ) (13601157023415,13607127661094)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (19109803291/12848736000:ℚ) (23853209665052,23948084599026), powerIntervalFromScaled (5305970023/3426329600:ℚ) (26059080173677,26173297316354)⟩,⟨powerIntervalFromScaled (541977286553341411/1000000000000000000:ℚ) (4097427356551,4102639888966), powerIntervalFromScaled (111347603872346549/125000000000000000:ℚ) (8449581195202,8451609774194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3969088507/2569747200:ℚ) (25910323554758,26023208424767), powerIntervalFromScaled (82532107321/51394944000:ℚ) (28215552328986,28349511611149)⟩,⟨powerIntervalFromScaled (747688675523941411/1000000000000000000:ℚ) (6547252181616,6551204672077), powerIntervalFromScaled (138550282557284049/125000000000000000:ℚ) (11614871358017,11617352730564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (27514011720652,27641462231791), powerIntervalFromScaled (5307683429/3212184000:ℚ) (30036482237184,30187706179808)⟩,⟨powerIntervalFromScaled (908057492113341411/1000000000000000000:ℚ) (8689344585374,8691084208021), powerIntervalFromScaled (161527714665521549/125000000000000000:ℚ) (14519269919949,14526997595397)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (5305970023/3426329600:ℚ) (26059080173677,26173297316354), powerIntervalFromScaled (41369943763/25697472000:ℚ) (28371351117635,28506766853772)⟩,⟨powerIntervalFromScaled (636459798730090937/1000000000000000000:ℚ) (5178079137923,5182937439564), powerIntervalFromScaled (504408721254770529/500000000000000000:ℚ) (10128510314428,10128694865976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82532107321/51394944000:ℚ) (28215552328986,28349511611149), powerIntervalFromScaled (14280407417/8565824000:ℚ) (30627918163127,30784860681759)⟩,⟨powerIntervalFromScaled (852107014260990937/1000000000000000000:ℚ) (7920567598021,7923199070009), powerIntervalFromScaled (618313412654120529/500000000000000000:ℚ) (13619630588765,13625635726151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (30036482237184,30187706179808), powerIntervalFromScaled (2758036933/1606092000:ℚ) (32679616582888,32856798854510)⟩,⟨powerIntervalFromScaled (1034200005080790937/1000000000000000000:ℚ) (10501297468193,10502030452645), powerIntervalFromScaled (721910321291670529/500000000000000000:ℚ) (17061580828853,17074592421703)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (41369943763/25697472000:ℚ) (28371351117635,28506766853772), powerIntervalFromScaled (56210037411/34263296000:ℚ) (29567633904321,29714362666726)⟩,⟨powerIntervalFromScaled (80044718614091549/100000000000000000:ℚ) (7230899984003,7234241328382), powerIntervalFromScaled (1003111309387061673/1000000000000000000:ℚ) (10045287391998,10045352160738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14280407417/8565824000:ℚ) (30627918163127,30784860681759), powerIntervalFromScaled (34903045237/20557977600:ℚ) (31874517565021,32043684685743)⟩,⟨powerIntervalFromScaled (102610389069011549/100000000000000000:ℚ) (10381934975997,10382490267061), powerIntervalFromScaled (1236043511288761673/1000000000000000000:ℚ) (13610287083978,13616274767725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (32679616582888,32856798854510), powerIntervalFromScaled (11240538169/6424368000:ℚ) (34046710732605,34237711481287)⟩,⟨powerIntervalFromScaled (123127373266621549/100000000000000000:ℚ) (13533960166184,13539805615456), powerIntervalFromScaled (1455446190843161673/1000000000000000000:ℚ) (17261769561588,17275221371717)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (56210037411/34263296000:ℚ) (29567633904321,29714362666726), powerIntervalFromScaled (85890224707/51394944000:ℚ) (30790810327106,30949337136937)⟩,⟨powerIntervalFromScaled (850018988073158111/1000000000000000000:ℚ) (7892312193562,7894974481069), powerIntervalFromScaled (1059140166005965943/1000000000000000000:ℚ) (10871661208563,10872957793863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34903045237/20557977600:ℚ) (31874517565021,32043684685743), powerIntervalFromScaled (88832781683/51394944000:ℚ) (33148186471659,33330075842822)⟩,⟨powerIntervalFromScaled (1080707354143158111/1000000000000000000:ℚ) (11195151460149,11196955093307), powerIntervalFromScaled (1297214036594465943/1000000000000000000:ℚ) (14600931595116,14608819649937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (34046710732605,34237711481287), powerIntervalFromScaled (5724464303/3212184000:ℚ) (35444301079298,35649690300335)⟩,⟨powerIntervalFromScaled (1297926670901558111/1000000000000000000:ℚ) (14612600152465,14620511177145), powerIntervalFromScaled (1529175482345765943/1000000000000000000:ℚ) (18548191258849,18564549545229)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (85890224707/51394944000:ℚ) (30790810327106,30949337136937), powerIntervalFromScaled (34986157319/20557977600:ℚ) (32040975136935,32211791810337)⟩,⟨powerIntervalFromScaled (224861294706008271/250000000000000000:ℚ) (8569561082672,8571446258583), powerIntervalFromScaled (278766610513119103/250000000000000000:ℚ) (11716586009626,11719234918733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88832781683/51394944000:ℚ) (33148186471659,33330075842822), powerIntervalFromScaled (60271966849/34263296000:ℚ) (34449017060350,34644132974321)⟩,⟨powerIntervalFromScaled (283795698319833271/250000000000000000:ℚ) (12025294152630,12028459225397), powerIntervalFromScaled (339575139612719103/250000000000000000:ℚ) (15611640848942,15621566834909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (35444301079298,35649690300335), powerIntervalFromScaled (11657319043/6424368000:ℚ) (36872494251373,37092849660377)⟩,⟨powerIntervalFromScaled (341198563510808271/250000000000000000:ℚ) (15720319216591,15730470016813), powerIntervalFromScaled (400793056764119103/250000000000000000:ℚ) (19867946873556,19887419588005)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (34986157319/20557977600:ℚ) (32040975136935,32211791810337), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (474358756846637231/500000000000000000:ℚ) (9261837444650,9262849500668), powerIntervalFromScaled (1170880747582475177/1000000000000000000:ℚ) (12579251077918,12583370588694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60271966849/34263296000:ℚ) (34449017060350,34644132974321), powerIntervalFromScaled (5748944929/3212184000:ℚ) (35777100193722,35985953509400)⟩,⟨powerIntervalFromScaled (594760853017387231/500000000000000000:ℚ) (12871600148500,12876237519420), powerIntervalFromScaled (1419293423157875177/1000000000000000000:ℚ) (16641631962999,16653731045379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (36872494251373,37092849660377), powerIntervalFromScaled (296642737/160609200:ℚ) (38331395316427,38567302256835)⟩,⟨powerIntervalFromScaled (715934712568537231/500000000000000000:ℚ) (16856546563883,16869110766475), powerIntervalFromScaled (1677428297901375177/1000000000000000000:ℚ) (21220463153280,21243257736642)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T16Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T16Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (5357254913/12848736000:ℚ) (1459419662274,1472242579386)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61221729109221549/125000000000000000:ℚ) (3535420273041,3540662062631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1070728000:ℚ) (207413310933,211099578814), powerIntervalFromScaled (120138137/321218400:ℚ) (1149045040584,1160401409980)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (63511221031259049/125000000000000000:ℚ) (3729638006884,3734883134604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (461763727/1070728000:ℚ) (1571916384685,1585192592516)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61221729109221549/125000000000000000:ℚ) (3535420273041,3540662062631)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (5357254913/12848736000:ℚ) (1459419662274,1472242579386), powerIntervalFromScaled (772306339/1511616000:ℚ) (2282263909229,2297642105804)⟩,⟨powerIntervalFromScaled (74335399645190771/250000000000000000:ℚ) (1708964918923,1713272452443), powerIntervalFromScaled (290382606133397427/500000000000000000:ℚ) (4531461647052,4536575438923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1149045040584,1160401409980), powerIntervalFromScaled (1017471559/2141456000:ℚ) (1945310228917,1959840550086)⟩,⟨powerIntervalFromScaled (82780438538140771/250000000000000000:ℚ) (1998959623218,2003550583214), powerIntervalFromScaled (305901337217897427/500000000000000000:ℚ) (4888477730019,4893465601737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1571916384685,1585192592516), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2498595680996,2514396308798)⟩,⟨powerIntervalFromScaled (68916544570340771/250000000000000000:ℚ) (1530561660481,1534660596425), powerIntervalFromScaled (284757770012847427/500000000000000000:ℚ) (4404172194930,4409321349071)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (772306339/1511616000:ℚ) (2282263909229,2297642105804), powerIntervalFromScaled (28673113463/51394944000:ℚ) (2769617555591,2785827741514)⟩,⟨powerIntervalFromScaled (223117667329129513/500000000000000000:ℚ) (3087077256681,3092251762558), powerIntervalFromScaled (145360013484285317/250000000000000000:ℚ) (4539133519088,4544245015441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/2141456000:ℚ) (1945310228917,1959840550086), powerIntervalFromScaled (6754481291/12848736000:ℚ) (2430018130420,2445694449480)⟩,⟨powerIntervalFromScaled (240124331930829513/500000000000000000:ℚ) (3435713375489,3440947595787), powerIntervalFromScaled (153783855492085317/250000000000000000:ℚ) (4927315163337,4932287046773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2498595680996,2514396308798), powerIntervalFromScaled (499341369/856582400:ℚ) (3050580443247,3067087724045)⟩,⟨powerIntervalFromScaled (209054668202579513/500000000000000000:ℚ) (2807778624285,2812865038908), powerIntervalFromScaled (139951719190110317/250000000000000000:ℚ) (4295237594433,4300412855270)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (28673113463/51394944000:ℚ) (2769617555591,2785827741514), powerIntervalFromScaled (51813019/85658240:ℚ) (3308822367988,3325498493675)⟩,⟨powerIntervalFromScaled (475281527885494803/1000000000000000000:ℚ) (3384074747191,3389303433934), powerIntervalFromScaled (605300453260196209/1000000000000000000:ℚ) (4812983554240,4818001244169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6754481291/12848736000:ℚ) (2430018130420,2445694449480), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2974064626474,2990503143946)⟩,⟨powerIntervalFromScaled (508781062858394803/1000000000000000000:ℚ) (3737031860068,3742276825229), powerIntervalFromScaled (639260395777296209/1000000000000000000:ℚ) (5211301510172,5216143447821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3050580443247,3067087724045), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3663144840367,3679904705515)⟩,⟨powerIntervalFromScaled (439840906701494803/1000000000000000000:ℚ) (3022852138840,3028009701037), powerIntervalFromScaled (577204164494596209/1000000000000000000:ℚ) (4491045677537,4496171256148)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (51813019/85658240:ℚ) (3308822367988,3325498493675), powerIntervalFromScaled (64590320737/102789888000:ℚ) (3598135434240,3614892075464)⟩,⟨powerIntervalFromScaled (129766478996416113/250000000000000000:ℚ) (3847575314560,3852815386459), powerIntervalFromScaled (11677322931217247/20000000000000000:ℚ) (4566747891306,4571850972427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2974064626474,2990503143946), powerIntervalFromScaled (15457918393/25697472000:ℚ) (3268687024766,3285343113774)⟩,⟨powerIntervalFromScaled (138005203038666113/250000000000000000:ℚ) (4208495729670,4213688968456), powerIntervalFromScaled (12346838414245247/20000000000000000:ℚ) (4953081053366,4958042088910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3663144840367,3679904705515), powerIntervalFromScaled (5643065627/8565824000:ℚ) (3992464831360,4009162317158)⟩,⟨powerIntervalFromScaled (119909722954066113/250000000000000000:ℚ) (3429360960000,3434594559578), powerIntervalFromScaled (10968677986459247/20000000000000000:ℚ) (4168722275538,4173922909129)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (64590320737/102789888000:ℚ) (3598135434240,3614892075464), powerIntervalFromScaled (33502509337/51394944000:ℚ) (3900724403716,3917452127601)⟩,⟨powerIntervalFromScaled (521383614592918721/1000000000000000000:ℚ) (3872625462710,3877863792100), powerIntervalFromScaled (146230661919562687/250000000000000000:ℚ) (4578789640943,4583888977889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15457918393/25697472000:ℚ) (3268687024766,3285343113774), powerIntervalFromScaled (536919011/856582400:ℚ) (3578550880227,3595305508044)⟩,⟨powerIntervalFromScaled (553598276548618721/1000000000000000000:ℚ) (4226024872430,4231214681829), powerIntervalFromScaled (154466872156412687/250000000000000000:ℚ) (4959224462937,4964182883775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (3992464831360,4009162317158), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4337306021118,4353805912767)⟩,⟨powerIntervalFromScaled (477748236076318721/1000000000000000000:ℚ) (3409688143986,3414919714736), powerIntervalFromScaled (136372426991562687/250000000000000000:ℚ) (4136164244476,4141370529181)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884)⟩ ![
    ⟨⟨powerIntervalFromScaled (33502509337/51394944000:ℚ) (3900724403716,3917452127601), powerIntervalFromScaled (27284947057/41115955200:ℚ) (4057028034555,4073698484104)⟩,⟨powerIntervalFromScaled (107169526796758619/200000000000000000:ℚ) (4030100640938,4035322787802), powerIntervalFromScaled (568731397106820011/1000000000000000000:ℚ) (4395342129365,4400493543920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/856582400:ℚ) (3578550880227,3595305508044), powerIntervalFromScaled (32864792597/51394944000:ℚ) (3739237901310,3755994884795)⟩,⟨powerIntervalFromScaled (113523598782938619/200000000000000000:ℚ) (4382813882971,4387968461266), powerIntervalFromScaled (600948749455720011/1000000000000000000:ℚ) (4762664217746,4767700847313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4337306021118,4353805912767), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4515583876469,4531932115441)⟩,⟨powerIntervalFromScaled (98004854170018619/200000000000000000:ℚ) (3538053831218,3543295765915), powerIntervalFromScaled (525073235366620011/1000000000000000000:ℚ) (3912608577894,3917843648302)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (27284947057/41115955200:ℚ) (4057028034555,4073698484104), powerIntervalFromScaled (23139905537/34263296000:ℚ) (4216687105600,4233270804999)⟩,⟨powerIntervalFromScaled (133503220868709051/250000000000000000:ℚ) (4010016266443,4015240972297), powerIntervalFromScaled (566557087377796449/1000000000000000000:ℚ) (4370886775251,4376044318079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32864792597/51394944000:ℚ) (3739237901310,3755994884795), powerIntervalFromScaled (16757222267/25697472000:ℚ) (3903782231520,3920509104214)⟩,⟨powerIntervalFromScaled (141322263388334051/250000000000000000:ℚ) (4356644439518,4361805461592), powerIntervalFromScaled (598336100702296449/1000000000000000000:ℚ) (4732533568326,4737581176765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4515583876469,4531932115441), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4697785768493,4713945991412)⟩,⟨powerIntervalFromScaled (121486341208384051/250000000000000000:ℚ) (3495237472561,3500476700154), powerIntervalFromScaled (520701503186396449/1000000000000000000:ℚ) (3865247775683,3870486642323)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (23139905537/34263296000:ℚ) (4216687105600,4233270804999), powerIntervalFromScaled (17958603637/25697472000:ℚ) (4546118587024,4562437609593)⟩,⟨powerIntervalFromScaled (514609711458940109/1000000000000000000:ℚ) (3799555232972,3804797994191), powerIntervalFromScaled (71960881389340071/125000000000000000:ℚ) (4473861774795,4478992208140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16757222267/25697472000:ℚ) (3903782231520,3920509104214), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4244503112073,4261068858823)⟩,⟨powerIntervalFromScaled (544746586535940109/1000000000000000000:ℚ) (4127959171707,4133166823083), powerIntervalFromScaled (75872192315340071/125000000000000000:ℚ) (4832420122481,4837430295649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4697785768493,4713945991412), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5074018010938,5089689791069)⟩,⟨powerIntervalFromScaled (461884493311340109/1000000000000000000:ℚ) (3246028121809,3251236453891), powerIntervalFromScaled (65947148103177571/125000000000000000:ℚ) (3939816214939,3945048734461)⟩⟩])

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (17958603637/25697472000:ℚ) (4546118587024,4562437609593), powerIntervalFromScaled (14849822497/20557977600:ℚ) (4889111285020,4905039555193)⟩,⟨powerIntervalFromScaled (505567160025278621/1000000000000000000:ℚ) (3702696021479,3707941564521), powerIntervalFromScaled (565450534282862577/1000000000000000000:ℚ) (4358457353233,4363617936111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4244503112073,4261068858823), powerIntervalFromScaled (6018842047/8565824000:ℚ) (4600831825619,4617096171760)⟩,⟨powerIntervalFromScaled (534361498368578621/1000000000000000000:ℚ) (4013830011189,4019054242128), powerIntervalFromScaled (595612081777962577/1000000000000000000:ℚ) (4701182440935,4706241182858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5074018010938,5089689791069), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5466113481111,5481141496186)⟩,⟨powerIntervalFromScaled (447956965925978621/1000000000000000000:ℚ) (3104441360143,3109620118248), powerIntervalFromScaled (512660591891462577/1000000000000000000:ℚ) (3778611028902,3783854692894)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (14849822497/20557977600:ℚ) (4889111285020,4905039555193), powerIntervalFromScaled (12777301737/17131648000:ℚ) (5245755182484,5261161316970)⟩,⟨powerIntervalFromScaled (49279081177091873/100000000000000000:ℚ) (3567187110813,3572430464818), powerIntervalFromScaled (55150991621463903/100000000000000000:ℚ) (4202823436532,4208017762787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/8565824000:ℚ) (4600831825619,4617096171760), powerIntervalFromScaled (9353089039/12848736000:ℚ) (4972883193322,4988699123191)⟩,⟨powerIntervalFromScaled (52003703114881873/100000000000000000:ℚ) (3858065117383,3863304487795), powerIntervalFromScaled (58033786215473903/100000000000000000:ℚ) (4526605463123,4531720698464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5466113481111,5481141496186), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5874179902866,5888402425436)⟩,⟨powerIntervalFromScaled (43006670092431873/100000000000000000:ℚ) (2925503178177,2930631335787), powerIntervalFromScaled (49380969660553903/100000000000000000:ℚ) (3577935412271,3583179204144)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (12777301737/17131648000:ℚ) (5245755182484,5261161316970), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6000345075941,6014292100489)⟩,⟨powerIntervalFromScaled (109492709689319511/250000000000000000:ℚ) (3004149489199,3009301753487), powerIntervalFromScaled (549700156286515623/1000000000000000000:ℚ) (4182749632971,4187947719998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9353089039/12848736000:ℚ) (4972883193322,4988699123191), powerIntervalFromScaled (1557/2000:ℚ) (5764597076987,5779048922782)⟩,⟨powerIntervalFromScaled (115373789131994511/250000000000000000:ℚ) (3242043314734,3247250936699), powerIntervalFromScaled (576987355202715623/1000000000000000000:ℚ) (4488588677137,4493714955638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5874179902866,5888402425436), powerIntervalFromScaled (536919011/642436800:ℚ) (6738642504432,6750743909365)⟩,⟨powerIntervalFromScaled (91081414467419511/250000000000000000:ℚ) (2297506614960,2302326543060), powerIntervalFromScaled (486857684248315623/1000000000000000000:ℚ) (3504799913786,3510039810473)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6000345075941,6014292100489), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (263827746203062769/500000000000000000:ℚ) (3940668049093,3945900484418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5764597076987,5779048922782), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (275615146150762769/500000000000000000:ℚ) (4199719888887,4204914805526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6738642504432,6750743909365), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (226912874778512769/500000000000000000:ℚ) (3163861801667,3169054068362)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14068652261357,14090598727567)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2813698727567/10000000000000:ℚ) (1576907344776,1581063190974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14448755601156,14473056732273)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3196156732273/10000000000000:ℚ) (1898588468437,1903088601068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (3983898929/3212184000:ℚ) (16024419112133,16058958441340)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (239102922067/500000000000:ℚ) (3414446432216,3419678508476)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14068652261357,14090598727567), powerIntervalFromScaled (32446791259/25697472000:ℚ) (16665032454001,16703942151408)⟩,⟨powerIntervalFromScaled (147556341680278621/1000000000000000000:ℚ) (615866514273,618317389722), powerIntervalFromScaled (489289889675715623/1000000000000000000:ℚ) (3530332960427,3535574461794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14448755601156,14473056732273), powerIntervalFromScaled (8249630173/6424368000:ℚ) (17291907845736,17335203851617)⟩,⟨powerIntervalFromScaled (185566675660178621/1000000000000000000:ℚ) (859966863396,862978512031), powerIntervalFromScaled (552416059696615623/1000000000000000000:ℚ) (4212885665423,4218078055112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (16024419112133,16058958441340), powerIntervalFromScaled (574496653/428291200:ℚ) (19025272689409,19081230321355)⟩,⟨powerIntervalFromScaled (343133026757878621/1000000000000000000:ℚ) (2105450090307,2110129561492), powerIntervalFromScaled (727018706670415623/1000000000000000000:ℚ) (6285276559920,6289436851641)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (32446791259/25697472000:ℚ) (16665032454001,16703942151408), powerIntervalFromScaled (263954041/201548800:ℚ) (18053205909879,18101968991125)⟩,⟨powerIntervalFromScaled (70868145558858619/200000000000000000:ℚ) (2206364547406,2211120797951), powerIntervalFromScaled (69021582598402571/125000000000000000:ℚ) (4210182112475,4215375025854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8249630173/6424368000:ℚ) (17291907845736,17335203851617), powerIntervalFromScaled (17148912283/12848736000:ℚ) (18818015374541,18872419464354)⟩,⟨powerIntervalFromScaled (83405653393558619/200000000000000000:ℚ) (2797210045581,2802292372897), powerIntervalFromScaled (78652213513765071/125000000000000000:ℚ) (5092478662765,5097377724163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (19025272689409,19081230321355), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20631112630003,20699450971722)⟩,⟨powerIntervalFromScaled (118072950267018619/200000000000000000:ℚ) (4640974640267,4646053926471), powerIntervalFromScaled (101490107355865071/125000000000000000:ℚ) (7382369068449,7385562233667)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (263954041/201548800:ℚ) (18053205909879,18101968991125), powerIntervalFromScaled (137031258847/102789888000:ℚ) (18769973847247,18824019326361)⟩,⟨powerIntervalFromScaled (463069418340918721/1000000000000000000:ℚ) (3258165098448,3263375550495), powerIntervalFromScaled (142939530934587687/250000000000000000:ℚ) (4429456087106,4434598629486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17148912283/12848736000:ℚ) (18818015374541,18872419464354), powerIntervalFromScaled (34947476503/25697472000:ℚ) (19607429848968,19667806373438)⟩,⟨powerIntervalFromScaled (539550364807118721/1000000000000000000:ℚ) (4070728791052,4075945326135), powerIntervalFromScaled (164034207111512687/250000000000000000:ℚ) (5412902706707,5417638943317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20631112630003,20699450971722), powerIntervalFromScaled (12139584997/8565824000:ℚ) (21460605866083,21535567741530)⟩,⟨powerIntervalFromScaled (720860090353318721/1000000000000000000:ℚ) (6207872012627,6212090755329), powerIntervalFromScaled (210728241313812687/250000000000000000:ℚ) (7796390280960,7799156104317)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (137031258847/102789888000:ℚ) (18769973847247,18824019326361), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19501931139931,19561500901249)⟩,⟨powerIntervalFromScaled (125543127064191113/250000000000000000:ℚ) (3666537230212,3671782891267), powerIntervalFromScaled (12310369469691247/20000000000000000:ℚ) (4931785138318,4936755153547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34947476503/25697472000:ℚ) (19607429848968,19667806373438), powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821)⟩,⟨powerIntervalFromScaled (146479527107216113/250000000000000000:ℚ) (4590144758273,4595240523211), powerIntervalFromScaled (14149639622835247/20000000000000000:ℚ) (6040769585364,6045109804556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12139584997/8565824000:ℚ) (21460605866083,21535567741530), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22307895928715,22389775807995)⟩,⟨powerIntervalFromScaled (192808927535091113/250000000000000000:ℚ) (6849745005609,6853439023754), powerIntervalFromScaled (17966919283183247/20000000000000000:ℚ) (8554310313694,8556213851052)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19501931139931,19561500901249), powerIntervalFromScaled (47286884907/34263296000:ℚ) (20249128286173,20314467723014)⟩,⟨powerIntervalFromScaled (270139403738197831/500000000000000000:ℚ) (4078736641196,4083952001854), powerIntervalFromScaled (658328981120696209/1000000000000000000:ℚ) (5439265056545,5443986671902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821), powerIntervalFromScaled (36246780377/25697472000:ℚ) (21239294477038,21312474498653)⟩,⟨powerIntervalFromScaled (315767959132197831/500000000000000000:ℚ) (5119830881899,5124717140347), powerIntervalFromScaled (758129658684596209/1000000000000000000:ℚ) (6680851787021,6684692520249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22307895928715,22389775807995), powerIntervalFromScaled (443741869/302323200:ℚ) (23173042707966,23262139262038)⟩,⟨powerIntervalFromScaled (410437643177397831/500000000000000000:ℚ) (7501262111350,7504335862073), powerIntervalFromScaled (953096135023096209/1000000000000000000:ℚ) (9324168028739,9325097772912)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (47286884907/34263296000:ℚ) (20249128286173,20314467723014), powerIntervalFromScaled (72137676329/51394944000:ℚ) (21011615080746,21082973055755)⟩,⟨powerIntervalFromScaled (577364205870294803/1000000000000000000:ℚ) (4492859623522,4497984684192), powerIntervalFromScaled (700162497666142527/1000000000000000000:ℚ) (5949950962422,5954354453639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36246780377/25697472000:ℚ) (21239294477038,21312474498653), powerIntervalFromScaled (18448216157/12848736000:ℚ) (22081867534058,22161887197106)⟩,⟨powerIntervalFromScaled (676380824956794803/1000000000000000000:ℚ) (5657871269959,5662464711151), powerIntervalFromScaled (808053911801242527/1000000000000000000:ℚ) (7331209845465,7334453558069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (23173042707966,23262139262038), powerIntervalFromScaled (6394618467/4282912000:ℚ) (24056105249580,24152721302110)⟩,⟨powerIntervalFromScaled (869755648049594803/1000000000000000000:ℚ) (8160650388384,8163014286947), powerIntervalFromScaled (1007137322301642527/1000000000000000000:ℚ) (10103983780402,10104132928977)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (37/64:ℚ) (2995351890798,3011810428246)⟩ ![
    ⟨⟨powerIntervalFromScaled (72137676329/51394944000:ℚ) (21011615080746,21082973055755), powerIntervalFromScaled (96988467751/68526592000:ℚ) (21398607469987,21473069111162)⟩,⟨powerIntervalFromScaled (316916328945863413/500000000000000000:ℚ) (5146975022956,5151848370098), powerIntervalFromScaled (175398338994060317/250000000000000000:ℚ) (5967670820914,5972062121019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18448216157/12848736000:ℚ) (22081867534058,22161887197106), powerIntervalFromScaled (14888503313/10278988800:ℚ) (22509840693479,22593391502161)⟩,⟨powerIntervalFromScaled (370428951611463413/500000000000000000:ℚ) (6460306836935,6464329977888), powerIntervalFromScaled (203406398769035317/250000000000000000:ℚ) (7404957905446,7408128591157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (24056105249580,24152721302110), powerIntervalFromScaled (77385073541/51394944000:ℚ) (24504373158658,24604863804180)⟩,⟨powerIntervalFromScaled (469140837387563413/500000000000000000:ℚ) (9113810790239,9115015926088), powerIntervalFromScaled (253693206319510317/250000000000000000:ℚ) (10215596974329,10215907915925)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (2995351890798,3011810428246), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (96988467751/68526592000:ℚ) (21398607469987,21473069111162), powerIntervalFromScaled (29338010119/20557977600:ℚ) (21789440636483,21867069443063)⟩,⟨powerIntervalFromScaled (652105121159013803/1000000000000000000:ℚ) (5364523248951,5369285841754), powerIntervalFromScaled (360617053466450169/500000000000000000:ℚ) (6212564257117,6216779495490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14888503313/10278988800:ℚ) (22509840693479,22593391502161), powerIntervalFromScaled (12515361417/8565824000:ℚ) (22942281536987,23029438405126)⟩,⟨powerIntervalFromScaled (763228443508213803/1000000000000000000:ℚ) (6746400948505,6750185453576), powerIntervalFromScaled (418735501569600169/500000000000000000:ℚ) (7723180089242,7726023804725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (24504373158658,24604863804180), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24957141781122,25061584261681)⟩,⟨powerIntervalFromScaled (962681690026113803/1000000000000000000:ℚ) (9461076867083,9461823737668), powerIntervalFromScaled (520342794397350169/500000000000000000:ℚ) (10597222649301,10598099842579)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921)⟩ ![
    ⟨⟨powerIntervalFromScaled (29338010119/20557977600:ℚ) (21789440636483,21867069443063), powerIntervalFromScaled (295794799127/205579776000:ℚ) (22184120616150,22264980510366)⟩,⟨powerIntervalFromScaled (670111829262295751/1000000000000000000:ℚ) (5581648489583,5586288012105), powerIntervalFromScaled (29624582092703339/40000000000000000:ℚ) (6457216077601,6461241699526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12515361417/8565824000:ℚ) (22942281536987,23029438405126), powerIntervalFromScaled (75741820439/51394944000:ℚ) (23379197446523,23470035807100)⟩,⟨powerIntervalFromScaled (785395919312695751/1000000000000000000:ℚ) (7033701120146,7037228597201), powerIntervalFromScaled (34444803279639339/40000000000000000:ℚ) (8042895885825,8045392297207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24957141781122,25061584261681), powerIntervalFromScaled (5245625161/3426329600:ℚ) (25414418271664,25522890335439)⟩,⟨powerIntervalFromScaled (986881943726195751/1000000000000000000:ℚ) (9809493287393,9809762143229), powerIntervalFromScaled (42656221392995339/40000000000000000:ℚ) (10980304556558,10981769918316)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (295794799127/205579776000:ℚ) (22184120616150,22264980510366), powerIntervalFromScaled (12425395711/8565824000:ℚ) (22582653404800,22666808729587)⟩,⟨powerIntervalFromScaled (343925085212329513/500000000000000000:ℚ) (5798159090489,5802663910877), powerIntervalFromScaled (759731849941286741/1000000000000000000:ℚ) (6701427679984,6705250861359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75741820439/51394944000:ℚ) (23379197446523,23470035807100), powerIntervalFromScaled (9548934047/6424368000:ℚ) (23820595752478,23915191554687)⟩,⟨powerIntervalFromScaled (403678926730979513/500000000000000000:ℚ) (7322012932218,7325265677957), powerIntervalFromScaled (884570132451286741/1000000000000000000:ℚ) (8363905312185,8366034811287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (25414418271664,25522890335439), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25876209736890,25988789635428)⟩,⟨powerIntervalFromScaled (505439967988029513/500000000000000000:ℚ) (10158644159068,10158872323670), powerIntervalFromScaled (1091929940525386741/1000000000000000000:ℚ) (11364649224035,11366723891599)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981)⟩ ![
    ⟨⟨powerIntervalFromScaled (12425395711/8565824000:ℚ) (22582653404800,22666808729587), powerIntervalFromScaled (300624195001/205579776000:ℚ) (22985044958725,23072560475475)⟩,⟨powerIntervalFromScaled (705317594973337611/1000000000000000000:ℚ) (6013869442212,6018228606321), powerIntervalFromScaled (389291613020847427/500000000000000000:ℚ) (6945006275060,6948614916541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9548934047/6424368000:ℚ) (23820595752478,23915191554687), powerIntervalFromScaled (25680374771/17131648000:ℚ) (24266483734487,24364913440831)⟩,⟨powerIntervalFromScaled (829111829741137611/1000000000000000000:ℚ) (7611147685247,7614108682134), powerIntervalFromScaled (453909261288647427/500000000000000000:ℚ) (8686013876404,8687757578230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25876209736890,25988789635428), powerIntervalFromScaled (79983681289/51394944000:ℚ) (26342523236035,26459289721517)⟩,⟨powerIntervalFromScaled (1034673228182337611/1000000000000000000:ℚ) (10508287462440,10509030913117), powerIntervalFromScaled (558628075322947427/500000000000000000:ℚ) (11750067723078,11752772057328)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981), powerIntervalFromScaled (83/128:ℚ) (3855758902557,3872497880876)⟩ ![
    ⟨⟨powerIntervalFromScaled (300624195001/205579776000:ℚ) (22985044958725,23072560475475), powerIntervalFromScaled (201221029313/137053184000:ℚ) (23187689623344,23276909651756)⟩,⟨powerIntervalFromScaled (183529195585998589/250000000000000000:ℚ) (6374860732571,6378951682668), powerIntervalFromScaled (388316364520071373/500000000000000000:ℚ) (6919677693374,6923309217868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25680374771/17131648000:ℚ) (24266483734487,24364913440831), powerIntervalFromScaled (154731900563/102789888000:ℚ) (24491113615212,24591489106686)⟩,⟨powerIntervalFromScaled (215565164980048589/250000000000000000:ℚ) (8058418023891,8060897107366), powerIntervalFromScaled (454045337266571373/500000000000000000:ℚ) (8689807106867,8691546162912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (26342523236035,26459289721517), powerIntervalFromScaled (32123402903/20557977600:ℚ) (26577377941559,26696267408292)⟩,⟨powerIntervalFromScaled (267466152518748589/250000000000000000:ℚ) (11032148634912,11033695078392), powerIntervalFromScaled (559284252346871373/500000000000000000:ℚ) (11770148560825,11772886202045)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3855758902557,3872497880876), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (201221029313/137053184000:ℚ) (23187689623344,23276909651756), powerIntervalFromScaled (151519446469/102789888000:ℚ) (23391301195278,23482242081614)⟩,⟨powerIntervalFromScaled (371388039449011281/500000000000000000:ℚ) (6484685489683,6488688988022), powerIntervalFromScaled (785724132478949667/1000000000000000000:ℚ) (7037983047230,7041506565453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154731900563/102789888000:ℚ) (24491113615212,24591489106686), powerIntervalFromScaled (310763105/205579776:ℚ) (24716868622211,24819209205635)⟩,⟨powerIntervalFromScaled (436559239042411281/500000000000000000:ℚ) (8206650822860,8208962296858), powerIntervalFromScaled (919420844881049667/1000000000000000000:ℚ) (8848185718237,8849728708290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32123402903/20557977600:ℚ) (26577377941559,26696267408292), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26813365781665,26934398104215)⟩,⟨powerIntervalFromScaled (540872455359761281/500000000000000000:ℚ) (11210788541193,11212617025999), powerIntervalFromScaled (1130939734739049667/1000000000000000000:ℚ) (11959971036897,11963025933853)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (85/128:ℚ) (4063120508919,4079788164997)⟩ ![
    ⟨⟨powerIntervalFromScaled (151519446469/102789888000:ℚ) (23391301195278,23482242081614), powerIntervalFromScaled (608492483813/411159552000:ℚ) (23595880408205,23688558550414)⟩,⟨powerIntervalFromScaled (751366487949253307/1000000000000000000:ℚ) (6594215787264,6598129430616), powerIntervalFromScaled (79474731238018327/100000000000000000:ℚ) (7156020313182,7159433248295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310763105/205579776:ℚ) (24716868622211,24819209205635), powerIntervalFromScaled (52010401479/34263296000:ℚ) (24943749651507,25048074697066)⟩,⟨powerIntervalFromScaled (883923230642553307/1000000000000000000:ℚ) (8354997126908,8357137047751), powerIntervalFromScaled (93069892704538327/100000000000000000:ℚ) (9006723799380,9008066485310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26813365781665,26934398104215), powerIntervalFromScaled (9524489317/6046464000:ℚ) (27050487625746,27173682740504)⟩,⟨powerIntervalFromScaled (1093572946587953307/1000000000000000000:ℚ) (11389530702089,11391645461652), powerIntervalFromScaled (114325973138918327/100000000000000000:ℚ) (12149947737694,12153324459827)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4063120508919,4079788164997), powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869)⟩ ![
    ⟨⟨powerIntervalFromScaled (608492483813/411159552000:ℚ) (23595880408205,23688558550414), powerIntervalFromScaled (814542909/548212736:ℚ) (23801427993438,23895859841020)⟩,⟨powerIntervalFromScaled (759887710129208739/1000000000000000000:ℚ) (6703430348663,6707251816895), powerIntervalFromScaled (803701947431713289/1000000000000000000:ℚ) (7273767476188,7277067338353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52010401479/34263296000:ℚ) (24943749651507,25048074697066), powerIntervalFromScaled (78340428187/51394944000:ℚ) (25171757596096,25278086537161)⟩,⟨powerIntervalFromScaled (894674634459408739/1000000000000000000:ℚ) (8503435172648,8505399681837), powerIntervalFromScaled (941924617045813289/1000000000000000000:ℚ) (9165398965010,9166537196982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (27050487625746,27173682740504), powerIntervalFromScaled (81282985163/51394944000:ℚ) (27288744340359,27414122245380)⟩,⟨powerIntervalFromScaled (1105348431883308739/1000000000000000000:ℚ) (11568353812846,11570758988860), powerIntervalFromScaled (1155528187867713289/1000000000000000000:ℚ) (12340056695652,12343759717525)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869), powerIntervalFromScaled (87/128:ℚ) (4276420694633,4292964821677)⟩ ![
    ⟨⟨powerIntervalFromScaled (814542909/548212736:ℚ) (23801427993438,23895859841020), powerIntervalFromScaled (613321879687/411159552000:ℚ) (24007944679943,24104146733816)⟩,⟨powerIntervalFromScaled (768339449368106387/1000000000000000000:ℚ) (6812308204445,6816035260023), powerIntervalFromScaled (812587719861432937/1000000000000000000:ℚ) (7391202823862,7394387209778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78340428187/51394944000:ℚ) (25171757596096,25278086537161), powerIntervalFromScaled (9254735783/6046464000:ℚ) (25400893345965,25509245678927)⟩,⟨powerIntervalFromScaled (905372409633906387/1000000000000000000:ℚ) (8651943481272,8653728805210), powerIntervalFromScaled (953097614372532937/1000000000000000000:ℚ) (9324189109722,9325118825956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (27288744340359,27414122245380), powerIntervalFromScaled (54405207421/34263296000:ℚ) (27528136789252,27655717544092)⟩,⟨powerIntervalFromScaled (1117071084060206387/1000000000000000000:ℚ) (11747236809736,11749936452449), powerIntervalFromScaled (1167744800889032937/1000000000000000000:ℚ) (12530276181606,12534309883159)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4276420694633,4292964821677), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (613321879687/411159552000:ℚ) (24007944679943,24104146733816), powerIntervalFromScaled (76967072203/51394944000:ℚ) (24215431194357,24313420006720)⟩,⟨powerIntervalFromScaled (776721412822682697/1000000000000000000:ℚ) (6920828685297,6924459172791), powerIntervalFromScaled (821404315358931223/1000000000000000000:ℚ) (7508304939655,7511371532083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9254735783/6046464000:ℚ) (25400893345965,25509245678927), powerIntervalFromScaled (6582506677/4282912000:ℚ) (25631157788117,25741553072212)⟩,⟨powerIntervalFromScaled (916016279424882697/1000000000000000000:ℚ) (8800500851145,8802103300854), powerIntervalFromScaled (964217621908131223/1000000000000000000:ℚ) (9483072400862,9483789627378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (27528136789252,27655717544092), powerIntervalFromScaled (819326371/513949440:ℚ) (27768665833379,27898469558932)⟩,⟨powerIntervalFromScaled (1128740623753582697/1000000000000000000:ℚ) (11926158864727,11929156933242), powerIntervalFromScaled (1179909270580131223/1000000000000000000:ℚ) (12720584699596,12724953366409)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (89/128:ℚ) (4495687148587,4512053921105)⟩ ![
    ⟨⟨powerIntervalFromScaled (76967072203/51394944000:ℚ) (24215431194357,24313420006720), powerIntervalFromScaled (206050425187/137053184000:ℚ) (24423888261003,24523680435206)⟩,⟨powerIntervalFromScaled (157006662161322051/200000000000000000:ℚ) (7028971415288,7032503260851), powerIntervalFromScaled (830151422999769573/1000000000000000000:ℚ) (7625052696342,7627999263623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6582506677/4282912000:ℚ) (25631157788117,25741553072212), powerIntervalFromScaled (31725962437/20557977600:ℚ) (25862551806595,25975009663730)⟩,⟨powerIntervalFromScaled (185321194036522051/200000000000000000:ℚ) (8949086350757,8950502321587), powerIntervalFromScaled (975284345852169573/1000000000000000000:ℚ) (9642027271720,9642528122081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27768665833379,27898469558932), powerIntervalFromScaled (164514926137/102789888000:ℚ) (28010332330924,28142379209263)⟩,⟨powerIntervalFromScaled (228071354941762051/200000000000000000:ℚ) (12105099380356,12108399742932), powerIntervalFromScaled (1192021300405469573/1000000000000000000:ℚ) (12910960981883,12915668805446)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4495687148587,4512053921105), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (206050425187/137053184000:ℚ) (24423888261003,24523680435206), powerIntervalFromScaled (18251940397/12092928000:ℚ) (24633316601906,24734928792317)⟩,⟨powerIntervalFromScaled (158654971344461309/200000000000000000:ℚ) (7136716305420,7140147516277), powerIntervalFromScaled (838828735172692597/1000000000000000000:ℚ) (7741425249829,7744249645389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31725962437/20557977600:ℚ) (25862551806595,25975009663730), powerIntervalFromScaled (79639732061/51394944000:ℚ) (26095076282501,26209616397089)⟩,⟨powerIntervalFromScaled (187428242256301309/200000000000000000:ℚ) (9097679311992,9098905283320), powerIntervalFromScaled (986297495649892597/1000000000000000000:ℚ) (9801032415059,9801313090098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (28010332330924,28142379209263), powerIntervalFromScaled (27527429679/17131648000:ℚ) (28253137137320,28387447411535)⟩,⟨powerIntervalFromScaled (230383852742881309/200000000000000000:ℚ) (12284037984814,12287644419175), powerIntervalFromScaled (1204080597094492597/1000000000000000000:ℚ) (13101383984169,13106435062162)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (91/128:ℚ) (4720947054959,4737081052377)⟩ ![
    ⟨⟨powerIntervalFromScaled (18251940397/12092928000:ℚ) (24633316601906,24734928792317), powerIntervalFromScaled (124596134287/82231910400:ℚ) (24843716936810,24947165848685)⟩,⟨powerIntervalFromScaled (801445766995098087/1000000000000000000:ℚ) (7244043547496,7247372211408), powerIntervalFromScaled (847435947509004853/1000000000000000000:ℚ) (7857402033238,7860102195082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79639732061/51394944000:ℚ) (26095076282501,26209616397089), powerIntervalFromScaled (53309705353/34263296000:ℚ) (26328732094018,26445374212809)⟩,⟨powerIntervalFromScaled (947621735054598087/1000000000000000000:ℚ) (9246259323691,9247291858613), powerIntervalFromScaled (997256783921404853/1000000000000000000:ℚ) (9960066776906,9960123564451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (28253137137320,28387447411535), powerIntervalFromScaled (165814230011/102789888000:ℚ) (28497081105267,28633675079306)⟩,⟨powerIntervalFromScaled (1163427820536498087/1000000000000000000:ℚ) (12462954527217,12466870720873), powerIntervalFromScaled (1216086870571104853/1000000000000000000:ℚ) (13291832881006,13297231217576)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4720947054959,4737081052377), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (124596134287/82231910400:ℚ) (24843716936810,24947165848685), powerIntervalFromScaled (52116280781/34263296000:ℚ) (25055089983196,25160392372547)⟩,⟨powerIntervalFromScaled (4047728805051519/5000000000000000:ℚ) (7350933608271,7354157893000), powerIntervalFromScaled (855972758814028529/1000000000000000000:ℚ) (7972962751249,7975536701456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53309705353/34263296000:ℚ) (26328732094018,26445374212809), powerIntervalFromScaled (40144691999/25697472000:ℚ) (26563520116435,26682284048346)⟩,⟨powerIntervalFromScaled (4790236383655519/5000000000000000:ℚ) (9394806225519,9395641970541), powerIntervalFromScaled (1008161926393928529/1000000000000000000:ℚ) (10118938825213,10119109550628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (28497081105267,28633675079306), powerIntervalFromScaled (41615970487/25697472000:ℚ) (28742165084754,28881063123268)⟩,⟨powerIntervalFromScaled (5874410889280019/5000000000000000:ℚ) (12641829073079,12646058623641), powerIntervalFromScaled (1228039833886128529/1000000000000000000:ℚ) (13482287061383,13488036567439)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904)⟩ ![
    ⟨⟨powerIntervalFromScaled (52116280781/34263296000:ℚ) (25055089983196,25160392372547), powerIntervalFromScaled (627810067309/411159552000:ℚ) (25267436456294,25374609129762)⟩,⟨powerIntervalFromScaled (102196820131457353/125000000000000000:ℚ) (7457367223863,7460485376627), powerIntervalFromScaled (864438871000465429/1000000000000000000:ℚ) (8088087374708,8090533218907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40144691999/25697472000:ℚ) (26563520116435,26682284048346), powerIntervalFromScaled (161228419933/102789888000:ℚ) (26799441222163,26920346838114)⟩,⟨powerIntervalFromScaled (121052196796944853/125000000000000000:ℚ) (9543300102101,9543935786812), powerIntervalFromScaled (1019012641835665429/1000000000000000000:ℚ) (10277738393836,10278140171249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (28742165084754,28881063123268), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28988389923076,29129612451259)⟩,⟨powerIntervalFromScaled (148285258900932353/125000000000000000:ℚ) (12820641899952,12825188315462), powerIntervalFromScaled (1239939203150165429/1000000000000000000:ℚ) (13672726124466,13678830617969)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (627810067309/411159552000:ℚ) (25267436456294,25374609129762), powerIntervalFromScaled (315112382623/205579776000:ℚ) (25480757069102,25589816883825)⟩,⟨powerIntervalFromScaled (103191486530146023/125000000000000000:ℚ) (7563325394410,7566335741330), powerIntervalFromScaled (872833989024390953/1000000000000000000:ℚ) (8202756135468,8205072062310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161228419933/102789888000:ℚ) (26799441222163,26920346838114), powerIntervalFromScaled (5395935729/3426329600:ℚ) (27036496280761,27159563513509)⟩,⟨powerIntervalFromScaled (122341546103508523/125000000000000000:ℚ) (9691721277395,9692153714144), powerIntervalFromScaled (1029808651992790953/1000000000000000000:ℚ) (10436502027712,10437138310043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28988389923076,29129612451259), powerIntervalFromScaled (83881592911/51394944000:ℚ) (29235756464853,29379323968288)⟩,⟨powerIntervalFromScaled (149703404864921023/125000000000000000:ℚ) (12999373493226,13004240192487), powerIntervalFromScaled (1251784697470690953/1000000000000000000:ℚ) (13863129875532,13869593081795)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616)⟩ ![
    ⟨⟨powerIntervalFromScaled (315112382623/205579776000:ℚ) (25480757069102,25589816883825), powerIntervalFromScaled (210879821061/137053184000:ℚ) (25695052532397,25806016395886)⟩,⟨powerIntervalFromScaled (104177185310211287/125000000000000000:ℚ) (7668789378979,7671690324520), powerIntervalFromScaled (881157820823326843/1000000000000000000:ℚ) (8316949521464,8319133802090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5395935729/3426329600:ℚ) (27036496280761,27159563513509), powerIntervalFromScaled (162527723807/102789888000:ℚ) (27274686158954,27399935002927)⟩,⟨powerIntervalFromScaled (123623925455948787/125000000000000000:ℚ) (9840050309325,9840276392889), powerIntervalFromScaled (1040549681527426843/1000000000000000000:ℚ) (10595209714976,10596083869330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (29235756464853,29379323968288), powerIntervalFromScaled (168412837759/102789888000:ℚ) (29484265552051,29630198576556)⟩,⟨powerIntervalFromScaled (151114677757098787/125000000000000000:ℚ) (13178004542102,13183194855014), powerIntervalFromScaled (1263576038890326843/1000000000000000000:ℚ) (14053478322035,14060303874032)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (210879821061/137053184000:ℚ) (25695052532397,25806016395886), powerIntervalFromScaled (3969088507/2569747200:ℚ) (25910323554758,26023208424767)⟩,⟨powerIntervalFromScaled (210307765600215771/250000000000000000:ℚ) (7773740690687,7776530717089), powerIntervalFromScaled (222352519313838597/250000000000000000:ℚ) (8430648271987,8432699259483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (162527723807/102789888000:ℚ) (27274686158954,27399935002927), powerIntervalFromScaled (79676453/50190375:ℚ) (27514011720652,27641462231791)⟩,⟨powerIntervalFromScaled (249798606264140771/250000000000000000:ℚ) (9988267984643,9988284691886), powerIntervalFromScaled (262808864489438597/250000000000000000:ℚ) (10753841669518,10754956977495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (29484265552051,29630198576556), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29733918023998,29882237175471)⟩,⟨powerIntervalFromScaled (305038091091565771/250000000000000000:ℚ) (13356515935720,13362033103619), powerIntervalFromScaled (318828238081438597/250000000000000000:ℚ) (14243751669812,14250943108488)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083)⟩ ![
    ⟨⟨powerIntervalFromScaled (3969088507/2569747200:ℚ) (25910323554758,26023208424767), powerIntervalFromScaled (637468859057/411159552000:ℚ) (26126570842574,26241393726976)⟩,⟨powerIntervalFromScaled (848972365296681173/1000000000000000000:ℚ) (7878161092041,7880838758747), powerIntervalFromScaled (112198809005121549/125000000000000000:ℚ) (8543833373178,8545749502025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (27514011720652,27641462231791), powerIntervalFromScaled (54609009227/34263296000:ℚ) (27754473826975,27884146122567)⟩,⟨powerIntervalFromScaled (1009341181886081173/1000000000000000000:ℚ) (10136159703509,10136355313987), powerIntervalFromScaled (132733213950009049/125000000000000000:ℚ) (10912378326205,10913737984218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29733918023998,29882237175471), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29984714717405,30135440661669)⟩,⟨powerIntervalFromScaled (1231331812220681173/1000000000000000000:ℚ) (13534888759405,13540735935410), powerIntervalFromScaled (160874395688784049/125000000000000000:ℚ) (14433930319452,14441491094032)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (637468859057/411159552000:ℚ) (26126570842574,26241393726976), powerIntervalFromScaled (106647259499/68526592000:ℚ) (26343795100062,26460573056721)⟩,⟨powerIntervalFromScaled (856641127084843383/1000000000000000000:ℚ) (7982032590478,7984596533552), powerIntervalFromScaled (36227948868229781/40000000000000000:ℚ) (8656486053695,8658265839213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54609009227/34263296000:ℚ) (27754473826975,27884146122567), powerIntervalFromScaled (82238339809/51394944000:ℚ) (27996073336269,28127987594790)⟩,⟨powerIntervalFromScaled (1019431425524943383/1000000000000000000:ℚ) (10283882738969,10284293527159), powerIntervalFromScaled (42897607020505781/40000000000000000:ℚ) (11070800336301,11072407455896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29984714717405,30135440661669), powerIntervalFromScaled (17036179357/10278988800:ℚ) (30236656466380,30389809929037)⟩,⟨powerIntervalFromScaled (1242455514567943383/1000000000000000000:ℚ) (13713104291087,13719284540447), powerIntervalFromScaled (51944896357493781/40000000000000000:ℚ) (14623994862778,14631928331096)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631)⟩ ![
    ⟨⟨powerIntervalFromScaled (106647259499/68526592000:ℚ) (26343795100062,26460573056721), powerIntervalFromScaled (642298254931/411159552000:ℚ) (26561997029281,26680747165931)⟩,⟨powerIntervalFromScaled (864237086247325761/1000000000000000000:ℚ) (8085337434090,8087786365634), powerIntervalFromScaled (913734545526014823/1000000000000000000:ℚ) (8768587780587,8770229818371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82238339809/51394944000:ℚ) (27996073336269,28127987594790), powerIntervalFromScaled (33025266311/20557977600:ℚ) (28238811104129,28372987565080)⟩,⟨powerIntervalFromScaled (1029464909868025761/1000000000000000000:ℚ) (10431435323744,10432064068604), powerIntervalFromScaled (1082958585440914823/1000000000000000000:ℚ) (11229088563063,11230946171250)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (30236656466380,30389809929037), powerIntervalFromScaled (57003815169/34263296000:ℚ) (30489744102452,30645345868726)⟩,⟨powerIntervalFromScaled (1253523222879125761/1000000000000000000:ℚ) (13891143997817,13897660298264), powerIntervalFromScaled (1310194415805514823/1000000000000000000:ℚ) (14813926079463,14822235508284)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (642298254931/411159552000:ℚ) (26561997029281,26680747165931), powerIntervalFromScaled (161178238217/102789888000:ℚ) (26781177330150,26901916804266)⟩,⟨powerIntervalFromScaled (108969997972837153/125000000000000000:ℚ) (8188058107538,8190390815097), powerIntervalFromScaled (460848832737325439/500000000000000000:ℚ) (8880120255316,8881623220664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33025266311/20557977600:ℚ) (28238811104129,28372987565080), powerIntervalFromScaled (13814665291/8565824000:ℚ) (28482687983416,28619146947167)⟩,⟨powerIntervalFromScaled (129930173908437153/125000000000000000:ℚ) (10578799193244,10579648593052), powerIntervalFromScaled (546710339882375439/500000000000000000:ℚ) (11387224077527,11389335117111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (30489744102452,30645345868726), powerIntervalFromScaled (42915274361/25697472000:ℚ) (30743978454583,30902049369173)⟩,⟨powerIntervalFromScaled (158066836387474653/125000000000000000:ℚ) (14068989532439,14075844774546), powerIntervalFromScaled (660855460982675439/500000000000000000:ℚ) (15003704933768,15012393499114)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530)⟩ ![
    ⟨⟨powerIntervalFromScaled (161178238217/102789888000:ℚ) (26781177330150,26901916804266), powerIntervalFromScaled (43141843387/27410636800:ℚ) (27001336700456,27124082719136)⟩,⟨powerIntervalFromScaled (87920956315818843/100000000000000000:ℚ) (8290177328137,8292392674103), powerIntervalFromScaled (929587806169604101/1000000000000000000:ℚ) (8991065409960,8992428057300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13814665291/8565824000:ℚ) (28482687983416,28619146947167), powerIntervalFromScaled (166425635429/102789888000:ℚ) (28727704824275,28866466651908)⟩,⟨powerIntervalFromScaled (104936062848478843/100000000000000000:ℚ) (10725956288626,10727028961344), powerIntervalFromScaled (1103826199446804101/1000000000000000000:ℚ) (11545188154443,11547555484367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (30743978454583,30902049369173), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30999360349189,31159921316120)⟩,⟨powerIntervalFromScaled (127548967560148843/100000000000000000:ℚ) (14246622730354,14253819717896), powerIntervalFromScaled (1333171665868004101/1000000000000000000:ℚ) (15193312571397,15202383358884)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (43141843387/27410636800:ℚ) (27001336700456,27124082719136), powerIntervalFromScaled (324771174371/205579776000:ℚ) (27222475835876,27347245655715)⟩,⟨powerIntervalFromScaled (110823196282806523/125000000000000000:ℚ) (8391678042102,8393774963106), powerIntervalFromScaled (37496187792923907/40000000000000000:ℚ) (9101405403561,9102626565868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166425635429/102789888000:ℚ) (28727704824275,28866466651908), powerIntervalFromScaled (83537643683/51394944000:ℚ) (28973862474162,29114947587311)⟩,⟨powerIntervalFromScaled (132402797830544023/125000000000000000:ℚ) (10872888752786,10874187236428), powerIntervalFromScaled (44566995519307907/40000000000000000:ℚ) (11702962268389,11705588664073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30999360349189,31159921316120), powerIntervalFromScaled (1695690209/1007744000:ℚ) (31255890610158,31418962592630)⟩,⟨powerIntervalFromScaled (160798491891969023/125000000000000000:ℚ) (14424025606424,14431567056741), powerIntervalFromScaled (53783055540583907/40000000000000000:ℚ) (15382730316446,15392186321622)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323)⟩ ![
    ⟨⟨powerIntervalFromScaled (324771174371/205579776000:ℚ) (27222475835876,27347245655715), powerIntervalFromScaled (651957046679/411159552000:ℚ) (27444595429984,27571406356956)⟩,⟨powerIntervalFromScaled (893887753359836613/1000000000000000000:ℚ) (8492543420938,8494520927247), powerIntervalFromScaled (945148061192831581/1000000000000000000:ℚ) (9211122618636,9212201206840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83537643683/51394944000:ℚ) (28973862474162,29114947587311), powerIntervalFromScaled (55908313101/34263296000:ℚ) (29221161777853,29364590658550)⟩,⟨powerIntervalFromScaled (1069026417188436613/1000000000000000000:ℚ) (11019578926498,11021105679501), powerIntervalFromScaled (1124466491352231581/1000000000000000000:ℚ) (11860528090012,11863416243704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (31255890610158,31418962592630), powerIntervalFromScaled (34722010651/20557977600:ℚ) (31513570058862,31679174079109)⟩,⟨powerIntervalFromScaled (1297229230788036613/1000000000000000000:ℚ) (14601180351958,14609068896325), powerIntervalFromScaled (1355924833408131581/1000000000000000000:ℚ) (15571939668489,15581783797175)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (651957046679/411159552000:ℚ) (27444595429984,27571406356956), powerIntervalFromScaled (27265489359/17131648000:ℚ) (27667696174271,27796565563604)⟩,⟨powerIntervalFromScaled (901115863046541411/1000000000000000000:ℚ) (8592756858006,8594614032903), powerIntervalFromScaled (190563527506800509/200000000000000000:ℚ) (9320199657810,9321134660206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55908313101/34263296000:ℚ) (29221161777853,29364590658550), powerIntervalFromScaled (247609693/151161600:ℚ) (29469603577470,29615396767991)⟩,⟨powerIntervalFromScaled (1078772497833441411/1000000000000000000:ℚ) (11166009344708,11167766746314), powerIntervalFromScaled (226940151594540509/200000000000000000:ℚ) (12017867482440,12021020003570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (31513570058862,31679174079109), powerIntervalFromScaled (21782463149/12848736000:ℚ) (31772399514182,31940556653318)⟩,⟨powerIntervalFromScaled (1308013325934341411/1000000000000000000:ℚ) (14778069331826,14786307515822), powerIntervalFromScaled (273443349301080509/200000000000000000:ℚ) (15760922299726,15771157368364)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372)⟩ ![
    ⟨⟨powerIntervalFromScaled (27265489359/17131648000:ℚ) (27667696174271,27796565563604), powerIntervalFromScaled (656786442553/411159552000:ℚ) (27891778758157,28022724014213)⟩,⟨powerIntervalFromScaled (227067413051792983/250000000000000000:ℚ) (8692301965200,8694037964367), powerIntervalFromScaled (480206579276820529/500000000000000000:ℚ) (9428619340607,9429409822254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (247609693/151161600:ℚ) (29469603577470,29615396767991), powerIntervalFromScaled (169024243177/102789888000:ℚ) (29719188712495,29867366815204)⟩,⟨powerIntervalFromScaled (272115098131767983/250000000000000000:ℚ) (11312162732969,11314153083602), powerIntervalFromScaled (572438719326370529/500000000000000000:ℚ) (12174962497806,12178381913339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (31772399514182,31940556653318), powerIntervalFromScaled (58303119043/34263296000:ℚ) (32032379792518,32203111190396)⟩,⟨powerIntervalFromScaled (329684996549567983/250000000000000000:ℚ) (14954675081656,14963265365541), powerIntervalFromScaled (689225938085970529/500000000000000000:ℚ) (15949660052267,15960288788267)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (656786442553/411159552000:ℚ) (27891778758157,28022724014213), powerIntervalFromScaled (65920114049/41115955200:ℚ) (28116843869003,28249882445163)⟩,⟨powerIntervalFromScaled (915348875972974201/1000000000000000000:ℚ) (8791162569772,8792776620665), powerIntervalFromScaled (193586872273012233/200000000000000000:ℚ) (9536364700349,9537009802465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (169024243177/102789888000:ℚ) (29719188712495,29867366815204), powerIntervalFromScaled (28278982519/17131648000:ℚ) (29969918019793,30120501696992)⟩,⟨powerIntervalFromScaled (1098089871406774201/1000000000000000000:ℚ) (11458022004010,11460247525661), powerIntervalFromScaled (230999257309592233/200000000000000000:ℚ) (12331795373916,12335484128720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (32032379792518,32203111190396), powerIntervalFromScaled (87779504533/51394944000:ℚ) (32293511707809,32466838562877)⟩,⟨powerIntervalFromScaled (1329408979409074201/1000000000000000000:ℚ) (15130980305133,15139925064224), powerIntervalFromScaled (277925994627292233/200000000000000000:ℚ) (16138134935476,16149159977570)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665)⟩ ![
    ⟨⟨powerIntervalFromScaled (65920114049/41115955200:ℚ) (28116843869003,28249882445163), powerIntervalFromScaled (12972859577/8061952000:ℚ) (28342892192125,28478041590666)⟩,⟨powerIntervalFromScaled (184470658336239523/200000000000000000:ℚ) (8889322711291,8890814112510), powerIntervalFromScaled (243845246360922793/250000000000000000:ℚ) (9643418981184,9643917920533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28278982519/17131648000:ℚ) (29969918019793,30120501696992), powerIntervalFromScaled (170323547051/102789888000:ℚ) (30221792333625,30374802307399)⟩,⟨powerIntervalFromScaled (221532141352039523/200000000000000000:ℚ) (11603570254440,11606033091058), powerIntervalFromScaled (291264264279247793/250000000000000000:ℚ) (12488348531025,12492308988234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (32293511707809,32466838562877), powerIntervalFromScaled (176208661003/102789888000:ℚ) (32555796071550,32731739640705)⟩,⟨powerIntervalFromScaled (268004015112359523/200000000000000000:ℚ) (15306967871390,15316269396445), powerIntervalFromScaled (350187697611897793/250000000000000000:ℚ) (16326329123414,16337753022016)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (12972859577/8061952000:ℚ) (28342892192125,28478041590666), powerIntervalFromScaled (166007634091/102789888000:ℚ) (28569924410811,28707202182790)⟩,⟨powerIntervalFromScaled (929282658834995951/1000000000000000000:ℚ) (8986766638702,8988134759355), powerIntervalFromScaled (122844096573186717/125000000000000000:ℚ) (9749765635242,9750117703522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170323547051/102789888000:ℚ) (30221792333625,30374802307399), powerIntervalFromScaled (42743299747/25697472000:ℚ) (30474812485671,30630269537738)⟩,⟨powerIntervalFromScaled (1117172672984995951/1000000000000000000:ℚ) (11748790761561,11751492979443), powerIntervalFromScaled (146882438510036717/125000000000000000:ℚ) (12644604568762,12648839010144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (32555796071550,32731739640705), powerIntervalFromScaled (2947638549/1713164800:ℚ) (32819233692806,32997815291251)⟩,⟨powerIntervalFromScaled (1350573046777495951/1000000000000000000:ℚ) (15482620812483,15492281310083), powerIntervalFromScaled (176476760428949217/125000000000000000:ℚ) (16514224952376,16526050169941)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (166007634091/102789888000:ℚ) (28569924410811,28707202182790), powerIntervalFromScaled (666445234301/411159552000:ℚ) (28797941206332,28937364951466)⟩,⟨powerIntervalFromScaled (936136739065319909/1000000000000000000:ℚ) (9083478807526,9084723086594), powerIntervalFromScaled (247512366716175219/250000000000000000:ℚ) (9855388319888,9855592883108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42743299747/25697472000:ℚ) (30474812485671,30630269537738), powerIntervalFromScaled (2288304679/1370531840:ℚ) (30728979305044,30886904276607)⟩,⟨powerIntervalFromScaled (1126625546551319909/1000000000000000000:ℚ) (11893666980314,11896610568502), powerIntervalFromScaled (296250849844700219/250000000000000000:ℚ) (12800546263135,12805056889470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (32819233692806,32997815291251), powerIntervalFromScaled (177507964877/102789888000:ℚ) (33083825378229,33265066379333)⟩,⟨powerIntervalFromScaled (1361067667264819909/1000000000000000000:ℚ) (15657922320949,15667943913885), powerIntervalFromScaled (355704902412850219/250000000000000000:ℚ) (16701804918499,16714033829886)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (666445234301/411159552000:ℚ) (28797941206332,28937364951466), powerIntervalFromScaled (111476655373/68526592000:ℚ) (29026943257953,29168530624507)⟩,⟨powerIntervalFromScaled (7366525750728317/7812500000000000:ℚ) (9179443877159,9180563822850), powerIntervalFromScaled (199454162918752781/200000000000000000:ℚ) (9960270895090,9960327392945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2288304679/1370531840:ℚ) (30728979305044,30886904276607), powerIntervalFromScaled (86136251431/51394944000:ℚ) (30984293618310,31144707409903)⟩,⟨powerIntervalFromScaled (8875149265347067/7812500000000000:ℚ) (12038182540322,12041369411002), powerIntervalFromScaled (238977698626672781/200000000000000000:ℚ) (12956156563654,12960945495109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (33083825378229,33265066379333), powerIntervalFromScaled (89078808407/51394944000:ℚ) (33349571932076,33533493767232)⟩,⟨powerIntervalFromScaled (42859491040091393/31250000000000000:ℚ) (15832855747445,15843240475109), powerIntervalFromScaled (286753425773252781/200000000000000000:ℚ) (16889051675449,16901686568291)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (111476655373/68526592000:ℚ) (29026943257953,29168530624507), powerIntervalFromScaled (42105583007/25697472000:ℚ) (29487905836621,29633873584408)⟩,⟨powerIntervalFromScaled (933246107157690937/1000000000000000000:ℚ) (9042651961791,9043948699968), powerIntervalFromScaled (1027733929962643821/1000000000000000000:ℚ) (10405932645025,10406523504320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86136251431/51394944000:ℚ) (30984293618310,31144707409903), powerIntervalFromScaled (3616079307/2141456000:ℚ) (31498368020145,31663822390006)⟩,⟨powerIntervalFromScaled (1128981143193390937/1000000000000000000:ℚ) (11929855485899,11932859760697), powerIntervalFromScaled (1230728810522443821/1000000000000000000:ℚ) (13525248758379,13531078013087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (33349571932076,33533493767232), powerIntervalFromScaled (11216057543/6424368000:ℚ) (33884532850180,34073880879013)⟩,⟨powerIntervalFromScaled (1365508974569990937/1000000000000000000:ℚ) (15732295151012,15742470790743), powerIntervalFromScaled (1471734659423143821/1000000000000000000:ℚ) (17543476604717,17557553506566)⟩⟩])

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (42105583007/25697472000:ℚ) (29487905836621,29633873584408), powerIntervalFromScaled (339259361993/205579776000:ℚ) (29952817541367,30103236843098)⟩,⟨powerIntervalFromScaled (946073450160902219/1000000000000000000:ℚ) (9224262173570,9225323562196), powerIntervalFromScaled (1041998727024261673/1000000000000000000:ℚ) (10616677807143,10617584399996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3616079307/2141456000:ℚ) (31498368020145,31663822390006), powerIntervalFromScaled (17487111061/10278988800:ℚ) (32017042253401,32187621511994)⟩,⟨powerIntervalFromScaled (1147119668513302219/1000000000000000000:ℚ) (12209660882849,12213139640694), powerIntervalFromScaled (1250437193913861673/1000000000000000000:ℚ) (13841428733624,13847850866096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (33884532850180,34073880879013), powerIntervalFromScaled (30126037427/17131648000:ℚ) (34424122833835,34618983474712)⟩,⟨powerIntervalFromScaled (1385736151516802219/1000000000000000000:ℚ) (16072402349568,16083288816434), powerIntervalFromScaled (1493573390185661673/1000000000000000000:ℚ) (17923402671318,17938332834556)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (339259361993/205579776000:ℚ) (29952817541367,30103236843098), powerIntervalFromScaled (11389135331/6852659200:ℚ) (30421683735508,30576626148126)⟩,⟨powerIntervalFromScaled (95859382851411549/100000000000000000:ℚ) (9402614145003,9403439453435), powerIntervalFromScaled (1055958454341049447/1000000000000000000:ℚ) (10824189614388,10825412939202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17487111061/10278988800:ℚ) (32017042253401,32187621511994), powerIntervalFromScaled (44042603621/25697472000:ℚ) (32540322840630,32716111767816)⟩,⟨powerIntervalFromScaled (116501629971751549/100000000000000000:ℚ) (12487713071160,12491672419816), powerIntervalFromScaled (1269907016310049447/1000000000000000000:ℚ) (14156013837107,14163036105617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (34424122833835,34618983474712), powerIntervalFromScaled (45513882109/25697472000:ℚ) (34968348232412,35168808362895)⟩,⟨powerIntervalFromScaled (140572435776091549/100000000000000000:ℚ) (16410715640373,16422319396244), powerIntervalFromScaled (1515176675817949447/1000000000000000000:ℚ) (18301725542482,18317516812615)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (11389135331/6852659200:ℚ) (30421683735508,30576626148126), powerIntervalFromScaled (344088757867/205579776000:ℚ) (30894509751527,31054047214406)⟩,⟨powerIntervalFromScaled (970805455312878687/1000000000000000000:ℚ) (9577595785968,9578184796122), powerIntervalFromScaled (1069611173752865943/1000000000000000000:ℚ) (11028347580780,11029888067741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44042603621/25697472000:ℚ) (32540322840630,32716111767816), powerIntervalFromScaled (29578286393/17131648000:ℚ) (33068216265246,33249300107985)⟩,⟨powerIntervalFromScaled (1182669365825078687/1000000000000000000:ℚ) (12763889950448,12768335410203), powerIntervalFromScaled (1289136463110765943/1000000000000000000:ℚ) (14468874604408,14476503633455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (34968348232412,35168808362895), powerIntervalFromScaled (18335483231/10278988800:ℚ) (35517215358419,35723362313087)⟩,⟨powerIntervalFromScaled (1425471905003278687/1000000000000000000:ℚ) (16747109971106,16759436837192), powerIntervalFromScaled (1536542683620965943/1000000000000000000:ℚ) (18678312718145,18694972253729)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (344088757867/205579776000:ℚ) (30894509751527,31054047214406), powerIntervalFromScaled (86625863951/51394944000:ℚ) (31371300891471,31535505724632)⟩,⟨powerIntervalFromScaled (982706572793758111/1000000000000000000:ℚ) (9749098011422,9749451006898), powerIntervalFromScaled (541477489430215417/500000000000000000:ℚ) (11229034168530,11230891690088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29578286393/17131648000:ℚ) (33068216265246,33249300107985), powerIntervalFromScaled (22346127779/12848736000:ℚ) (33600728972047,33787193442121)⟩,⟨powerIntervalFromScaled (1200077224165658111/1000000000000000000:ℚ) (13038071920797,13043008431250), powerIntervalFromScaled (654061875304665417/500000000000000000:ℚ) (14779884042070,14788125828781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (35517215358419,35723362313087), powerIntervalFromScaled (7693922341/4282912000:ℚ) (36070730487980,36282652056270)⟩,⟨powerIntervalFromScaled (1444977133482958111/1000000000000000000:ℚ) (17081462577565,17094517741010), powerIntervalFromScaled (778834806012115417/500000000000000000:ℚ) (19053033972182,19070568251025)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (86625863951/51394944000:ℚ) (31371300891471,31535505724632), powerIntervalFromScaled (116306051247/68526592000:ℚ) (31852062427329,32021007329682)⟩,⟨powerIntervalFromScaled (49714772569635491/50000000000000000:ℚ) (9917014680704,9917132435801), powerIntervalFromScaled (273996998496744103/250000000000000000:ℚ) (11426134728706,11428308610197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22346127779/12848736000:ℚ) (33600728972047,33787193442121), powerIntervalFromScaled (90034163053/51394944000:ℚ) (34137867367723,34329798639493)⟩,⟨powerIntervalFromScaled (60861912972515491/50000000000000000:ℚ) (13310141813630,13315573740568), powerIntervalFromScaled (331716781242019103/250000000000000000:ℚ) (15088917560875,15097777481504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (36070730487980,36282652056270), powerIntervalFromScaled (92976720029/51394944000:ℚ) (36628899861293,36846684285379)⟩,⟨powerIntervalFromScaled (73211920552180491/50000000000000000:ℚ) (17413652926813,17427440947360), powerIntervalFromScaled (394638922389169103/250000000000000000:ℚ) (19425761296945,19444176122387)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (116306051247/68526592000:ℚ) (31852062427329,32021007329682), powerIntervalFromScaled (10333319167/6046464000:ℚ) (32336799601419,32510557649018)⟩,⟨powerIntervalFromScaled (251392597211583271/250000000000000000:ℚ) (10081126310071,10081242541477), powerIntervalFromScaled (1108708373191034767/1000000000000000000:ℚ) (11619537446288,11622026476680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90034163053/51394944000:ℚ) (34137867367723,34329798639493), powerIntervalFromScaled (3022793833/1713164800:ℚ) (34679637821357,34877122529543)⟩,⟨powerIntervalFromScaled (308537720721433271/250000000000000000:ℚ) (13579984827139,13585915969485), powerIntervalFromScaled (1345364861243534767/1000000000000000000:ℚ) (15395852913415,15405335729935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (36628899861293,36846684285379), powerIntervalFromScaled (46813185983/25697472000:ℚ) (37191729683091,37415465655774)⟩,⟨powerIntervalFromScaled (370813533060683271/250000000000000000:ℚ) (17743562663697,17758087480428), powerIntervalFromScaled (1599199173866634767/1000000000000000000:ℚ) (19796368851046,19815669358327)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (10333319167/6046464000:ℚ) (32336799601419,32510557649018), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (489149980070837231/500000000000000000:ℚ) (9685484875000,9685925917322), powerIntervalFromScaled (1170880747582475177/1000000000000000000:ℚ) (12579251077918,12583370588694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3022793833/1713164800:ℚ) (34679637821357,34877122529543), powerIntervalFromScaled (5748944929/3212184000:ℚ) (35777100193722,35985953509400)⟩,⟨powerIntervalFromScaled (606291891067737231/500000000000000000:ℚ) (13236176610392,13241473059120), powerIntervalFromScaled (1419293423157875177/1000000000000000000:ℚ) (16641631962999,16653731045379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (37191729683091,37415465655774), powerIntervalFromScaled (296642737/160609200:ℚ) (38331395316427,38567302256835)⟩,⟨powerIntervalFromScaled (731896484154437231/500000000000000000:ℚ) (17405948022731,17419718941876), powerIntervalFromScaled (1677428297901375177/1000000000000000000:ℚ) (21220463153280,21243257736642)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T16Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T16Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T16Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T16Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T16Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T16Pack4Fast.wy smallRowParametersB9T16Pack4Fast.wz smallRowParametersB9T16Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB9T17Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(6673413273129/8000000000000:ℚ),(4105461273129/8000000000000:ℚ),(57927/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (559686231/2141456000:ℚ) (522297597556,529353359352)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (921899429988796209/1000000000000000000:ℚ) (8882951930389,8884451338799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (890948762532996209/1000000000000000000:ℚ) (8451901590027,8453927418506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1070728000:ℚ) (207413310933,211099578814), powerIntervalFromScaled (409375663/1284873600:ℚ) (807561400688,816851171975)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (903372166700696209/1000000000000000000:ℚ) (8624114550098,8625933729619)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB9T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (559686231/2141456000:ℚ) (522297597556,529353359352), powerIntervalFromScaled (663312269/2055797760:ℚ) (830276626345,839721814562)⟩,⟨powerIntervalFromScaled (199145735518966113/250000000000000000:ℚ) (7180108438393,7183498464537), powerIntervalFromScaled (223126607836662687/250000000000000000:ℚ) (8473434199304,8475434460581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1368671253810,1381099788766)⟩,⟨powerIntervalFromScaled (185611286163866113/250000000000000000:ℚ) (6480477495786,6484484393964), powerIntervalFromScaled (211787890784262687/250000000000000000:ℚ) (7853561503701,7856265818707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (409375663/1284873600:ℚ) (807561400688,816851171975), powerIntervalFromScaled (6508454567/17131648000:ℚ) (1189304924604,1200871201091)⟩,⟨powerIntervalFromScaled (190117000855741113/250000000000000000:ℚ) (6710888264929,6714703345941), powerIntervalFromScaled (215995012758362687/250000000000000000:ℚ) (8081834959829,8084287821658)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (663312269/2055797760:ℚ) (830276626345,839721814562), powerIntervalFromScaled (12105316877/34263296000:ℚ) (1013732694004,1024334931113)⟩,⟨powerIntervalFromScaled (168156797856578619/200000000000000000:ℚ) (7767723591500,7770520031911), powerIntervalFromScaled (889232228198796449/1000000000000000000:ℚ) (8428192787297,8430246676609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1368671253810,1381099788766), powerIntervalFromScaled (437175413/1007744000:ℚ) (1592473145458,1605828133427)⟩,⟨powerIntervalFromScaled (156526933810298619/200000000000000000:ℚ) (6997709728007,7001270333796), powerIntervalFromScaled (835392765452296449/1000000000000000000:ℚ) (7695278950424,7698152091915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6508454567/17131648000:ℚ) (1189304924604,1200871201091), powerIntervalFromScaled (42201064583/102789888000:ℚ) (1410654409370,1423268706380)⟩,⟨powerIntervalFromScaled (160178122351238619/200000000000000000:ℚ) (7236735535922,7240071254552), powerIntervalFromScaled (853329398372896449/1000000000000000000:ℚ) (7937123719703,7939737068787)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (12105316877/34263296000:ℚ) (1013732694004,1024334931113), powerIntervalFromScaled (9866571953/25697472000:ℚ) (1217326142842,1229034828129)⟩,⟨powerIntervalFromScaled (847949989605340109/1000000000000000000:ℚ) (7864345517912,7867038164267), powerIntervalFromScaled (111997811534290071/125000000000000000:ℚ) (8521547792152,8523490643613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1592473145458,1605828133427), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1834879024480,1849075630588)⟩,⟨powerIntervalFromScaled (785945909359440109/1000000000000000000:ℚ) (7040876850130,7044397690803), powerIntervalFromScaled (104763555891115071/125000000000000000:ℚ) (7731744360933,7734579015283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42201064583/102789888000:ℚ) (1410654409370,1423268706380), powerIntervalFromScaled (11337850441/25697472000:ℚ) (1652755873213,1666334959723)⟩,⟨powerIntervalFromScaled (804219976445940109/1000000000000000000:ℚ) (7280597605780,7283890825263), powerIntervalFromScaled (107036290092215071/125000000000000000:ℚ) (7977271702349,7979840900140)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (9866571953/25697472000:ℚ) (1217326142842,1229034828129), powerIntervalFromScaled (5472194187/13705318400:ℚ) (1326780915897,1339018238204)⟩,⟨powerIntervalFromScaled (862169291724178621/1000000000000000000:ℚ) (8057174247435,8059654720951), powerIntervalFromScaled (866477154916577/976562500000000:ℚ) (8401151996098,8403237773975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1834879024480,1849075630588), powerIntervalFromScaled (16347177727/34263296000:ℚ) (1963134347258,1977715809099)⟩,⟨powerIntervalFromScaled (798299534634678621/1000000000000000000:ℚ) (7202657440667,7206025917367), powerIntervalFromScaled (12898708101105857/15625000000000000:ℚ) (7563130905129,7566141451875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11337850441/25697472000:ℚ) (1652755873213,1666334959723), powerIntervalFromScaled (93853140709/205579776000:ℚ) (1781683377885,1795708523484)⟩,⟨powerIntervalFromScaled (816500263196178621/1000000000000000000:ℚ) (7443098041208,7446230548911), powerIntervalFromScaled (26366551049921089/31250000000000000:ℚ) (7807395512031,7810149541521)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (5472194187/13705318400:ℚ) (1326780915897,1339018238204), powerIntervalFromScaled (42616624993/102789888000:ℚ) (1441395136124,1454141823467)⟩,⟨powerIntervalFromScaled (862370195423984417/1000000000000000000:ℚ) (8059909187491,8062386604086), powerIntervalFromScaled (887384301395562577/1000000000000000000:ℚ) (8402692538376,8404776502852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (1963134347258,1977715809099), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2096130212276,2111070418085)⟩,⟨powerIntervalFromScaled (796677335962184417/1000000000000000000:ℚ) (7181347811834,7184736656159), powerIntervalFromScaled (823748958259462577/1000000000000000000:ℚ) (7539543498347,7542578226831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (93853140709/205579776000:ℚ) (1781683377885,1795708523484), powerIntervalFromScaled (3233449263/6852659200:ℚ) (1915910498359,1930354836272)⟩,⟨powerIntervalFromScaled (814748894143484417/1000000000000000000:ℚ) (7419854150067,7423009957943), powerIntervalFromScaled (841894055196762577/1000000000000000000:ℚ) (7782666513348,7785447012937)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122)⟩ ![
    ⟨⟨powerIntervalFromScaled (42616624993/102789888000:ℚ) (1441395136124,1454141823467), powerIntervalFromScaled (88383587167/205579776000:ℚ) (1561207820424,1574442504648)⟩,⟨powerIntervalFromScaled (86146269300311873/100000000000000000:ℚ) (8047557497158,8050048709096), powerIntervalFromScaled (221598251985702863/250000000000000000:ℚ) (8389023286814,8391123327573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2096130212276,2111070418085), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2233894956792,2249166225706)⟩,⟨powerIntervalFromScaled (79399032089731873/100000000000000000:ℚ) (7146094054519,7149516396422), powerIntervalFromScaled (205229875081902863/250000000000000000:ℚ) (7501850641355,7504923794259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3233449263/6852659200:ℚ) (1915910498359,1930354836272), powerIntervalFromScaled (100153815071/205579776000:ℚ) (2055472349550,2070307082717)⟩,⟨powerIntervalFromScaled (81187623519621873/100000000000000000:ℚ) (7381778067375,7384971819413), powerIntervalFromScaled (209735367929827863/250000000000000000:ℚ) (7742940806730,7745763594701)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (88383587167/205579776000:ℚ) (1561207820424,1574442504648), powerIntervalFromScaled (7627827029/17131648000:ℚ) (1686256848079,1699956112713)⟩,⟨powerIntervalFromScaled (429724085301456591/500000000000000000:ℚ) (8020159787944,8022681503441), powerIntervalFromScaled (88430026267423903/100000000000000000:ℚ) (8360188698672,8362322547506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2233894956792,2249166225706), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2376456260019,2392029370836)⟩,⟨powerIntervalFromScaled (395120422395306591/500000000000000000:ℚ) (7096991759958,7100460345268), powerIntervalFromScaled (81703154903743903/100000000000000000:ℚ) (7450153686293,7453279100810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100153815071/205579776000:ℚ) (2055472349550,2070307082717), powerIntervalFromScaled (25826038063/51394944000:ℚ) (2200403145296,2215597585394)⟩,⟨powerIntervalFromScaled (403942011667406591/500000000000000000:ℚ) (7328964801087,7332210720272), powerIntervalFromScaled (83487380976163903/100000000000000000:ℚ) (7688316711909,7691197173714)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB9T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (7627827029/17131648000:ℚ) (1686256848079,1699956112713), powerIntervalFromScaled (9783459871/20557977600:ℚ) (1952210187803,1966760394165)⟩,⟨powerIntervalFromScaled (210681002347419511/250000000000000000:ℚ) (7793844649352,7796613197614), powerIntervalFromScaled (222462604731265939/250000000000000000:ℚ) (8436728842953,8438772640237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2376456260019,2392029370836), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2676076167188,2692159273000)⟩,⟨powerIntervalFromScaled (192546030376544511/250000000000000000:ℚ) (6836144831327,6839850885201), powerIntervalFromScaled (205207619432765939/250000000000000000:ℚ) (7500665680745,7503740037245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25826038063/51394944000:ℚ) (2200403145296,2215597585394), powerIntervalFromScaled (3223671371/6046464000:ℚ) (2506504218674,2522318626358)⟩,⟨powerIntervalFromScaled (196792046542594511/250000000000000000:ℚ) (7056832127600,7060338174946), powerIntervalFromScaled (209608947300840939/250000000000000000:ℚ) (7736143466553,7738973461330)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (9783459871/20557977600:ℚ) (1952210187803,1966760394165), powerIntervalFromScaled (6508454567/12848736000:ℚ) (2239538009632,2254821997340)⟩,⟨powerIntervalFromScaled (52006895349236801/62500000000000000:ℚ) (7651275477531,7654194734562), powerIntervalFromScaled (879054655754615623/1000000000000000000:ℚ) (8288049812851,8290267622225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2676076167188,2692159273000), powerIntervalFromScaled (3714001811/6424368000:ℚ) (2995199414395,3011657810898)⟩,⟨powerIntervalFromScaled (47276671514499301/62500000000000000:ℚ) (6659004129377,6662863400546), powerIntervalFromScaled (806668057816115623/1000000000000000000:ℚ) (7312902338140,7316164016019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3223671371/6046464000:ℚ) (2506504218674,2522318626358), powerIntervalFromScaled (2414697937/4282912000:ℚ) (2834471220902,2850761042501)⟩,⟨powerIntervalFromScaled (48282276316980551/62500000000000000:ℚ) (6866319852784,6869999150739), powerIntervalFromScaled (823625252667515623/1000000000000000000:ℚ) (7537894306490,7540930721795)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB9T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (6508454567/12848736000:ℚ) (2239538009632,2254821997340), powerIntervalFromScaled (29184155449/51394944000:ℚ) (2879378861381,2895719859861)⟩,⟨powerIntervalFromScaled (391979026175823787/500000000000000000:ℚ) (7014952085235,7018496852877), powerIntervalFromScaled (875370562889173797/1000000000000000000:ℚ) (8237502561493,8239778669463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (2995199414395,3011657810898), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3692751437052,3709511026745)⟩,⟨powerIntervalFromScaled (351289467831623787/500000000000000000:ℚ) (5979885918334,5984268770918), powerIntervalFromScaled (799804422412873797/1000000000000000000:ℚ) (7222443731132,7225793215845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/4282912000:ℚ) (2834471220902,2850761042501), powerIntervalFromScaled (1285068497/2055797760:ℚ) (3556976164634,3573728010305)⟩,⟨powerIntervalFromScaled (358078618653623787/500000000000000000:ℚ) (6148967085383,6153229389425), powerIntervalFromScaled (815877241762173797/1000000000000000000:ℚ) (7434826788469,7437967599312)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (29184155449/51394944000:ℚ) (2879378861381,2895719859861), powerIntervalFromScaled (1077816421/1713164800:ℚ) (3607783248316,3624540703069)⟩,⟨powerIntervalFromScaled (92048932863286419/125000000000000000:ℚ) (6403653239785,6407721521524), powerIntervalFromScaled (103515893260195371/125000000000000000:ℚ) (7597984453230,7600959076640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3692751437052,3709511026745), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4470628504243,4487018049374)⟩,⟨powerIntervalFromScaled (81267966034473919/125000000000000000:ℚ) (5341036322647,5345811486969), powerIntervalFromScaled (93348736064307871/125000000000000000:ℚ) (6535791184927,6539753082961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1285068497/2055797760:ℚ) (3556976164634,3573728010305), powerIntervalFromScaled (17638524803/25697472000:ℚ) (4369765071232,4386239790251)⟩,⟨powerIntervalFromScaled (82527694273511419/125000000000000000:ℚ) (5462056995852,5466765823506), powerIntervalFromScaled (95045926969532871/125000000000000000:ℚ) (6709595328272,6713411517446)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1077816421/1713164800:ℚ) (3607783248316,3624540703069), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5337492433683,5352746157916)⟩,⟨powerIntervalFromScaled (290273075571717907/500000000000000000:ℚ) (4528972146720,4534086679506), powerIntervalFromScaled (383455837584312769/500000000000000000:ℚ) (6793876610289,6797619823982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4470628504243,4487018049374), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (340313574787962769/500000000000000000:ℚ) (5709684763245,5714246043933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17638524803/25697472000:ℚ) (4369765071232,4386239790251), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (345356746438512769/500000000000000000:ℚ) (5833349583259,5837831410629)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T17Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5337492433683,5352746157916), powerIntervalFromScaled (1595946611/1284873600:ℚ) (16077033513236,16111927411377)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (210268908274908887/250000000000000000:ℚ) (7771648622234,7774440879457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (186883600823033887/250000000000000000:ℚ) (6545284512194,6549238619816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17744590456869,17791119137072)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (186883600823033887/250000000000000000:ℚ) (6545284512194,6549238619816)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB9T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (16077033513236,16111927411377), powerIntervalFromScaled (11689756467/8565824000:ℚ) (19757388229812,19818915998091)⟩,⟨powerIntervalFromScaled (38570730066629513/500000000000000000:ℚ) (239441882044,240718576864), powerIntervalFromScaled (608773808628396209/1000000000000000000:ℚ) (4853265196976,4858267184931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20444493927127,20511363047796)⟩,⟨powerIntervalFromScaled (79700865214579513/500000000000000000:ℚ) (689183067370,691814824901), powerIntervalFromScaled (678018513598896209/1000000000000000000:ℚ) (5677836742135,5682417870493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17744590456869,17791119137072), powerIntervalFromScaled (36540547889/25697472000:ℚ) (21618093498737,21694329765307)⟩,⟨powerIntervalFromScaled (121948577248279513/500000000000000000:ℚ) (1280537958354,1284293662999), powerIntervalFromScaled (796315185349996209/1000000000000000000:ℚ) (7176593209364,7179986585839)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (11689756467/8565824000:ℚ) (19757388229812,19818915998091), powerIntervalFromScaled (19109803291/12848736000:ℚ) (23853209665052,23948084599026)⟩,⟨powerIntervalFromScaled (61866158035590771/250000000000000000:ℚ) (1307911919738,1311708375447), powerIntervalFromScaled (433067819198397427/500000000000000000:ℚ) (8111222664172,8113642481837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20444493927127,20511363047796), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24358825754216,24458054189786)⟩,⟨powerIntervalFromScaled (79043800468465771/250000000000000000:ℚ) (1868892564941,1873364392040), powerIntervalFromScaled (458566298736397427/500000000000000000:ℚ) (8816127271538,8817710276615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36540547889/25697472000:ℚ) (21618093498737,21694329765307), powerIntervalFromScaled (3969088507/2569747200:ℚ) (25910323554758,26023208424767)⟩,⟨powerIntervalFromScaled (108383789758715771/250000000000000000:ℚ) (2959933854305,2965072931764), powerIntervalFromScaled (536824010485447427/500000000000000000:ℚ) (11088941107250,11090576771085)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (19109803291/12848736000:ℚ) (23853209665052,23948084599026), powerIntervalFromScaled (5305970023/3426329600:ℚ) (26059080173677,26173297316354)⟩,⟨powerIntervalFromScaled (541977286553341411/1000000000000000000:ℚ) (4097427356551,4102639888966), powerIntervalFromScaled (111347603872346549/125000000000000000:ℚ) (8449581195202,8451609774194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24358825754216,24458054189786), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26456328164344,26574122195884)⟩,⟨powerIntervalFromScaled (592538895469741411/1000000000000000000:ℚ) (4665891220495,4670962138716), powerIntervalFromScaled (116357914866471549/125000000000000000:ℚ) (9009041205192,9010380933586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3969088507/2569747200:ℚ) (25910323554758,26023208424767), powerIntervalFromScaled (82532107321/51394944000:ℚ) (28215552328986,28349511611149)⟩,⟨powerIntervalFromScaled (747688675523941411/1000000000000000000:ℚ) (6547252181616,6551204672077), powerIntervalFromScaled (138550282557284049/125000000000000000:ℚ) (11614871358017,11617352730564)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (5305970023/3426329600:ℚ) (26059080173677,26173297316354), powerIntervalFromScaled (9548790463/6046464000:ℚ) (27201865771120,27326446622797)⟩,⟨powerIntervalFromScaled (700901456990195951/1000000000000000000:ℚ) (5959100228511,5963497434479), powerIntervalFromScaled (445392709706020529/500000000000000000:ℚ) (8449644593240,8451673097095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26456328164344,26574122195884), powerIntervalFromScaled (81624493463/51394944000:ℚ) (27540462125351,27668156556300)⟩,⟨powerIntervalFromScaled (740626256056895951/1000000000000000000:ℚ) (6457364714232,6461390216893), powerIntervalFromScaled (462478206381170529/500000000000000000:ℚ) (8925889928690,8927335244425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82532107321/51394944000:ℚ) (28215552328986,28349511611149), powerIntervalFromScaled (168214551823/102789888000:ℚ) (29408294730706,29553503571809)⟩,⟨powerIntervalFromScaled (916548672521095951/1000000000000000000:ℚ) (8807952301280,8809545483748), powerIntervalFromScaled (556745557156620529/500000000000000000:ℚ) (11692516953811,11695126103818)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (9548790463/6046464000:ℚ) (27201865771120,27326446622797), powerIntervalFromScaled (41369943763/25697472000:ℚ) (28371351117635,28506766853772)⟩,⟨powerIntervalFromScaled (750738358474390937/1000000000000000000:ℚ) (6586187476712,6590107794718), powerIntervalFromScaled (236747414273825219/250000000000000000:ℚ) (9237277136100,9238321461981)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (27540462125351,27668156556300), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28648294916583,28786309327542)⟩,⟨powerIntervalFromScaled (784597993897490937/1000000000000000000:ℚ) (7023294651740,7026831734564), powerIntervalFromScaled (243735976118075219/250000000000000000:ℚ) (9637125067525,9637632647019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (168214551823/102789888000:ℚ) (29408294730706,29553503571809), powerIntervalFromScaled (14280407417/8565824000:ℚ) (30627918163127,30784860681759)⟩,⟨powerIntervalFromScaled (971381254432990937/1000000000000000000:ℚ) (9585871408254,9586449129541), powerIntervalFromScaled (293699759973500219/250000000000000000:ℚ) (12640527899353,12644755157361)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (41369943763/25697472000:ℚ) (28371351117635,28506766853772), powerIntervalFromScaled (56210037411/34263296000:ℚ) (29567633904321,29714362666726)⟩,⟨powerIntervalFromScaled (80044718614091549/100000000000000000:ℚ) (7230899984003,7234241328382), powerIntervalFromScaled (1003111309387061673/1000000000000000000:ℚ) (10045287391998,10045352160738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28648294916583,28786309327542), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29779907766780,29928667535158)⟩,⟨powerIntervalFromScaled (82814156603571549/100000000000000000:ℚ) (7598177167358,7601151591505), powerIntervalFromScaled (1024541796230261673/1000000000000000000:ℚ) (10358953853870,10359475157683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14280407417/8565824000:ℚ) (30627918163127,30784860681759), powerIntervalFromScaled (34903045237/20557977600:ℚ) (31874517565021,32043684685743)⟩,⟨powerIntervalFromScaled (102610389069011549/100000000000000000:ℚ) (10381934975997,10382490267061), powerIntervalFromScaled (1236043511288761673/1000000000000000000:ℚ) (13610287083978,13616274767725)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (56210037411/34263296000:ℚ) (29567633904321,29714362666726), powerIntervalFromScaled (85890224707/51394944000:ℚ) (30790810327106,30949337136937)⟩,⟨powerIntervalFromScaled (850018988073158111/1000000000000000000:ℚ) (7892312193562,7894974481069), powerIntervalFromScaled (1059140166005965943/1000000000000000000:ℚ) (10871661208563,10872957793863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29779907766780,29928667535158), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30935380738685,31095316970809)⟩,⟨powerIntervalFromScaled (871246374319058111/1000000000000000000:ℚ) (8181032156101,8183372871917), powerIntervalFromScaled (1073738149393165943/1000000000000000000:ℚ) (11090295128564,11091932924634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34903045237/20557977600:ℚ) (31874517565021,32043684685743), powerIntervalFromScaled (88832781683/51394944000:ℚ) (33148186471659,33330075842822)⟩,⟨powerIntervalFromScaled (1080707354143158111/1000000000000000000:ℚ) (11195151460149,11196955093307), powerIntervalFromScaled (1297214036594465943/1000000000000000000:ℚ) (14600931595116,14608819649937)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB9T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (85890224707/51394944000:ℚ) (30790810327106,30949337136937), powerIntervalFromScaled (34986157319/20557977600:ℚ) (32040975136935,32211791810337)⟩,⟨powerIntervalFromScaled (224861294706008271/250000000000000000:ℚ) (8569561082672,8571446258583), powerIntervalFromScaled (278766610513119103/250000000000000000:ℚ) (11716586009626,11719234918733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30935380738685,31095316970809), powerIntervalFromScaled (87557348203/51394944000:ℚ) (32114792765806,32286342230948)⟩,⟨powerIntervalFromScaled (228475554995483271/250000000000000000:ℚ) (8770931692453,8772570828237), powerIntervalFromScaled (280630371028394103/250000000000000000:ℚ) (11830699329193,11833537698714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88832781683/51394944000:ℚ) (33148186471659,33330075842822), powerIntervalFromScaled (60271966849/34263296000:ℚ) (34449017060350,34644132974321)⟩,⟨powerIntervalFromScaled (283795698319833271/250000000000000000:ℚ) (12025294152630,12028459225397), powerIntervalFromScaled (339575139612719103/250000000000000000:ℚ) (15611640848942,15621566834909)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (34986157319/20557977600:ℚ) (32040975136935,32211791810337), powerIntervalFromScaled (353011910371/205579776000:ℚ) (32676207413318,32853355550547)⟩,⟨powerIntervalFromScaled (493473631444125261/500000000000000000:ℚ) (9810439034686,9810706568738), powerIntervalFromScaled (1106033627272575177/1000000000000000000:ℚ) (11578785997529,11581208238422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (32114792765806,32286342230948), powerIntervalFromScaled (176597910091/102789888000:ℚ) (32713500291660,32891021913876)⟩,⟨powerIntervalFromScaled (497164512887675261/500000000000000000:ℚ) (9917502460104,9917619525928), powerIntervalFromScaled (1109800263605475177/1000000000000000000:ℚ) (11636185943632,11638702318856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60271966849/34263296000:ℚ) (34449017060350,34644132974321), powerIntervalFromScaled (14591285531/8223191040:ℚ) (35109646430252,35311566780272)⟩,⟨powerIntervalFromScaled (613875727614875261/500000000000000000:ℚ) (13477682181066,13483423150807), powerIntervalFromScaled (1351854750245075177/1000000000000000000:ℚ) (15503997228844,15513701607420)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (353011910371/205579776000:ℚ) (32676207413318,32853355550547), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (506120370665787231/500000000000000000:ℚ) (10178541374219,10178798406325), powerIntervalFromScaled (226640796627971943/200000000000000000:ℚ) (11994815961465,11997929565570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (32713500291660,32891021913876), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (507985014582887231/500000000000000000:ℚ) (10233132013696,10233468532738), powerIntervalFromScaled (226640796627971943/200000000000000000:ℚ) (11994815961465,11997929565570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14591285531/8223191040:ℚ) (35109646430252,35311566780272), powerIntervalFromScaled (5748944929/3212184000:ℚ) (35777100193722,35985953509400)⟩,⟨powerIntervalFromScaled (627792321512487231/500000000000000000:ℚ) (13924384048822,13930963452734), powerIntervalFromScaled (276323331743051943/200000000000000000:ℚ) (16002951491957,16013691962540)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB9T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T17Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T17Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (5357254913/12848736000:ℚ) (1459419662274,1472242579386)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61221729109221549/125000000000000000:ℚ) (3535420273041,3540662062631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (1017471559/3212184000:ℚ) (797238201053,806456379689)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65041346001496549/125000000000000000:ℚ) (3861239770663,3866478920761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1070728000:ℚ) (207413310933,211099578814), powerIntervalFromScaled (120138137/321218400:ℚ) (1149045040584,1160401409980)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (63511221031259049/125000000000000000:ℚ) (3729638006884,3734883134604)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (5357254913/12848736000:ℚ) (1459419662274,1472242579386), powerIntervalFromScaled (772306339/1511616000:ℚ) (2282263909229,2297642105804)⟩,⟨powerIntervalFromScaled (74335399645190771/250000000000000000:ℚ) (1708964918923,1713272452443), powerIntervalFromScaled (290382606133397427/500000000000000000:ℚ) (4531461647052,4536575438923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (797238201053,806456379689), powerIntervalFromScaled (536919011/1284873600:ℚ) (1466582257020,1479435183523)⟩,⟨powerIntervalFromScaled (94790572702215771/250000000000000000:ℚ) (2435049814662,2439956140005), powerIntervalFromScaled (323491679194447427/500000000000000000:ℚ) (5303260150118,5308055225543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/321218400:ℚ) (1149045040584,1160401409980), powerIntervalFromScaled (1017471559/2141456000:ℚ) (1945310228917,1959840550086)⟩,⟨powerIntervalFromScaled (82780438538140771/250000000000000000:ℚ) (1998959623218,2003550583214), powerIntervalFromScaled (305901337217897427/500000000000000000:ℚ) (4888477730019,4893465601737)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (772306339/1511616000:ℚ) (2282263909229,2297642105804), powerIntervalFromScaled (28673113463/51394944000:ℚ) (2769617555591,2785827741514)⟩,⟨powerIntervalFromScaled (223117667329129513/500000000000000000:ℚ) (3087077256681,3092251762558), powerIntervalFromScaled (145360013484285317/250000000000000000:ℚ) (4539133519088,4544245015441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1466582257020,1479435183523), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1885539300355,1899892653609)⟩,⟨powerIntervalFromScaled (267414421724379513/500000000000000000:ℚ) (4018944411956,4024167997909), powerIntervalFromScaled (165752054789510317/250000000000000000:ℚ) (5495670659060,5500360380340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/2141456000:ℚ) (1945310228917,1959840550086), powerIntervalFromScaled (6754481291/12848736000:ℚ) (2430018130420,2445694449480)⟩,⟨powerIntervalFromScaled (240124331930829513/500000000000000000:ℚ) (3435713375489,3440947595787), powerIntervalFromScaled (153783855492085317/250000000000000000:ℚ) (4927315163337,4932287046773)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (28673113463/51394944000:ℚ) (2769617555591,2785827741514), powerIntervalFromScaled (51813019/85658240:ℚ) (3308822367988,3325498493675)⟩,⟨powerIntervalFromScaled (475281527885494803/1000000000000000000:ℚ) (3384074747191,3389303433934), powerIntervalFromScaled (605300453260196209/1000000000000000000:ℚ) (4812983554240,4818001244169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1885539300355,1899892653609), powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836)⟩,⟨powerIntervalFromScaled (570028823769394803/1000000000000000000:ℚ) (4409955180785,4415102840866), powerIntervalFromScaled (693708278783796209/1000000000000000000:ℚ) (5870227108923,5874684516637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6754481291/12848736000:ℚ) (2430018130420,2445694449480), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2974064626474,2990503143946)⟩,⟨powerIntervalFromScaled (508781062858394803/1000000000000000000:ℚ) (3737031860068,3742276825229), powerIntervalFromScaled (639260395777296209/1000000000000000000:ℚ) (5211301510172,5216143447821)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (51813019/85658240:ℚ) (3308822367988,3325498493675), powerIntervalFromScaled (64590320737/102789888000:ℚ) (3598135434240,3614892075464)⟩,⟨powerIntervalFromScaled (129766478996416113/250000000000000000:ℚ) (3847575314560,3852815386459), powerIntervalFromScaled (11677322931217247/20000000000000000:ℚ) (4566747891306,4571850972427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2623074243790,2639078770777)⟩,⟨powerIntervalFromScaled (154161811613591113/250000000000000000:ℚ) (4944964608771,4949929082125), powerIntervalFromScaled (13570007159467247/20000000000000000:ℚ) (5683715223692,5688292707685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2974064626474,2990503143946), powerIntervalFromScaled (15457918393/25697472000:ℚ) (3268687024766,3285343113774)⟩,⟨powerIntervalFromScaled (138005203038666113/250000000000000000:ℚ) (4208495729670,4213688968456), powerIntervalFromScaled (12346838414245247/20000000000000000:ℚ) (4953081053366,4958042088910)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (64590320737/102789888000:ℚ) (3598135434240,3614892075464), powerIntervalFromScaled (33502509337/51394944000:ℚ) (3900724403716,3917452127601)⟩,⟨powerIntervalFromScaled (521383614592918721/1000000000000000000:ℚ) (3872625462710,3877863792100), powerIntervalFromScaled (146230661919562687/250000000000000000:ℚ) (4578789640943,4583888977889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2623074243790,2639078770777), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2898607755650,2914969689982)⟩,⟨powerIntervalFromScaled (621631858354818721/1000000000000000000:ℚ) (5003296210946,5008235557349), powerIntervalFromScaled (170607191680812687/250000000000000000:ℚ) (5731712718854,5736260123654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15457918393/25697472000:ℚ) (3268687024766,3285343113774), powerIntervalFromScaled (536919011/856582400:ℚ) (3578550880227,3595305508044)⟩,⟨powerIntervalFromScaled (553598276548618721/1000000000000000000:ℚ) (4226024872430,4231214681829), powerIntervalFromScaled (154466872156412687/250000000000000000:ℚ) (4959224462937,4964182883775)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884)⟩ ![
    ⟨⟨powerIntervalFromScaled (33502509337/51394944000:ℚ) (3900724403716,3917452127601), powerIntervalFromScaled (27284947057/41115955200:ℚ) (4057028034555,4073698484104)⟩,⟨powerIntervalFromScaled (107169526796758619/200000000000000000:ℚ) (4030100640938,4035322787802), powerIntervalFromScaled (568731397106820011/1000000000000000000:ℚ) (4395342129365,4400493543920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2898607755650,2914969689982), powerIntervalFromScaled (29922235621/51394944000:ℚ) (3042019619884,3058519645110)⟩,⟨powerIntervalFromScaled (127473103576638619/200000000000000000:ℚ) (5188816036955,5193669083142), powerIntervalFromScaled (668943061913420011/1000000000000000000:ℚ) (5567473693832,5572121623028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/856582400:ℚ) (3578550880227,3595305508044), powerIntervalFromScaled (32864792597/51394944000:ℚ) (3739237901310,3755994884795)⟩,⟨powerIntervalFromScaled (113523598782938619/200000000000000000:ℚ) (4382813882971,4387968461266), powerIntervalFromScaled (600948749455720011/1000000000000000000:ℚ) (4762664217746,4767700847313)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (27284947057/41115955200:ℚ) (4057028034555,4073698484104), powerIntervalFromScaled (23139905537/34263296000:ℚ) (4216687105600,4233270804999)⟩,⟨powerIntervalFromScaled (133503220868709051/250000000000000000:ℚ) (4010016266443,4015240972297), powerIntervalFromScaled (566557087377796449/1000000000000000000:ℚ) (4370886775251,4376044318079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29922235621/51394944000:ℚ) (3042019619884,3058519645110), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3189217100535,3205826876454)⟩,⟨powerIntervalFromScaled (159189319082334051/250000000000000000:ℚ) (5181604834063,5186461413454), powerIntervalFromScaled (668057928844896449/1000000000000000000:ℚ) (5556746332620,5561400589756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32864792597/51394944000:ℚ) (3739237901310,3755994884795), powerIntervalFromScaled (16757222267/25697472000:ℚ) (3903782231520,3920509104214)⟩,⟨powerIntervalFromScaled (141322263388334051/250000000000000000:ℚ) (4356644439518,4361805461592), powerIntervalFromScaled (598336100702296449/1000000000000000000:ℚ) (4732533568326,4737581176765)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732)⟩ ![
    ⟨⟨powerIntervalFromScaled (23139905537/34263296000:ℚ) (4216687105600,4233270804999), powerIntervalFromScaled (141254131159/205579776000:ℚ) (4379713412282,4396180196540)⟩,⟨powerIntervalFromScaled (531235452764240109/1000000000000000000:ℚ) (3979672624730,3984900924665), powerIntervalFromScaled (563440240443677007/1000000000000000000:ℚ) (4335905023721,4341070993532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3189217100535,3205826876454), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3340216495845,3356906749791)⟩,⟨powerIntervalFromScaled (635162797439140109/1000000000000000000:ℚ) (5162715909008,5167581675418), powerIntervalFromScaled (666187240950177007/1000000000000000000:ℚ) (5534095901470,5538763422873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16757222267/25697472000:ℚ) (3903782231520,3920509104214), powerIntervalFromScaled (11388032157/17131648000:ℚ) (4072199002266,4088862418762)⟩,⟨powerIntervalFromScaled (561967230542040109/1000000000000000000:ℚ) (4319403474687,4324573280299), powerIntervalFromScaled (594730727851677007/1000000000000000000:ℚ) (4691052807452,4696115083074)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (141254131159/205579776000:ℚ) (4379713412282,4396180196540), powerIntervalFromScaled (17958603637/25697472000:ℚ) (4546118587024,4562437609593)⟩,⟨powerIntervalFromScaled (131879649680404523/250000000000000000:ℚ) (3939178949845,3944411532183), powerIntervalFromScaled (69923052555815071/125000000000000000:ℚ) (4290516936914,4295693240816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3340216495845,3356906749791), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3495033829263,3511774368617)⟩,⟨powerIntervalFromScaled (158146230704804523/250000000000000000:ℚ) (5132223016432,5137103405833), powerIntervalFromScaled (82916764011277571/125000000000000000:ℚ) (5499605906338,5504293371600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11388032157/17131648000:ℚ) (4072199002266,4088862418762), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4244503112073,4261068858823)⟩,⟨powerIntervalFromScaled (139413868449654523/250000000000000000:ℚ) (4271214121004,4276394612938), powerIntervalFromScaled (73766982681015071/125000000000000000:ℚ) (4638353902897,4643434058192)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (17958603637/25697472000:ℚ) (4546118587024,4562437609593), powerIntervalFromScaled (2864382883/4030976000:ℚ) (4715914104228,4732053844412)⟩,⟨powerIntervalFromScaled (522865731103378621/1000000000000000000:ℚ) (3888671162275,3893908254114), powerIntervalFromScaled (8662396284630857/15625000000000000:ℚ) (4234868697802,4240056737662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3495033829263,3511774368617), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3653684859655,3670444583944)⟩,⟨powerIntervalFromScaled (629026657150178621/1000000000000000000:ℚ) (5090226530125,5095126636387), powerIntervalFromScaled (20609432437264839/31250000000000000:ℚ) (5453386054495,5458099763082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4244503112073,4261068858823), powerIntervalFromScaled (7092680069/10278988800:ℚ) (4420709234496,4437142240291)⟩,⟨powerIntervalFromScaled (552356891515478621/1000000000000000000:ℚ) (4212228404907,4217420922137), powerIntervalFromScaled (18267340928483589/31250000000000000:ℚ) (4574597122865,4579697768527)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (2864382883/4030976000:ℚ) (4715914104228,4732053844412), powerIntervalFromScaled (14849822497/20557977600:ℚ) (4889111285020,4905039555193)⟩,⟨powerIntervalFromScaled (517280422251384417/1000000000000000000:ℚ) (3828312129484,3833553383370), powerIntervalFromScaled (548470982562462577/1000000000000000000:ℚ) (4169132866713,4174333426718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3653684859655,3670444583944), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3816185090936,3832932003539)⟩,⟨powerIntervalFromScaled (624491177416784417/1000000000000000000:ℚ) (5036853556458,5041778008053), powerIntervalFromScaled (654693907019762577/1000000000000000000:ℚ) (5395572375464,5400318124378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7092680069/10278988800:ℚ) (4420709234496,4437142240291), powerIntervalFromScaled (6018842047/8565824000:ℚ) (4600831825619,4617096171760)⟩,⟨powerIntervalFromScaled (546074760594684417/1000000000000000000:ℚ) (4142627614649,4147832806460), powerIntervalFromScaled (577991469535662577/1000000000000000000:ℚ) (4499971388274,4505094408242)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (14849822497/20557977600:ℚ) (4889111285020,4905039555193), powerIntervalFromScaled (12777301737/17131648000:ℚ) (5245755182484,5261161316970)⟩,⟨powerIntervalFromScaled (49279081177091873/100000000000000000:ℚ) (3567187110813,3572430464818), powerIntervalFromScaled (55150991621463903/100000000000000000:ℚ) (4202823436532,4208017762787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3816185090936,3832932003539), powerIntervalFromScaled (574496653/856582400:ℚ) (4152793951158,4169415722285)⟩,⟨powerIntervalFromScaled (60196537123941873/100000000000000000:ℚ) (4774404706094,4779436984109), powerIntervalFromScaled (65880253562303903/100000000000000000:ℚ) (5444965190946,5449683620903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/8565824000:ℚ) (4600831825619,4617096171760), powerIntervalFromScaled (9353089039/12848736000:ℚ) (4972883193322,4988699123191)⟩,⟨powerIntervalFromScaled (52003703114881873/100000000000000000:ℚ) (3858065117383,3863304487795), powerIntervalFromScaled (58033786215473903/100000000000000000:ℚ) (4526605463123,4531720698464)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (12777301737/17131648000:ℚ) (5245755182484,5261161316970), powerIntervalFromScaled (79078508359/102789888000:ℚ) (5616137950109,5630885367426)⟩,⟨powerIntervalFromScaled (119077878015894511/250000000000000000:ℚ) (3394762363963,3399992287575), powerIntervalFromScaled (133475146371140939/250000000000000000:ℚ) (4008788001379,4014012859086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4152793951158,4169415722285), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4504979675836,4521337842146)⟩,⟨powerIntervalFromScaled (146816566147894511/250000000000000000:ℚ) (4605537083194,4610627942267), powerIntervalFromScaled (160799177154290939/250000000000000000:ℚ) (5258108856539,5262927227360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9353089039/12848736000:ℚ) (4972883193322,4988699123191), powerIntervalFromScaled (3871166003/5139494400:ℚ) (5360768776337,5375982686852)⟩,⟨powerIntervalFromScaled (125450445030244511/250000000000000000:ℚ) (3662595090016,3667840733310), powerIntervalFromScaled (140296946100190939/250000000000000000:ℚ) (4310679630933,4315851428144)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (79078508359/102789888000:ℚ) (5616137950109,5630885367426), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6000345075941,6014292100489)⟩,⟨powerIntervalFromScaled (28510207204555551/62500000000000000:ℚ) (3187627397994,3192824620565), powerIntervalFromScaled (512661879524015623/1000000000000000000:ℚ) (3778624853135,3783868516585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4504979675836,4521337842146), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410)⟩,⟨powerIntervalFromScaled (35544487205049301/62500000000000000:ℚ) (4395121468578,4400272939296), powerIntervalFromScaled (623777706951315623/1000000000000000000:ℚ) (5028473590292,5033401791343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3871166003/5139494400:ℚ) (5360768776337,5375982686852), powerIntervalFromScaled (1557/2000:ℚ) (5764597076987,5779048922782)⟩,⟨powerIntervalFromScaled (29980477065224301/62500000000000000:ℚ) (3429868595416,3435102245212), powerIntervalFromScaled (538198796901215623/1000000000000000000:ℚ) (4055883932853,4061102585674)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6000345075941,6014292100489), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (263827746203062769/500000000000000000:ℚ) (3940668049093,3945900484418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (116746013663673787/500000000000000000:ℚ) (1201743571440,1205377250326), powerIntervalFromScaled (320202100728662769/500000000000000000:ℚ) (5224889165996,5229724323896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5764597076987,5779048922782), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (275615146150762769/500000000000000000:ℚ) (4199719888887,4204914805526)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14068652261357,14090598727567)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2813698727567/10000000000000:ℚ) (1576907344776,1581063190974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12961289038798,12976649392702)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14448755601156,14473056732273)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3196156732273/10000000000000:ℚ) (1898588468437,1903088601068)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14068652261357,14090598727567), powerIntervalFromScaled (32446791259/25697472000:ℚ) (16665032454001,16703942151408)⟩,⟨powerIntervalFromScaled (147556341680278621/1000000000000000000:ℚ) (615866514273,618317389722), powerIntervalFromScaled (489289889675715623/1000000000000000000:ℚ) (3530332960427,3535574461794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12961289038798,12976649392702), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15648125617991,15680152408761)⟩,⟨powerIntervalFromScaled (36820019424378621/1000000000000000000:ℚ) (81531954784,82092601637), powerIntervalFromScaled (386910915411015623/1000000000000000000:ℚ) (2507872737965,2512820280270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14448755601156,14473056732273), powerIntervalFromScaled (8249630173/6424368000:ℚ) (17291907845736,17335203851617)⟩,⟨powerIntervalFromScaled (185566675660178621/1000000000000000000:ℚ) (859966863396,862978512031), powerIntervalFromScaled (552416059696615623/1000000000000000000:ℚ) (4212885665423,4218078055112)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (32446791259/25697472000:ℚ) (16665032454001,16703942151408), powerIntervalFromScaled (263954041/201548800:ℚ) (18053205909879,18101968991125)⟩,⟨powerIntervalFromScaled (70868145558858619/200000000000000000:ℚ) (2206364547406,2211120797951), powerIntervalFromScaled (69021582598402571/125000000000000000:ℚ) (4210182112475,4215375025854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15648125617991,15680152408761), powerIntervalFromScaled (5471091013/4282912000:ℚ) (17095160649285,17137068561768)⟩,⟨powerIntervalFromScaled (50530008838658619/200000000000000000:ℚ) (1348022611249,1351877306886), powerIntervalFromScaled (56960327231440071/125000000000000000:ℚ) (3182735684237,3187931907434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8249630173/6424368000:ℚ) (17291907845736,17335203851617), powerIntervalFromScaled (17148912283/12848736000:ℚ) (18818015374541,18872419464354)⟩,⟨powerIntervalFromScaled (83405653393558619/200000000000000000:ℚ) (2797210045581,2802292372897), powerIntervalFromScaled (78652213513765071/125000000000000000:ℚ) (5092478662765,5097377724163)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (263954041/201548800:ℚ) (18053205909879,18101968991125), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19501931139931,19561500901249)⟩,⟨powerIntervalFromScaled (107623928629991113/250000000000000000:ℚ) (2929755060757,2934884597994), powerIntervalFromScaled (161376570306787687/250000000000000000:ℚ) (5285633367450,5290437602655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5471091013/4282912000:ℚ) (17095160649285,17137068561768), powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153)⟩,⟨powerIntervalFromScaled (83672797115141113/250000000000000000:ℚ) (2030424623925,2035042559780), powerIntervalFromScaled (138960579004387687/250000000000000000:ℚ) (4251000466341,4256185210706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17148912283/12848736000:ℚ) (18818015374541,18872419464354), powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821)⟩,⟨powerIntervalFromScaled (126744165246541113/250000000000000000:ℚ) (3717742239764,3722987585172), powerIntervalFromScaled (184367447221087687/250000000000000000:ℚ) (6417316704200,6421374164145)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19501931139931,19561500901249), powerIntervalFromScaled (47286884907/34263296000:ℚ) (20249128286173,20314467723014)⟩,⟨powerIntervalFromScaled (270139403738197831/500000000000000000:ℚ) (4078736641196,4083952001854), powerIntervalFromScaled (658328981120696209/1000000000000000000:ℚ) (5439265056545,5443986671902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153), powerIntervalFromScaled (11591833963/8565824000:ℚ) (19396741635166,19455509612210)⟩,⟨powerIntervalFromScaled (225642399330147831/500000000000000000:ℚ) (3138091759260,3143278364507), powerIntervalFromScaled (572433170040296209/1000000000000000000:ℚ) (4437075740433,4442216249899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821), powerIntervalFromScaled (36246780377/25697472000:ℚ) (21239294477038,21312474498653)⟩,⟨powerIntervalFromScaled (315767959132197831/500000000000000000:ℚ) (5119830881899,5124717140347), powerIntervalFromScaled (758129658684596209/1000000000000000000:ℚ) (6680851787021,6684692520249)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (47286884907/34263296000:ℚ) (20249128286173,20314467723014), powerIntervalFromScaled (72137676329/51394944000:ℚ) (21011615080746,21082973055755)⟩,⟨powerIntervalFromScaled (577364205870294803/1000000000000000000:ℚ) (4492859623522,4497984684192), powerIntervalFromScaled (700162497666142527/1000000000000000000:ℚ) (5949950962422,5954354453639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11591833963/8565824000:ℚ) (19396741635166,19455509612210), powerIntervalFromScaled (1041916289/755808000:ℚ) (20199133599402,20264082975880)⟩,⟨powerIntervalFromScaled (492125540769594803/1000000000000000000:ℚ) (3560174583949,3565417627408), powerIntervalFromScaled (618273489678642527/1000000000000000000:ℚ) (4963971878963,4968928271821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36246780377/25697472000:ℚ) (21239294477038,21312474498653), powerIntervalFromScaled (18448216157/12848736000:ℚ) (22081867534058,22161887197106)⟩,⟨powerIntervalFromScaled (676380824956794803/1000000000000000000:ℚ) (5657871269959,5662464711151), powerIntervalFromScaled (808053911801242527/1000000000000000000:ℚ) (7331209845465,7334453558069)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (72137676329/51394944000:ℚ) (21011615080746,21082973055755), powerIntervalFromScaled (29338010119/20557977600:ℚ) (21789440636483,21867069443063)⟩,⟨powerIntervalFromScaled (613405882234913803/1000000000000000000:ℚ) (4907148330412,4912128570606), powerIntervalFromScaled (185248347291585317/250000000000000000:ℚ) (6462027822262,6466049580856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20199133599402,20264082975880), powerIntervalFromScaled (36074805763/25697472000:ℚ) (21019229096052,21090647820789)⟩,⟨powerIntervalFromScaled (532157734100513803/1000000000000000000:ℚ) (3989740604614,3994967748455), powerIntervalFromScaled (165837806734735317/250000000000000000:ℚ) (5499812597273,5504499943932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18448216157/12848736000:ℚ) (22081867534058,22161887197106), powerIntervalFromScaled (12515361417/8565824000:ℚ) (22942281536987,23029438405126)⟩,⟨powerIntervalFromScaled (720431127566113803/1000000000000000000:ℚ) (6202491806122,6206714560731), powerIntervalFromScaled (214307571343160317/250000000000000000:ℚ) (7990030220604,7992585327388)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921)⟩ ![
    ⟨⟨powerIntervalFromScaled (29338010119/20557977600:ℚ) (21789440636483,21867069443063), powerIntervalFromScaled (295794799127/205579776000:ℚ) (22184120616150,22264980510366)⟩,⟨powerIntervalFromScaled (670111829262295751/1000000000000000000:ℚ) (5581648489583,5586288012105), powerIntervalFromScaled (29624582092703339/40000000000000000:ℚ) (6457216077601,6461241699526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (21019229096052,21090647820789), powerIntervalFromScaled (72799263463/51394944000:ℚ) (21435934839954,21510697558247)⟩,⟨powerIntervalFromScaled (593090675219195751/1000000000000000000:ℚ) (4672221492621,4677290254651), powerIntervalFromScaled (26607450284227339/40000000000000000:ℚ) (5521987830552,5526662388421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12515361417/8565824000:ℚ) (22942281536987,23029438405126), powerIntervalFromScaled (75741820439/51394944000:ℚ) (23379197446523,23470035807100)⟩,⟨powerIntervalFromScaled (785395919312695751/1000000000000000000:ℚ) (7033701120146,7037228597201), powerIntervalFromScaled (34444803279639339/40000000000000000:ℚ) (8042895885825,8045392297207)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (295794799127/205579776000:ℚ) (22184120616150,22264980510366), powerIntervalFromScaled (12425395711/8565824000:ℚ) (22582653404800,22666808729587)⟩,⟨powerIntervalFromScaled (343925085212329513/500000000000000000:ℚ) (5798159090489,5802663910877), powerIntervalFromScaled (759731849941286741/1000000000000000000:ℚ) (6701427679984,6705250861359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72799263463/51394944000:ℚ) (21435934839954,21510697558247), powerIntervalFromScaled (122414859/85658240:ℚ) (21857089360125,21935269659174)⟩,⟨powerIntervalFromScaled (306515796402529513/500000000000000000:ℚ) (4902787443070,4907769474828), powerIntervalFromScaled (686577942899986741/1000000000000000000:ℚ) (5782544732177,5787059657484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75741820439/51394944000:ℚ) (23379197446523,23470035807100), powerIntervalFromScaled (9548934047/6424368000:ℚ) (23820595752478,23915191554687)⟩,⟨powerIntervalFromScaled (403678926730979513/500000000000000000:ℚ) (7322012932218,7325265677957), powerIntervalFromScaled (884570132451286741/1000000000000000000:ℚ) (8363905312185,8366034811287)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981)⟩ ![
    ⟨⟨powerIntervalFromScaled (12425395711/8565824000:ℚ) (22582653404800,22666808729587), powerIntervalFromScaled (300624195001/205579776000:ℚ) (22985044958725,23072560475475)⟩,⟨powerIntervalFromScaled (705317594973337611/1000000000000000000:ℚ) (6013869442212,6018228606321), powerIntervalFromScaled (389291613020847427/500000000000000000:ℚ) (6945006275060,6948614916541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21857089360125,21935269659174), powerIntervalFromScaled (74098567337/51394944000:ℚ) (22282700172596,22364372166404)⟩,⟨powerIntervalFromScaled (632761190505837611/1000000000000000000:ℚ) (5134306228981,5139185627564), powerIntervalFromScaled (353882197567297427/500000000000000000:ℚ) (6044282351541,6048620084195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9548934047/6424368000:ℚ) (23820595752478,23915191554687), powerIntervalFromScaled (25680374771/17131648000:ℚ) (24266483734487,24364913440831)⟩,⟨powerIntervalFromScaled (829111829741137611/1000000000000000000:ℚ) (7611147685247,7614108682134), powerIntervalFromScaled (453909261288647427/500000000000000000:ℚ) (8686013876404,8687757578230)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (300624195001/205579776000:ℚ) (22985044958725,23072560475475), powerIntervalFromScaled (151519446469/102789888000:ℚ) (23391301195278,23482242081614)⟩,⟨powerIntervalFromScaled (361255806218061281/500000000000000000:ℚ) (6228599646964,6232802871495), powerIntervalFromScaled (398582986012971373/500000000000000000:ℚ) (7187764580584,7191147301257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74098567337/51394944000:ℚ) (22282700172596,22364372166404), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22712774739738,22798013066058)⟩,⟨powerIntervalFromScaled (326138566911611281/500000000000000000:ℚ) (5366584574871,5371346057338), powerIntervalFromScaled (364371535235171373/500000000000000000:ℚ) (6307003035573,6311146676169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25680374771/17131648000:ℚ) (24266483734487,24364913440831), powerIntervalFromScaled (310763105/205579776:ℚ) (24716868622211,24819209205635)⟩,⟨powerIntervalFromScaled (425327745006161281/500000000000000000:ℚ) (7900922054940,7903574967707), powerIntervalFromScaled (465431342214021373/500000000000000000:ℚ) (9009032260336,9010372000148)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869)⟩ ![
    ⟨⟨powerIntervalFromScaled (151519446469/102789888000:ℚ) (23391301195278,23482242081614), powerIntervalFromScaled (814542909/548212736:ℚ) (23801427993438,23895859841020)⟩,⟨powerIntervalFromScaled (739429788836508739/1000000000000000000:ℚ) (6442175219516,6446212884750), powerIntervalFromScaled (81547744144078327/100000000000000000:ℚ) (7429520545304,7432666675950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22712774739738,22798013066058), powerIntervalFromScaled (25132623737/17131648000:ℚ) (23147320471115,23236200288435)⟩,⟨powerIntervalFromScaled (671577143282508739/1000000000000000000:ℚ) (5599435753498,5604064654385), powerIntervalFromScaled (74951148618228327/100000000000000000:ℚ) (6570515301035,6574448608564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310763105/205579776:ℚ) (24716868622211,24819209205635), powerIntervalFromScaled (78340428187/51394944000:ℚ) (25171757596096,25278086537161)⟩,⟨powerIntervalFromScaled (871986531529808739/1000000000000000000:ℚ) (8191157781875,8193486953663), powerIntervalFromScaled (95370011105488327/100000000000000000:ℚ) (9332776033082,9333694363104)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (814542909/548212736:ℚ) (23801427993438,23895859841020), powerIntervalFromScaled (76967072203/51394944000:ℚ) (24215431194357,24313420006720)⟩,⟨powerIntervalFromScaled (756069744172182697/1000000000000000000:ℚ) (6654426817934,6658289960076), powerIntervalFromScaled (833515047151832937/1000000000000000000:ℚ) (7670097099563,7672996675543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (23147320471115,23236200288435), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23586344724309,23678941708887)⟩,⟨powerIntervalFromScaled (690658991939882697/1000000000000000000:ℚ) (5832679138842,5837161407104), powerIntervalFromScaled (770067217368532937/1000000000000000000:ℚ) (6834633435933,6838340824968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78340428187/51394944000:ℚ) (25171757596096,25278086537161), powerIntervalFromScaled (6582506677/4282912000:ℚ) (25631157788117,25741553072212)⟩,⟨powerIntervalFromScaled (893102704437982697/1000000000000000000:ℚ) (8481681391519,8483671839681), powerIntervalFromScaled (976328353701032937/1000000000000000000:ℚ) (9657065391556,9657545577345)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (89/128:ℚ) (4495687148587,4512053921105)⟩ ![
    ⟨⟨powerIntervalFromScaled (76967072203/51394944000:ℚ) (24215431194357,24313420006720), powerIntervalFromScaled (206050425187/137053184000:ℚ) (24423888261003,24523680435206)⟩,⟨powerIntervalFromScaled (157006662161322051/200000000000000000:ℚ) (7028971415288,7032503260851), powerIntervalFromScaled (830151422999769573/1000000000000000000:ℚ) (7625052696342,7627999263623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23586344724309,23678941708887), powerIntervalFromScaled (2994994083/2015488000:ℚ) (23807538581818,23902022689622)⟩,⟨powerIntervalFromScaled (144424932760362051/200000000000000000:ℚ) (6223741257120,6227948127809), powerIntervalFromScaled (767985648441369573/1000000000000000000:ℚ) (6807739416235,6811470483682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6582506677/4282912000:ℚ) (25631157788117,25741553072212), powerIntervalFromScaled (31725962437/20557977600:ℚ) (25862551806595,25975009663730)⟩,⟨powerIntervalFromScaled (185321194036522051/200000000000000000:ℚ) (8949086350757,8950502321587), powerIntervalFromScaled (975284345852169573/1000000000000000000:ℚ) (9642027271720,9642528122081)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4495687148587,4512053921105), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (206050425187/137053184000:ℚ) (24423888261003,24523680435206), powerIntervalFromScaled (18251940397/12092928000:ℚ) (24633316601906,24734928792317)⟩,⟨powerIntervalFromScaled (158654971344461309/200000000000000000:ℚ) (7136716305420,7140147516277), powerIntervalFromScaled (838828735172692597/1000000000000000000:ℚ) (7741425249829,7744249645389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2994994083/2015488000:ℚ) (23807538581818,23902022689622), powerIntervalFromScaled (15339435017/10278988800:ℚ) (24029854805729,24126245148663)⟩,⟨powerIntervalFromScaled (146327977760761309/200000000000000000:ℚ) (6343554948844,6347670335872), powerIntervalFromScaled (777960370807292597/1000000000000000000:ℚ) (6936914907205,6940530873119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31725962437/20557977600:ℚ) (25862551806595,25975009663730), powerIntervalFromScaled (79639732061/51394944000:ℚ) (26095076282501,26209616397089)⟩,⟨powerIntervalFromScaled (187428242256301309/200000000000000000:ℚ) (9097679311992,9098905283320), powerIntervalFromScaled (986297495649892597/1000000000000000000:ℚ) (9801032415059,9801313090098)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (91/128:ℚ) (4720947054959,4737081052377)⟩ ![
    ⟨⟨powerIntervalFromScaled (18251940397/12092928000:ℚ) (24633316601906,24734928792317), powerIntervalFromScaled (124596134287/82231910400:ℚ) (24843716936810,24947165848685)⟩,⟨powerIntervalFromScaled (801445766995098087/1000000000000000000:ℚ) (7244043547496,7247372211408), powerIntervalFromScaled (847435947509004853/1000000000000000000:ℚ) (7857402033238,7860102195082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (24029854805729,24126245148663), powerIntervalFromScaled (154044002107/102789888000:ℚ) (24253294301478,24351610055350)⟩,⟨powerIntervalFromScaled (741099587377398087/1000000000000000000:ℚ) (6463376886001,6467397560521), powerIntervalFromScaled (787880368175504853/1000000000000000000:ℚ) (7066133981235,7069631380434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79639732061/51394944000:ℚ) (26095076282501,26209616397089), powerIntervalFromScaled (53309705353/34263296000:ℚ) (26328732094018,26445374212809)⟩,⟨powerIntervalFromScaled (947621735054598087/1000000000000000000:ℚ) (9246259323691,9247291858613), powerIntervalFromScaled (997256783921404853/1000000000000000000:ℚ) (9960066776906,9960123564451)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4720947054959,4737081052377), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (124596134287/82231910400:ℚ) (24843716936810,24947165848685), powerIntervalFromScaled (52116280781/34263296000:ℚ) (25055089983196,25160392372547)⟩,⟨powerIntervalFromScaled (4047728805051519/5000000000000000:ℚ) (7350933608271,7354157893000), powerIntervalFromScaled (855972758814028529/1000000000000000000:ℚ) (7972962751249,7975536701456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154044002107/102789888000:ℚ) (24253294301478,24351610055350), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24477857971399,24578118375742)⟩,⟨powerIntervalFromScaled (3752517487385519/5000000000000000:ℚ) (6583186435709,6587109245174), powerIntervalFromScaled (797745359133528529/1000000000000000000:ℚ) (7195375419639,7198750866563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53309705353/34263296000:ℚ) (26328732094018,26445374212809), powerIntervalFromScaled (40144691999/25697472000:ℚ) (26563520116435,26682284048346)⟩,⟨powerIntervalFromScaled (4790236383655519/5000000000000000:ℚ) (9394806225519,9395641970541), powerIntervalFromScaled (1008161926393928529/1000000000000000000:ℚ) (10118938825213,10119109550628)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904)⟩ ![
    ⟨⟨powerIntervalFromScaled (52116280781/34263296000:ℚ) (25055089983196,25160392372547), powerIntervalFromScaled (627810067309/411159552000:ℚ) (25267436456294,25374609129762)⟩,⟨powerIntervalFromScaled (102196820131457353/125000000000000000:ℚ) (7457367223863,7460485376627), powerIntervalFromScaled (864438871000465429/1000000000000000000:ℚ) (8088087374708,8090533218907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24477857971399,24578118375742), powerIntervalFromScaled (155343305981/102789888000:ℚ) (24703546714747,24805771072646)⟩,⟨powerIntervalFromScaled (94981419983994853/125000000000000000:ℚ) (6702963262508,6706785130376), powerIntervalFromScaled (807555065288865429/1000000000000000000:ℚ) (7324618294733,7327868483174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40144691999/25697472000:ℚ) (26563520116435,26682284048346), powerIntervalFromScaled (161228419933/102789888000:ℚ) (26799441222163,26920346838114)⟩,⟨powerIntervalFromScaled (121052196796944853/125000000000000000:ℚ) (9543300102101,9543935786812), powerIntervalFromScaled (1019012641835665429/1000000000000000000:ℚ) (10277738393836,10278140171249)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (627810067309/411159552000:ℚ) (25267436456294,25374609129762), powerIntervalFromScaled (315112382623/205579776000:ℚ) (25480757069102,25589816883825)⟩,⟨powerIntervalFromScaled (103191486530146023/125000000000000000:ℚ) (7563325394410,7566335741330), powerIntervalFromScaled (872833989024390953/1000000000000000000:ℚ) (8202756135468,8205072062310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155343305981/102789888000:ℚ) (24703546714747,24805771072646), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24930361427727,25034569105639)⟩,⟨powerIntervalFromScaled (96142864760808523/125000000000000000:ℚ) (6822687320133,6826405245569), powerIntervalFromScaled (817309211205790953/1000000000000000000:ℚ) (7453841961994,7456963664824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161228419933/102789888000:ℚ) (26799441222163,26920346838114), powerIntervalFromScaled (5395935729/3426329600:ℚ) (27036496280761,27159563513509)⟩,⟨powerIntervalFromScaled (122341546103508523/125000000000000000:ℚ) (9691721277395,9692153714144), powerIntervalFromScaled (1029808651992790953/1000000000000000000:ℚ) (10436502027712,10437138310043)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616)⟩ ![
    ⟨⟨powerIntervalFromScaled (315112382623/205579776000:ℚ) (25480757069102,25589816883825), powerIntervalFromScaled (210879821061/137053184000:ℚ) (25695052532397,25806016395886)⟩,⟨powerIntervalFromScaled (104177185310211287/125000000000000000:ℚ) (7668789378979,7671690324520), powerIntervalFromScaled (881157820823326843/1000000000000000000:ℚ) (8316949521464,8319133802090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24930361427727,25034569105639), powerIntervalFromScaled (10442840657/6852659200:ℚ) (25158303003509,25264513431093)⟩,⟨powerIntervalFromScaled (97297239793023787/125000000000000000:ℚ) (6942338843705,6945949901270), powerIntervalFromScaled (827007524344026843/1000000000000000000:ℚ) (7583026052610,7586016121489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5395935729/3426329600:ℚ) (27036496280761,27159563513509), powerIntervalFromScaled (162527723807/102789888000:ℚ) (27274686158954,27399935002927)⟩,⟨powerIntervalFromScaled (123623925455948787/125000000000000000:ℚ) (9840050309325,9840276392889), powerIntervalFromScaled (1040549681527426843/1000000000000000000:ℚ) (10595209714976,10596083869330)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (210879821061/137053184000:ℚ) (25695052532397,25806016395886), powerIntervalFromScaled (3969088507/2569747200:ℚ) (25910323554758,26023208424767)⟩,⟨powerIntervalFromScaled (210307765600215771/250000000000000000:ℚ) (7773740690687,7776530717089), powerIntervalFromScaled (222352519313838597/250000000000000000:ℚ) (8430648271987,8432699259483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (25158303003509,25264513431093), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25387372332259,25495605002199)⟩,⟨powerIntervalFromScaled (196889027378015771/250000000000000000:ℚ) (7061898342293,7065399681625), powerIntervalFromScaled (209162433749638597/250000000000000000:ℚ) (7712150466372,7715005831453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (162527723807/102789888000:ℚ) (27274686158954,27399935002927), powerIntervalFromScaled (79676453/50190375:ℚ) (27514011720652,27641462231791)⟩,⟨powerIntervalFromScaled (249798606264140771/250000000000000000:ℚ) (9988267984643,9988284691886), powerIntervalFromScaled (262808864489438597/250000000000000000:ℚ) (10753841669518,10754956977495)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083)⟩ ![
    ⟨⟨powerIntervalFromScaled (3969088507/2569747200:ℚ) (25910323554758,26023208424767), powerIntervalFromScaled (637468859057/411159552000:ℚ) (26126570842574,26241393726976)⟩,⟨powerIntervalFromScaled (848972365296681173/1000000000000000000:ℚ) (7878161092041,7880838758747), powerIntervalFromScaled (112198809005121549/125000000000000000:ℚ) (8543833373178,8545749502025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25387372332259,25495605002199), powerIntervalFromScaled (157941913729/102789888000:ℚ) (25617570301154,25727844768991)⟩,⟨powerIntervalFromScaled (796677243046781173/1000000000000000000:ℚ) (7181346591840,7184735437329), powerIntervalFromScaled (105779447030309049/125000000000000000:ℚ) (7841195364925,7843913034549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (27514011720652,27641462231791), powerIntervalFromScaled (54609009227/34263296000:ℚ) (27754473826975,27884146122567)⟩,⟨powerIntervalFromScaled (1009341181886081173/1000000000000000000:ℚ) (10136159703509,10136355313987), powerIntervalFromScaled (132733213950009049/125000000000000000:ℚ) (10912378326205,10913737984218)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (637468859057/411159552000:ℚ) (26126570842574,26241393726976), powerIntervalFromScaled (106647259499/68526592000:ℚ) (26343795100062,26460573056721)⟩,⟨powerIntervalFromScaled (856641127084843383/1000000000000000000:ℚ) (7982032590478,7984596533552), powerIntervalFromScaled (36227948868229781/40000000000000000:ℚ) (8656486053695,8658265839213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (25617570301154,25727844768991), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25848897794411,25961233678368)⟩,⟨powerIntervalFromScaled (805741072942843383/1000000000000000000:ℚ) (7300664628431,7303938278880), powerIntervalFromScaled (34230591354817781/40000000000000000:ℚ) (7970141165314,7972718225700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54609009227/34263296000:ℚ) (27754473826975,27884146122567), powerIntervalFromScaled (82238339809/51394944000:ℚ) (27996073336269,28127987594790)⟩,⟨powerIntervalFromScaled (1019431425524943383/1000000000000000000:ℚ) (10283882738969,10284293527159), powerIntervalFromScaled (42897607020505781/40000000000000000:ℚ) (11070800336301,11072407455896)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631)⟩ ![
    ⟨⟨powerIntervalFromScaled (106647259499/68526592000:ℚ) (26343795100062,26460573056721), powerIntervalFromScaled (642298254931/411159552000:ℚ) (26561997029281,26680747165931)⟩,⟨powerIntervalFromScaled (864237086247325761/1000000000000000000:ℚ) (8085337434090,8087786365634), powerIntervalFromScaled (913734545526014823/1000000000000000000:ℚ) (8768587780587,8770229818371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25848897794411,25961233678368), powerIntervalFromScaled (159241217603/102789888000:ℚ) (26081355693305,26195772674119)⟩,⟨powerIntervalFromScaled (814747355682225761/1000000000000000000:ℚ) (7419833741875,7422989570163), powerIntervalFromScaled (865237096344814823/1000000000000000000:ℚ) (8098968533848,8101402148772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82238339809/51394944000:ℚ) (27996073336269,28127987594790), powerIntervalFromScaled (33025266311/20557977600:ℚ) (28238811104129,28372987565080)⟩,⟨powerIntervalFromScaled (1029464909868025761/1000000000000000000:ℚ) (10431435323744,10432064068604), powerIntervalFromScaled (1082958585440914823/1000000000000000000:ℚ) (11229088563063,11230946171250)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (642298254931/411159552000:ℚ) (26561997029281,26680747165931), powerIntervalFromScaled (161178238217/102789888000:ℚ) (26781177330150,26901916804266)⟩,⟨powerIntervalFromScaled (108969997972837153/125000000000000000:ℚ) (8188058107538,8190390815097), powerIntervalFromScaled (460848832737325439/500000000000000000:ℚ) (8880120255316,8881623220664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (26081355693305,26195772674119), powerIntervalFromScaled (7994543477/5139494400:ℚ) (26314944876189,26431462696946)⟩,⟨powerIntervalFromScaled (102961981273137153/125000000000000000:ℚ) (7538835469580,7541870922311), powerIntervalFromScaled (437326127371325439/500000000000000000:ℚ) (8227658380235,8229945790702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33025266311/20557977600:ℚ) (28238811104129,28372987565080), powerIntervalFromScaled (13814665291/8565824000:ℚ) (28482687983416,28619146947167)⟩,⟨powerIntervalFromScaled (129930173908437153/125000000000000000:ℚ) (10578799193244,10579648593052), powerIntervalFromScaled (546710339882375439/500000000000000000:ℚ) (11387224077527,11389335117111)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530)⟩ ![
    ⟨⟨powerIntervalFromScaled (161178238217/102789888000:ℚ) (26781177330150,26901916804266), powerIntervalFromScaled (43141843387/27410636800:ℚ) (27001336700456,27124082719136)⟩,⟨powerIntervalFromScaled (87920956315818843/100000000000000000:ℚ) (8290177328137,8292392674103), powerIntervalFromScaled (929587806169604101/1000000000000000000:ℚ) (8991065409960,8992428057300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (26314944876189,26431462696946), powerIntervalFromScaled (53513507159/34263296000:ℚ) (26549666218523,26668304684483)⟩,⟨powerIntervalFromScaled (83258631776208843/100000000000000000:ℚ) (7657651590716,7660564187862), powerIntervalFromScaled (884010002704304101/1000000000000000000:ℚ) (8356191851973,8358330375884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13814665291/8565824000:ℚ) (28482687983416,28619146947167), powerIntervalFromScaled (166425635429/102789888000:ℚ) (28727704824275,28866466651908)⟩,⟨powerIntervalFromScaled (104936062848478843/100000000000000000:ℚ) (10725956288626,10727028961344), powerIntervalFromScaled (1103826199446804101/1000000000000000000:ℚ) (11545188154443,11547555484367)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (43141843387/27410636800:ℚ) (27001336700456,27124082719136), powerIntervalFromScaled (324771174371/205579776000:ℚ) (27222475835876,27347245655715)⟩,⟨powerIntervalFromScaled (110823196282806523/125000000000000000:ℚ) (8391678042102,8393774963106), powerIntervalFromScaled (37496187792923907/40000000000000000:ℚ) (9101405403561,9102626565868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (26549666218523,26668304684483), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26785520592887,26906299571325)⟩,⟨powerIntervalFromScaled (105177315258644023/125000000000000000:ℚ) (7776264120650,7779051455194), powerIntervalFromScaled (35732403455363907/40000000000000000:ℚ) (8484550329012,8486537360826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166425635429/102789888000:ℚ) (28727704824275,28866466651908), powerIntervalFromScaled (83537643683/51394944000:ℚ) (28973862474162,29114947587311)⟩,⟨powerIntervalFromScaled (132402797830544023/125000000000000000:ℚ) (10872888752786,10874187236428), powerIntervalFromScaled (44566995519307907/40000000000000000:ℚ) (11702962268389,11705588664073)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323)⟩ ![
    ⟨⟨powerIntervalFromScaled (324771174371/205579776000:ℚ) (27222475835876,27347245655715), powerIntervalFromScaled (651957046679/411159552000:ℚ) (27444595429984,27571406356956)⟩,⟨powerIntervalFromScaled (893887753359836613/1000000000000000000:ℚ) (8492543420938,8494520927247), powerIntervalFromScaled (945148061192831581/1000000000000000000:ℚ) (9211122618636,9212201206840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26785520592887,26906299571325), powerIntervalFromScaled (161839825351/102789888000:ℚ) (27022508869006,27145448289043)⟩,⟨powerIntervalFromScaled (850192229060936613/1000000000000000000:ℚ) (7894655305601,7897315043164), powerIntervalFromScaled (902552254401531581/1000000000000000000:ℚ) (8612715418628,8614548429011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83537643683/51394944000:ℚ) (28973862474162,29114947587311), powerIntervalFromScaled (55908313101/34263296000:ℚ) (29221161777853,29364590658550)⟩,⟨powerIntervalFromScaled (1069026417188436613/1000000000000000000:ℚ) (11019578926498,11021105679501), powerIntervalFromScaled (1124466491352231581/1000000000000000000:ℚ) (11860528090012,11863416243704)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (651957046679/411159552000:ℚ) (27444595429984,27571406356956), powerIntervalFromScaled (27265489359/17131648000:ℚ) (27667696174271,27796565563604)⟩,⟨powerIntervalFromScaled (901115863046541411/1000000000000000000:ℚ) (8592756858006,8594614032903), powerIntervalFromScaled (190563527506800509/200000000000000000:ℚ) (9320199657810,9321134660206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (27022508869006,27145448289043), powerIntervalFromScaled (6770394887/4282912000:ℚ) (27260631913771,27385751766210)⟩,⟨powerIntervalFromScaled (858907206948741411/1000000000000000000:ℚ) (8012807617570,8015337496041), powerIntervalFromScaled (182347251558920509/200000000000000000:ℚ) (8740668950535,8742345486012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55908313101/34263296000:ℚ) (29221161777853,29364590658550), powerIntervalFromScaled (247609693/151161600:ℚ) (29469603577470,29615396767991)⟩,⟨powerIntervalFromScaled (1078772497833441411/1000000000000000000:ℚ) (11166009344708,11167766746314), powerIntervalFromScaled (226940151594540509/200000000000000000:ℚ) (12017867482440,12021020003570)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372)⟩ ![
    ⟨⟨powerIntervalFromScaled (27265489359/17131648000:ℚ) (27667696174271,27796565563604), powerIntervalFromScaled (656786442553/411159552000:ℚ) (27891778758157,28022724014213)⟩,⟨powerIntervalFromScaled (227067413051792983/250000000000000000:ℚ) (8692301965200,8694037964367), powerIntervalFromScaled (480206579276820529/500000000000000000:ℚ) (9428619340607,9429409822254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (27260631913771,27385751766210), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27499890591260,27627210928423)⟩,⟨powerIntervalFromScaled (216890806539292983/250000000000000000:ℚ) (8130703749460,8133101578615), powerIntervalFromScaled (460430924987320529/500000000000000000:ℚ) (8868392972210,8869910654804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (247609693/151161600:ℚ) (29469603577470,29615396767991), powerIntervalFromScaled (169024243177/102789888000:ℚ) (29719188712495,29867366815204)⟩,⟨powerIntervalFromScaled (272115098131767983/250000000000000000:ℚ) (11312162732969,11314153083602), powerIntervalFromScaled (572438719326370529/500000000000000000:ℚ) (12174962497806,12178381913339)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (656786442553/411159552000:ℚ) (27891778758157,28022724014213), powerIntervalFromScaled (65920114049/41115955200:ℚ) (28116843869003,28249882445163)⟩,⟨powerIntervalFromScaled (915348875972974201/1000000000000000000:ℚ) (8791162569772,8792776620665), powerIntervalFromScaled (193586872273012233/200000000000000000:ℚ) (9536364700349,9537009802465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27499890591260,27627210928423), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27740285762754,27869826698323)⟩,⟨powerIntervalFromScaled (876160059283274201/1000000000000000000:ℚ) (8248326610423,8250590271544), powerIntervalFromScaled (185985757336212233/200000000000000000:ℚ) (8995869744395,8997226271264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (169024243177/102789888000:ℚ) (29719188712495,29867366815204), powerIntervalFromScaled (28278982519/17131648000:ℚ) (29969918019793,30120501696992)⟩,⟨powerIntervalFromScaled (1098089871406774201/1000000000000000000:ℚ) (11458022004010,11460247525661), powerIntervalFromScaled (230999257309592233/200000000000000000:ℚ) (12331795373916,12335484128720)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665)⟩ ![
    ⟨⟨powerIntervalFromScaled (65920114049/41115955200:ℚ) (28116843869003,28249882445163), powerIntervalFromScaled (12972859577/8061952000:ℚ) (28342892192125,28478041590666)⟩,⟨powerIntervalFromScaled (184470658336239523/200000000000000000:ℚ) (8889322711291,8890814112510), powerIntervalFromScaled (243845246360922793/250000000000000000:ℚ) (9643418981184,9643917920533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27740285762754,27869826698323), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27981818286763,28113599995615)⟩,⟨powerIntervalFromScaled (176939496211259523/200000000000000000:ℚ) (8365659321400,8367786766884), powerIntervalFromScaled (234734206484647793/250000000000000000:ℚ) (9123081736808,9124274879876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28278982519/17131648000:ℚ) (29969918019793,30120501696992), powerIntervalFromScaled (170323547051/102789888000:ℚ) (30221792333625,30374802307399)⟩,⟨powerIntervalFromScaled (221532141352039523/200000000000000000:ℚ) (11603570254440,11606033091058), powerIntervalFromScaled (291264264279247793/250000000000000000:ℚ) (12488348531025,12492308988234)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (12972859577/8061952000:ℚ) (28342892192125,28478041590666), powerIntervalFromScaled (166007634091/102789888000:ℚ) (28569924410811,28707202182790)⟩,⟨powerIntervalFromScaled (929282658834995951/1000000000000000000:ℚ) (8986766638702,8988134759355), powerIntervalFromScaled (122844096573186717/125000000000000000:ℚ) (9749765635242,9750117703522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27981818286763,28113599995615), powerIntervalFromScaled (41272021259/25697472000:ℚ) (28224489019043,28358531737090)⟩,⟨powerIntervalFromScaled (893175268298795951/1000000000000000000:ℚ) (8482685210852,8484674463817), powerIntervalFromScaled (118485716001936717/125000000000000000:ℚ) (9250011624025,9251039229608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170323547051/102789888000:ℚ) (30221792333625,30374802307399), powerIntervalFromScaled (42743299747/25697472000:ℚ) (30474812485671,30630269537738)⟩,⟨powerIntervalFromScaled (1117172672984995951/1000000000000000000:ℚ) (11748790761561,11751492979443), powerIntervalFromScaled (146882438510036717/125000000000000000:ℚ) (12644604568762,12648839010144)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (166007634091/102789888000:ℚ) (28569924410811,28707202182790), powerIntervalFromScaled (666445234301/411159552000:ℚ) (28797941206332,28937364951466)⟩,⟨powerIntervalFromScaled (936136739065319909/1000000000000000000:ℚ) (9083478807526,9084723086594), powerIntervalFromScaled (247512366716175219/250000000000000000:ℚ) (9855388319888,9855592883108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (28224489019043,28358531737090), powerIntervalFromScaled (165737736973/102789888000:ℚ) (28468298812615,28604622836649)⟩,⟨powerIntervalFromScaled (901593199888519909/1000000000000000000:ℚ) (8599387810664,8601236964550), powerIntervalFromScaled (239193813845750219/250000000000000000:ℚ) (9376642281540,9377502269968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42743299747/25697472000:ℚ) (30474812485671,30630269537738), powerIntervalFromScaled (2288304679/1370531840:ℚ) (30728979305044,30886904276607)⟩,⟨powerIntervalFromScaled (1126625546551319909/1000000000000000000:ℚ) (11893666980314,11896610568502), powerIntervalFromScaled (296250849844700219/250000000000000000:ℚ) (12800546263135,12805056889470)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (666445234301/411159552000:ℚ) (28797941206332,28937364951466), powerIntervalFromScaled (111476655373/68526592000:ℚ) (29026943257953,29168530624507)⟩,⟨powerIntervalFromScaled (7366525750728317/7812500000000000:ℚ) (9179443877159,9180563822850), powerIntervalFromScaled (199454162918752781/200000000000000000:ℚ) (9960270895090,9960327392945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (28468298812615,28604622836649), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28713248517785,28851874205317)⟩,⟨powerIntervalFromScaled (28435970522547643/31250000000000000:ℚ) (8715750852224,8717458070392), powerIntervalFromScaled (193121034534952781/200000000000000000:ℚ) (9502956781964,9503647147193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2288304679/1370531840:ℚ) (30728979305044,30886904276607), powerIntervalFromScaled (86136251431/51394944000:ℚ) (30984293618310,31144707409903)⟩,⟨powerIntervalFromScaled (8875149265347067/7812500000000000:ℚ) (12038182540322,12041369411002), powerIntervalFromScaled (238977698626672781/200000000000000000:ℚ) (12956156563654,12960945495109)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181)⟩ ![
    ⟨⟨powerIntervalFromScaled (111476655373/68526592000:ℚ) (29026943257953,29168530624507), powerIntervalFromScaled (26850985207/16446382080:ℚ) (29256931242950,29400699927617)⟩,⟨powerIntervalFromScaled (949618095693191811/1000000000000000000:ℚ) (9274646708276,9275641897375), powerIntervalFromScaled (1004416564283543821/1000000000000000000:ℚ) (10064305366117,10064397420883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28713248517785,28851874205317), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28959338982164,29100286751269)⟩,⟨powerIntervalFromScaled (918248621676391811/1000000000000000000:ℚ) (8831758262659,8833321777981), powerIntervalFromScaled (974375246648743821/1000000000000000000:ℚ) (9628938391394,9629457200623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86136251431/51394944000:ℚ) (30984293618310,31144707409903), powerIntervalFromScaled (172922154799/102789888000:ℚ) (31240756249503,31403679820850)⟩,⟨powerIntervalFromScaled (1145353131728891811/1000000000000000000:ℚ) (12182321243058,12185753231962), powerIntervalFromScaled (1204714553606843821/1000000000000000000:ℚ) (13111418590567,13116487867079)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (26850985207/16446382080:ℚ) (29256931242950,29400699927617), powerIntervalFromScaled (42105583007/25697472000:ℚ) (29487905836621,29633873584408)⟩,⟨powerIntervalFromScaled (956244905657390937/1000000000000000000:ℚ) (9369072360337,9369942437558), powerIntervalFromScaled (63217904162867529/62500000000000000:ℚ) (10167511132723,10167752154936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28959338982164,29100286751269), powerIntervalFromScaled (10480418299/6424368000:ℚ) (29206571050688,29349861379845)⟩,⟨powerIntervalFromScaled (926485679578790937/1000000000000000000:ℚ) (8947394161221,8948812275671), powerIntervalFromScaled (61442827884348779/62500000000000000:ℚ) (9754570565927,9754915959203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (172922154799/102789888000:ℚ) (31240756249503,31403679820850), powerIntervalFromScaled (3616079307/2141456000:ℚ) (31498368020145,31663822390006)⟩,⟨powerIntervalFromScaled (1154627406312690937/1000000000000000000:ℚ) (12326067059086,12329745925897), powerIntervalFromScaled (75905084197855029/62500000000000000:ℚ) (13266315632181,13271667213842)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (42105583007/25697472000:ℚ) (29487905836621,29633873584408), powerIntervalFromScaled (225368008683/137053184000:ℚ) (29719867712300,29868052316412)⟩,⟨powerIntervalFromScaled (120349436970128871/125000000000000000:ℚ) (9462706089197,9463450766522), powerIntervalFromScaled (1018480274355661673/1000000000000000000:ℚ) (10269929217507,10270319550217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (29206571050688,29349861379845), powerIntervalFromScaled (56112114907/34263296000:ℚ) (29454945565633,29600598993576)⟩,⟨powerIntervalFromScaled (116832752145966371/125000000000000000:ℚ) (9062642855821,9063913940061), powerIntervalFromScaled (991734942072061673/1000000000000000000:ℚ) (9879836948306,9880007138126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3616079307/2141456000:ℚ) (31498368020145,31663822390006), powerIntervalFromScaled (174221458673/102789888000:ℚ) (31757129749263,31925135995290)⟩,⟨powerIntervalFromScaled (145480214264178871/125000000000000000:ℚ) (12469404125429,12473331554192), powerIntervalFromScaled (1224188642243461673/1000000000000000000:ℚ) (13420831142285,13426466909730)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (225368008683/137053184000:ℚ) (29719867712300,29868052316412), powerIntervalFromScaled (339259361993/205579776000:ℚ) (29952817541367,30103236843098)⟩,⟨powerIntervalFromScaled (969269637728802219/1000000000000000000:ℚ) (9555533344805,9556152400828), powerIntervalFromScaled (512698871207316451/500000000000000000:ℚ) (10371544337615,10372084252738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (29454945565633,29600598993576), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29704463366637,29852500492198)⟩,⟨powerIntervalFromScaled (942777423062102219/1000000000000000000:ℚ) (9177488839701,9178611332656), powerIntervalFromScaled (500162053662316451/500000000000000000:ℚ) (10004714635594,10004721364690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (174221458673/102789888000:ℚ) (31757129749263,31925135995290), powerIntervalFromScaled (17487111061/10278988800:ℚ) (32017042253401,32187621511994)⟩,⟨powerIntervalFromScaled (1172995841425102219/1000000000000000000:ℚ) (12612316743017,12616494342547), powerIntervalFromScaled (616918104652116451/500000000000000000:ℚ) (13574948737651,13580870492449)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (339259361993/205579776000:ℚ) (29952817541367,30103236843098), powerIntervalFromScaled (680933421923/411159552000:ℚ) (30186755993265,30339427881877)⟩,⟨powerIntervalFromScaled (975667105201481761/1000000000000000000:ℚ) (9647539768988,9648033048245), powerIntervalFromScaled (1032238627716149447/1000000000000000000:ℚ) (10472341400425,10473031099390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29704463366637,29852500492198), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29955125290717,30105566772673)⟩,⟨powerIntervalFromScaled (950831687728481761/1000000000000000000:ℚ) (9291916788231,9292889196674), powerIntervalFromScaled (1008852516795749447/1000000000000000000:ℚ) (10129022529747,10129207821561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17487111061/10278988800:ℚ) (32017042253401,32187621511994), powerIntervalFromScaled (58506920849/34263296000:ℚ) (32278106346644,32451279812804)⟩,⟨powerIntervalFromScaled (1182089576404881761/1000000000000000000:ℚ) (12754789374213,12759218678516), powerIntervalFromScaled (1243423820808849447/1000000000000000000:ℚ) (13728652195643,13734861660695)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (680933421923/411159552000:ℚ) (30186755993265,30339427881877), powerIntervalFromScaled (11389135331/6852659200:ℚ) (30421683735508,30576626148126)⟩,⟨powerIntervalFromScaled (98198767370391549/100000000000000000:ℚ) (9738711193326,9739078605629), powerIntervalFromScaled (519501344605294107/500000000000000000:ℚ) (10572305501461,10573145115865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29955125290717,30105566772673), powerIntervalFromScaled (14190441711/8565824000:ℚ) (30206932172289,30359798729208)⟩,⟨powerIntervalFromScaled (95882460344911549/100000000000000000:ℚ) (9405911555834,9406732453955), powerIntervalFromScaled (508659973659394107/500000000000000000:ℚ) (10252915075638,10253280502744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58506920849/34263296000:ℚ) (32278106346644,32451279812804), powerIntervalFromScaled (44042603621/25697472000:ℚ) (32540322840630,32716111767816)⟩,⟨powerIntervalFromScaled (119112270904181549/100000000000000000:ℚ) (12896806640447,12901489109129), powerIntervalFromScaled (626475625589794107/500000000000000000:ℚ) (13881925451882,13888424271818)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (11389135331/6852659200:ℚ) (30421683735508,30576626148126), powerIntervalFromScaled (685762817797/411159552000:ℚ) (30657601433696,30814832355190)⟩,⟨powerIntervalFromScaled (988231120614017269/1000000000000000000:ℚ) (9829033637112,9829275156878), powerIntervalFromScaled (1045689687831265943/1000000000000000000:ℚ) (10671421922377,10672411514644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (30206932172289,30359798729208), powerIntervalFromScaled (170934952469/102789888000:ℚ) (30459884843183,30615197253278)⟩,⟨powerIntervalFromScaled (966755964292117269/1000000000000000000:ℚ) (9519458173039,9520126202014), powerIntervalFromScaled (1025726177640065943/1000000000000000000:ℚ) (10376376702397,10376923766545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44042603621/25697472000:ℚ) (32540322840630,32716111767816), powerIntervalFromScaled (176820066421/102789888000:ℚ) (32803692544565,32982118244554)⟩,⟨powerIntervalFromScaled (1200095031126217269/1000000000000000000:ℚ) (13038353319919,13043290338613), powerIntervalFromScaled (1262418276767665943/1000000000000000000:ℚ) (14034752598006,14041542339586)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (685762817797/411159552000:ℚ) (30657601433696,30814832355190), powerIntervalFromScaled (344088757867/205579776000:ℚ) (30894509751527,31054047214406)⟩,⟨powerIntervalFromScaled (994397225131678687/1000000000000000000:ℚ) (9918493305383,9918608970953), powerIntervalFromScaled (1052299386462895739/1000000000000000000:ℚ) (10769676129048,10770815693087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (30459884843183,30615197253278), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30713984132663,30871763233638)⟩,⟨powerIntervalFromScaled (974625566080378687/1000000000000000000:ℚ) (9632541843621,9633055711184), powerIntervalFromScaled (1034070988386095739/1000000000000000000:ℚ) (10499392010456,10500122142991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176820066421/102789888000:ℚ) (32803692544565,32982118244554), powerIntervalFromScaled (29578286393/17131648000:ℚ) (33068216265246,33249300107985)⟩,⟨powerIntervalFromScaled (1209006336218578687/1000000000000000000:ℚ) (13179414345367,13184607226152), powerIntervalFromScaled (1271824675820795739/1000000000000000000:ℚ) (14187117879507,14194200032026)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (344088757867/205579776000:ℚ) (30894509751527,31054047214406), powerIntervalFromScaled (86625863951/51394944000:ℚ) (31371300891471,31535505724632)⟩,⟨powerIntervalFromScaled (982706572793758111/1000000000000000000:ℚ) (9749098011422,9749451006898), powerIntervalFromScaled (541477489430215417/500000000000000000:ℚ) (11229034168530,11230891690088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30713984132663,30871763233638), powerIntervalFromScaled (4322097707/2569747200:ℚ) (31225625871709,31388401104780)⟩,⟨powerIntervalFromScaled (964654010907358111/1000000000000000000:ℚ) (9489324692590,9490033479439), powerIntervalFromScaled (534122258437615417/500000000000000000:ℚ) (11007857430637,11009365840354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29578286393/17131648000:ℚ) (33068216265246,33249300107985), powerIntervalFromScaled (22346127779/12848736000:ℚ) (33600728972047,33787193442121)⟩,⟨powerIntervalFromScaled (1200077224165658111/1000000000000000000:ℚ) (13038071920797,13043008431250), powerIntervalFromScaled (654061875304665417/500000000000000000:ℚ) (14779884042070,14788125828781)⟩⟩])

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (86625863951/51394944000:ℚ) (31371300891471,31535505724632), powerIntervalFromScaled (116306051247/68526592000:ℚ) (31852062427329,32021007329682)⟩,⟨powerIntervalFromScaled (49714772569635491/50000000000000000:ℚ) (9917014680704,9917132435801), powerIntervalFromScaled (273996998496744103/250000000000000000:ℚ) (11426134728706,11428308610197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (31225625871709,31388401104780), powerIntervalFromScaled (29030535359/17131648000:ℚ) (31741863972873,31909719399049)⟩,⟨powerIntervalFromScaled (48986397470825491/50000000000000000:ℚ) (9706084794082,9706497388987), powerIntervalFromScaled (271214800230919103/250000000000000000:ℚ) (11257765143046,11259668473983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22346127779/12848736000:ℚ) (33600728972047,33787193442121), powerIntervalFromScaled (90034163053/51394944000:ℚ) (34137867367723,34329798639493)⟩,⟨powerIntervalFromScaled (60861912972515491/50000000000000000:ℚ) (13310141813630,13315573740568), powerIntervalFromScaled (331716781242019103/250000000000000000:ℚ) (15088917560875,15097777481504)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (116306051247/68526592000:ℚ) (31852062427329,32021007329682), powerIntervalFromScaled (10333319167/6046464000:ℚ) (32336799601419,32510557649018)⟩,⟨powerIntervalFromScaled (251392597211583271/250000000000000000:ℚ) (10081126310071,10081242541477), powerIntervalFromScaled (1108708373191034767/1000000000000000000:ℚ) (11619537446288,11622026476680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (31741863972873,31909719399049), powerIntervalFromScaled (43870629007/25697472000:ℚ) (32262704979643,32435725130558)⟩,⟨powerIntervalFromScaled (248637635850183271/250000000000000000:ℚ) (9920720927717,9920833444716), powerIntervalFromScaled (1101225121345034767/1000000000000000000:ℚ) (11505637993145,11507940862975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90034163053/51394944000:ℚ) (34137867367723,34329798639493), powerIntervalFromScaled (3022793833/1713164800:ℚ) (34679637821357,34877122529543)⟩,⟨powerIntervalFromScaled (308537720721433271/250000000000000000:ℚ) (13579984827139,13585915969485), powerIntervalFromScaled (1345364861243534767/1000000000000000000:ℚ) (15395852913415,15405335729935)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (10333319167/6046464000:ℚ) (32336799601419,32510557649018), powerIntervalFromScaled (70749509923/41115955200:ℚ) (32825517626750,33004162271076)⟩,⟨powerIntervalFromScaled (508264854668325261/500000000000000000:ℚ) (10241332682322,10241681177992), powerIntervalFromScaled (1121114299325475177/1000000000000000000:ℚ) (11809133289264,11811935732026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (32262704979643,32435725130558), powerIntervalFromScaled (88390909951/51394944000:ℚ) (32788155396090,32966425271690)⟩,⟨powerIntervalFromScaled (504560123579525261/500000000000000000:ℚ) (10132932657725,10133123601769), powerIntervalFromScaled (1117340599386875177/1000000000000000000:ℚ) (11751359583380,11754066058891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3022793833/1713164800:ℚ) (34679637821357,34877122529543), powerIntervalFromScaled (91333466927/51394944000:ℚ) (35226046664914,35429171902403)⟩,⟨powerIntervalFromScaled (625406765665225261/500000000000000000:ℚ) (13847488465915,13853922062762), powerIntervalFromScaled (1363615262458175177/1000000000000000000:ℚ) (15700570135620,15710680002404)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (70749509923/41115955200:ℚ) (32825517626750,33004162271076), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (513585881337387231/500000000000000000:ℚ) (10397654382691,10398232963385), powerIntervalFromScaled (226640796627971943/200000000000000000:ℚ) (11994815961465,11997929565570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (32788155396090,32966425271690), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (511717769804387231/500000000000000000:ℚ) (10342688527227,10343185819938), powerIntervalFromScaled (226640796627971943/200000000000000000:ℚ) (11994815961465,11997929565570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91333466927/51394944000:ℚ) (35226046664914,35429171902403), powerIntervalFromScaled (5748944929/3212184000:ℚ) (35777100193722,35985953509400)⟩,⟨powerIntervalFromScaled (633612333245587231/500000000000000000:ℚ) (14112542484478,14119481222193), powerIntervalFromScaled (276323331743051943/200000000000000000:ℚ) (16002951491957,16013691962540)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T17Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T17Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T17Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T17Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T17Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T17Pack4Fast.wy smallRowParametersB9T17Pack4Fast.wz smallRowParametersB9T17Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB9T18Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(2414697937/3212184000:ℚ)],![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(7044103273129/8000000000000:ℚ),(4208263273129/8000000000000:ℚ),(-2377/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (747574441/3212184000:ℚ) (404649368074,410591851486)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (921899429988796209/1000000000000000000:ℚ) (8882951930389,8884451338799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (890948762532996209/1000000000000000000:ℚ) (8451901590027,8453927418506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (559686231/2141456000:ℚ) (522297597556,529353359352)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (921899429988796209/1000000000000000000:ℚ) (8882951930389,8884451338799)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB9T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (404649368074,410591851486), powerIntervalFromScaled (7463809213/25697472000:ℚ) (658801048660,666996539182)⟩,⟨powerIntervalFromScaled (203463867403466113/250000000000000000:ℚ) (7408005543872,7411173189179), powerIntervalFromScaled (226067813573712687/250000000000000000:ℚ) (8636619876707,8638423858526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (975846279652,986223011312), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1368671253810,1381099788766)⟩,⟨powerIntervalFromScaled (185611286163866113/250000000000000000:ℚ) (6480477495786,6484484393964), powerIntervalFromScaled (211787890784262687/250000000000000000:ℚ) (7853561503701,7856265818707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/2141456000:ℚ) (522297597556,529353359352), powerIntervalFromScaled (663312269/2055797760:ℚ) (830276626345,839721814562)⟩,⟨powerIntervalFromScaled (199145735518966113/250000000000000000:ℚ) (7180108438393,7183498464537), powerIntervalFromScaled (223126607836662687/250000000000000000:ℚ) (8473434199304,8475434460581)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (658801048660,666996539182), powerIntervalFromScaled (1491170483/4282912000:ℚ) (981598585900,992009982865)⟩,⟨powerIntervalFromScaled (168803296821538619/200000000000000000:ℚ) (7811262196907,7814012077382), powerIntervalFromScaled (116434457101090071/125000000000000000:ℚ) (9017674877502,9019003579906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1368671253810,1381099788766), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1834879024480,1849075630588)⟩,⟨powerIntervalFromScaled (151661983867078619/200000000000000000:ℚ) (6683165766096,6687004529927), powerIntervalFromScaled (107561079536715071/125000000000000000:ℚ) (8034306569796,8036812551414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (663312269/2055797760:ℚ) (830276626345,839721814562), powerIntervalFromScaled (9866571953/25697472000:ℚ) (1217326142842,1229034828129)⟩,⟨powerIntervalFromScaled (164062799916258619/200000000000000000:ℚ) (7493792109233,7496873442141), powerIntervalFromScaled (114291012380027571/125000000000000000:ℚ) (8776885914812,8778517674661)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (981598585900,992009982865), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1169548690621,1181012753476)⟩,⟨powerIntervalFromScaled (877969840196978621/1000000000000000000:ℚ) (8273155634856,8275390668122), powerIntervalFromScaled (921902534395262577/1000000000000000000:ℚ) (8882995501561,8884494855231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1834879024480,1849075630588), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2096130212276,2111070418085)⟩,⟨powerIntervalFromScaled (784964073736078621/1000000000000000000:ℚ) (7028068430988,7031601110062), powerIntervalFromScaled (836574490537262577/1000000000000000000:ℚ) (7711140181141,7713996612173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9866571953/25697472000:ℚ) (1217326142842,1229034828129), powerIntervalFromScaled (42616624993/102789888000:ℚ) (1441395136124,1454141823467)⟩,⟨powerIntervalFromScaled (850656933197878621/1000000000000000000:ℚ) (7900941580027,7903594471519), powerIntervalFromScaled (898329778701062577/1000000000000000000:ℚ) (8554085816376,8555989623733)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1169548690621,1181012753476), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1375587647531,1388047185104)⟩,⟨powerIntervalFromScaled (88010222495751873/100000000000000000:ℚ) (8302440577972,8304641709422), powerIntervalFromScaled (92346617565453903/100000000000000000:ℚ) (8904950136202,8906421868397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2096130212276,2111070418085), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2376456260019,2392029370836)⟩,⟨powerIntervalFromScaled (77970400638431873/100000000000000000:ℚ) (6959573517420,6963168938583), powerIntervalFromScaled (83080802348903903/100000000000000000:ℚ) (7633839111292,7636776542061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42616624993/102789888000:ℚ) (1441395136124,1454141823467), powerIntervalFromScaled (7627827029/17131648000:ℚ) (1686256848079,1699956112713)⟩,⟨powerIntervalFromScaled (84891133219661873/100000000000000000:ℚ) (7877336125808,7880014687959), powerIntervalFromScaled (89628153110423903/100000000000000000:ℚ) (8525690899665,8527628789401)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1375587647531,1388047185104), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1599984463527,1613367934423)⟩,⟨powerIntervalFromScaled (219515813840969511/250000000000000000:ℚ) (8274437865373,8276671417345), powerIntervalFromScaled (230229334744965939/250000000000000000:ℚ) (8869171384941,8870688091343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2376456260019,2392029370836), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2676076167188,2692159273000)⟩,⟨powerIntervalFromScaled (192546030376544511/250000000000000000:ℚ) (6836144831327,6839850885201), powerIntervalFromScaled (205207619432765939/250000000000000000:ℚ) (7500665680745,7503740037245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7627827029/17131648000:ℚ) (1686256848079,1699956112713), powerIntervalFromScaled (9783459871/20557977600:ℚ) (1952210187803,1966760394165)⟩,⟨powerIntervalFromScaled (210681002347419511/250000000000000000:ℚ) (7793844649352,7796613197614), powerIntervalFromScaled (222462604731265939/250000000000000000:ℚ) (8436728842953,8438772640237)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1599984463527,1613367934423), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1842993231868,1857215368435)⟩,⟨powerIntervalFromScaled (54491936779893051/62500000000000000:ℚ) (8189576851379,8191907826729), powerIntervalFromScaled (914277228182215623/1000000000000000000:ℚ) (8776174621868,8777807263151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2676076167188,2692159273000), powerIntervalFromScaled (3714001811/6424368000:ℚ) (2995199414395,3011657810898)⟩,⟨powerIntervalFromScaled (47276671514499301/62500000000000000:ℚ) (6659004129377,6662863400546), powerIntervalFromScaled (806668057816115623/1000000000000000000:ℚ) (7312902338140,7316164016019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9783459871/20557977600:ℚ) (1952210187803,1966760394165), powerIntervalFromScaled (6508454567/12848736000:ℚ) (2239538009632,2254821997340)⟩,⟨powerIntervalFromScaled (52006895349236801/62500000000000000:ℚ) (7651275477531,7654194734562), powerIntervalFromScaled (879054655754615623/1000000000000000000:ℚ) (8288049812851,8290267622225)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1842993231868,1857215368435), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2385798583228,2401390088141)⟩,⟨powerIntervalFromScaled (416695514761823787/500000000000000000:ℚ) (7668434825405,7671336142211), powerIntervalFromScaled (915025040665573797/1000000000000000000:ℚ) (8786632599606,8788252273111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (2995199414395,3011657810898), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3692751437052,3709511026745)⟩,⟨powerIntervalFromScaled (351289467831623787/500000000000000000:ℚ) (5979885918334,5984268770918), powerIntervalFromScaled (799804422412873797/1000000000000000000:ℚ) (7222443731132,7225793215845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6508454567/12848736000:ℚ) (2239538009632,2254821997340), powerIntervalFromScaled (29184155449/51394944000:ℚ) (2879378861381,2895719859861)⟩,⟨powerIntervalFromScaled (391979026175823787/500000000000000000:ℚ) (7014952085235,7018496852877), powerIntervalFromScaled (875370562889173797/1000000000000000000:ℚ) (8237502561493,8239778669463)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2385798583228,2401390088141), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3005797427238,3022265536333)⟩,⟨powerIntervalFromScaled (99577372447486419/125000000000000000:ℚ) (7180581595926,7183971170921), powerIntervalFromScaled (109685646737107871/125000000000000000:ℚ) (8266504033034,8268746746008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3692751437052,3709511026745), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4470628504243,4487018049374)⟩,⟨powerIntervalFromScaled (81267966034473919/125000000000000000:ℚ) (5341036322647,5345811486969), powerIntervalFromScaled (93348736064307871/125000000000000000:ℚ) (6535791184927,6539753082961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29184155449/51394944000:ℚ) (2879378861381,2895719859861), powerIntervalFromScaled (1077816421/1713164800:ℚ) (3607783248316,3624540703069)⟩,⟨powerIntervalFromScaled (92048932863286419/125000000000000000:ℚ) (6403653239785,6407721521524), powerIntervalFromScaled (103515893260195371/125000000000000000:ℚ) (7597984453230,7600959076640)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3005797427238,3022265536333), powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230)⟩,⟨powerIntervalFromScaled (332900898056017907/500000000000000000:ℚ) (5529432510862,5534102746812), powerIntervalFromScaled (413555128638212769/500000000000000000:ℚ) (7584398202821,7587386856619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4470628504243,4487018049374), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (340313574787962769/500000000000000000:ℚ) (5709684763245,5714246043933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1077816421/1713164800:ℚ) (3607783248316,3624540703069), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5337492433683,5352746157916)⟩,⟨powerIntervalFromScaled (290273075571717907/500000000000000000:ℚ) (4528972146720,4534086679506), powerIntervalFromScaled (383455837584312769/500000000000000000:ℚ) (6793876610289,6797619823982)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T18Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8430890068161,8437433549080)⟩,⟨powerIntervalFromScaled (70986661273/250000000000:ℚ) (1597986674693,1602167758863), powerIntervalFromScaled (366734377597626213/500000000000000000:ℚ) (6366665566307,6370762934650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10893638510283,10897897009265)⟩,⟨powerIntervalFromScaled (75800598147/2000000000000:ℚ) (85039561103,85619188725), powerIntervalFromScaled (277279744243226213/500000000000000000:ℚ) (4236717270436,4241904937093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5337492433683,5352746157916), powerIntervalFromScaled (4269709643/4282912000:ℚ) (9932308961206,9932615608744)⟩,⟨powerIntervalFromScaled (168035548907/1250000000000:ℚ) (537702322266,539946552188), powerIntervalFromScaled (324050359146976213/500000000000000000:ℚ) (5316606442290,5321394526777)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8430890068161,8437433549080), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (132933967412958887/250000000000000000:ℚ) (3985134379523,3990362056789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10893638510283,10897897009265), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (512913172278115623/1000000000000000000:ℚ) (3781323076391,3786566632786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4269709643/4282912000:ℚ) (9932308961206,9932615608744), powerIntervalFromScaled (1595946611/1284873600:ℚ) (16077033513236,16111927411377)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (430088415672615623/1000000000000000000:ℚ) (2925718342931,2930846570568)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB9T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16926702331689,16967430004628)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (323625209282096209/1000000000000000000:ℚ) (1933380737487,1937913191368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20444493927127,20511363047796)⟩,⟨powerIntervalFromScaled (79700865214579513/500000000000000000:ℚ) (689183067370,691814824901), powerIntervalFromScaled (678018513598896209/1000000000000000000:ℚ) (5677836742135,5682417870493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (16077033513236,16111927411377), powerIntervalFromScaled (11689756467/8565824000:ℚ) (19757388229812,19818915998091)⟩,⟨powerIntervalFromScaled (38570730066629513/500000000000000000:ℚ) (239441882044,240718576864), powerIntervalFromScaled (608773808628396209/1000000000000000000:ℚ) (4853265196976,4858267184931)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16926702331689,16967430004628), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20474509532682,20541614434515)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (262744310972847427/500000000000000000:ℚ) (3917118032014,3922352698218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20444493927127,20511363047796), powerIntervalFromScaled (9646856551/6424368000:ℚ) (24358825754216,24458054189786)⟩,⟨powerIntervalFromScaled (79043800468465771/250000000000000000:ℚ) (1868892564941,1873364392040), powerIntervalFromScaled (458566298736397427/500000000000000000:ℚ) (8816127271538,8817710276615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11689756467/8565824000:ℚ) (19757388229812,19818915998091), powerIntervalFromScaled (19109803291/12848736000:ℚ) (23853209665052,23948084599026)⟩,⟨powerIntervalFromScaled (61866158035590771/250000000000000000:ℚ) (1307911919738,1311708375447), powerIntervalFromScaled (433067819198397427/500000000000000000:ℚ) (8111222664172,8113642481837)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20474509532682,20541614434515), powerIntervalFromScaled (37128082913/25697472000:ℚ) (22386621214426,22469151484864)⟩,⟨powerIntervalFromScaled (204107273316341411/1000000000000000000:ℚ) (987928165658,991192005387), powerIntervalFromScaled (65045780978721549/125000000000000000:ℚ) (3861623285327,3866862408558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (24358825754216,24458054189786), powerIntervalFromScaled (13356879963/8565824000:ℚ) (26456328164344,26574122195884)⟩,⟨powerIntervalFromScaled (592538895469741411/1000000000000000000:ℚ) (4665891220495,4670962138716), powerIntervalFromScaled (116357914866471549/125000000000000000:ℚ) (9009041205192,9010380933586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19109803291/12848736000:ℚ) (23853209665052,23948084599026), powerIntervalFromScaled (5305970023/3426329600:ℚ) (26059080173677,26173297316354)⟩,⟨powerIntervalFromScaled (541977286553341411/1000000000000000000:ℚ) (4097427356551,4102639888966), powerIntervalFromScaled (111347603872346549/125000000000000000:ℚ) (8449581195202,8451609774194)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (22386621214426,22469151484864), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24391837923759,24491352295683)⟩,⟨powerIntervalFromScaled (269213902804990937/1000000000000000000:ℚ) (1478658978664,1482691800697), powerIntervalFromScaled (303637993350320529/500000000000000000:ℚ) (4835881558515,4840890381338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (26456328164344,26574122195884), powerIntervalFromScaled (20776926787/12848736000:ℚ) (28648294916583,28786309327542)⟩,⟨powerIntervalFromScaled (676184597796790937/1000000000000000000:ℚ) (5655480495029,5660075403908), powerIntervalFromScaled (518385844943270529/500000000000000000:ℚ) (10539301416726,10540091385152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5305970023/3426329600:ℚ) (26059080173677,26173297316354), powerIntervalFromScaled (41369943763/25697472000:ℚ) (28371351117635,28506766853772)⟩,⟨powerIntervalFromScaled (636459798730090937/1000000000000000000:ℚ) (5178079137923,5182937439564), powerIntervalFromScaled (504408721254770529/500000000000000000:ℚ) (10128510314428,10128694865976)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24391837923759,24491352295683), powerIntervalFromScaled (78705806881/51394944000:ℚ) (25429578910284,25538185224606)⟩,⟨powerIntervalFromScaled (40249586675331549/100000000000000000:ℚ) (2656361577004,2661383911582), powerIntervalFromScaled (585493565175061673/1000000000000000000:ℚ) (4585300959268,4590398252832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (28648294916583,28786309327542), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29779907766780,29928667535158)⟩,⟨powerIntervalFromScaled (82814156603571549/100000000000000000:ℚ) (7598177167358,7601151591505), powerIntervalFromScaled (1024541796230261673/1000000000000000000:ℚ) (10358953853870,10359475157683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41369943763/25697472000:ℚ) (28371351117635,28506766853772), powerIntervalFromScaled (56210037411/34263296000:ℚ) (29567633904321,29714362666726)⟩,⟨powerIntervalFromScaled (80044718614091549/100000000000000000:ℚ) (7230899984003,7234241328382), powerIntervalFromScaled (1003111309387061673/1000000000000000000:ℚ) (10045287391998,10045352160738)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (25429578910284,25538185224606), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26490855328215,26608961552338)⟩,⟨powerIntervalFromScaled (436213488669458111/1000000000000000000:ℚ) (2986607337005,2991754481306), powerIntervalFromScaled (625102607546065943/1000000000000000000:ℚ) (5044038501870,5048959722885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29779907766780,29928667535158), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30935380738685,31095316970809)⟩,⟨powerIntervalFromScaled (871246374319058111/1000000000000000000:ℚ) (8181032156101,8183372871917), powerIntervalFromScaled (1073738149393165943/1000000000000000000:ℚ) (11090295128564,11091932924634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56210037411/34263296000:ℚ) (29567633904321,29714362666726), powerIntervalFromScaled (85890224707/51394944000:ℚ) (30790810327106,30949337136937)⟩,⟨powerIntervalFromScaled (850018988073158111/1000000000000000000:ℚ) (7892312193562,7894974481069), powerIntervalFromScaled (1059140166005965943/1000000000000000000:ℚ) (10871661208563,10872957793863)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26490855328215,26608961552338), powerIntervalFromScaled (81672234251/51394944000:ℚ) (27575750815487,27703770853230)⟩,⟨powerIntervalFromScaled (117362419733733271/250000000000000000:ℚ) (3323760381444,3328981181910), powerIntervalFromScaled (166066086585444103/250000000000000000:ℚ) (5510843598339,5515524599137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30935380738685,31095316970809), powerIntervalFromScaled (87557348203/51394944000:ℚ) (32114792765806,32286342230948)⟩,⟨powerIntervalFromScaled (228475554995483271/250000000000000000:ℚ) (8770931692453,8772570828237), powerIntervalFromScaled (280630371028394103/250000000000000000:ℚ) (11830699329193,11833537698714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85890224707/51394944000:ℚ) (30790810327106,30949337136937), powerIntervalFromScaled (34986157319/20557977600:ℚ) (32040975136935,32211791810337)⟩,⟨powerIntervalFromScaled (224861294706008271/250000000000000000:ℚ) (8569561082672,8571446258583), powerIntervalFromScaled (278766610513119103/250000000000000000:ℚ) (11716586009626,11719234918733)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (27575750815487,27703770853230), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (251097540774237231/500000000000000000:ℚ) (3666777306399,3672022968341), powerIntervalFromScaled (702968210788075177/1000000000000000000:ℚ) (5984712680764,5989092185536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (32114792765806,32286342230948), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (478049638290187231/500000000000000000:ℚ) (9366994066151,9367866911690), powerIntervalFromScaled (1170880747582475177/1000000000000000000:ℚ) (12579251077918,12583370588694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34986157319/20557977600:ℚ) (32040975136935,32211791810337), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (474358756846637231/500000000000000000:ℚ) (9261837444650,9262849500668), powerIntervalFromScaled (1170880747582475177/1000000000000000000:ℚ) (12579251077918,12583370588694)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T18Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T18Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1351463427179,1363814134160)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61221729109221549/125000000000000000:ℚ) (3535420273041,3540662062631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (1017471559/3212184000:ℚ) (797238201053,806456379689)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65041346001496549/125000000000000000:ℚ) (3861239770663,3866478920761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (5357254913/12848736000:ℚ) (1459419662274,1472242579386)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61221729109221549/125000000000000000:ℚ) (3535420273041,3540662062631)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1351463427179,1363814134160), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2076571970777,2091461892495)⟩,⟨powerIntervalFromScaled (79489904977915771/250000000000000000:ℚ) (1884276179004,1888762752797), powerIntervalFromScaled (295780417888147427/500000000000000000:ℚ) (4654677081624,4659751789517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (797238201053,806456379689), powerIntervalFromScaled (536919011/1284873600:ℚ) (1466582257020,1479435183523)⟩,⟨powerIntervalFromScaled (94790572702215771/250000000000000000:ℚ) (2435049814662,2439956140005), powerIntervalFromScaled (323491679194447427/500000000000000000:ℚ) (5303260150118,5308055225543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5357254913/12848736000:ℚ) (1459419662274,1472242579386), powerIntervalFromScaled (772306339/1511616000:ℚ) (2282263909229,2297642105804)⟩,⟨powerIntervalFromScaled (74335399645190771/250000000000000000:ℚ) (1708964918923,1713272452443), powerIntervalFromScaled (290382606133397427/500000000000000000:ℚ) (4531461647052,4536575438923)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2076571970777,2091461892495), powerIntervalFromScaled (13692872393/25697472000:ℚ) (2503393674859,2519202676289)⟩,⟨powerIntervalFromScaled (236448920590379513/500000000000000000:ℚ) (3359381015363,3364606660105), powerIntervalFromScaled (150502311945585317/250000000000000000:ℚ) (4774911619664,4779943708868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1466582257020,1479435183523), powerIntervalFromScaled (6018842047/12848736000:ℚ) (1885539300355,1899892653609)⟩,⟨powerIntervalFromScaled (267414421724379513/500000000000000000:ℚ) (4018944411956,4024167997909), powerIntervalFromScaled (165752054789510317/250000000000000000:ℚ) (5495670659060,5500360380340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (772306339/1511616000:ℚ) (2282263909229,2297642105804), powerIntervalFromScaled (28673113463/51394944000:ℚ) (2769617555591,2785827741514)⟩,⟨powerIntervalFromScaled (223117667329129513/500000000000000000:ℚ) (3087077256681,3092251762558), powerIntervalFromScaled (145360013484285317/250000000000000000:ℚ) (4539133519088,4544245015441)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (13692872393/25697472000:ℚ) (2503393674859,2519202676289), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2974064626474,2990503143946)⟩,⟨powerIntervalFromScaled (508781062858394803/1000000000000000000:ℚ) (3737031860068,3742276825229), powerIntervalFromScaled (631922841333396209/1000000000000000000:ℚ) (5124400600837,5129284699984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (1885539300355,1899892653609), powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836)⟩,⟨powerIntervalFromScaled (570028823769394803/1000000000000000000:ℚ) (4409955180785,4415102840866), powerIntervalFromScaled (693708278783796209/1000000000000000000:ℚ) (5870227108923,5874684516637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28673113463/51394944000:ℚ) (2769617555591,2785827741514), powerIntervalFromScaled (51813019/85658240:ℚ) (3308822367988,3325498493675)⟩,⟨powerIntervalFromScaled (475281527885494803/1000000000000000000:ℚ) (3384074747191,3389303433934), powerIntervalFromScaled (605300453260196209/1000000000000000000:ℚ) (4812983554240,4818001244169)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2974064626474,2990503143946), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3226061704235,3242694058693)⟩,⟨powerIntervalFromScaled (139071429415691113/250000000000000000:ℚ) (4255940870656,4261124588305), powerIntervalFromScaled (12346838414245247/20000000000000000:ℚ) (4953081053366,4958042088910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2623074243790,2639078770777)⟩,⟨powerIntervalFromScaled (154161811613591113/250000000000000000:ℚ) (4944964608771,4949929082125), powerIntervalFromScaled (13570007159467247/20000000000000000:ℚ) (5683715223692,5688292707685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/85658240:ℚ) (3308822367988,3325498493675), powerIntervalFromScaled (64590320737/102789888000:ℚ) (3598135434240,3614892075464)⟩,⟨powerIntervalFromScaled (129766478996416113/250000000000000000:ℚ) (3847575314560,3852815386459), powerIntervalFromScaled (11677322931217247/20000000000000000:ℚ) (4566747891306,4571850972427)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3226061704235,3242694058693), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3489277572520,3506016809077)⟩,⟨powerIntervalFromScaled (562527146445318721/1000000000000000000:ℚ) (4325673667786,4330842026446), powerIntervalFromScaled (155532505169687687/250000000000000000:ℚ) (5009137649860,5014074426458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2623074243790,2639078770777), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2898607755650,2914969689982)⟩,⟨powerIntervalFromScaled (621631858354818721/1000000000000000000:ℚ) (5003296210946,5008235557349), powerIntervalFromScaled (170607191680812687/250000000000000000:ℚ) (5731712718854,5736260123654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64590320737/102789888000:ℚ) (3598135434240,3614892075464), powerIntervalFromScaled (33502509337/51394944000:ℚ) (3900724403716,3917452127601)⟩,⟨powerIntervalFromScaled (521383614592918721/1000000000000000000:ℚ) (3872625462710,3877863792100), powerIntervalFromScaled (146230661919562687/250000000000000000:ℚ) (4578789640943,4583888977889)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3489277572520,3506016809077), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3763792523492,3780547068091)⟩,⟨powerIntervalFromScaled (113032555117018619/200000000000000000:ℚ) (4355226905323,4360388270059), powerIntervalFromScaled (623332133581296449/1000000000000000000:ℚ) (5023242390860,5028172922430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2898607755650,2914969689982), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3189217100535,3205826876454)⟩,⟨powerIntervalFromScaled (124526958949758619/200000000000000000:ℚ) (5015058796871,5019992958695), powerIntervalFromScaled (682399115268296449/1000000000000000000:ℚ) (5731349962225,5735897596511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33502509337/51394944000:ℚ) (3900724403716,3917452127601), powerIntervalFromScaled (23139905537/34263296000:ℚ) (4216687105600,4233270804999)⟩,⟨powerIntervalFromScaled (103978080378858619/200000000000000000:ℚ) (3856480682051,3861720161028), powerIntervalFromScaled (582187450461696449/1000000000000000000:ℚ) (4547634970177,4552743901218)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3763792523492,3780547068091), powerIntervalFromScaled (13408164853/20557977600:ℚ) (3905311635551,3922038078430)⟩,⟨powerIntervalFromScaled (578649664575240109/1000000000000000000:ℚ) (4507437635591,4512558495914), powerIntervalFromScaled (608729698654477007/1000000000000000000:ℚ) (4852752979669,4857755170287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3189217100535,3205826876454), powerIntervalFromScaled (6244307899/10278988800:ℚ) (3340216495845,3356906749791)⟩,⟨powerIntervalFromScaled (635162797439140109/1000000000000000000:ℚ) (5162715909008,5167581675418), powerIntervalFromScaled (666187240950177007/1000000000000000000:ℚ) (5534095901470,5538763422873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23139905537/34263296000:ℚ) (4216687105600,4233270804999), powerIntervalFromScaled (141254131159/205579776000:ℚ) (4379713412282,4396180196540)⟩,⟨powerIntervalFromScaled (531235452764240109/1000000000000000000:ℚ) (3979672624730,3984900924665), powerIntervalFromScaled (563440240443677007/1000000000000000000:ℚ) (4335905023721,4341070993532)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (3905311635551,3922038078430), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4049684629436,4066358390770)⟩,⟨powerIntervalFromScaled (144281630150979523/250000000000000000:ℚ) (4490165726443,4495291555933), powerIntervalFromScaled (75853074764952571/125000000000000000:ℚ) (4830646603352,4835657467022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6244307899/10278988800:ℚ) (3340216495845,3356906749791), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3495033829263,3511774368617)⟩,⟨powerIntervalFromScaled (158146230704804523/250000000000000000:ℚ) (5132223016432,5137103405833), powerIntervalFromScaled (82916764011277571/125000000000000000:ℚ) (5499605906338,5504293371600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (141254131159/205579776000:ℚ) (4379713412282,4396180196540), powerIntervalFromScaled (17958603637/25697472000:ℚ) (4546118587024,4562437609593)⟩,⟨powerIntervalFromScaled (131879649680404523/250000000000000000:ℚ) (3939178949845,3944411532183), powerIntervalFromScaled (69923052555815071/125000000000000000:ℚ) (4290516936914,4295693240816)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4049684629436,4066358390770), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4196920939226,4213516889566)⟩,⟨powerIntervalFromScaled (574719426587978621/1000000000000000000:ℚ) (4462912564560,4468046042219), powerIntervalFromScaled (9438074343362107/15625000000000000:ℚ) (4798354199237,4803377473101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3495033829263,3511774368617), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3653684859655,3670444583944)⟩,⟨powerIntervalFromScaled (629026657150178621/1000000000000000000:ℚ) (5090226530125,5095126636387), powerIntervalFromScaled (20609432437264839/31250000000000000:ℚ) (5453386054495,5458099763082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17958603637/25697472000:ℚ) (4546118587024,4562437609593), powerIntervalFromScaled (2864382883/4030976000:ℚ) (4715914104228,4732053844412)⟩,⟨powerIntervalFromScaled (522865731103378621/1000000000000000000:ℚ) (3888671162275,3893908254114), powerIntervalFromScaled (8662396284630857/15625000000000000:ℚ) (4234868697802,4240056737662)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4196920939226,4213516889566), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4347029876278,4363522342265)⟩,⟨powerIntervalFromScaled (571432143544184417/1000000000000000000:ℚ) (4425778022968,4430921539973), powerIntervalFromScaled (600370299062662577/1000000000000000000:ℚ) (4755988011458,4761027097148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3653684859655,3670444583944), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3816185090936,3832932003539)⟩,⟨powerIntervalFromScaled (624491177416784417/1000000000000000000:ℚ) (5036853556458,5041778008053), powerIntervalFromScaled (654693907019762577/1000000000000000000:ℚ) (5395572375464,5400318124378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2864382883/4030976000:ℚ) (4715914104228,4732053844412), powerIntervalFromScaled (14849822497/20557977600:ℚ) (4889111285020,4905039555193)⟩,⟨powerIntervalFromScaled (517280422251384417/1000000000000000000:ℚ) (3828312129484,3833553383370), powerIntervalFromScaled (548470982562462577/1000000000000000000:ℚ) (4169132866713,4174333426718)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4347029876278,4363522342265), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4655902285010,4672108614280)⟩,⟨powerIntervalFromScaled (55169608203991873/100000000000000000:ℚ) (4204890090731,4210084022038), powerIntervalFromScaled (60571805708883903/100000000000000000:ℚ) (4817821074668,4822836904202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3816185090936,3832932003539), powerIntervalFromScaled (574496653/856582400:ℚ) (4152793951158,4169415722285)⟩,⟨powerIntervalFromScaled (60196537123941873/100000000000000000:ℚ) (4774404706094,4779436984109), powerIntervalFromScaled (65880253562303903/100000000000000000:ℚ) (5444965190946,5449683620903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14849822497/20557977600:ℚ) (4889111285020,4905039555193), powerIntervalFromScaled (12777301737/17131648000:ℚ) (5245755182484,5261161316970)⟩,⟨powerIntervalFromScaled (49279081177091873/100000000000000000:ℚ) (3567187110813,3572430464818), powerIntervalFromScaled (55150991621463903/100000000000000000:ℚ) (4202823436532,4208017762787)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4655902285010,4672108614280), powerIntervalFromScaled (37424291353/51394944000:ℚ) (4976374022467,4992185131258)⟩,⟨powerIntervalFromScaled (135045383920094511/250000000000000000:ℚ) (4077667036300,4082882555123), powerIntervalFromScaled (148221468807990939/250000000000000000:ℚ) (4669871618610,4674941182472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4152793951158,4169415722285), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4504979675836,4521337842146)⟩,⟨powerIntervalFromScaled (146816566147894511/250000000000000000:ℚ) (4605537083194,4610627942267), powerIntervalFromScaled (160799177154290939/250000000000000000:ℚ) (5258108856539,5262927227360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12777301737/17131648000:ℚ) (5245755182484,5261161316970), powerIntervalFromScaled (79078508359/102789888000:ℚ) (5616137950109,5630885367426)⟩,⟨powerIntervalFromScaled (119077878015894511/250000000000000000:ℚ) (3394762363963,3399992287575), powerIntervalFromScaled (133475146371140939/250000000000000000:ℚ) (4008788001379,4014012859086)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (4976374022467,4992185131258), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5308515502681,5323818147510)⟩,⟨powerIntervalFromScaled (32825669410674301/62500000000000000:ℚ) (3914100834195,3919335771665), powerIntervalFromScaled (576638272288215623/1000000000000000000:ℚ) (4484633566145,4489760967256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4504979675836,4521337842146), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410)⟩,⟨powerIntervalFromScaled (35544487205049301/62500000000000000:ℚ) (4395121468578,4400272939296), powerIntervalFromScaled (623777706951315623/1000000000000000000:ℚ) (5028473590292,5033401791343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79078508359/102789888000:ℚ) (5616137950109,5630885367426), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6000345075941,6014292100489)⟩,⟨powerIntervalFromScaled (28510207204555551/62500000000000000:ℚ) (3187627397994,3192824620565), powerIntervalFromScaled (512661879524015623/1000000000000000000:ℚ) (3778624853135,3783868516585)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5308515502681,5323818147510), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (116746013663673787/500000000000000000:ℚ) (1201743571440,1205377250326), powerIntervalFromScaled (298419224866062769/500000000000000000:ℚ) (4715288802233,4720342571407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4872857985429,4888807300410), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (116746013663673787/500000000000000000:ℚ) (1201743571440,1205377250326), powerIntervalFromScaled (320202100728662769/500000000000000000:ℚ) (5224889165996,5229724323896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6000345075941,6014292100489), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (263827746203062769/500000000000000000:ℚ) (3940668049093,3945900484418)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12250372290697,12261731312561)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12961289038798,12976649392702)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14068652261357,14090598727567)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2813698727567/10000000000000:ℚ) (1576907344776,1581063190974)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12250372290697,12261731312561), powerIntervalFromScaled (894817157/755808000:ℚ) (14473613514698,14498070249497)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (268702699484615623/1000000000000000000:ℚ) (1474570870403,1478598375722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12961289038798,12976649392702), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15648125617991,15680152408761)⟩,⟨powerIntervalFromScaled (36820019424378621/1000000000000000000:ℚ) (81531954784,82092601637), powerIntervalFromScaled (386910915411015623/1000000000000000000:ℚ) (2507872737965,2512820280270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14068652261357,14090598727567), powerIntervalFromScaled (32446791259/25697472000:ℚ) (16665032454001,16703942151408)⟩,⟨powerIntervalFromScaled (147556341680278621/1000000000000000000:ℚ) (615866514273,618317389722), powerIntervalFromScaled (489289889675715623/1000000000000000000:ℚ) (3530332960427,3535574461794)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14473613514698,14498070249497), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15661101827906,15693214574990)⟩,⟨powerIntervalFromScaled (27039766772798619/200000000000000000:ℚ) (542196786346,544453317306), powerIntervalFromScaled (38912152396715071/125000000000000000:ℚ) (1827041493423,1831472283788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15648125617991,15680152408761), powerIntervalFromScaled (5471091013/4282912000:ℚ) (17095160649285,17137068561768)⟩,⟨powerIntervalFromScaled (50530008838658619/200000000000000000:ℚ) (1348022611249,1351877306886), powerIntervalFromScaled (56960327231440071/125000000000000000:ℚ) (3182735684237,3187931907434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32446791259/25697472000:ℚ) (16665032454001,16703942151408), powerIntervalFromScaled (263954041/201548800:ℚ) (18053205909879,18101968991125)⟩,⟨powerIntervalFromScaled (70868145558858619/200000000000000000:ℚ) (2206364547406,2211120797951), powerIntervalFromScaled (69021582598402571/125000000000000000:ℚ) (4210182112475,4215375025854)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15661101827906,15693214574990), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432)⟩,⟨powerIntervalFromScaled (47821326580666113/250000000000000000:ℚ) (898839907279,901930870878), powerIntervalFromScaled (95843422211362687/250000000000000000:ℚ) (2474545830652,2479474889817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5471091013/4282912000:ℚ) (17095160649285,17137068561768), powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153)⟩,⟨powerIntervalFromScaled (83672797115141113/250000000000000000:ℚ) (2030424623925,2035042559780), powerIntervalFromScaled (138960579004387687/250000000000000000:ℚ) (4251000466341,4256185210706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263954041/201548800:ℚ) (18053205909879,18101968991125), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19501931139931,19561500901249)⟩,⟨powerIntervalFromScaled (107623928629991113/250000000000000000:ℚ) (2929755060757,2934884597994), powerIntervalFromScaled (161376570306787687/250000000000000000:ℚ) (5285633367450,5290437602655)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17538151757386,17583199557846)⟩,⟨powerIntervalFromScaled (140024657551397831/500000000000000000:ℚ) (1566138564656,1570281362746), powerIntervalFromScaled (385202164603896209/1000000000000000000:ℚ) (2491755844391,2496694527612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153), powerIntervalFromScaled (11591833963/8565824000:ℚ) (19396741635166,19455509612210)⟩,⟨powerIntervalFromScaled (225642399330147831/500000000000000000:ℚ) (3138091759260,3143278364507), powerIntervalFromScaled (572433170040296209/1000000000000000000:ℚ) (4437075740433,4442216249899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19501931139931,19561500901249), powerIntervalFromScaled (47286884907/34263296000:ℚ) (20249128286173,20314467723014)⟩,⟨powerIntervalFromScaled (270139403738197831/500000000000000000:ℚ) (4078736641196,4083952001854), powerIntervalFromScaled (658328981120696209/1000000000000000000:ℚ) (5439265056545,5443986671902)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17538151757386,17583199557846), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18189554924289,18239312936837)⟩,⟨powerIntervalFromScaled (306266552991594803/1000000000000000000:ℚ) (1784193037559,1788580396194), powerIntervalFromScaled (415796485774342527/1000000000000000000:ℚ) (2785183342330,2790260949168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11591833963/8565824000:ℚ) (19396741635166,19455509612210), powerIntervalFromScaled (1041916289/755808000:ℚ) (20199133599402,20264082975880)⟩,⟨powerIntervalFromScaled (492125540769594803/1000000000000000000:ℚ) (3560174583949,3565417627408), powerIntervalFromScaled (618273489678642527/1000000000000000000:ℚ) (4963971878963,4968928271821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47286884907/34263296000:ℚ) (20249128286173,20314467723014), powerIntervalFromScaled (72137676329/51394944000:ℚ) (21011615080746,21082973055755)⟩,⟨powerIntervalFromScaled (577364205870294803/1000000000000000000:ℚ) (4492859623522,4497984684192), powerIntervalFromScaled (700162497666142527/1000000000000000000:ℚ) (5949950962422,5954354453639)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18189554924289,18239312936837), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18853886559070,18908558780867)⟩,⟨powerIntervalFromScaled (331199866589213803/1000000000000000000:ℚ) (1999646543676,2004238100091), powerIntervalFromScaled (111285580736685317/250000000000000000:ℚ) (3076069168975,3081240907075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (20199133599402,20264082975880), powerIntervalFromScaled (36074805763/25697472000:ℚ) (21019229096052,21090647820789)⟩,⟨powerIntervalFromScaled (532157734100513803/1000000000000000000:ℚ) (3989740604614,3994967748455), powerIntervalFromScaled (165837806734735317/250000000000000000:ℚ) (5499812597273,5504499943932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72137676329/51394944000:ℚ) (21011615080746,21082973055755), powerIntervalFromScaled (29338010119/20557977600:ℚ) (21789440636483,21867069443063)⟩,⟨powerIntervalFromScaled (613405882234913803/1000000000000000000:ℚ) (4907148330412,4912128570606), powerIntervalFromScaled (185248347291585317/250000000000000000:ℚ) (6462027822262,6466049580856)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18853886559070,18908558780867), powerIntervalFromScaled (138426044297/102789888000:ℚ) (19190913166238,19248119865847)⟩,⟨powerIntervalFromScaled (376556421520995751/1000000000000000000:ℚ) (2410711020130,2415602882203), powerIntervalFromScaled (17557139514627339/40000000000000000:ℚ) (3013722443547,3018877440239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (21019229096052,21090647820789), powerIntervalFromScaled (72799263463/51394944000:ℚ) (21435934839954,21510697558247)⟩,⟨powerIntervalFromScaled (593090675219195751/1000000000000000000:ℚ) (4672221492621,4677290254651), powerIntervalFromScaled (26607450284227339/40000000000000000:ℚ) (5521987830552,5526662388421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29338010119/20557977600:ℚ) (21789440636483,21867069443063), powerIntervalFromScaled (295794799127/205579776000:ℚ) (22184120616150,22264980510366)⟩,⟨powerIntervalFromScaled (670111829262295751/1000000000000000000:ℚ) (5581648489583,5586288012105), powerIntervalFromScaled (29624582092703339/40000000000000000:ℚ) (6457216077601,6461241699526)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (19190913166238,19248119865847), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19531186961117,19590980183203)⟩,⟨powerIntervalFromScaled (194264712716729513/500000000000000000:ℚ) (2523168486644,2528124300080), powerIntervalFromScaled (452148995302886741/1000000000000000000:ℚ) (3146848930583,3152037493411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72799263463/51394944000:ℚ) (21435934839954,21510697558247), powerIntervalFromScaled (122414859/85658240:ℚ) (21857089360125,21935269659174)⟩,⟨powerIntervalFromScaled (306515796402529513/500000000000000000:ℚ) (4902787443070,4907769474828), powerIntervalFromScaled (686577942899986741/1000000000000000000:ℚ) (5782544732177,5787059657484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (295794799127/205579776000:ℚ) (22184120616150,22264980510366), powerIntervalFromScaled (12425395711/8565824000:ℚ) (22582653404800,22666808729587)⟩,⟨powerIntervalFromScaled (343925085212329513/500000000000000000:ℚ) (5798159090489,5802663910877), powerIntervalFromScaled (759731849941286741/1000000000000000000:ℚ) (6701427679984,6705250861359)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19531186961117,19590980183203), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19874712898925,19937145032763)⟩,⟨powerIntervalFromScaled (400170950605037611/1000000000000000000:ℚ) (2634040974696,2639052838979), powerIntervalFromScaled (232520840885247427/500000000000000000:ℚ) (3278398097182,3283611940204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21857089360125,21935269659174), powerIntervalFromScaled (74098567337/51394944000:ℚ) (22282700172596,22364372166404)⟩,⟨powerIntervalFromScaled (632761190505837611/1000000000000000000:ℚ) (5134306228981,5139185627564), powerIntervalFromScaled (353882197567297427/500000000000000000:ℚ) (6044282351541,6048620084195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12425395711/8565824000:ℚ) (22582653404800,22666808729587), powerIntervalFromScaled (300624195001/205579776000:ℚ) (22985044958725,23072560475475)⟩,⟨powerIntervalFromScaled (705317594973337611/1000000000000000000:ℚ) (6013869442212,6018228606321), powerIntervalFromScaled (389291613020847427/500000000000000000:ℚ) (6945006275060,6948614916541)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19874712898925,19937145032763), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20221495902896,20286619680574)⟩,⟨powerIntervalFromScaled (205739203228061281/500000000000000000:ℚ) (2743151612456,2748212138285), powerIntervalFromScaled (238801865960971373/500000000000000000:ℚ) (3408185996848,3413417406049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74098567337/51394944000:ℚ) (22282700172596,22364372166404), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22712774739738,22798013066058)⟩,⟨powerIntervalFromScaled (326138566911611281/500000000000000000:ℚ) (5366584574871,5371346057338), powerIntervalFromScaled (364371535235171373/500000000000000000:ℚ) (6307003035573,6311146676169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (300624195001/205579776000:ℚ) (22985044958725,23072560475475), powerIntervalFromScaled (151519446469/102789888000:ℚ) (23391301195278,23482242081614)⟩,⟨powerIntervalFromScaled (361255806218061281/500000000000000000:ℚ) (6228599646964,6232802871495), powerIntervalFromScaled (398582986012971373/500000000000000000:ℚ) (7187764580584,7191147301257)⟩⟩])

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20221495902896,20286619680574), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20571540864745,20639409359378)⟩,⟨powerIntervalFromScaled (422449259598308739/1000000000000000000:ℚ) (2850331378561,2855433678469), powerIntervalFromScaled (48983239327658327/100000000000000000:ℚ) (3536036028042,3541277851811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22712774739738,22798013066058), powerIntervalFromScaled (25132623737/17131648000:ℚ) (23147320471115,23236200288435)⟩,⟨powerIntervalFromScaled (671577143282508739/1000000000000000000:ℚ) (5599435753498,5604064654385), powerIntervalFromScaled (74951148618228327/100000000000000000:ℚ) (6570515301035,6574448608564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151519446469/102789888000:ℚ) (23391301195278,23482242081614), powerIntervalFromScaled (814542909/548212736:ℚ) (23801427993438,23895859841020)⟩,⟨powerIntervalFromScaled (739429788836508739/1000000000000000000:ℚ) (6442175219516,6446212884750), powerIntervalFromScaled (81547744144078327/100000000000000000:ℚ) (7429520545304,7432666675950)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869), powerIntervalFromScaled (87/128:ℚ) (4276420694633,4292964821677)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20571540864745,20639409359378), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20747788100024,20817048961645)⟩,⟨powerIntervalFromScaled (445350736498806387/1000000000000000000:ℚ) (3078167220501,3083339490441), powerIntervalFromScaled (483877942644332937/1000000000000000000:ℚ) (3473598202339,3478835778015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (23147320471115,23236200288435), powerIntervalFromScaled (151445394359/102789888000:ℚ) (23366272324644,23457001233815)⟩,⟨powerIntervalFromScaled (702928697135806387/1000000000000000000:ℚ) (5984222681094,5988602525979), powerIntervalFromScaled (747873169861332937/1000000000000000000:ℚ) (6549605563144,6553556118332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (814542909/548212736:ℚ) (23801427993438,23895859841020), powerIntervalFromScaled (613321879687/411159552000:ℚ) (24007944679943,24104146733816)⟩,⟨powerIntervalFromScaled (768339449368106387/1000000000000000000:ℚ) (6812308204445,6816035260023), powerIntervalFromScaled (812587719861432937/1000000000000000000:ℚ) (7391202823862,7394387209778)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4276420694633,4292964821677), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20747788100024,20817048961645), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20924852645108,20995519269087)⟩,⟨powerIntervalFromScaled (450705754830782697/1000000000000000000:ℚ) (3132228411314,3137413686405), powerIntervalFromScaled (489614241595631223/1000000000000000000:ℚ) (3533742362205,3538984057887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151445394359/102789888000:ℚ) (23366272324644,23457001233815), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23586344724309,23678941708887)⟩,⟨powerIntervalFromScaled (712554177292782697/1000000000000000000:ℚ) (6103956749806,6108251798731), powerIntervalFromScaled (757956485575631223/1000000000000000000:ℚ) (6678629026258,6682471650172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (613321879687/411159552000:ℚ) (24007944679943,24104146733816), powerIntervalFromScaled (76967072203/51394944000:ℚ) (24215431194357,24313420006720)⟩,⟨powerIntervalFromScaled (776721412822682697/1000000000000000000:ℚ) (6920828685297,6924459172791), powerIntervalFromScaled (821404315358931223/1000000000000000000:ℚ) (7508304939655,7511371532083)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (89/128:ℚ) (4495687148587,4512053921105)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20924852645108,20995519269087), powerIntervalFromScaled (289121423287/205579776000:ℚ) (21102735102793,21174820926638)⟩,⟨powerIntervalFromScaled (91195091176342051/200000000000000000:ℚ) (3185715407035,3190912240262), powerIntervalFromScaled (495265472142969573/1000000000000000000:ℚ) (3593310086602,3598554424869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23586344724309,23678941708887), powerIntervalFromScaled (2994994083/2015488000:ℚ) (23807538581818,23902022689622)⟩,⟨powerIntervalFromScaled (144424932760362051/200000000000000000:ℚ) (6223741257120,6227948127809), powerIntervalFromScaled (767985648441369573/1000000000000000000:ℚ) (6807739416235,6811470483682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76967072203/51394944000:ℚ) (24215431194357,24313420006720), powerIntervalFromScaled (206050425187/137053184000:ℚ) (24423888261003,24523680435206)⟩,⟨powerIntervalFromScaled (157006662161322051/200000000000000000:ℚ) (7028971415288,7032503260851), powerIntervalFromScaled (830151422999769573/1000000000000000000:ℚ) (7625052696342,7627999263623)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4495687148587,4512053921105), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (21102735102793,21174820926638), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21281436073986,21354954577237)⟩,⟨powerIntervalFromScaled (92231908180261309/200000000000000000:ℚ) (3238609567806,3243816572258), powerIntervalFromScaled (500831313664692597/1000000000000000000:ℚ) (3652281925673,3657527493884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2994994083/2015488000:ℚ) (23807538581818,23902022689622), powerIntervalFromScaled (15339435017/10278988800:ℚ) (24029854805729,24126245148663)⟩,⟨powerIntervalFromScaled (146327977760761309/200000000000000000:ℚ) (6343554948844,6347670335872), powerIntervalFromScaled (777960370807292597/1000000000000000000:ℚ) (6936914907205,6940530873119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (206050425187/137053184000:ℚ) (24423888261003,24523680435206), powerIntervalFromScaled (18251940397/12092928000:ℚ) (24633316601906,24734928792317)⟩,⟨powerIntervalFromScaled (158654971344461309/200000000000000000:ℚ) (7136716305420,7140147516277), powerIntervalFromScaled (838828735172692597/1000000000000000000:ℚ) (7741425249829,7744249645389)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (91/128:ℚ) (4720947054959,4737081052377)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21281436073986,21354954577237), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21460956157722,21535920861843)⟩,⟨powerIntervalFromScaled (466257714203098087/1000000000000000000:ℚ) (3290892646957,3296108495069), powerIntervalFromScaled (506311448824804853/1000000000000000000:ℚ) (3710638813027,3715884262573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (24029854805729,24126245148663), powerIntervalFromScaled (154044002107/102789888000:ℚ) (24253294301478,24351610055350)⟩,⟨powerIntervalFromScaled (741099587377398087/1000000000000000000:ℚ) (6463376886001,6467397560521), powerIntervalFromScaled (787880368175504853/1000000000000000000:ℚ) (7066133981235,7069631380434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18251940397/12092928000:ℚ) (24633316601906,24734928792317), powerIntervalFromScaled (124596134287/82231910400:ℚ) (24843716936810,24947165848685)⟩,⟨powerIntervalFromScaled (801445766995098087/1000000000000000000:ℚ) (7244043547496,7247372211408), powerIntervalFromScaled (847435947509004853/1000000000000000000:ℚ) (7857402033238,7860102195082)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4720947054959,4737081052377), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21460956157722,21535920861843), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21641295951170,21717720419445)⟩,⟨powerIntervalFromScaled (2356348415507519/5000000000000000:ℚ) (3342546782112,3347770204892), powerIntervalFromScaled (511705563503828529/1000000000000000000:ℚ) (3768362057341,3773606102881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154044002107/102789888000:ℚ) (24253294301478,24351610055350), powerIntervalFromScaled (12891137837/8565824000:ℚ) (24477857971399,24578118375742)⟩,⟨powerIntervalFromScaled (3752517487385519/5000000000000000:ℚ) (6583186435709,6587109245174), powerIntervalFromScaled (797745359133528529/1000000000000000000:ℚ) (7195375419639,7198750866563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124596134287/82231910400:ℚ) (24843716936810,24947165848685), powerIntervalFromScaled (52116280781/34263296000:ℚ) (25055089983196,25160392372547)⟩,⟨powerIntervalFromScaled (4047728805051519/5000000000000000:ℚ) (7350933608271,7354157893000), powerIntervalFromScaled (855972758814028529/1000000000000000000:ℚ) (7972962751249,7975536701456)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21641295951170,21717720419445), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21822456049654,21900353887079)⟩,⟨powerIntervalFromScaled (59524394731132353/125000000000000000:ℚ) (3393554486817,3398784273049), powerIntervalFromScaled (517013346732165429/1000000000000000000:ℚ) (3825433334446,3830674753130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (24477857971399,24578118375742), powerIntervalFromScaled (155343305981/102789888000:ℚ) (24703546714747,24805771072646)⟩,⟨powerIntervalFromScaled (94981419983994853/125000000000000000:ℚ) (6702963262508,6706785130376), powerIntervalFromScaled (807555065288865429/1000000000000000000:ℚ) (7324618294733,7327868483174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52116280781/34263296000:ℚ) (25055089983196,25160392372547), powerIntervalFromScaled (627810067309/411159552000:ℚ) (25267436456294,25374609129762)⟩,⟨powerIntervalFromScaled (102196820131457353/125000000000000000:ℚ) (7457367223863,7460485376627), powerIntervalFromScaled (864438871000465429/1000000000000000000:ℚ) (8088087374708,8090533218907)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21822456049654,21900353887079), powerIntervalFromScaled (147349196801/102789888000:ℚ) (22004437046661,22083821899842)⟩,⟨powerIntervalFromScaled (60129231447146023/125000000000000000:ℚ) (3443898642661,3449133638102), powerIntervalFromScaled (522234490626090953/1000000000000000000:ℚ) (3881834679878,3887072310548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155343305981/102789888000:ℚ) (24703546714747,24805771072646), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24930361427727,25034569105639)⟩,⟨powerIntervalFromScaled (96142864760808523/125000000000000000:ℚ) (6822687320133,6826405245569), powerIntervalFromScaled (817309211205790953/1000000000000000000:ℚ) (7453841961994,7456963664824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (627810067309/411159552000:ℚ) (25267436456294,25374609129762), powerIntervalFromScaled (315112382623/205579776000:ℚ) (25480757069102,25589816883825)⟩,⟨powerIntervalFromScaled (103191486530146023/125000000000000000:ℚ) (7563325394410,7566335741330), powerIntervalFromScaled (872833989024390953/1000000000000000000:ℚ) (8202756135468,8205072062310)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (22004437046661,22083821899842), powerIntervalFromScaled (59162757533/41115955200:ℚ) (22187239533851,22268125090902)⟩,⟨powerIntervalFromScaled (60723185029698787/125000000000000000:ℚ) (3493562491853,3498801598412), powerIntervalFromScaled (527368690324926843/1000000000000000000:ℚ) (3937548481835,3942781224223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24930361427727,25034569105639), powerIntervalFromScaled (10442840657/6852659200:ℚ) (25158303003509,25264513431093)⟩,⟨powerIntervalFromScaled (97297239793023787/125000000000000000:ℚ) (6942338843705,6945949901270), powerIntervalFromScaled (827007524344026843/1000000000000000000:ℚ) (7583026052610,7586016121489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (315112382623/205579776000:ℚ) (25480757069102,25589816883825), powerIntervalFromScaled (210879821061/137053184000:ℚ) (25695052532397,25806016395886)⟩,⟨powerIntervalFromScaled (104177185310211287/125000000000000000:ℚ) (7668789378979,7671690324520), powerIntervalFromScaled (881157820823326843/1000000000000000000:ℚ) (8316949521464,8319133802090)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (22187239533851,22268125090902), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22370864101077,22453264091511)⟩,⟨powerIntervalFromScaled (122612440636565771/250000000000000000:ℚ) (3542529630234,3547771805136), powerIntervalFromScaled (133103910982438597/250000000000000000:ℚ) (3992557474536,3997784288434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (25158303003509,25264513431093), powerIntervalFromScaled (4915383181/3212184000:ℚ) (25387372332259,25495605002199)⟩,⟨powerIntervalFromScaled (196889027378015771/250000000000000000:ℚ) (7061898342293,7065399681625), powerIntervalFromScaled (209162433749638597/250000000000000000:ℚ) (7712150466372,7715005831453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (210879821061/137053184000:ℚ) (25695052532397,25806016395886), powerIntervalFromScaled (3969088507/2569747200:ℚ) (25910323554758,26023208424767)⟩,⟨powerIntervalFromScaled (210307765600215771/250000000000000000:ℚ) (7773740690687,7776530717089), powerIntervalFromScaled (222352519313838597/250000000000000000:ℚ) (8430648271987,8432699259483)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22370864101077,22453264091511), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22555311336392,22639239531024)⟩,⟨powerIntervalFromScaled (495026419928581173/1000000000000000000:ℚ) (3590784000683,3596028255623), powerIntervalFromScaled (67171881555721549/125000000000000000:ℚ) (4046844731956,4052064636390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (25387372332259,25495605002199), powerIntervalFromScaled (157941913729/102789888000:ℚ) (25617570301154,25727844768991)⟩,⟨powerIntervalFromScaled (796677243046781173/1000000000000000000:ℚ) (7181346591840,7184735437329), powerIntervalFromScaled (105779447030309049/125000000000000000:ℚ) (7841195364925,7843913034549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3969088507/2569747200:ℚ) (25910323554758,26023208424767), powerIntervalFromScaled (637468859057/411159552000:ℚ) (26126570842574,26241393726976)⟩,⟨powerIntervalFromScaled (848972365296681173/1000000000000000000:ℚ) (7878161092041,7880838758747), powerIntervalFromScaled (112198809005121549/125000000000000000:ℚ) (8543833373178,8545749502025)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22555311336392,22639239531024), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22740581826062,22826052036904)⟩,⟨powerIntervalFromScaled (499515176466643383/1000000000000000000:ℚ) (3638309886913,3643555287191), powerIntervalFromScaled (21689864788961781/40000000000000000:ℚ) (4100393661903,4105605734279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (25617570301154,25727844768991), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25848897794411,25961233678368)⟩,⟨powerIntervalFromScaled (805741072942843383/1000000000000000000:ℚ) (7300664628431,7303938278880), powerIntervalFromScaled (34230591354817781/40000000000000000:ℚ) (7970141165314,7972718225700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (637468859057/411159552000:ℚ) (26126570842574,26241393726976), powerIntervalFromScaled (106647259499/68526592000:ℚ) (26343795100062,26460573056721)⟩,⟨powerIntervalFromScaled (856641127084843383/1000000000000000000:ℚ) (7982032590478,7984596533552), powerIntervalFromScaled (36227948868229781/40000000000000000:ℚ) (8656486053695,8658265839213)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22740581826062,22826052036904), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22926676154578,23013702234739)⟩,⟨powerIntervalFromScaled (503915758847325761/1000000000000000000:ℚ) (3685091907605,3690337571259), powerIntervalFromScaled (547030052406814823/1000000000000000000:ℚ) (4153188000434,4158391375679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25848897794411,25961233678368), powerIntervalFromScaled (159241217603/102789888000:ℚ) (26081355693305,26195772674119)⟩,⟨powerIntervalFromScaled (814747355682225761/1000000000000000000:ℚ) (7419833741875,7422989570163), powerIntervalFromScaled (865237096344814823/1000000000000000000:ℚ) (8098968533848,8101402148772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (106647259499/68526592000:ℚ) (26343795100062,26460573056721), powerIntervalFromScaled (642298254931/411159552000:ℚ) (26561997029281,26680747165931)⟩,⟨powerIntervalFromScaled (864237086247325761/1000000000000000000:ℚ) (8085337434090,8087786365634), powerIntervalFromScaled (913734545526014823/1000000000000000000:ℚ) (8768587780587,8770229818371)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22926676154578,23013702234739), powerIntervalFromScaled (15069537899/10278988800:ℚ) (23113594904669,23202190748254)⟩,⟨powerIntervalFromScaled (63528487039049653/125000000000000000:ℚ) (3731115010892,3736360107808), powerIntervalFromScaled (275862529936725439/500000000000000000:ℚ) (4205211806566,4210405676261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (26081355693305,26195772674119), powerIntervalFromScaled (7994543477/5139494400:ℚ) (26314944876189,26431462696946)⟩,⟨powerIntervalFromScaled (102961981273137153/125000000000000000:ℚ) (7538835469580,7541870922311), powerIntervalFromScaled (437326127371325439/500000000000000000:ℚ) (8227658380235,8229945790702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (642298254931/411159552000:ℚ) (26561997029281,26680747165931), powerIntervalFromScaled (161178238217/102789888000:ℚ) (26781177330150,26901916804266)⟩,⟨powerIntervalFromScaled (108969997972837153/125000000000000000:ℚ) (8188058107538,8190390815097), powerIntervalFromScaled (460848832737325439/500000000000000000:ℚ) (8880120255316,8881623220664)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (23113594904669,23202190748254), powerIntervalFromScaled (302506152043/205579776000:ℚ) (23301338657315,23391518199325)⟩,⟨powerIntervalFromScaled (51245132061008843/100000000000000000:ℚ) (3776364469147,3781608220166), powerIntervalFromScaled (556331354188504101/1000000000000000000:ℚ) (4256449457302,4261633068793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (26314944876189,26431462696946), powerIntervalFromScaled (53513507159/34263296000:ℚ) (26549666218523,26668304684483)⟩,⟨powerIntervalFromScaled (83258631776208843/100000000000000000:ℚ) (7657651590716,7660564187862), powerIntervalFromScaled (884010002704304101/1000000000000000000:ℚ) (8356191851973,8358330375884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161178238217/102789888000:ℚ) (26781177330150,26901916804266), powerIntervalFromScaled (43141843387/27410636800:ℚ) (27001336700456,27124082719136)⟩,⟨powerIntervalFromScaled (87920956315818843/100000000000000000:ℚ) (8290177328137,8292392674103), powerIntervalFromScaled (929587806169604101/1000000000000000000:ℚ) (8991065409960,8992428057300)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (23301338657315,23391518199325), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23489907991753,23581685207987)⟩,⟨powerIntervalFromScaled (64573220743544023/125000000000000000:ℚ) (3820825874078,3826067550093), powerIntervalFromScaled (22433946002011907/40000000000000000:ℚ) (4306885642899,4312058298410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (26549666218523,26668304684483), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26785520592887,26906299571325)⟩,⟨powerIntervalFromScaled (105177315258644023/125000000000000000:ℚ) (7776264120650,7779051455194), powerIntervalFromScaled (35732403455363907/40000000000000000:ℚ) (8484550329012,8486537360826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43141843387/27410636800:ℚ) (27001336700456,27124082719136), powerIntervalFromScaled (324771174371/205579776000:ℚ) (27222475835876,27347245655715)⟩,⟨powerIntervalFromScaled (110823196282806523/125000000000000000:ℚ) (8391678042102,8393774963106), powerIntervalFromScaled (37496187792923907/40000000000000000:ℚ) (9101405403561,9102626565868)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23489907991753,23581685207987), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23679303485497,23772692392449)⟩,⟨powerIntervalFromScaled (520630968947536613/1000000000000000000:ℚ) (3864485132087,3869724053119), powerIntervalFromScaled (565276664742131581/1000000000000000000:ℚ) (4356505362436,4361666418158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26785520592887,26906299571325), powerIntervalFromScaled (161839825351/102789888000:ℚ) (27022508869006,27145448289043)⟩,⟨powerIntervalFromScaled (850192229060936613/1000000000000000000:ℚ) (7894655305601,7897315043164), powerIntervalFromScaled (902552254401531581/1000000000000000000:ℚ) (8612715418628,8614548429011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324771174371/205579776000:ℚ) (27222475835876,27347245655715), powerIntervalFromScaled (651957046679/411159552000:ℚ) (27444595429984,27571406356956)⟩,⟨powerIntervalFromScaled (893887753359836613/1000000000000000000:ℚ) (8492543420938,8494520927247), powerIntervalFromScaled (945148061192831581/1000000000000000000:ℚ) (9211122618636,9212201206840)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23679303485497,23772692392449), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23869525714342,23964540369107)⟩,⟨powerIntervalFromScaled (524586668597841411/1000000000000000000:ℚ) (3907328459919,3912563994195), powerIntervalFromScaled (113923023616860509/200000000000000000:ℚ) (4405293919599,4410442784782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (27022508869006,27145448289043), powerIntervalFromScaled (6770394887/4282912000:ℚ) (27260631913771,27385751766210)⟩,⟨powerIntervalFromScaled (858907206948741411/1000000000000000000:ℚ) (8012807617570,8015337496041), powerIntervalFromScaled (182347251558920509/200000000000000000:ℚ) (8740668950535,8742345486012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (651957046679/411159552000:ℚ) (27444595429984,27571406356956), powerIntervalFromScaled (27265489359/17131648000:ℚ) (27667696174271,27796565563604)⟩,⟨powerIntervalFromScaled (901115863046541411/1000000000000000000:ℚ) (8592756858006,8594614032903), powerIntervalFromScaled (190563527506800509/200000000000000000:ℚ) (9320199657810,9321134660206)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23869525714342,23964540369107), powerIntervalFromScaled (61393545659/41115955200:ℚ) (24060575252381,24157229752554)⟩,⟨powerIntervalFromScaled (132113151553567983/250000000000000000:ℚ) (3949342380536,3954573943551), powerIntervalFromScaled (286931866193870529/500000000000000000:ℚ) (4453236918721,4458373054748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (27260631913771,27385751766210), powerIntervalFromScaled (6525565169/4111595520:ℚ) (27499890591260,27627210928423)⟩,⟨powerIntervalFromScaled (216890806539292983/250000000000000000:ℚ) (8130703749460,8133101578615), powerIntervalFromScaled (460430924987320529/500000000000000000:ℚ) (8868392972210,8869910654804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27265489359/17131648000:ℚ) (27667696174271,27796565563604), powerIntervalFromScaled (656786442553/411159552000:ℚ) (27891778758157,28022724014213)⟩,⟨powerIntervalFromScaled (227067413051792983/250000000000000000:ℚ) (8692301965200,8694037964367), powerIntervalFromScaled (480206579276820529/500000000000000000:ℚ) (9428619340607,9429409822254)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (24060575252381,24157229752554), powerIntervalFromScaled (154041561179/102789888000:ℚ) (24252452672010,24350761155594)⟩,⟨powerIntervalFromScaled (532228525395374201/1000000000000000000:ℚ) (3990513719252,3995740772819), powerIntervalFromScaled (115604446481632233/200000000000000000:ℚ) (4500320261029,4505443180477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (27499890591260,27627210928423), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27740285762754,27869826698323)⟩,⟨powerIntervalFromScaled (876160059283274201/1000000000000000000:ℚ) (8248326610423,8250590271544), powerIntervalFromScaled (185985757336212233/200000000000000000:ℚ) (8995869744395,8997226271264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (656786442553/411159552000:ℚ) (27891778758157,28022724014213), powerIntervalFromScaled (65920114049/41115955200:ℚ) (28116843869003,28249882445163)⟩,⟨powerIntervalFromScaled (915348875972974201/1000000000000000000:ℚ) (8791162569772,8792776620665), powerIntervalFromScaled (193586872273012233/200000000000000000:ℚ) (9536364700349,9537009802465)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (24252452672010,24350761155594), powerIntervalFromScaled (309198516421/205579776000:ℚ) (24445158543947,24545135189249)⟩,⟨powerIntervalFromScaled (107182834396379523/200000000000000000:ℚ) (4030829600076,4036051651376), powerIntervalFromScaled (145522586325497793/250000000000000000:ℚ) (4546530141104,4551639406808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27740285762754,27869826698323), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27981818286763,28113599995615)⟩,⟨powerIntervalFromScaled (176939496211259523/200000000000000000:ℚ) (8365659321400,8367786766884), powerIntervalFromScaled (234734206484647793/250000000000000000:ℚ) (9123081736808,9124274879876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65920114049/41115955200:ℚ) (28116843869003,28249882445163), powerIntervalFromScaled (12972859577/8061952000:ℚ) (28342892192125,28478041590666)⟩,⟨powerIntervalFromScaled (184470658336239523/200000000000000000:ℚ) (8889322711291,8890814112510), powerIntervalFromScaled (243845246360922793/250000000000000000:ℚ) (9643418981184,9643917920533)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (24445158543947,24545135189249), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24638693437236,24740352462778)⟩,⟨powerIntervalFromScaled (539509294017195951/1000000000000000000:ℚ) (4070277442291,4075494042901), powerIntervalFromScaled (73258475073036717/125000000000000000:ℚ) (4591853043565,4596948267659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27981818286763,28113599995615), powerIntervalFromScaled (41272021259/25697472000:ℚ) (28224489019043,28358531737090)⟩,⟨powerIntervalFromScaled (893175268298795951/1000000000000000000:ℚ) (8482685210852,8484674463817), powerIntervalFromScaled (118485716001936717/125000000000000000:ℚ) (9250011624025,9251039229608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12972859577/8061952000:ℚ) (28342892192125,28478041590666), powerIntervalFromScaled (166007634091/102789888000:ℚ) (28569924410811,28707202182790)⟩,⟨powerIntervalFromScaled (929282658834995951/1000000000000000000:ℚ) (8986766638702,8988134759355), powerIntervalFromScaled (122844096573186717/125000000000000000:ℚ) (9749765635242,9750117703522)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24638693437236,24740352462778), powerIntervalFromScaled (31254469861/20557977600:ℚ) (25028252555757,25133319157713)⟩,⟨powerIntervalFromScaled (4117113431122067/7812500000000000:ℚ) (3933436270680,3938669412457), powerIntervalFromScaled (152411221872350219/250000000000000000:ℚ) (4863383878415,4868381847070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (28224489019043,28358531737090), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28713248517785,28851874205317)⟩,⟨powerIntervalFromScaled (27674064917635143/31250000000000000:ℚ) (8377680944074,8379794300398), powerIntervalFromScaled (245375098062450219/250000000000000000:ℚ) (9731672813630,9732049986195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166007634091/102789888000:ℚ) (28569924410811,28707202182790), powerIntervalFromScaled (111476655373/68526592000:ℚ) (29026943257953,29168530624507)⟩,⟨powerIntervalFromScaled (28753550516910143/31250000000000000:ℚ) (8857898670628,8859429504418), powerIntervalFromScaled (253291508542200219/250000000000000000:ℚ) (10192077626243,10192354328944)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (25028252555757,25133319157713), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25421134546919,25529666079542)⟩,⟨powerIntervalFromScaled (533377036938090937/1000000000000000000:ℚ) (4003063219297,4008288777693), powerIntervalFromScaled (617313179476043821/1000000000000000000:ℚ) (4952745163375,4957706341565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28713248517785,28851874205317), powerIntervalFromScaled (10480418299/6424368000:ℚ) (29206571050688,29349861379845)⟩,⟨powerIntervalFromScaled (901876633140890937/1000000000000000000:ℚ) (8603325898914,8605170285719), powerIntervalFromScaled (999332709506343821/1000000000000000000:ℚ) (9990281587506,9990295428625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (111476655373/68526592000:ℚ) (29026943257953,29168530624507), powerIntervalFromScaled (42105583007/25697472000:ℚ) (29487905836621,29633873584408)⟩,⟨powerIntervalFromScaled (933246107157690937/1000000000000000000:ℚ) (9042651961791,9043948699968), powerIntervalFromScaled (1027733929962643821/1000000000000000000:ℚ) (10405932645025,10406523504320)⟩⟩])

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25421134546919,25529666079542), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25817343904014,25929398039856)⟩,⟨powerIntervalFromScaled (539396321190702219/1000000000000000000:ℚ) (4069036004730,4074252785204), powerIntervalFromScaled (624614846700061673/1000000000000000000:ℚ) (5038306541233,5043230340697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (29206571050688,29349861379845), powerIntervalFromScaled (84492998329/51394944000:ℚ) (29704463366637,29852500492198)⟩,⟨powerIntervalFromScaled (917939971567602219/1000000000000000000:ℚ) (8827434453084,8829003363560), powerIntervalFromScaled (1016925091934261673/1000000000000000000:ℚ) (10247127231227,10247484195177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42105583007/25697472000:ℚ) (29487905836621,29633873584408), powerIntervalFromScaled (339259361993/205579776000:ℚ) (29952817541367,30103236843098)⟩,⟨powerIntervalFromScaled (946073450160902219/1000000000000000000:ℚ) (9224262173570,9225323562196), powerIntervalFromScaled (1041998727024261673/1000000000000000000:ℚ) (10616677807143,10617584399996)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25817343904014,25929398039856), powerIntervalFromScaled (4694662691/3023232000:ℚ) (26216885094613,26332519823040)⟩,⟨powerIntervalFromScaled (54504646477881549/100000000000000000:ℚ) (4131269621273,4136476724040), powerIntervalFromScaled (631547821832449447/1000000000000000000:ℚ) (5119971448827,5124857640941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (29704463366637,29852500492198), powerIntervalFromScaled (14190441711/8565824000:ℚ) (30206932172289,30359798729208)⟩,⟨powerIntervalFromScaled (93375841104111549/100000000000000000:ℚ) (9049883459727,9051170925112), powerIntervalFromScaled (1034275712449249447/1000000000000000000:ℚ) (10502415646593,10503150304864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (339259361993/205579776000:ℚ) (29952817541367,30103236843098), powerIntervalFromScaled (11389135331/6852659200:ℚ) (30421683735508,30576626148126)⟩,⟨powerIntervalFromScaled (95859382851411549/100000000000000000:ℚ) (9402614145003,9403439453435), powerIntervalFromScaled (1055958454341049447/1000000000000000000:ℚ) (10824189614388,10825412939202)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (26216885094613,26332519823040), powerIntervalFromScaled (160733925557/102789888000:ℚ) (26619762560895,26739036186621)⟩,⟨powerIntervalFromScaled (550325591223378687/1000000000000000000:ℚ) (4189683531660,4194880335123), powerIntervalFromScaled (638110070974365943/1000000000000000000:ℚ) (5197647603342,5202496302971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (30206932172289,30359798729208), powerIntervalFromScaled (85792302203/51394944000:ℚ) (30713984132663,30871763233638)⟩,⟨powerIntervalFromScaled (949330298990978687/1000000000000000000:ℚ) (9270552681091,9271553263842), powerIntervalFromScaled (1051382775676065943/1000000000000000000:ℚ) (10756033766427,10757152430388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11389135331/6852659200:ℚ) (30421683735508,30576626148126), powerIntervalFromScaled (344088757867/205579776000:ℚ) (30894509751527,31054047214406)⟩,⟨powerIntervalFromScaled (970805455312878687/1000000000000000000:ℚ) (9577595785968,9578184796122), powerIntervalFromScaled (1069611173752865943/1000000000000000000:ℚ) (11028347580780,11029888067741)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (26619762560895,26739036186621), powerIntervalFromScaled (8092465981/5139494400:ℚ) (27025980719964,27148951861606)⟩,⟨powerIntervalFromScaled (555231853730558111/1000000000000000000:ℚ) (4244201607551,4249387751479), powerIntervalFromScaled (322149796278915417/500000000000000000:ℚ) (5271246941715,5276058590811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (30713984132663,30871763233638), powerIntervalFromScaled (4322097707/2569747200:ℚ) (31225625871709,31388401104780)⟩,⟨powerIntervalFromScaled (964654010907358111/1000000000000000000:ℚ) (9489324692590,9490033479439), powerIntervalFromScaled (534122258437615417/500000000000000000:ℚ) (11007857430637,11009365840354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (344088757867/205579776000:ℚ) (30894509751527,31054047214406), powerIntervalFromScaled (86625863951/51394944000:ℚ) (31371300891471,31535505724632)⟩,⟨powerIntervalFromScaled (982706572793758111/1000000000000000000:ℚ) (9749098011422,9749451006898), powerIntervalFromScaled (541477489430215417/500000000000000000:ℚ) (11229034168530,11230891690088)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (27025980719964,27148951861606), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27848456661399,27978999939165)⟩,⟨powerIntervalFromScaled (130740554527458271/250000000000000000:ℚ) (3889716471391,3894953479332), powerIntervalFromScaled (172946813733819103/250000000000000000:ℚ) (5846563414534,5851036529992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (31225625871709,31388401104780), powerIntervalFromScaled (43870629007/25697472000:ℚ) (32262704979643,32435725130558)⟩,⟨powerIntervalFromScaled (235731683321083271/250000000000000000:ℚ) (9179606062216,9180725796566), powerIntervalFromScaled (284364943518644103/250000000000000000:ℚ) (12060394744416,12063619228498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86625863951/51394944000:ℚ) (31371300891471,31535505724632), powerIntervalFromScaled (10333319167/6046464000:ℚ) (32336799601419,32510557649018)⟩,⟨powerIntervalFromScaled (239373558815133271/250000000000000000:ℚ) (9386907665806,9387753959177), powerIntervalFromScaled (286235756480144103/250000000000000000:ℚ) (12175977019006,12179398167603)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27848456661399,27978999939165), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (264732833069837231/500000000000000000:ℚ) (3960375299275,3965605713583), powerIntervalFromScaled (702968210788075177/1000000000000000000:ℚ) (5984712680764,5989092185536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (32262704979643,32435725130558), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (485445248982037231/500000000000000000:ℚ) (9578817912973,9579405256650), powerIntervalFromScaled (1170880747582475177/1000000000000000000:ℚ) (12579251077918,12583370588694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10333319167/6046464000:ℚ) (32336799601419,32510557649018), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (489149980070837231/500000000000000000:ℚ) (9685484875000,9685925917322), powerIntervalFromScaled (1170880747582475177/1000000000000000000:ℚ) (12579251077918,12583370588694)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T18Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T18Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T18Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T18Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T18Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T18Pack4Fast.wy smallRowParametersB9T18Pack4Fast.wz smallRowParametersB9T18Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6740032273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3295048273129/8000000000000:ℚ)):ℝ)*|v|^p+(((144383/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6673413273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4105461273129/8000000000000:ℚ)):ℝ)*|v|^p+(((57927/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(649651937/803046000:ℚ),(2414697937/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7044103273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4208263273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-2377/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB9T16Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB9T17Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB9T18Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
