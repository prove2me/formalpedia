-- Prove2me | solution 1 for Hlawka310.small_row_band_5_packet_13_14_15
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T14:04:34.070499+00:00
-- url     : https://prove2.me/submissions/bf822200-2954-4d8a-a110-631655bc4e6d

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

def smallRowParametersB5T13Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(7127025273129/8000000000000:ℚ),(3206177273129/8000000000000:ℚ),(23757/200000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (994636483669,1005321169876), powerIntervalFromScaled (44982853/535364000:ℚ) (47500624387,48691745128)⟩,⟨powerIntervalFromScaled (2375031219237231/500000000000000000:ℚ) (3945430068,3991141737), powerIntervalFromScaled (155608043825649853/250000000000000000:ℚ) (4992532351128,4997631987670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (3978399/2141456000:ℚ) (12619385,13438422)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (140986125754924853/250000000000000000:ℚ) (4320483518888,4325815769846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (12240313/401523000:ℚ) (5316396053,5505243163)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (140986125754924853/250000000000000000:ℚ) (4320483518888,4325815769846)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/535364000:ℚ) (47500624387,48691745128), powerIntervalFromScaled (18788821/107072800:ℚ) (233085897133,237177667451)⟩,⟨powerIntervalFromScaled (496437033316694543/1000000000000000000:ℚ) (3584310684228,3589719774144), powerIntervalFromScaled (440115734477163229/500000000000000000:ℚ) (8295221801788,8297500806746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/2141456000:ℚ) (12619385,13438422), powerIntervalFromScaled (747574441/3212184000:ℚ) (428948057345,435247379465)⟩,⟨powerIntervalFromScaled (476630062115294543/1000000000000000000:ℚ) (3376745854301,3382138221862), powerIntervalFromScaled (437680516251513229/500000000000000000:ℚ) (8228061701686,8230420589001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (5316396053,5505243163), powerIntervalFromScaled (232871063/803046000:ℚ) (689811167926,698403601442)⟩,⟨powerIntervalFromScaled (450314439917594543/1000000000000000000:ℚ) (3107137451286,3112479900287), powerIntervalFromScaled (437415327418113229/500000000000000000:ℚ) (8220758615149,8223126140593)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB5T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (233085897133,237177667451), powerIntervalFromScaled (257351689/1070728000:ℚ) (459866087703,466469127091)⟩,⟨powerIntervalFromScaled (826960303745281199/1000000000000000000:ℚ) (7570166580043,7573264373349), powerIntervalFromScaled (228819176456761877/250000000000000000:ℚ) (8783544568900,8785219140845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (428948057345,435247379465), powerIntervalFromScaled (7463809213/25697472000:ℚ) (692199811469,700810782878)⟩,⟨powerIntervalFromScaled (803526138166581199/1000000000000000000:ℚ) (7257949901766,7261369407187), powerIntervalFromScaled (223922622451461877/250000000000000000:ℚ) (8509535468396,8511554255418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (689811167926,698403601442), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1066896923244,1078007781410)⟩,⟨powerIntervalFromScaled (765806438313381199/1000000000000000000:ℚ) (6764269150569,6768156748234), powerIntervalFromScaled (217401044686936877/250000000000000000:ℚ) (8148902372078,8151354380266)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/1070728000:ℚ) (459866087703,466469127091), powerIntervalFromScaled (584166857/2141456000:ℚ) (604488380373,612392241036)⟩,⟨powerIntervalFromScaled (218944075959324551/250000000000000000:ℚ) (8233781257262,8236133372812), powerIntervalFromScaled (184114158079447413/200000000000000000:ℚ) (8858080136956,8859658888547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (692199811469,700810782878), powerIntervalFromScaled (16410832111/51394944000:ℚ) (849364379148,859116265303)⟩,⟨powerIntervalFromScaled (212775975352649551/250000000000000000:ℚ) (7896167275893,7898908984535), powerIntervalFromScaled (179467483604127413/200000000000000000:ℚ) (8532469492352,8534459960201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1066896923244,1078007781410), powerIntervalFromScaled (497627963/1284873600:ℚ) (1288771253940,1301054223557)⟩,⟨powerIntervalFromScaled (201727526396299551/250000000000000000:ℚ) (7302776630112,7306151138388), powerIntervalFromScaled (171973541368627413/200000000000000000:ℚ) (8015575825078,8018182117432)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (584166857/2141456000:ℚ) (604488380373,612392241036), powerIntervalFromScaled (5106487/16730125:ℚ) (770523301413,779721565921)⟩,⟨powerIntervalFromScaled (443563612415837971/500000000000000000:ℚ) (8390605573377,8392769755541), powerIntervalFromScaled (46584593279091061/50000000000000000:ℚ) (9015303504360,9016677125339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16410832111/51394944000:ℚ) (849364379148,859116265303), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1023911446719,1034771638126)⟩,⟨powerIntervalFromScaled (430811108805587971/500000000000000000:ℚ) (8039549641645,8042128430246), powerIntervalFromScaled (45360213285216061/50000000000000000:ℚ) (8670278135014,8672096538337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1288771253940,1301054223557), powerIntervalFromScaled (674132563/1606092000:ℚ) (1533295126766,1546664104888)⟩,⟨powerIntervalFromScaled (405216485467487971/500000000000000000:ℚ) (7349536294109,7352863434483), powerIntervalFromScaled (43163178911256061/50000000000000000:ℚ) (8061997929624,8064550869472)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB5T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (23/64:ℚ) (1096436240891,1107714659929)⟩ ![
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (770523301413,779721565921), powerIntervalFromScaled (1376724151/4282912000:ℚ) (861693475436,871528767217)⟩,⟨powerIntervalFromScaled (903651778279006601/1000000000000000000:ℚ) (8620580395552,8622461223639), powerIntervalFromScaled (926993651409662821/1000000000000000000:ℚ) (8948775745824,8950236661405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1023911446719,1034771638126), powerIntervalFromScaled (37271305277/102789888000:ℚ) (1117779891908,1129177070451)⟩,⟨powerIntervalFromScaled (877886947955606601/1000000000000000000:ℚ) (8262870772074,8265188356417), powerIntervalFromScaled (901654836879062821/1000000000000000000:ℚ) (8592683911172,8594599595579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1533295126766,1546664104888), powerIntervalFromScaled (5601450941/12848736000:ℚ) (1664143153238,1678016709683)⟩,⟨powerIntervalFromScaled (823002984032406601/1000000000000000000:ℚ) (7517150207948,7520303984491), powerIntervalFromScaled (850716468874362821/1000000000000000000:ℚ) (7890901577741,7893649197256)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1096436240891,1107714659929), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (1376724151/4282912000:ℚ) (861693475436,871528767217), powerIntervalFromScaled (144618763/428291200:ℚ) (958359961181,968821585404)⟩,⟨powerIntervalFromScaled (905891966974066599/1000000000000000000:ℚ) (8651909089580,8653750614894), powerIntervalFromScaled (929196286435819341/1000000000000000000:ℚ) (8979946069771,8981366175172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37271305277/102789888000:ℚ) (1117779891908,1129177070451), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1216083591857,1228003795647)⟩,⟨powerIntervalFromScaled (879973745949766599/1000000000000000000:ℚ) (8291663630772,8293946888013), powerIntervalFromScaled (903587644788619341/1000000000000000000:ℚ) (8619684029911,8621565980059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5601450941/12848736000:ℚ) (1664143153238,1678016709683), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1800762167913,1815111545892)⟩,⟨powerIntervalFromScaled (821262970925266599/1000000000000000000:ℚ) (7493876650862,7497054830219), powerIntervalFromScaled (848951318655619341/1000000000000000000:ℚ) (7866925073658,7869699542108)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/428291200:ℚ) (958359961181,968821585404), powerIntervalFromScaled (1515651109/4282912000:ℚ) (1060566232454,1071640688010)⟩,⟨powerIntervalFromScaled (906995693022531053/1000000000000000000:ℚ) (8667357789459,8669179872582), powerIntervalFromScaled (232566954072178721/250000000000000000:ℚ) (8995122130717,8996522309133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1216083591857,1228003795647), powerIntervalFromScaled (13412577549/34263296000:ℚ) (1318850331909,1331277775467)⟩,⟨powerIntervalFromScaled (881031984276831053/1000000000000000000:ℚ) (8306276952877,8308542731804), powerIntervalFromScaled (226123863305278721/250000000000000000:ℚ) (8632374824338,8634240875548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1800762167913,1815111545892), powerIntervalFromScaled (1203646363/2569747200:ℚ) (1943186003948,1957980168349)⟩,⟨powerIntervalFromScaled (818361744988631053/1000000000000000000:ℚ) (7455122272068,7458340850563), powerIntervalFromScaled (211506898903878721/250000000000000000:ℚ) (7827262365402,7830081012551)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (1515651109/4282912000:ℚ) (1060566232454,1071640688010), powerIntervalFromScaled (396278647/1070728000:ℚ) (1168354041823,1180025113641)⟩,⟨powerIntervalFromScaled (453481466783505499/500000000000000000:ℚ) (8666899133943,8668721794867), powerIntervalFromScaled (37208328274103221/40000000000000000:ℚ) (8994277669509,8995678957737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13412577549/34263296000:ℚ) (1318850331909,1331277775467), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1426107017662,1439024140029)⟩,⟨powerIntervalFromScaled (440531515464105499/500000000000000000:ℚ) (8306705802616,8308971068046), powerIntervalFromScaled (36175191876283221/40000000000000000:ℚ) (8630757666434,8632625745132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1203646363/2569747200:ℚ) (1943186003948,1957980168349), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2091447489636,2106653183696)⟩,⟨powerIntervalFromScaled (407150063280755499/500000000000000000:ℚ) (7400974740447,7404249268842), powerIntervalFromScaled (33677849188127221/40000000000000000:ℚ) (7772001833339,7774881540720)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB5T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (19/64:ℚ) (725703193546,734570186553)⟩ ![
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1168354041823,1180025113641), powerIntervalFromScaled (1654578067/4282912000:ℚ) (1281763563245,1294012407667)⟩,⟨powerIntervalFromScaled (113224246016532743/125000000000000000:ℚ) (8650537836395,8652381085476), powerIntervalFromScaled (464508886192355563/500000000000000000:ℚ) (8977418568643,8978841989135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1426107017662,1439024140029), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1537879733794,1551267243712)⟩,⟨powerIntervalFromScaled (110008560565970243/125000000000000000:ℚ) (8292971552605,8295253247041), powerIntervalFromScaled (451621237400405563/500000000000000000:ℚ) (8614860248745,8616748234900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2091447489636,2106653183696), powerIntervalFromScaled (6435012689/12848736000:ℚ) (2245578511563,2261160310298)⟩,⟨powerIntervalFromScaled (101134897233645243/125000000000000000:ℚ) (7331555932577,7334901339036), powerIntervalFromScaled (418354213801705563/500000000000000000:ℚ) (7701265874789,7704222899665)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (725703193546,734570186553), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654578067/4282912000:ℚ) (1281763563245,1294012407667), powerIntervalFromScaled (862020773/2141456000:ℚ) (1400833517240,1413638741242)⟩,⟨powerIntervalFromScaled (903489380508404743/1000000000000000000:ℚ) (8618310690607,8620194359621), powerIntervalFromScaled (463348588923587381/500000000000000000:ℚ) (8944582863960,8946049256982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1537879733794,1551267243712), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1654193797020,1668030715468)⟩,⟨powerIntervalFromScaled (878050183085804743/1000000000000000000:ℚ) (8265121882871,8267436788721), powerIntervalFromScaled (450542780396137381/500000000000000000:ℚ) (8584736608102,8586662198255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6435012689/12848736000:ℚ) (2245578511563,2261160310298), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2405610071844,2421530432517)⟩,⟨powerIntervalFromScaled (802700211380904743/1000000000000000000:ℚ) (7247022327757,7250452740764), powerIntervalFromScaled (415157841507687381/500000000000000000:ℚ) (7615211290142,7618261089491)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1400833517240,1413638741242), powerIntervalFromScaled (232871063/535364000:ℚ) (1656102988242,1669946958697)⟩,⟨powerIntervalFromScaled (7095594158479087/8000000000000000:ℚ) (8388139707338,8390306878027), powerIntervalFromScaled (232786685658745163/250000000000000000:ℚ) (9007576422687,9008960219869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1654193797020,1668030715468), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1900543674528,1915209920298)⟩,⟨powerIntervalFromScaled (6899383789198287/8000000000000000:ℚ) (8050498806299,8053064998636), powerIntervalFromScaled (226452678664245163/250000000000000000:ℚ) (8650772158004,8652615112548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2405610071844,2421530432517), powerIntervalFromScaled (882523/1606092:ℚ) (2743494701221,2759971322826)⟩,⟨powerIntervalFromScaled (6223574667175887/8000000000000000:ℚ) (6921957822620,6925701477806), powerIntervalFromScaled (207667271793645163/250000000000000000:ℚ) (7619960544712,7623005261019)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB5T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB5T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB5T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1656102988242,1669946958697), powerIntervalFromScaled (1000947731/2141456000:ℚ) (1934447051298,1949215357708)⟩,⟨powerIntervalFromScaled (218880101919028061/250000000000000000:ℚ) (8230256635762,8232612925038), powerIntervalFromScaled (459883169147750999/500000000000000000:ℚ) (8846741354656,8848334742556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1900543674528,1915209920298), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2165345536360,2180737902593)⟩,⟨powerIntervalFromScaled (213092038296903061/250000000000000000:ℚ) (7913357810614,7916080186596), powerIntervalFromScaled (447661134833450999/500000000000000000:ℚ) (8504410561318,8506435664234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2743494701221,2759971322826), powerIntervalFromScaled (3738482437/6424368000:ℚ) (3105333572319,3122192018857)⟩,⟨powerIntervalFromScaled (189555685390303061/250000000000000000:ℚ) (6666353568559,6670327837504), powerIntervalFromScaled (405513583498800999/500000000000000000:ℚ) (7357432504945,7360751603213)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (1000947731/2141456000:ℚ) (1934447051298,1949215357708), powerIntervalFromScaled (107041121/214145600:ℚ) (2236132971338,2251693169084)⟩,⟨powerIntervalFromScaled (429779659526792959/500000000000000000:ℚ) (8011364331631,8013975444723), powerIntervalFromScaled (112989411277308599/125000000000000000:ℚ) (8624263696796,8626139912731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2165345536360,2180737902593), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2448778625851,2464781713557)⟩,⟨powerIntervalFromScaled (419125232303142959/500000000000000000:ℚ) (7722069590022,7725003974150), powerIntervalFromScaled (110103180214033599/125000000000000000:ℚ) (8303424143767,8305693337773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3738482437/6424368000:ℚ) (3105333572319,3122192018857), powerIntervalFromScaled (1973436437/3212184000:ℚ) (3491347625750,3508398086146)⟩,⟨powerIntervalFromScaled (366944413673692959/500000000000000000:ℚ) (6355251328427,6359486805266), powerIntervalFromScaled (98353329764546099/125000000000000000:ℚ) (7038023423449,7041657753760)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2236132971338,2251693169084), powerIntervalFromScaled (151167271/267682000:ℚ) (2910525345186,2927204064306)⟩,⟨powerIntervalFromScaled (402063799221479441/500000000000000000:ℚ) (7265910919373,7269322463125), powerIntervalFromScaled (713154756082853/800000000000000:ℚ) (8450484469880,8452575755531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2448778625851,2464781713557), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3072213194696,3089045181307)⟩,⟨powerIntervalFromScaled (393971743371429441/500000000000000000:ℚ) (7052664781548,7056285120228), powerIntervalFromScaled (696143103721813/800000000000000:ℚ) (8156793847459,8159236622809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1973436437/3212184000:ℚ) (3491347625750,3508398086146), powerIntervalFromScaled (1090913437/1606092000:ℚ) (4336735389061,4353541866291)⟩,⟨powerIntervalFromScaled (330746909122229441/500000000000000000:ℚ) (5458199599809,5463058838003), powerIntervalFromScaled (612737583729893/800000000000000:ℚ) (6765764444710,6769650702585)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2910525345186,2927204064306), powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918)⟩,⟨powerIntervalFromScaled (658161222245083307/1000000000000000000:ℚ) (5417958596619,5422840987078), powerIntervalFromScaled (418318732740812769/500000000000000000:ℚ) (7700308949364,7703267013681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3072213194696,3089045181307), powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918)⟩,⟨powerIntervalFromScaled (658161222245083307/1000000000000000000:ℚ) (5417958596619,5422840987078), powerIntervalFromScaled (410234340265312769/500000000000000000:ℚ) (7483260233256,7486449508925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/1606092000:ℚ) (4336735389061,4353541866291), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (480816956657683307/1000000000000000000:ℚ) (3420293630629,3425691023781), powerIntervalFromScaled (347008230547062769/500000000000000000:ℚ) (5855827431336,5860434964813)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB5T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB5T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T13Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918), powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (926804539428818801/1000000000000000000:ℚ) (8946101154713,8947565564623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (926804539428818801/1000000000000000000:ℚ) (8946101154713,8947565564623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (749140894977918801/1000000000000000000:ℚ) (6549693088594,6553767861368)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB5T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181), powerIntervalFromScaled (89889427/66920500:ℚ) (18859113966083,18914844675802)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (255733381010863229/500000000000000000:ℚ) (3744412238993,3749822099555)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16764766900527,16805104937425)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (150246394092013229/500000000000000000:ℚ) (1717774578452,1722227658585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22485821832821,22570727118522)⟩,⟨powerIntervalFromScaled (30199277692641787/100000000000000000:ℚ) (1730352116312,1734819200865), powerIntervalFromScaled (438527503146863229/500000000000000000:ℚ) (8251400820187,8253732038115)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (89889427/66920500:ℚ) (18859113966083,18914844675802), powerIntervalFromScaled (157715779/107072800:ℚ) (22994362255048,23083588770954)⟩,⟨powerIntervalFromScaled (150686196670094543/1000000000000000000:ℚ) (624859047890,627410713575), powerIntervalFromScaled (772076211384180397/1000000000000000000:ℚ) (6845561689427,6849375747314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16764766900527,16805104937425), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20208274944144,20274507266056)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (491168060894380397/1000000000000000000:ℚ) (3528712044032,3534118430795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22485821832821,22570727118522), powerIntervalFromScaled (79676453/50190375:ℚ) (27010059188801,27135175289079)⟩,⟨powerIntervalFromScaled (513356983343894543/1000000000000000000:ℚ) (3764704191898,3770113422599), powerIntervalFromScaled (1177234863196680397/1000000000000000000:ℚ) (12696093517863,12700555112685)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB5T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22994362255048,23083588770954), powerIntervalFromScaled (1646621269/1070728000:ℚ) (25227040596934,25335848399057)⟩,⟨powerIntervalFromScaled (225061939118999/500000000000000:ℚ) (3105211215209,3110553187241), powerIntervalFromScaled (200026224555174853/250000000000000000:ℚ) (7212718607547,7216183104185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20208274944144,20274507266056), powerIntervalFromScaled (37128082913/25697472000:ℚ) (22059520395124,22140844779295)⟩,⟨powerIntervalFromScaled (85757573573799/500000000000000:ℚ) (755377594568,758250818483), powerIntervalFromScaled (120151134061124853/250000000000000000:ℚ) (3418079988898,3423477146336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (27010059188801,27135175289079), powerIntervalFromScaled (5307683429/3212184000:ℚ) (29439124107261,29587340545516)⟩,⟨powerIntervalFromScaled (425846785806649/500000000000000:ℚ) (7904183779564,7906916479589), powerIntervalFromScaled (306313528216649853/250000000000000000:ℚ) (13460823123394,13466712746580)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (1646621269/1070728000:ℚ) (25227040596934,25335848399057), powerIntervalFromScaled (429021187/267682000:ℚ) (27570718180465,27701078293554)⟩,⟨powerIntervalFromScaled (109749553299277127/200000000000000000:ℚ) (4150981483526,4156349016317), powerIntervalFromScaled (461146149808969913/500000000000000000:ℚ) (8882360357630,8883907696244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (22059520395124,22140844779295), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23997807552675,24095714350581)⟩,⟨powerIntervalFromScaled (46399149263077127/200000000000000000:ℚ) (1175856843139,1179561999750), powerIntervalFromScaled (280877952660319913/500000000000000000:ℚ) (4295939730097,4301277704098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (29439124107261,29587340545516), powerIntervalFromScaled (2758036933/1606092000:ℚ) (31980390772074,32153781982769)⟩,⟨powerIntervalFromScaled (193991223505817127/200000000000000000:ℚ) (9562914354446,9563542521990), powerIntervalFromScaled (683781334269719913/500000000000000000:ℚ) (15808321969494,15818981203897)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB5T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (27570718180465,27701078293554), powerIntervalFromScaled (140065319/85658240:ℚ) (28784398332146,28926292317538)⟩,⟨powerIntervalFromScaled (358398781704284473/500000000000000000:ℚ) (6139586012425,6143989502353), powerIntervalFromScaled (919802215586272417/1000000000000000000:ℚ) (8847246948169,8848839683894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23997807552675,24095714350581), powerIntervalFromScaled (78705806881/51394944000:ℚ) (24999752756643,25106523341222)⟩,⟨powerIntervalFromScaled (179753250314784473/500000000000000000:ℚ) (2233874257303,2238800665095), powerIntervalFromScaled (537825317954672417/1000000000000000000:ℚ) (4030492336077,4035878787120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (31980390772074,32153781982769), powerIntervalFromScaled (11240538169/6424368000:ℚ) (33293303754552,33480077918822)⟩,⟨powerIntervalFromScaled (578882411284734473/500000000000000000:ℚ) (12390082995936,12393991965111), powerIntervalFromScaled (1375180775714672417/1000000000000000000:ℚ) (15937318504264,15948255489014)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (140065319/85658240:ℚ) (28784398332146,28926292317538), powerIntervalFromScaled (1785548227/1070728000:ℚ) (30026085281556,30180027976100)⟩,⟨powerIntervalFromScaled (769164696734692653/1000000000000000000:ℚ) (6807773272484,6811621692303), powerIntervalFromScaled (30582076548581061/31250000000000000:ℚ) (9688415141938,9688865886383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (24999752756643,25106523341222), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26023649464128,26139672708302)⟩,⟨powerIntervalFromScaled (390700139184392653/1000000000000000000:ℚ) (2523500319470,2528612344928), powerIntervalFromScaled (17955966336712311/31250000000000000:ℚ) (4440507450756,4445808785774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (33293303754552,33480077918822), powerIntervalFromScaled (5724464303/3212184000:ℚ) (34634509344144,34835206062052)⟩,⟨powerIntervalFromScaled (1220055238975292653/1000000000000000000:ℚ) (13377347251282,13383077812277), powerIntervalFromScaled (45129508067181061/31250000000000000:ℚ) (17120023792257,17133577601494)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (30026085281556,30180027976100), powerIntervalFromScaled (3640559933/2141456000:ℚ) (31295861676614,31462375056351)⟩,⟨powerIntervalFromScaled (821635909175257883/1000000000000000000:ℚ) (7498862959754,7502035919783), powerIntervalFromScaled (1037595665304323361/1000000000000000000:ℚ) (10554765479612,10555604307167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26023649464128,26139672708302), powerIntervalFromScaled (81672234251/51394944000:ℚ) (27069559238422,27195229288843)⟩,⟨powerIntervalFromScaled (421392327432457883/1000000000000000000:ℚ) (2819176475937,2824427499057), powerIntervalFromScaled (610881088553523361/1000000000000000000:ℚ) (4857375168537,4862532882763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (34634509344144,34835206062052), powerIntervalFromScaled (11657319043/6424368000:ℚ) (36004085609951,36219251282127)⟩,⟨powerIntervalFromScaled (1282478315434057883/1000000000000000000:ℚ) (14390410838588,14398122321550), powerIntervalFromScaled (1513283287881923361/1000000000000000000:ℚ) (18332286735814,18348647887009)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/2141456000:ℚ) (31295861676614,31462375056351), powerIntervalFromScaled (927505853/535364000:ℚ) (32593808809706,32773421889963)⟩,⟨powerIntervalFromScaled (437103083830587231/500000000000000000:ℚ) (8212162318197,8214539999183), powerIntervalFromScaled (548351960229322269/500000000000000000:ℚ) (11445882981197,11448158316766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (27069559238422,27195229288843), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (225787961920987231/500000000000000000:ℚ) (3119898345406,3125243909933), powerIntervalFromScaled (323343810193672269/500000000000000000:ℚ) (5280140750598,5285099086379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (36004085609951,36219251282127), powerIntervalFromScaled (296642737/160609200:ℚ) (37402109422315,37632297160741)⟩,⟨powerIntervalFromScaled (672514280497437231/500000000000000000:ℚ) (15428703251902,15438554162159), powerIntervalFromScaled (791295723768222269/500000000000000000:ℚ) (19573531607367,19592889789213)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB5T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB5T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB5T13Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T13Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T13Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (994636483669,1005321169876), powerIntervalFromScaled (221487453/428291200:ℚ) (2406564755801,2422486984624)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (105609102487024853/250000000000000000:ℚ) (2829416302897,2834671293753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1401547611763,1414356026348)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (120117697441299853/250000000000000000:ℚ) (3416686444854,3422083452823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (461763727/1070728000:ℚ) (1625697787187,1639428225970)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (120117697441299853/250000000000000000:ℚ) (3416686444854,3422083452823)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2406564755801,2422486984624), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3364844316718,3381854761116)⟩,⟨powerIntervalFromScaled (181969323950194543/1000000000000000000:ℚ) (823780086335,826808146687), powerIntervalFromScaled (478440858708680397/1000000000000000000:ℚ) (3395558158353,3400952797591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1401547611763,1414356026348), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2136775328574,2152096934480)⟩,⟨powerIntervalFromScaled (304945106613794543/1000000000000000000:ℚ) (1755192564563,1759686913384), powerIntervalFromScaled (578942573112480397/1000000000000000000:ℚ) (4489866085470,4495153315942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1625697787187,1639428225970), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2562400244070,2578604359384)⟩,⟨powerIntervalFromScaled (262294364123394543/1000000000000000000:ℚ) (1407531886952,1411593901663), powerIntervalFromScaled (556527555570080397/1000000000000000000:ℚ) (4237487018766,4242837790696)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3364844316718,3381854761116), powerIntervalFromScaled (5545143123/8565824000:ℚ) (3909040810384,3926076597090)⟩,⟨powerIntervalFromScaled (32456475416741787/100000000000000000:ℚ) (1923090229680,1927755647466), powerIntervalFromScaled (465777965488095433/1000000000000000000:ℚ) (3264702130224,3270077746921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2136775328574,2152096934480), powerIntervalFromScaled (13692872393/25697472000:ℚ) (2567231212106,2583443349378)⟩,⟨powerIntervalFromScaled (45882807893861787/100000000000000000:ℚ) (3193580654354,3198942717222), powerIntervalFromScaled (588584864302495433/1000000000000000000:ℚ) (4599848735051,4605101682531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2562400244070,2578604359384), powerIntervalFromScaled (499341369/856582400:ℚ) (3117147446973,3134014934702)⟩,⟨powerIntervalFromScaled (40377092040621787/100000000000000000:ℚ) (2648146651377,2653323160516), powerIntervalFromScaled (546022372752895433/1000000000000000000:ℚ) (4120811364301,4126184122418)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (5545143123/8565824000:ℚ) (3909040810384,3926076597090), powerIntervalFromScaled (739617643/1070728000:ℚ) (4497267304274,4513936241841)⟩,⟨powerIntervalFromScaled (174495491172179061/500000000000000000:ℚ) (2138797410344,2143651169035), powerIntervalFromScaled (242229106701563229/500000000000000000:ℚ) (3458309959967,3463711073701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/25697472000:ℚ) (2567231212106,2583443349378), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3040365870688,3057170854360)⟩,⟨powerIntervalFromScaled (247333760546229061/500000000000000000:ℚ) (3565607878816,3571016201889), powerIntervalFromScaled (309319586615463229/500000000000000000:ℚ) (4948021341099,4953140705089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3117147446973,3134014934702), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3730645791026,3747714491036)⟩,⟨powerIntervalFromScaled (212806578712429061/500000000000000000:ℚ) (2860644587983,2865911343560), powerIntervalFromScaled (281823774872113229/500000000000000000:ℚ) (4317150766807,4322483806932)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4497267304274,4513936241841), powerIntervalFromScaled (12205680309/17131648000:ℚ) (4808036459270,4824364619079)⟩,⟨powerIntervalFromScaled (391170754546481199/1000000000000000000:ℚ) (2527955031202,2533069514634), powerIntervalFromScaled (458469146955541439/1000000000000000000:ℚ) (3189921058507,3195282361409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3040365870688,3057170854360), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3293107393505,3310085410189)⟩,⟨powerIntervalFromScaled (542598675435481199/1000000000000000000:ℚ) (4083010189877,4088389036573), powerIntervalFromScaled (604159290314141439/1000000000000000000:ℚ) (4779268595999,4784457363608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3730645791026,3747714491036), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4059674942352,4076653517633)⟩,⟨powerIntervalFromScaled (465941864691081199/1000000000000000000:ℚ) (3266385382051,3271761291742), powerIntervalFromScaled (535131298280341439/1000000000000000000:ℚ) (4000947400090,4006337687941)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (12205680309/17131648000:ℚ) (4808036459270,4824364619079), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5129983641019,5145860821935)⟩,⟨powerIntervalFromScaled (391940403220239571/1000000000000000000:ℚ) (2535245680213,2540364161505), powerIntervalFromScaled (114445412403336877/250000000000000000:ℚ) (3182915199084,3188275029897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3293107393505,3310085410189), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3556717884004,3573780654388)⟩,⟨powerIntervalFromScaled (549148419974939571/1000000000000000000:ℚ) (4155422606182,4160789342526), powerIntervalFromScaled (152318639047461877/250000000000000000:ℚ) (4838670900308,4843836220073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4059674942352,4076653517633), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4403683155063,4420435557260)⟩,⟨powerIntervalFromScaled (464482929687739571/1000000000000000000:ℚ) (3251411748739,3256785007195), powerIntervalFromScaled (133154450326286877/250000000000000000:ℚ) (3973444537160,3978838108535)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (27/64:ℚ) (1550233033006,1563670161470)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5129983641019,5145860821935), powerIntervalFromScaled (25526754681/34263296000:ℚ) (5295165857359,5310775011682)⟩,⟨powerIntervalFromScaled (101484506693174551/250000000000000000:ℚ) (2668996386319,2674182828203), powerIntervalFromScaled (219936703499523193/500000000000000000:ℚ) (3002158500442,3007472365721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3556717884004,3573780654388), powerIntervalFromScaled (3812355067/6046464000:ℚ) (3692618497368,3709689169854)⟩,⟨powerIntervalFromScaled (141511652738874551/250000000000000000:ℚ) (4344099127989,4349425678922), powerIntervalFromScaled (298599991350273193/500000000000000000:ℚ) (4698826989240,4704045777896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4403683155063,4420435557260), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4581332813646,4597919090347)⟩,⟨powerIntervalFromScaled (119305904726549551/250000000000000000:ℚ) (3382908639716,3388301768390), powerIntervalFromScaled (256251727797323193/500000000000000000:ℚ) (3755537067694,3760946602900)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1550233033006,1563670161470), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (25526754681/34263296000:ℚ) (5295165857359,5310775011682), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5463162651218,5478474784810)⟩,⟨powerIntervalFromScaled (40350900108018957/100000000000000000:ℚ) (2645630243106,2650805537149), powerIntervalFromScaled (87408162686327413/200000000000000000:ℚ) (2973876466206,2979181715744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3812355067/6046464000:ℚ) (3692618497368,3709689169854), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3831259529104,3848314403476)⟩,⟨powerIntervalFromScaled (56652503921358957/100000000000000000:ℚ) (4349479617550,4354804843389), powerIntervalFromScaled (119459109886147413/200000000000000000:ℚ) (4699928692541,4705147083624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4581332813646,4597919090347), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4762760969430,4779144704825)⟩,⟨powerIntervalFromScaled (47344200907868957/100000000000000000:ℚ) (3343706033178,3349094037616), powerIntervalFromScaled (101684823560587413/200000000000000000:ℚ) (3711821994118,3717232527679)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (25/64:ℚ) (1312809391618,1325208078172)⟩ ![
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5463162651218,5478474784810), powerIntervalFromScaled (26270350723/34263296000:ℚ) (5633980542123,5648966189977)⟩,⟨powerIntervalFromScaled (200101381213037971/500000000000000000:ℚ) (2613930725526,2619090410322), powerIntervalFromScaled (216664766297414879/500000000000000000:ℚ) (2936950061688,2942243466309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3831259529104,3848314403476), powerIntervalFromScaled (13408164853/20557977600:ℚ) (3972648471646,3989663318076)⟩,⟨powerIntervalFromScaled (283066524808087971/500000000000000000:ℚ) (4345071076095,4350397388383), powerIntervalFromScaled (298259922403114879/500000000000000000:ℚ) (4690988656948,4696210263266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4762760969430,4779144704825), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4947978508755,4964122507372)⟩,⟨powerIntervalFromScaled (234343565343287971/500000000000000000:ℚ) (3294620282122,3300000916943), powerIntervalFromScaled (251684850386814879/500000000000000000:ℚ) (3657883707459,3663294429069)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1312809391618,1325208078172), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (26270350723/34263296000:ℚ) (5633980542123,5648966189977), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5807625971448,5822255202473)⟩,⟨powerIntervalFromScaled (99005522496330433/250000000000000000:ℚ) (2574021445414,2579160673661), powerIntervalFromScaled (21437132470341061/50000000000000000:ℚ) (2891514530845,2896792423488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (3972648471646,3989663318076), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4116792711685,4133742777040)⟩,⟨powerIntervalFromScaled (141218333132155433/250000000000000000:ℚ) (4330913183667,4336242940574), powerIntervalFromScaled (29743792822726061/50000000000000000:ℚ) (4672059479551,4677287810973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4947978508755,4964122507372), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5136996156198,5152862452714)⟩,⟨powerIntervalFromScaled (115740341240305433/250000000000000000:ℚ) (3235818609221,3241188999001), powerIntervalFromScaled (24867142637181061/50000000000000000:ℚ) (3593896727546,3599306154857)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (23/64:ℚ) (1096436240891,1107714659929)⟩ ![
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5807625971448,5822255202473), powerIntervalFromScaled (5402789353/6852659200:ℚ) (5984105304432,5998347726132)⟩,⟨powerIntervalFromScaled (390969882387506601/1000000000000000000:ℚ) (2526053327134,2531166762677), powerIntervalFromScaled (423283384406162821/1000000000000000000:ℚ) (2837731648352,2842989821146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4116792711685,4133742777040), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4263699533380,4280559547362)⟩,⟨powerIntervalFromScaled (562748700264506601/1000000000000000000:ℚ) (4307067819002,4312403223652), powerIntervalFromScaled (592366710382462821/1000000000000000000:ℚ) (4643215610000,4648453972175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5136996156198,5152862452714), powerIntervalFromScaled (38405957321/51394944000:ℚ) (5329824479740,5345374348505)⟩,⟨powerIntervalFromScaled (456267220150206601/1000000000000000000:ℚ) (3167499849314,3172856361132), powerIntervalFromScaled (490346365931162821/1000000000000000000:ℚ) (3520066351789,3525472203039)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1096436240891,1107714659929), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (5402789353/6852659200:ℚ) (5984105304432,5998347726132), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6163424832129,6177249595159)⟩,⟨powerIntervalFromScaled (385049165998566599/1000000000000000000:ℚ) (2470205124038,2475286840205), powerIntervalFromScaled (416955103536219341/1000000000000000000:ℚ) (2775790211940,2781023814610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4263699533380,4280559547362), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4413376121427,4430120302545)⟩,⟨powerIntervalFromScaled (559762095259966599/1000000000000000000:ℚ) (4273619042680,4278962042483), powerIntervalFromScaled (588995680641419341/1000000000000000000:ℚ) (4604553357127,4609804751279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38405957321/51394944000:ℚ) (5329824479740,5345374348505), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5526473895694,5541667859981)⟩,⟨powerIntervalFromScaled (448607339516366599/1000000000000000000:ℚ) (3089895260531,3095233377473), powerIntervalFromScaled (482383186005419341/1000000000000000000:ℚ) (3436629405856,3442028473459)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658)⟩ ![
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6163424832129,6177249595159), powerIntervalFromScaled (27757542807/34263296000:ℚ) (6345590773270,6358966575899)⟩,⟨powerIntervalFromScaled (378263104233631053/1000000000000000000:ℚ) (2406684108705,2411727488080), powerIntervalFromScaled (102440332298478721/250000000000000000:ℚ) (2705906689879,2711110129605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4413376121427,4430120302545), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4565829563988,4582431625359)⟩,⟨powerIntervalFromScaled (555916599287631053/1000000000000000000:ℚ) (4230673161613,4236025348607), powerIntervalFromScaled (146191550066028721/250000000000000000:ℚ) (4556190971656,4561457995484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5526473895694,5541667859981), powerIntervalFromScaled (2647017413/3426329600:ℚ) (5726954673394,5741752514381)⟩,⟨powerIntervalFromScaled (439984510385431053/1000000000000000000:ℚ) (3003269543292,3008583739015), powerIntervalFromScaled (118364105709353721/250000000000000000:ℚ) (3343855179901,3349243205109)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (27757542807/34263296000:ℚ) (6345590773270,6358966575899), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6530609276064,6543504368529)⟩,⟨powerIntervalFromScaled (185307504039105499/500000000000000000:ℚ) (2335726956169,2340724591988), powerIntervalFromScaled (16068230110839221/40000000000000000:ℚ) (2628326040283,2633492883172)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4565829563988,4582431625359), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4721066855484,4737500010495)⟩,⟨powerIntervalFromScaled (275607721940805499/500000000000000000:ℚ) (4178358876421,4183721388641), powerIntervalFromScaled (23187274947967221/40000000000000000:ℚ) (4498268806998,4503553556681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2647017413/3426329600:ℚ) (5726954673394,5741752514381), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5931276939658,5945637705167)⟩,⟨powerIntervalFromScaled (215200837207205499/500000000000000000:ℚ) (2907922094174,2913205708692), powerIntervalFromScaled (18542774510343221/40000000000000000:ℚ) (3242046573409,3247418122168)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6530609276064,6543504368529), powerIntervalFromScaled (2887293687/3426329600:ℚ) (6909228217142,6921064869061)⟩,⟨powerIntervalFromScaled (42886090249107743/125000000000000000:ℚ) (2086010140431,2090820896995), powerIntervalFromScaled (200906303282637381/500000000000000000:ℚ) (2629350417928,2634517765764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4721066855484,4737500010495), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5039920510201,5055933521105)⟩,⟨powerIntervalFromScaled (66200232098557743/125000000000000000:ℚ) (3940523458333,3945920592081), powerIntervalFromScaled (291383424311637381/500000000000000000:ℚ) (4533385699206,4538659832003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5931276939658,5945637705167), powerIntervalFromScaled (6942369501/8565824000:ℚ) (6351485757977,6364846624817)⟩,⟨powerIntervalFromScaled (49838818302157743/125000000000000000:ℚ) (2599663458905,2604815934258), powerIntervalFromScaled (230872920102937381/500000000000000000:ℚ) (3223378908309,3228746930367)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (2887293687/3426329600:ℚ) (6909228217142,6921064869061), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7299329494667,7309975435292)⟩,⟨powerIntervalFromScaled (2583571377203087/8000000000000000:ℚ) (1909057773708,1913709747116), powerIntervalFromScaled (95076818161195163/250000000000000000:ℚ) (2425763249555,2430818399888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5039920510201,5055933521105), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5369991264922,5385471123467)⟩,⟨powerIntervalFromScaled (4123174826663087/8000000000000000:ℚ) (3786641676265,3792050045227), powerIntervalFromScaled (141809510834720163/250000000000000000:ℚ) (4357502111394,4362825343314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6942369501/8565824000:ℚ) (6351485757977,6364846624817), powerIntervalFromScaled (536919011/642436800:ℚ) (6787178672169,6799367239437)⟩,⟨powerIntervalFromScaled (2992057933887087/8000000000000000:ℚ) (2367116057399,2372134314052), powerIntervalFromScaled (109020379640320163/250000000000000000:ℚ) (2964317667615,2969619915971)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7299329494667,7309975435292), powerIntervalFromScaled (814772927/856582400:ℚ) (8975479870483,8979972419844)⟩,⟨powerIntervalFromScaled (43111175365628061/250000000000000000:ℚ) (761383175043,764270347145), powerIntervalFromScaled (308099034216533/800000000000000:ℚ) (2470906584434,2475988710427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5369991264922,5385471123467), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6803483406951,6815625543848)⟩,⟨powerIntervalFromScaled (97219847265528061/250000000000000000:ℚ) (2506289128806,2511391548820), powerIntervalFromScaled (462446092596133/800000000000000:ℚ) (4479814423151,4485104590885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6787178672169,6799367239437), powerIntervalFromScaled (6018842047/6424368000:ℚ) (8686289065328,8691954665441)⟩,⟨powerIntervalFromScaled (50311619225703061/250000000000000000:ℚ) (954730896999,958032562486), powerIntervalFromScaled (349071100016373/800000000000000:ℚ) (2966881111544,2972184169186)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (814772927/856582400:ℚ) (8975479870483,8979972419844), powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723)⟩,⟨powerIntervalFromScaled (30898609964583307/1000000000000000000:ℚ) (61317573723,61778392094), powerIntervalFromScaled (115071006475962769/500000000000000000:ℚ) (1162116902221,1165798902810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6803483406951,6815625543848), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (272074580149683307/1000000000000000000:ℚ) (1485087828382,1489256259562), powerIntervalFromScaled (223670829652562769/500000000000000000:ℚ) (3077131216985,3082466035923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/6424368000:ℚ) (8686289065328,8691954665441), powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723)⟩,⟨powerIntervalFromScaled (30898609964583307/1000000000000000000:ℚ) (61317573723,61778392094), powerIntervalFromScaled (129530546733712769/500000000000000000:ℚ) (1382184459197,1386210346708)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15109053785832,15138084632858)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1930592316429/5000000000000:ℚ) (2480262105243,2485349669216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12205041333516,12216358322753)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15887003065191,15921246205310)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (464434620531/1000000000000:ℚ) (3250916306238,3256289475242)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15109053785832,15138084632858), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17532710950450,17578558341266)⟩,⟨powerIntervalFromScaled (246330033583906601/1000000000000000000:ℚ) (1283814236855,1287693320513), powerIntervalFromScaled (143426482121395163/250000000000000000:ℚ) (4430490609901,4435794709186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12205041333516,12216358322753), powerIntervalFromScaled (894817157/755808000:ℚ) (14376198439807,14400490567843)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (63974787785820163/250000000000000000:ℚ) (1357538106205,1361528209777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15887003065191,15921246205310), powerIntervalFromScaled (574496653/428291200:ℚ) (18803078370230,18858382478406)⟩,⟨powerIntervalFromScaled (324124961519806601/1000000000000000000:ℚ) (1919273587431,1923935363484), powerIntervalFromScaled (175422085549895163/250000000000000000:ℚ) (5950910964266,5955452328035)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17532710950450,17578558341266), powerIntervalFromScaled (11493911459/8565824000:ℚ) (18817078907855,18872489529511)⟩,⟨powerIntervalFromScaled (108726655746474551/250000000000000000:ℚ) (2952623855945,2957922371144), powerIntervalFromScaled (31200482828511061/50000000000000000:ℚ) (5011081369714,5016172612868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14376198439807,14400490567843), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15533306613768,15565157319557)⟩,⟨powerIntervalFromScaled (29813842980399551/250000000000000000:ℚ) (443540020477,445575647726), powerIntervalFromScaled (14663821778741061/50000000000000000:ℚ) (1657673934187,1662058207123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18803078370230,18858382478406), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20360007987592,20427448324340)⟩,⟨powerIntervalFromScaled (140485841240974551/250000000000000000:ℚ) (4298040237002,4303377729259), powerIntervalFromScaled (38975276802656061/50000000000000000:ℚ) (6942286851998,6946011563881)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (18817078907855,18872489529511), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19477503658633,19537993513547)⟩,⟨powerIntervalFromScaled (532854376199239571/1000000000000000000:ℚ) (3976030588135,3981423862651), powerIntervalFromScaled (159251161723761877/250000000000000000:ℚ) (5164712316872,5169730199353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15533306613768,15565157319557), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16129857649973,16165764882733)⟩,⟨powerIntervalFromScaled (204477146790539571/1000000000000000000:ℚ) (977269713992,980615694449), powerIntervalFromScaled (74945445953411877/250000000000000000:ℚ) (1711822929059,1716269335176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20360007987592,20427448324340), powerIntervalFromScaled (12139584997/8565824000:ℚ) (21163358600821,21237282191859)⟩,⟨powerIntervalFromScaled (687147284172939571/1000000000000000000:ℚ) (5771106111924,5775770694624), powerIntervalFromScaled (201733378681561877/250000000000000000:ℚ) (7303087031293,7306461226577)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19477503658633,19537993513547), powerIntervalFromScaled (296642737/214145600:ℚ) (20150128161099,20215898963799)⟩,⟨powerIntervalFromScaled (565977582317681199/1000000000000000000:ℚ) (4343322994161,4348649735431), powerIntervalFromScaled (674405773762841439/1000000000000000000:ℚ) (5615000276003,5619765172365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16129857649973,16165764882733), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214)⟩,⟨powerIntervalFromScaled (231212981451681199/1000000000000000000:ℚ) (1170048707740,1173744104859), powerIntervalFromScaled (330675984704341439/1000000000000000000:ℚ) (1976373430870,1981088536141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12139584997/8565824000:ℚ) (21163358600821,21237282191859), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21983359845503,22064048533314)⟩,⟨powerIntervalFromScaled (734563076536481199/1000000000000000000:ℚ) (6363807662773,6368036249723), powerIntervalFromScaled (859220730714341439/1000000000000000000:ℚ) (8006741214131,8009357615389)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20150128161099,20215898963799), powerIntervalFromScaled (1417836293/1007744000:ℚ) (20834981347348,20906237253898)⟩,⟨powerIntervalFromScaled (597866882390820279/1000000000000000000:ℚ) (4706516788928,4711732794647), powerIntervalFromScaled (355303009915663229/500000000000000000:ℚ) (6062043661821,6066504861489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17359111718027,17403699643349)⟩,⟨powerIntervalFromScaled (256698962993720279/1000000000000000000:ℚ) (1363759081737,1367758279189), powerIntervalFromScaled (180176129388213229/500000000000000000:ℚ) (2241578105204,2246510135433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21983359845503,22064048533314), powerIntervalFromScaled (443741869/302323200:ℚ) (22820055942563,22907795320333)⟩,⟨powerIntervalFromScaled (781190050831220279/1000000000000000000:ℚ) (6964278024728,6967982146051), powerIntervalFromScaled (455380913237413229/500000000000000000:ℚ) (8720137641145,8721892996321)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209), powerIntervalFromScaled (35/64:ℚ) (2715427625452,2731865737151)⟩ ![
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (20834981347348,20906237253898), powerIntervalFromScaled (48578231983/34263296000:ℚ) (21182002633203,21256078405655)⟩,⟨powerIntervalFromScaled (647738367422018881/1000000000000000000:ℚ) (5292715091919,5297666715544), powerIntervalFromScaled (177571750692121557/250000000000000000:ℚ) (6058056803195,6062520930807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17359111718027,17403699643349), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17673979493208,17720857736510)⟩,⟨powerIntervalFromScaled (300151404489918881/1000000000000000000:ℚ) (1714916117893,1719365996420), powerIntervalFromScaled (89191233963496557/250000000000000000:ℚ) (2208959845536,2213867802018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22820055942563,22907795320333), powerIntervalFromScaled (76085769667/51394944000:ℚ) (23244678200380,23336051179727)⟩,⟨powerIntervalFromScaled (846245826943518881/1000000000000000000:ℚ) (7830220654426,7833036016620), powerIntervalFromScaled (229571070043921557/250000000000000000:ℚ) (8825863766443,8827484047703)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2715427625452,2731865737151), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (21182002633203,21256078405655), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21532091766690,21609039347239)⟩,⟨powerIntervalFromScaled (331602434924379061/500000000000000000:ℚ) (5478897194312,5483744354431), powerIntervalFromScaled (181749469207325853/250000000000000000:ℚ) (6268013930327,6272318684511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17673979493208,17720857736510), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17991876606415,18041093864653)⟩,⟨powerIntervalFromScaled (156201277924629061/500000000000000000:ℚ) (1818436345265,1822997790683), powerIntervalFromScaled (92550832142675853/250000000000000000:ℚ) (2331926653491,2336921750793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76085769667/51394944000:ℚ) (23244678200380,23336051179727), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23673490458949,23768569823378)⟩,⟨powerIntervalFromScaled (434736213283229061/500000000000000000:ℚ) (8147093565612,8149547688480), powerIntervalFromScaled (235737731110800853/250000000000000000:ℚ) (9175369260916,9176529908674)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (37/64:ℚ) (3061730638561,3078553906815)⟩ ![
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21532091766690,21609039347239), powerIntervalFromScaled (1972873121/1370531840:ℚ) (21885252258446,21965123886871)⟩,⟨powerIntervalFromScaled (135670746230275853/200000000000000000:ℚ) (5663224281490,5667958861397), powerIntervalFromScaled (743394785846995433/1000000000000000000:ℚ) (6476220225283,6480356732797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17991876606415,18041093864653), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18312806827725,18364412114010)⟩,⟨powerIntervalFromScaled (64866443024775853/200000000000000000:ℚ) (1921071891648,1925735384983), powerIntervalFromScaled (383323608560895433/1000000000000000000:ℚ) (2454003254484,2459075423047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23673490458949,23768569823378), powerIntervalFromScaled (77385073541/51394944000:ℚ) (24106498065350,24205357054159)⟩,⟨powerIntervalFromScaled (178498720075455853/200000000000000000:ℚ) (8465073699603,8467147129808), powerIntervalFromScaled (967418102575795433/1000000000000000000:ℚ) (9526275661678,9526955171653)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3061730638561,3078553906815), powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358)⟩ ![
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (21885252258446,21965123886871), powerIntervalFromScaled (24846813023/17131648000:ℚ) (22241487596512,22324335808556)⟩,⟨powerIntervalFromScaled (346591365272262349/500000000000000000:ℚ) (5845523690336,5850138258780), powerIntervalFromScaled (759475278475714591/1000000000000000000:ℚ) (6682494215143,6686454341527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18312806827725,18364412114010), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18636773900847,18690816542564)⟩,⟨powerIntervalFromScaled (167969093736212349/500000000000000000:ℚ) (2022622796642,2027379314823), powerIntervalFromScaled (396123351876514591/1000000000000000000:ℚ) (2574985799890,2580125533114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (24106498065350,24205357054159), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24543706328317,24646418633818)⟩,⟨powerIntervalFromScaled (457653655617462349/500000000000000000:ℚ) (8783974888416,8785648909814), powerIntervalFromScaled (991683561001914591/1000000000000000000:ℚ) (9878390504916,9878568147662)⟩⟩])

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358), powerIntervalFromScaled (77/128:ℚ) (3336156627658,3353154962706)⟩ ![
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (22241487596512,22324335808556), powerIntervalFromScaled (99759050113/68526592000:ℚ) (22420759416824,22505115713629)⟩,⟨powerIntervalFromScaled (359163413830903543/500000000000000000:ℚ) (6158786512527,6163175489897), powerIntervalFromScaled (757080650392819423/1000000000000000000:ℚ) (6651646971091,6655634076111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18636773900847,18690816542564), powerIntervalFromScaled (275736694531/205579776000:ℚ) (18799897419634,18855177334541)⟩,⟨powerIntervalFromScaled (178927729047653543/500000000000000000:ℚ) (2218859515671,2223774852955), powerIntervalFromScaled (392086812484019423/1000000000000000000:ℚ) (2536633325263,2541752563982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24543706328317,24646418633818), powerIntervalFromScaled (156719102893/102789888000:ℚ) (24763887354656,24868554093935)⟩,⟨powerIntervalFromScaled (474274350421153543/500000000000000000:ℚ) (9255282848669,9256335630121), powerIntervalFromScaled (993424488423419423/1000000000000000000:ℚ) (9903808602957,9903949296592)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3336156627658,3353154962706), powerIntervalFromScaled (39/64:ℚ) (3430447738199,3447481632681)⟩ ![
    ⟨⟨powerIntervalFromScaled (99759050113/68526592000:ℚ) (22420759416824,22505115713629), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22600801246651,22686678872412)⟩,⟨powerIntervalFromScaled (725616885446596311/1000000000000000000:ℚ) (6250577085196,6254895473377), powerIntervalFromScaled (382381420248417499/500000000000000000:ℚ) (6750768041938,6754667714678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (275736694531/205579776000:ℚ) (18799897419634,18855177334541), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18963781543517,19020311180478)⟩,⟨powerIntervalFromScaled (363530685727596311/1000000000000000000:ℚ) (2270604927376,2275557793340), powerIntervalFromScaled (199063035651717499/500000000000000000:ℚ) (2594081978492,2599231602151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156719102893/102789888000:ℚ) (24763887354656,24868554093935), powerIntervalFromScaled (5245625161/3426329600:ℚ) (24985120518840,25091760283614)⟩,⟨powerIntervalFromScaled (959929679229796311/1000000000000000000:ℚ) (9418433686122,9419263113647), powerIntervalFromScaled (502635490808517499/500000000000000000:ℚ) (10077206507884,10077320585345)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3430447738199,3447481632681), powerIntervalFromScaled (79/128:ℚ) (3526151622248,3543209335439)⟩ ![
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22600801246651,22686678872412), powerIntervalFromScaled (20100529231/13705318400:ℚ) (22781613515784,22869025751240)⟩,⟨powerIntervalFromScaled (732825951116979409/1000000000000000000:ℚ) (6341770676171,6346016973814), powerIntervalFromScaled (772364414135036969/1000000000000000000:ℚ) (6849305870380,6853116506885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18963781543517,19020311180478), powerIntervalFromScaled (277967482657/205579776000:ℚ) (19128426733221,19186218579866)⟩,⟨powerIntervalFromScaled (369123980803579409/1000000000000000000:ℚ) (2321972293606,2326960698403), powerIntervalFromScaled (404083696997636969/1000000000000000000:ℚ) (2651152669194,2656330625237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (24985120518840,25091760283614), powerIntervalFromScaled (158018406767/102789888000:ℚ) (25207406473939,25316037911788)⟩,⟨powerIntervalFromScaled (971257878335879409/1000000000000000000:ℚ) (9581723841853,9582325571255), powerIntervalFromScaled (1017065630189836969/1000000000000000000:ℚ) (10250647122075,10251020638451)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3526151622248,3543209335439), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (20100529231/13705318400:ℚ) (22781613515784,22869025751240), powerIntervalFromScaled (6304652761/4282912000:ℚ) (22963196652656,23052156814997)⟩,⟨powerIntervalFromScaled (73995376545481787/100000000000000000:ℚ) (6432347632881,6436520421035), powerIntervalFromScaled (97485636151301911/125000000000000000:ℚ) (6947239953452,6950960036609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (277967482657/205579776000:ℚ) (19128426733221,19186218579866), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19293833447891,19352900030508)⟩,⟨powerIntervalFromScaled (37463508719851787/100000000000000000:ℚ) (2372940224900,2377962240123), powerIntervalFromScaled (51244926345189411/125000000000000000:ℚ) (2707823357566,2713027659644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158018406767/102789888000:ℚ) (25207406473939,25316037911788), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25430745870735,25541387684934)⟩,⟨powerIntervalFromScaled (98253306127031787/100000000000000000:ℚ) (9745131826966,9745501605198), powerIntervalFromScaled (128601022025514411/125000000000000000:ℚ) (10424249096566,10424886625378)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (81/128:ℚ) (3721809210702,3738878529783)⟩ ![
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (22963196652656,23052156814997), powerIntervalFromScaled (101246242197/68526592000:ℚ) (23145551084360,23236072527126)⟩,⟨powerIntervalFromScaled (747000072340500873/1000000000000000000:ℚ) (6522288621638,6526386562964), powerIntervalFromScaled (787324587001380397/1000000000000000000:ℚ) (7044550104911,7048178203689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19293833447891,19352900030508), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19460002145114,19520356028534)⟩,⟨powerIntervalFromScaled (380063751864000873/1000000000000000000:ℚ) (2423487852359,2428541610500), powerIntervalFromScaled (415752937142180397/1000000000000000000:ℚ) (2764072506521,2769301233933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25430745870735,25541387684934), powerIntervalFromScaled (53105903547/34263296000:ℚ) (25655139357742,25767810307096)⟩,⟨powerIntervalFromScaled (993754994148400873/1000000000000000000:ℚ) (9908636433926,9908770098740), powerIntervalFromScaled (1040498364998380397/1000000000000000000:ℚ) (10597990666989,10598896687763)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3721809210702,3738878529783), powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564)⟩ ![
    ⟨⟨powerIntervalFromScaled (101246242197/68526592000:ℚ) (23145551084360,23236072527126), powerIntervalFromScaled (50809020109/34263296000:ℚ) (23328677236648,23420773349635)⟩,⟨powerIntervalFromScaled (188491154670135821/250000000000000000:ℚ) (6611574621542,6615596459521), powerIntervalFromScaled (397341316040923081/500000000000000000:ℚ) (7141216449297,7144751217978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19460002145114,19520356028534), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19626933280922,19688587068409)⟩,⟨powerIntervalFromScaled (96352431188985821/250000000000000000:ℚ) (2473594810448,2478678504322), powerIntervalFromScaled (210732001979623081/500000000000000000:ℚ) (2819879065775,2825130362880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53105903547/34263296000:ℚ) (25655139357742,25767810307096), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25880587581219,25995306479898)⟩,⟨powerIntervalFromScaled (251230861504685821/250000000000000000:ℚ) (10072110209104,10072216729512), powerIntervalFromScaled (526067972554073081/500000000000000000:ℚ) (10771850340341,10773029238932)⟩⟩])

private theorem secondRRLRLLLChecked : secondRRLRLLL.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564), powerIntervalFromScaled (83/128:ℚ) (3923152091933,3940183643819)⟩ ![
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (23328677236648,23420773349635), powerIntervalFromScaled (101989838239/68526592000:ℚ) (23512575533949,23606259743111)⟩,⟨powerIntervalFromScaled (760847154334975189/1000000000000000000:ℚ) (6700186918630,6704131476764), powerIntervalFromScaled (200489738060669163/250000000000000000:ℚ) (7237219416233,7240659593637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19626933280922,19688587068409), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19794627309806,19857593642948)⟩,⟨powerIntervalFromScaled (390672758762375189/1000000000000000000:ℚ) (2523241220939,2528353103078), powerIntervalFromScaled (106773085556594163/250000000000000000:ℚ) (2875222456949,2880494532551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25880587581219,25995306479898), powerIntervalFromScaled (32123402903/20557977600:ℚ) (26107091185188,26223876902567)⟩,⟨powerIntervalFromScaled (1016038188792075189/1000000000000000000:ℚ) (10235501360715,10235852048046), powerIntervalFromScaled (265930167047069163/250000000000000000:ℚ) (10945806888415,10947262957329)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3923152091933,3940183643819), powerIntervalFromScaled (167/256:ℚ) (3974378754588,3991392965194)⟩ ![
    ⟨⟨powerIntervalFromScaled (101989838239/68526592000:ℚ) (23512575533949,23606259743111), powerIntervalFromScaled (204351474499/137053184000:ℚ) (23604814369253,23699297672508)⟩,⟨powerIntervalFromScaled (386731080051468907/500000000000000000:ℚ) (6863573168527,6867370740240), powerIntervalFromScaled (799829828995607523/1000000000000000000:ℚ) (7209085891671,7212553983710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19794627309806,19857593642948), powerIntervalFromScaled (565973511881/411159552000:ℚ) (19878760550762,19942387909272)⟩,⟨powerIntervalFromScaled (200833668844318907/500000000000000000:ℚ) (2627957796529,2633124457755), powerIntervalFromScaled (424138852672007523/1000000000000000000:ℚ) (2846138242873,2851399596104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32123402903/20557977600:ℚ) (26107091185188,26223876902567), powerIntervalFromScaled (321883680967/205579776000:ℚ) (26220738955507,26338565175458)⟩,⟨powerIntervalFromScaled (516456862613418907/500000000000000000:ℚ) (10485162891166,10485894070912), powerIntervalFromScaled (1063756579290607523/1000000000000000000:ℚ) (10946347500371,10947804437045)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (167/256:ℚ) (3974378754588,3991392965194), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (204351474499/137053184000:ℚ) (23604814369253,23699297672508), powerIntervalFromScaled (5118081813/3426329600:ℚ) (23697246399373,23792532166726)⟩,⟨powerIntervalFromScaled (776871315581316649/1000000000000000000:ℚ) (6907941662652,6911698327544), powerIntervalFromScaled (200844124724116457/250000000000000000:ℚ) (7255969684592,7259391168401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (565973511881/411159552000:ℚ) (19878760550762,19942387909272), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19963084684730,20027376243327)⟩,⟨powerIntervalFromScaled (404265933732216649/1000000000000000000:ℚ) (2652904600086,2658083397085), powerIntervalFromScaled (106715226639141457/250000000000000000:ℚ) (2872940027734,2878211277579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321883680967/205579776000:ℚ) (26220738955507,26338565175458), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26334650811453,26453522271948)⟩,⟨powerIntervalFromScaled (1038463774206716649/1000000000000000000:ℚ) (10567686953958,10568545840548), powerIntervalFromScaled (267368877354666457/250000000000000000:ℚ) (11032548978171,11034144782881)⟩⟩]))

private theorem secondRRLRLLRChecked : secondRRLRLLR.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLRLL : SmallRowFastTree := .split secondRRLRLLL secondRRLRLLR

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLLChecked secondRRLRLLRChecked

private def secondRRLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (169/256:ℚ) (4077903617607,4094873495704)⟩ ![
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (23697246399373,23792532166726), powerIntervalFromScaled (205095070541/137053184000:ℚ) (23789871676994,23885963282943)⟩,⟨powerIntervalFromScaled (97532481337531953/125000000000000000:ℚ) (6952131624672,6955847131421), powerIntervalFromScaled (806902565079207861/1000000000000000000:ℚ) (7302676645193,7306051254284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19963084684730,20027376243327), powerIntervalFromScaled (568204300007/411159552000:ℚ) (20047599768092,20112558706255)⟩,⟨powerIntervalFromScaled (50855459904494453/125000000000000000:ℚ) (2677725036677,2682915565633), powerIntervalFromScaled (429562107410407861/1000000000000000000:ℚ) (2899615191094,2904895925772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26334650811453,26453522271948), powerIntervalFromScaled (323182984841/205579776000:ℚ) (26448826832908,26568748278772)⟩,⟨powerIntervalFromScaled (130500036488531953/125000000000000000:ℚ) (10650213515212,10651201062580), powerIntervalFromScaled (1075181064662107861/1000000000000000000:ℚ) (11118761778042,11120497462187)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (169/256:ℚ) (4077903617607,4094873495704), powerIntervalFromScaled (85/128:ℚ) (4130202498755,4147145337302)⟩ ![
    ⟨⟨powerIntervalFromScaled (205095070541/137053184000:ℚ) (23789871676994,23885963282943), powerIntervalFromScaled (6043143193/4030976000:ℚ) (23882690254719,23979591078249)⟩,⟨powerIntervalFromScaled (391813867578595381/500000000000000000:ℚ) (6996140816869,6999814923926), powerIntervalFromScaled (810407994770976217/1000000000000000000:ℚ) (7349204447368,7352531925448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (568204300007/411159552000:ℚ) (20047599768092,20112558706255), powerIntervalFromScaled (56931969407/41115955200:ℚ) (20132305857138,20197935359097)⟩,⟨powerIntervalFromScaled (204700272133495381/500000000000000000:ℚ) (2702416786724,2707618651137), powerIntervalFromScaled (432242422855776217/1000000000000000000:ℚ) (2926161335095,2931451150539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (323182984841/205579776000:ℚ) (26448826832908,26568748278772), powerIntervalFromScaled (9524489317/6046464000:ℚ) (26563267099617,26684243282521)⟩,⟨powerIntervalFromScaled (524761625374295381/500000000000000000:ℚ) (10732740092576,10733857243474), powerIntervalFromScaled (1080873215198176217/1000000000000000000:ℚ) (11204983347354,11206859910849)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4130202498755,4147145337302), powerIntervalFromScaled (171/256:ℚ) (4182859464033,4199771982120)⟩ ![
    ⟨⟨powerIntervalFromScaled (6043143193/4030976000:ℚ) (23882690254719,23979591078249), powerIntervalFromScaled (205838666583/137053184000:ℚ) (23975702185070,24073415609647)⟩,⟨powerIntervalFromScaled (19674373470505243/25000000000000000:ℚ) (7039967019440,7043599494976), powerIntervalFromScaled (162778551076519481/200000000000000000:ℚ) (7395550782931,7398830883847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (20132305857138,20197935359097), powerIntervalFromScaled (570435088133/411159552000:ℚ) (20217203008064,20283506262796)⟩,⟨powerIntervalFromScaled (10298412476552743/25000000000000000:ℚ) (2726977557674,2732190368310), powerIntervalFromScaled (86980364139499481/200000000000000000:ℚ) (2952576088576,2957874588387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (26563267099617,26684243282521), powerIntervalFromScaled (21632152581/13705318400:ℚ) (26677971691187,26800007369639)⟩,⟨powerIntervalFromScaled (26375815582750243/25000000000000000:ℚ) (10815264218940,10816511904970), powerIntervalFromScaled (217310386276359481/200000000000000000:ℚ) (11291211148669,11293229579964)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (171/256:ℚ) (4182859464033,4199771982120), powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442)⟩ ![
    ⟨⟨powerIntervalFromScaled (205838666583/137053184000:ℚ) (23975702185070,24073415609647), powerIntervalFromScaled (51552616151/34263296000:ℚ) (24068907520489,24167436934054)⟩,⟨powerIntervalFromScaled (395150715862779051/500000000000000000:ℚ) (7083608030341,7087198652198), powerIntervalFromScaled (817356814505862623/1000000000000000000:ℚ) (7441713361453,7444945849143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (570435088133/411159552000:ℚ) (20217203008064,20283506262796), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20302291276970,20369271478193)⟩,⟨powerIntervalFromScaled (207225757012479051/500000000000000000:ℚ) (2751405083620,2756628458468), powerIntervalFromScaled (437540268919762623/1000000000000000000:ℚ) (2978857106704,2984163902107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21632152581/13705318400:ℚ) (26677971691187,26800007369639), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26792940687092,26916040626423)⟩,⟨powerIntervalFromScaled (530264191168629051/500000000000000000:ℚ) (10897783442256,10899162583888), powerIntervalFromScaled (1092217183742762623/1000000000000000000:ℚ) (11377442659556,11379603935661)⟩⟩]))

private theorem secondRRLRLRLChecked : secondRRLRLRL.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442), powerIntervalFromScaled (173/256:ℚ) (4289248990103,4306090929003)⟩ ![
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (24068907520489,24167436934054), powerIntervalFromScaled (1652658101/1096425472:ℚ) (24162306313335,24261655108301)⟩,⟨powerIntervalFromScaled (793607184076160693/1000000000000000000:ℚ) (7127061665150,7130610220786), powerIntervalFromScaled (410400069955861727/500000000000000000:ℚ) (7487689910126,7490874558570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20302291276970,20369271478193), powerIntervalFromScaled (572665876259/411159552000:ℚ) (20387570719866,20455231066028)⟩,⟨powerIntervalFromScaled (416945559724260693/1000000000000000000:ℚ) (2775697124947,2780930689174), powerIntervalFromScaled (220078867842211727/500000000000000000:ℚ) (3005002070634,3010316780435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26792940687092,26916040626423), powerIntervalFromScaled (325781592589/205579776000:ℚ) (26908174166671,27032343139026)⟩,⟨powerIntervalFromScaled (1066010500736460693/1000000000000000000:ℚ) (10980295325378,10981806831976), powerIntervalFromScaled (548934471492111727/500000000000000000:ℚ) (11463675372435,11465980458939)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (173/256:ℚ) (4289248990103,4306090929003), powerIntervalFromScaled (87/128:ℚ) (4342982218355,4359783851005)⟩ ![
    ⟨⟨powerIntervalFromScaled (1652658101/1096425472:ℚ) (24162306313335,24261655108301), powerIntervalFromScaled (103477030323/68526592000:ℚ) (24255898615890,24356070189131)⟩,⟨powerIntervalFromScaled (159378433247903431/200000000000000000:ℚ) (7170325756923,7173832043359), powerIntervalFromScaled (824222699548174793/1000000000000000000:ℚ) (7533478173622,7536614766787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (572665876259/411159552000:ℚ) (20387570719866,20455231066028), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20473041392666,20541385086944)⟩,⟨powerIntervalFromScaled (83883721378523431/200000000000000000:ℚ) (2799851467998,2805094853903), powerIntervalFromScaled (442754189329474793/1000000000000000000:ℚ) (3031008687187,3036330937724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (325781592589/205579776000:ℚ) (26908174166671,27032343139026), powerIntervalFromScaled (54405207421/34263296000:ℚ) (27023672209125,27148914993458)⟩,⟨powerIntervalFromScaled (214295790314623431/200000000000000000:ℚ) (11062797445894,11064442215740), powerIntervalFromScaled (1103507179980874793/1000000000000000000:ℚ) (11549906794412,11552356645508)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4342982218355,4359783851005), powerIntervalFromScaled (175/256:ℚ) (4397074865692,4413832816138)⟩ ![
    ⟨⟨powerIntervalFromScaled (103477030323/68526592000:ℚ) (24255898615890,24356070189131), powerIntervalFromScaled (207325858667/137053184000:ℚ) (24349684480354,24450682233204)⟩,⟨powerIntervalFromScaled (400078174372966939/500000000000000000:ℚ) (7213398156052,7216861979823), powerIntervalFromScaled (165524892307745001/200000000000000000:ℚ) (7579075913963,7582164245752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20473041392666,20541385086944), powerIntervalFromScaled (114979332877/82231910400:ℚ) (20558703351195,20627733601485)⟩,⟨powerIntervalFromScaled (210935313211766939/500000000000000000:ℚ) (2823865924724,2829118771690), powerIntervalFromScaled (89065919673365001/200000000000000000:ℚ) (3056874688517,3062204113616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (27023672209125,27148914993458), powerIntervalFromScaled (327080896463/205579776000:ℚ) (27139434893525,27265756275584)⟩,⟨powerIntervalFromScaled (538466854034716939/500000000000000000:ℚ) (11145287395950,11147066316268), powerIntervalFromScaled (221826373155345001/200000000000000000:ℚ) (11636134447116,11638730005624)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (175/256:ℚ) (4397074865692,4413832816138), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (207325858667/137053184000:ℚ) (24349684480354,24450682233204), powerIntervalFromScaled (12981103543/8565824000:ℚ) (24443663958849,24545491297092)⟩,⟨powerIntervalFromScaled (200849925571780457/250000000000000000:ℚ) (7256276730137,7259697907235), powerIntervalFromScaled (207751348544994713/250000000000000000:ℚ) (7624480910376,7627520784579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114979332877/82231910400:ℚ) (20558703351195,20627733601485), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20644556651184,20714276670093)⟩,⟨powerIntervalFromScaled (106075397342805457/250000000000000000:ℚ) (2847738332383,2853000286832), powerIntervalFromScaled (111970982870019713/250000000000000000:ℚ) (3082597831802,3087934072727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (327080896463/205579776000:ℚ) (27139434893525,27265756275584), powerIntervalFromScaled (819326371/513949440:ℚ) (27255462298805,27382867071123)⟩,⟨powerIntervalFromScaled (270593685901055457/250000000000000000:ℚ) (11227762782114,11229676729095), powerIntervalFromScaled (278685742895769713/250000000000000000:ℚ) (11722355866541,11725098063929)⟩⟩]))

private theorem secondRRLRLRRChecked : secondRRLRLRR.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split secondRRLRLRL secondRRLRLRR

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLRLChecked secondRRLRLRRChecked

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (177/256:ℚ) (4506339734869,4523000099060)⟩ ![
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (24443663958849,24545491297092), powerIntervalFromScaled (208069454709/137053184000:ℚ) (24537837103416,24640497437284)⟩,⟨powerIntervalFromScaled (40331109885700143/50000000000000000:ℚ) (7298959363846,7302337719673), powerIntervalFromScaled (41718273297011021/50000000000000000:ℚ) (7669690959175,7672682189415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20644556651184,20714276670093), powerIntervalFromScaled (577127452511/411159552000:ℚ) (20730601348271,20801014353114)⟩,⟨powerIntervalFromScaled (21335573347375143/50000000000000000:ℚ) (2871466553207,2876737268550), powerIntervalFromScaled (22520857876161021/50000000000000000:ℚ) (3108175898941,3113518604351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27255462298805,27382867071123), powerIntervalFromScaled (109460066779/68526592000:ℚ) (27371754503768,27500247465655)⟩,⟨powerIntervalFromScaled (54390101585480143/50000000000000000:ℚ) (11310221225199,11312271064025), powerIntervalFromScaled (56017023438866021/50000000000000000:ℚ) (11808568602900,11811458359309)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (177/256:ℚ) (4506339734869,4523000099060), powerIntervalFromScaled (89/128:ℚ) (4561512611403,4578119024790)⟩ ![
    ⟨⟨powerIntervalFromScaled (208069454709/137053184000:ℚ) (24537837103416,24640497437284), powerIntervalFromScaled (20844125273/13705318400:ℚ) (24632203966017,24735700710183)⟩,⟨powerIntervalFromScaled (80982380603505649/100000000000000000:ℚ) (7341443958791,7344779328097), powerIntervalFromScaled (837704645456857739/1000000000000000000:ℚ) (7714703873620,7717646283300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (577127452511/411159552000:ℚ) (20730601348271,20801014353114), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20816837498005,20887946710796)⟩,⟨powerIntervalFromScaled (42910023052055649/100000000000000000:ℚ) (2895048474110,2900327610699), powerIntervalFromScaled (452929245518157739/1000000000000000000:ℚ) (3133606696261,3138955522156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (109460066779/68526592000:ℚ) (27371754503768,27500247465655), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27488311587085,27617897544617)⟩,⟨powerIntervalFromScaled (109321554607025649/100000000000000000:ℚ) (11392660360125,11394846944994), powerIntervalFromScaled (1125924328900257739/1000000000000000000:ℚ) (11894770220465,11897808444728)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4561512611403,4578119024790), powerIntervalFromScaled (179/256:ℚ) (4617046216443,4633595209563)⟩ ![
    ⟨⟨powerIntervalFromScaled (20844125273/13705318400:ℚ) (24632203966017,24735700710183), powerIntervalFromScaled (208813050751/137053184000:ℚ) (24726764598536,24831101172107)⟩,⟨powerIntervalFromScaled (813004498414490053/1000000000000000000:ℚ) (7383728433393,7387020660231), powerIntervalFromScaled (841022901535395093/1000000000000000000:ℚ) (7759517483803,7762410906057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20816837498005,20887946710796), powerIntervalFromScaled (579358240637/411159552000:ℚ) (20903265155842,20975073803288)⟩,⟨powerIntervalFromScaled (431467851613290053/1000000000000000000:ℚ) (2918482006386,2923769231466), powerIntervalFromScaled (455420164653495093/1000000000000000000:ℚ) (3158888054228,3164242663905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27488311587085,27617897544617), powerIntervalFromScaled (329679504211/205579776000:ℚ) (27605133627291,27735817393301)⟩,⟨powerIntervalFromScaled (1098615260521290053/1000000000000000000:ℚ) (11475077835757,11477402009909), powerIntervalFromScaled (1131494523654795093/1000000000000000000:ℚ) (11980958297421,11984145887093)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (179/256:ℚ) (4617046216443,4633595209563), powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724)⟩ ![
    ⟨⟨powerIntervalFromScaled (208813050751/137053184000:ℚ) (24726764598536,24831101172107), powerIntervalFromScaled (52296212193/34263296000:ℚ) (24821519052779,24926698879291)⟩,⟨powerIntervalFromScaled (204041061542774561/250000000000000000:ℚ) (7425810722768,7429059660436), powerIntervalFromScaled (844320203147039333/1000000000000000000:ℚ) (7804129636520,7806973914154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (579358240637/411159552000:ℚ) (20903265155842,20975073803288), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20989884377147,21062395690644)⟩,⟨powerIntervalFromScaled (108453575475424561/250000000000000000:ℚ) (2941765085432,2947060073091), powerIntervalFromScaled (457889884282339333/1000000000000000000:ℚ) (3184017827176,3189377891179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (329679504211/205579776000:ℚ) (27605133627291,27735817393301), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27722220702793,27854007096861)⟩,⟨powerIntervalFromScaled (276000287261649561/250000000000000000:ℚ) (11557471314765,11559933910504), powerIntervalFromScaled (1137051024904039333/1000000000000000000:ℚ) (12067130425728,12070468267103)⟩⟩]))

private theorem secondRRLRRLLChecked : secondRRLRRLL.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724), powerIntervalFromScaled (181/256:ℚ) (4729196904481,4745620556196)⟩ ![
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (24821519052779,24926698879291), powerIntervalFromScaled (209556646793/137053184000:ℚ) (24916467380472,25022493887885)⟩,⟨powerIntervalFromScaled (204825755194058319/250000000000000000:ℚ) (7467688778600,7470894289589), powerIntervalFromScaled (847596519427372187/1000000000000000000:ℚ) (7848538195152,7851333180599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20989884377147,21062395690644), powerIntervalFromScaled (34211119339/24185856000:ℚ) (21076695217197,21149912432818)⟩,⟨powerIntervalFromScaled (109034888303258319/250000000000000000:ℚ) (2964895670463,2970198101580), powerIntervalFromScaled (460338373920672187/1000000000000000000:ℚ) (3208993893032,3214359089100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27722220702793,27854007096861), powerIntervalFromScaled (66195761617/41115955200:ℚ) (27839572891865,27972466740309)⟩,⟨powerIntervalFromScaled (277343296444408319/250000000000000000:ℚ) (11639838473480,11642440312202), powerIntervalFromScaled (1142593804669772187/1000000000000000000:ℚ) (12153284210971,12156773179110)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (181/256:ℚ) (4729196904481,4745620556196), powerIntervalFromScaled (91/128:ℚ) (4785814629929,4802170314495)⟩ ![
    ⟨⟨powerIntervalFromScaled (209556646793/137053184000:ℚ) (24916467380472,25022493887885), powerIntervalFromScaled (104964222407/68526592000:ℚ) (25011609633264,25118486253956)⟩,⟨powerIntervalFromScaled (164484158770382669/200000000000000000:ℚ) (7509360569018,7512522524957), powerIntervalFromScaled (850851819674182111/1000000000000000000:ℚ) (7892741039548,7895486594809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34211119339/24185856000:ℚ) (21076695217197,21149912432818), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21163697731175,21237624089669)⟩,⟨powerIntervalFromScaled (87688715504882669/200000000000000000:ℚ) (2987871744245,2993181306446), powerIntervalFromScaled (462765603245482111/1000000000000000000:ℚ) (3233814153058,3239184166076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66195761617/41115955200:ℚ) (27839572891865,27972466740309), powerIntervalFromScaled (165814230011/102789888000:ℚ) (27957190272652,28091196408516)⟩,⟨powerIntervalFromScaled (222946268998242669/200000000000000000:ℚ) (11722177001746,11724918893964), powerIntervalFromScaled (1148122835130182111/1000000000000000000:ℚ) (12239417272224,12243058230976)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4785814629929,4802170314495), powerIntervalFromScaled (183/256:ℚ) (4842794368814,4859078524740)⟩ ![
    ⟨⟨powerIntervalFromScaled (104964222407/68526592000:ℚ) (25011609633264,25118486253956), powerIntervalFromScaled (42060048567/27410636800:ℚ) (25106945862725,25214676033486)⟩,⟨powerIntervalFromScaled (41275876858499747/50000000000000000:ℚ) (7550824078491,7553942360092), powerIntervalFromScaled (854086073346136599/1000000000000000000:ℚ) (7936736065909,7939432062503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21163697731175,21237624089669), powerIntervalFromScaled (583819816889/411159552000:ℚ) (21250891974178,21325530720959)⟩,⟨powerIntervalFromScaled (22036317348054747/50000000000000000:ℚ) (3010691312838,3016007700437), powerIntervalFromScaled (465171542093436599/1000000000000000000:ℚ) (3258476531598,3263851053549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (27957190272652,28091196408516), powerIntervalFromScaled (110759370653/68526592000:ℚ) (28075072923167,28210196186214)⟩,⟨powerIntervalFromScaled (56003780055439747/50000000000000000:ℚ) (11804484602796,11807367348165), powerIntervalFromScaled (1153638088618936599/1000000000000000000:ℚ) (12325527241915,12329321043942)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (183/256:ℚ) (4842794368814,4859078524740), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (42060048567/27410636800:ℚ) (25106945862725,25214676033486), powerIntervalFromScaled (26334005107/17131648000:ℚ) (25202476120348,25311063282376)⟩,⟨powerIntervalFromScaled (414296611324802347/500000000000000000:ℚ) (7592077307698,7595151804706), powerIntervalFromScaled (428649625030407017/500000000000000000:ℚ) (7980521186679,7983167505587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (583819816889/411159552000:ℚ) (21250891974178,21325530720959), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21338278001210,21413632386355)⟩,⟨powerIntervalFromScaled (221493916897452347/500000000000000000:ℚ) (3033352405337,3038675319289), powerIntervalFromScaled (233778080229357017/500000000000000000:ℚ) (3282978975831,3288357705741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110759370653/68526592000:ℚ) (28075072923167,28210196186214), powerIntervalFromScaled (41615970487/25697472000:ℚ) (28193220921293,28329466157996)⟩,⟨powerIntervalFromScaled (562702964346902347/500000000000000000:ℚ) (11886758993096,11889783380436), powerIntervalFromScaled (579569768811407017/500000000000000000:ℚ) (12411611765688,12415559252489)⟩⟩]))

private theorem secondRRLRRLRChecked : secondRRLRRLR.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) true)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split secondRRLRRLL secondRRLRRLR

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRRLLChecked secondRRLRRLRChecked

private def secondRRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (185/256:ℚ) (4957841155533,4973971478671)⟩ ![
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (25202476120348,25311063282376), powerIntervalFromScaled (211043838877/137053184000:ℚ) (25298200457551,25407648056441)⟩,⟨powerIntervalFromScaled (831647822356550001/1000000000000000000:ℚ) (7633118273430,7636148884564), powerIntervalFromScaled (860491319592963229/1000000000000000000:ℚ) (8024094330427,8026690862040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21338278001210,21413632386355), powerIntervalFromScaled (117210121003/82231910400:ℚ) (21425855867188,21501929145427)⟩,⟨powerIntervalFromScaled (445228010442750001/1000000000000000000:ℚ) (3055853073629,3061182221480), powerIntervalFromScaled (469919428491563229/1000000000000000000:ℚ) (3307319455532,3312702099419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (28193220921293,28329466157996), powerIntervalFromScaled (333577415833/205579776000:ℚ) (28311634344785,28449006408316)⟩,⟨powerIntervalFromScaled (1130722302451050001/1000000000000000000:ℚ) (11968997902227,11972164709552), powerIntervalFromScaled (1164627154780463229/1000000000000000000:ℚ) (12497668502274,12501770504209)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (185/256:ℚ) (4957841155533,4973971478671), powerIntervalFromScaled (93/128:ℚ) (5015908834064,5031956807754)⟩ ![
    ⟨⟨powerIntervalFromScaled (211043838877/137053184000:ℚ) (25298200457551,25407648056441), powerIntervalFromScaled (105707818449/68526592000:ℚ) (25394118925670,25504430411417)⟩,⟨powerIntervalFromScaled (417340654250744587/500000000000000000:ℚ) (7673945008480,7676931641380), powerIntervalFromScaled (863662251873399123/1000000000000000000:ℚ) (8067453441751,8070000085817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117210121003/82231910400:ℚ) (21425855867188,21501929145427), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21513625626939,21590421057650)⟩,⟨powerIntervalFromScaled (223723424732594587/500000000000000000:ℚ) (3078191392157,3083526487985), powerIntervalFromScaled (472261316496699123/1000000000000000000:ℚ) (3331495962838,3336882233664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (333577415833/205579776000:ℚ) (28311634344785,28449006408316), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28430313271268,28568817021489)⟩,⟨powerIntervalFromScaled (568012348612444587/500000000000000000:ℚ) (12051199072749,12054509067292), powerIntervalFromScaled (1170100912880599123/1000000000000000000:ℚ) (12583695123361,12587952459675)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5015908834064,5031956807754), powerIntervalFromScaled (187/256:ℚ) (5074339787457,5090301759609)⟩ ![
    ⟨⟨powerIntervalFromScaled (105707818449/68526592000:ℚ) (25394118925670,25504430411417), powerIntervalFromScaled (12458084407/8061952000:ℚ) (25490231575969,25601410402954)⟩,⟨powerIntervalFromScaled (837693653437652679/1000000000000000000:ℚ) (7714555561520,7717498132693), powerIntervalFromScaled (54175751061677299/62500000000000000:ℚ) (8110596481161,8113093146729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21513625626939,21590421057650), powerIntervalFromScaled (588281393141/411159552000:ℚ) (21601587335202,21679108182405)⟩,⟨powerIntervalFromScaled (449644323564552679/1000000000000000000:ℚ) (3100365457678,3105706222048), powerIntervalFromScaled (29661362183246049/62500000000000000:ℚ) (3355506512029,3360896129643)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28430313271268,28568817021489), powerIntervalFromScaled (19698630571/12092928000:ℚ) (28549257778241,28688898081692)⟩,⟨powerIntervalFromScaled (1141313087997452679/1000000000000000000:ℚ) (12133360260069,12136814198306), powerIntervalFromScaled (73472549053789799/62500000000000000:ℚ) (12669689313469,12674102792317)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (187/256:ℚ) (5074339787457,5090301759609), powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594)⟩ ![
    ⟨⟨powerIntervalFromScaled (12458084407/8061952000:ℚ) (25490231575969,25601410402954), powerIntervalFromScaled (10607961647/6852659200:ℚ) (25586538459633,25698588086623)⟩,⟨powerIntervalFromScaled (420342414830414107/500000000000000000:ℚ) (7754947997019,7757846431783), powerIntervalFromScaled (869940585170561567/1000000000000000000:ℚ) (8153521424983,8155968030350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (588281393141/411159552000:ℚ) (21601587335202,21679108182405), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21689741046627,21767990578977)⟩,⟨powerIntervalFromScaled (225910202792064107/500000000000000000:ℚ) (3122373389052,3127719548958), powerIntervalFromScaled (476880834405961567/1000000000000000000:ℚ) (3379349139302,3384741830388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19698630571/12092928000:ℚ) (28549257778241,28688898081692), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28668467943071,28809249672965)⟩,⟨powerIntervalFromScaled (573293724944014107/500000000000000000:ℚ) (12215479232325,12219077860003), powerIntervalFromScaled (1181006743804761567/1000000000000000000:ℚ) (12755648769822,12760219188293)⟩⟩]))

private theorem secondRRLRRRLChecked : secondRRLRRRL.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594), powerIntervalFromScaled (189/256:ℚ) (5192292764599,5208071687755)⟩ ![
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (25586538459633,25698588086623), powerIntervalFromScaled (212531030961/137053184000:ℚ) (25683039627771,25795963517911)⟩,⟨powerIntervalFromScaled (168730961961371281/200000000000000000:ℚ) (7795120395126,7797974627555), powerIntervalFromScaled (54565495425800089/62500000000000000:ℚ) (8196226265254,8198622737911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21689741046627,21767990578977), powerIntervalFromScaled (590512181267/411159552000:ℚ) (21778086815777,21857068306558)⟩,⟨powerIntervalFromScaled (90795013701251281/200000000000000000:ℚ) (3144213327012,3149564615827), powerIntervalFromScaled (29947400354843839/62500000000000000:ℚ) (3403021902562,3408417400588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28668467943071,28809249672965), powerIntervalFromScaled (112058674527/68526592000:ℚ) (28787943843001,28929871879213)⟩,⟨powerIntervalFromScaled (230369551630131281/200000000000000000:ℚ) (12297553770251,12301297822413), powerIntervalFromScaled (74152422683937589/62500000000000000:ℚ) (12841571202233,12846299346375)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (189/256:ℚ) (5192292764599,5208071687755), powerIntervalFromScaled (95/128:ℚ) (5251815407755,5267497238841)⟩ ![
    ⟨⟨powerIntervalFromScaled (212531030961/137053184000:ℚ) (25683039627771,25795963517911), powerIntervalFromScaled (106451414491/68526592000:ℚ) (25779735131416,25893536752225)⟩,⟨powerIntervalFromScaled (846603566650239271/1000000000000000000:ℚ) (7835070851570,7837880824439), powerIntervalFromScaled (876134012451435369/1000000000000000000:ℚ) (8238709009629,8241055286205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (590512181267/411159552000:ℚ) (21778086815777,21857068306558), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21866624697126,21946341424245)⟩,⟨powerIntervalFromScaled (456108285450839271/1000000000000000000:ℚ) (3165883433958,3171239591375), powerIntervalFromScaled (481414479653435369/1000000000000000000:ℚ) (3426522881215,3431920926377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112058674527/68526592000:ℚ) (28787943843001,28929871879213), powerIntervalFromScaled (168412837759/102789888000:ℚ) (28907685555145,29050764784202)⟩,⟨powerIntervalFromScaled (1157093988173239271/1000000000000000000:ℚ) (12379581667062,12383471868072), powerIntervalFromScaled (1191856815649135369/1000000000000000000:ℚ) (12927454332979,12932340977822)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5251815407755,5267497238841), powerIntervalFromScaled (191/256:ℚ) (5311702564611,5327283562311)⟩ ![
    ⟨⟨powerIntervalFromScaled (106451414491/68526592000:ℚ) (25779735131416,25893536752225), powerIntervalFromScaled (213274627003/137053184000:ℚ) (25876625021525,25991307844888)⟩,⟨powerIntervalFromScaled (849531073103350841/1000000000000000000:ℚ) (7874797477570,7877563142300), powerIntervalFromScaled (175839762554335281/200000000000000000:ℚ) (8280967681270,8283263707479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21866624697126,21946341424245), powerIntervalFromScaled (592742969393/411159552000:ℚ) (21955354745062,22035809991041)⟩,⟨powerIntervalFromScaled (458220029674350841/1000000000000000000:ℚ) (3187381893748,3192742665730), powerIntervalFromScaled (96729805477395281/200000000000000000:ℚ) (3449850175963,3455250515131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (28907685555145,29050764784202), powerIntervalFromScaled (67495065491/41115955200:ℚ) (29027693156492,29171928471563)⟩,⟨powerIntervalFromScaled (1162326115476250841/1000000000000000000:ℚ) (12461560728334,12465597791907), powerIntervalFromScaled (239452175087835281/200000000000000000:ℚ) (13013295896681,13018341806264)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (191/256:ℚ) (5311702564611,5327283562311), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (213274627003/137053184000:ℚ) (25876625021525,25991307844888), powerIntervalFromScaled (3338225391/2141456000:ℚ) (25973709348980,26089276851144)⟩,⟨powerIntervalFromScaled (852437302214294543/1000000000000000000:ℚ) (7914298399726,7917019716328), powerIntervalFromScaled (882242298605782141/1000000000000000000:ℚ) (8323000318769,8325246049354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (592742969393/411159552000:ℚ) (21955354745062,22035809991041), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22044277013885,22125474065856)⟩,⟨powerIntervalFromScaled (460310274567994543/1000000000000000000:ℚ) (3208706911497,3214072050222), powerIntervalFromScaled (485862020076982141/1000000000000000000:ℚ) (3473001908614,3478404295281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67495065491/41115955200:ℚ) (29027693156492,29171928471563), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29147966723904,29293363024793)⟩,⟨powerIntervalFromScaled (1167544115710994543/1000000000000000000:ℚ) (12543488771887,12547673401110), powerIntervalFromScaled (1202650915970682141/1000000000000000000:ℚ) (13099093640198,13104299567595)⟩⟩]))

private theorem secondRRLRRRRChecked : secondRRLRRRR.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split secondRRLRRRL secondRRLRRRR

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRRLChecked secondRRLRRRRChecked

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (193/256:ℚ) (5432571643218,5447939661890)⟩ ![
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (25973709348980,26089276851144), powerIntervalFromScaled (42803644609/27410636800:ℚ) (26070988164587,26187443826157)⟩,⟨powerIntervalFromScaled (85532222716632659/100000000000000000:ℚ) (7953571759940,7956248696961), powerIntervalFromScaled (221316110232674853/250000000000000000:ℚ) (8364804976044,8367000374720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22044277013885,22125474065856), powerIntervalFromScaled (594973757519/411159552000:ℚ) (22133391557808,22215333707508)⟩,⟨powerIntervalFromScaled (46237899365682659/100000000000000000:ℚ) (3229856713386,3235225977192), powerIntervalFromScaled (122013357266449853/250000000000000000:ℚ) (3495976221893,3501380416116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29147966723904,29293363024793), powerIntervalFromScaled (338774631329/205579776000:ℚ) (29268506334116,29415068527251)⟩,⟨powerIntervalFromScaled (117274796465872659/100000000000000000:ℚ) (12625363627671,12629696515035), powerIntervalFromScaled (302006727760024853/250000000000000000:ℚ) (13184845322500,13190212009841)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (193/256:ℚ) (5432571643218,5447939661890), powerIntervalFromScaled (97/128:ℚ) (5493554173516,5508810002598)⟩ ![
    ⟨⟨powerIntervalFromScaled (42803644609/27410636800:ℚ) (26070988164587,26187443826157), powerIntervalFromScaled (107195010533/68526592000:ℚ) (26168461519077,26285808825008)⟩,⟨powerIntervalFromScaled (429092910637863069/500000000000000000:ℚ) (7992615715311,7995248249774), powerIntervalFromScaled (444132605433374679/500000000000000000:ℚ) (8406379722245,8408524761650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (594973757519/411159552000:ℚ) (22133391557808,22215333707508), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22222698430958,22305388974721)⟩,⟨powerIntervalFromScaled (232213080298913069/500000000000000000:ℚ) (3250829546469,3256202699796), powerIntervalFromScaled (245111612919024679/500000000000000000:ℚ) (3518771279250,3524177047596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (338774631329/205579776000:ℚ) (29268506334116,29415068527251), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29389312063741,29537045062165)⟩,⟨powerIntervalFromScaled (588968819114313069/500000000000000000:ℚ) (12707183137648,12711664965069), powerIntervalFromScaled (606694417291224679/500000000000000000:ℚ) (13270548714574,13276076893073)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5493554173516,5508810002598), powerIntervalFromScaled (195/256:ℚ) (5554902434637,5570042244912)⟩ ![
    ⟨⟨powerIntervalFromScaled (107195010533/68526592000:ℚ) (26168461519077,26285808825008), powerIntervalFromScaled (214761819087/137053184000:ℚ) (26266129463108,26384371902699)⟩,⟨powerIntervalFromScaled (53814253624451167/62500000000000000:ℚ) (8031428438053,8034016555405), powerIntervalFromScaled (222811144919168549/250000000000000000:ℚ) (8447722641677,8449817303310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22222698430958,22305388974721), powerIntervalFromScaled (119440909129/82231910400:ℚ) (22312197687376,22395639926127)⟩,⟨powerIntervalFromScaled (29153234323707417/62500000000000000:ℚ) (3271623678493,3277000491831), powerIntervalFromScaled (123092845504868549/250000000000000000:ℚ) (3541385264691,3546792380184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29389312063741,29537045062165), powerIntervalFromScaled (113357978401/68526592000:ℚ) (29510383989264,29659292712627)⟩,⟨powerIntervalFromScaled (73944569528601167/62500000000000000:ℚ) (12788945155695,12793576594544), powerIntervalFromScaled (304684165167368549/250000000000000000:ℚ) (13356201599301,13361891989282)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (195/256:ℚ) (5554902434637,5570042244912), powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045)⟩ ![
    ⟨⟨powerIntervalFromScaled (214761819087/137053184000:ℚ) (26266129463108,26384371902699), powerIntervalFromScaled (53783404277/34263296000:ℚ) (26363992047259,26483133114152)⟩,⟨powerIntervalFromScaled (172769782178406679/200000000000000000:ℚ) (8070008115400,8072551809454), powerIntervalFromScaled (894202518763620147/1000000000000000000:ℚ) (8488831833701,8490876107869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119440909129/82231910400:ℚ) (22312197687376,22395639926127), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22401889381017,22486086620266)⟩,⟨powerIntervalFromScaled (93691146663766679/200000000000000000:ℚ) (3292237397714,3297617647544), powerIntervalFromScaled (494497869375020147/1000000000000000000:ℚ) (3563816382594,3569224624657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (113357978401/68526592000:ℚ) (29510383989264,29659292712627), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29631722187049,29781811561595)⟩,⟨powerIntervalFromScaled (237654872701526679/200000000000000000:ℚ) (12870647547473,12875429258603), powerIntervalFromScaled (1224070363507920147/1000000000000000000:ℚ) (13441801771352,13447655082271)⟩⟩]))

private theorem secondRRRLLLLChecked : secondRRRLLLL.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045), powerIntervalFromScaled (197/256:ℚ) (5678697351988,5693593549992)⟩ ![
    ⟨⟨powerIntervalFromScaled (53783404277/34263296000:ℚ) (26363992047259,26483133114152), powerIntervalFromScaled (215505415129/137053184000:ℚ) (26462049322039,26582092514209)⟩,⟨powerIntervalFromScaled (108331044210856519/125000000000000000:ℚ) (8108352949523,8110852222401), powerIntervalFromScaled (224284749917558821/250000000000000000:ℚ) (8529705412656,8531699298420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22401889381017,22486086620266), powerIntervalFromScaled (599435333771/411159552000:ℚ) (22491773565751,22576729115585)⟩,⟨powerIntervalFromScaled (58804760882831519/125000000000000000:ℚ) (3312669012733,3318052481471), powerIntervalFromScaled (124150664951958821/250000000000000000:ℚ) (3586062857548,3591472011946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29631722187049,29781811561595), powerIntervalFromScaled (341373239077/205579776000:ℚ) (29753326733331,29904601691897)⟩,⟨powerIntervalFromScaled (149177670958231519/125000000000000000:ℚ) (12952288190347,12957220824117), powerIntervalFromScaled (307347479359758821/250000000000000000:ℚ) (13527347037092,13533363967565)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (197/256:ℚ) (5678697351988,5693593549992), powerIntervalFromScaled (99/128:ℚ) (5741144606316,5755913167546)⟩ ![
    ⟨⟨powerIntervalFromScaled (215505415129/137053184000:ℚ) (26462049322039,26582092514209), powerIntervalFromScaled (4317544263/2741063680:ℚ) (26560301337881,26681250157632)⟩,⟨powerIntervalFromScaled (434713180106452563/500000000000000000:ℚ) (8146461157446,8148916019525), powerIntervalFromScaled (225013498519216307/250000000000000000:ℚ) (8570341507769,8572285012884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (599435333771/411159552000:ℚ) (22491773565751,22576729115585), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22581850295360,22667567470442)⟩,⟨powerIntervalFromScaled (236199392292052563/500000000000000000:ℚ) (3332916852318,3338303328262), powerIntervalFromScaled (124671431339466307/250000000000000000:ℚ) (3608122934184,3613532792968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (341373239077/205579776000:ℚ) (29753326733331,29904601691897), powerIntervalFromScaled (57003815169/34263296000:ℚ) (29875197704228,30027663186225)⟩,⟨powerIntervalFromScaled (599277050671052563/500000000000000000:ℚ) (13033864973257,13038949169561), powerIntervalFromScaled (308673824234041307/250000000000000000:ℚ) (13612835214457,13619016452286)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5741144606316,5755913167546), powerIntervalFromScaled (199/256:ℚ) (5803958787689,5818595796310)⟩ ![
    ⟨⟨powerIntervalFromScaled (4317544263/2741063680:ℚ) (26560301337881,26681250157632), powerIntervalFromScaled (216249011171/137053184000:ℚ) (26658748145145,26780606099105)⟩,⟨powerIntervalFromScaled (87218290443401761/100000000000000000:ℚ) (8184330970958,8186741440812), powerIntervalFromScaled (225736868450212749/250000000000000000:ℚ) (8610738263080,8612631403943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22581850295360,22667567470442), powerIntervalFromScaled (601666121897/411159552000:ℚ) (22672119623545,22758601743103)⟩,⟨powerIntervalFromScaled (47433780018191761/100000000000000000:ℚ) (3352979265242,3358368542510), powerIntervalFromScaled (125186759550162749/250000000000000000:ℚ) (3629994877016,3635405238469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (29875197704228,30027663186225), powerIntervalFromScaled (342672542951/205579776000:ℚ) (29997335175730,30150996127141)⟩,⟨powerIntervalFromScaled (120367254106871761/100000000000000000:ℚ) (13115375796632,13120612184925), powerIntervalFromScaled (309996619151112749/250000000000000000:ℚ) (13698264132876,13704610355074)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (199/256:ℚ) (5803958787689,5818595796310), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (216249011171/137053184000:ℚ) (26658748145145,26780606099105), powerIntervalFromScaled (27077601149/17131648000:ℚ) (26757389794115,26880160393231)⟩,⟨powerIntervalFromScaled (54682372527507539/62500000000000000:ℚ) (8221960636542,8224326740884), powerIntervalFromScaled (905819410794199159/1000000000000000000:ℚ) (8650893837351,8652736638942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (601666121897/411159552000:ℚ) (22672119623545,22758601743103), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22762581603920,22849831991741)⟩,⟨powerIntervalFromScaled (29765944267507539/62500000000000000:ℚ) (3372854620132,3378246498609), powerIntervalFromScaled (502786570645199159/1000000000000000000:ℚ) (3651676970280,3657087638857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (342672542951/205579776000:ℚ) (29997335175730,30150996127141), powerIntervalFromScaled (42915274361/25697472000:ℚ) (30119739223706,30274600597075)⟩,⟨powerIntervalFromScaled (75548541468663789/62500000000000000:ℚ) (13196818572279,13202207771604), powerIntervalFromScaled (1245263431178599159/1000000000000000000:ℚ) (13783631633150,13790143505965)⟩⟩]))

private theorem secondRRRLLLRChecked : secondRRRLLLR.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRRLLL : SmallRowFastTree := .split secondRRRLLLL secondRRRLLLR

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLLChecked secondRRRLLLRChecked

private def secondRRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (201/256:ℚ) (5930689113841,5945051183980)⟩ ![
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (26757389794115,26880160393231), powerIntervalFromScaled (216992607213/137053184000:ℚ) (26856226335004,26979913094536)⟩,⟨powerIntervalFromScaled (43881575122262969/50000000000000000:ℚ) (8259348415279,8261670188906), powerIntervalFromScaled (181733955428728707/200000000000000000:ℚ) (8690806404002,8692598899831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22762581603920,22849831991741), powerIntervalFromScaled (603896910023/411159552000:ℚ) (22853236290013,22941258274441)⟩,⟨powerIntervalFromScaled (23907534171287969/50000000000000000:ℚ) (3392541305307,3397935590582), powerIntervalFromScaled (100960859026828707/200000000000000000:ℚ) (3673167517799,3678578304068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (30119739223706,30274600597075), powerIntervalFromScaled (4586291291/2741063680:ℚ) (30242409923904,30398476678325)⟩,⟨powerIntervalFromScaled (60693322270217969/50000000000000000:ℚ) (13278191223288,13283733842305), powerIntervalFromScaled (250105227104508707/200000000000000000:ℚ) (13868935567370,13875613746315)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (201/256:ℚ) (5930689113841,5945051183980), powerIntervalFromScaled (101/128:ℚ) (5994605846654,6008824488230)⟩ ![
    ⟨⟨powerIntervalFromScaled (216992607213/137053184000:ℚ) (26856226335004,26979913094536), powerIntervalFromScaled (108682202617/68526592000:ℚ) (26955257817951,27079864257467)⟩,⟨powerIntervalFromScaled (88032350478719113/100000000000000000:ℚ) (8296492582787,8298770068523), powerIntervalFromScaled (911498545067964271/1000000000000000000:ℚ) (8730474151020,8732216383066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (603896910023/411159552000:ℚ) (22853236290013,22941258274441), powerIntervalFromScaled (302506152043/205579776000:ℚ) (22944083735272,23032880649198)⟩,⟨powerIntervalFromScaled (48002450028809113/100000000000000000:ℚ) (3412037728625,3417434231939), powerIntervalFromScaled (506800184241064271/1000000000000000000:ℚ) (3694464842816,3699875563406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4586291291/2741063680:ℚ) (30242409923904,30398476678325), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30365347351948,30522624453058)⟩,⟨powerIntervalFromScaled (121894186367719113/100000000000000000:ℚ) (13359491683935,13365188320945), powerIntervalFromScaled (1255774564627064271/1000000000000000000:ℚ) (13954173798807,13961018928680)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5994605846654,6008824488230), powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292)⟩ ![
    ⟨⟨powerIntervalFromScaled (108682202617/68526592000:ℚ) (26955257817951,27079864257467), powerIntervalFromScaled (3207470607/2015488000:ℚ) (27153905810211,27280362185600)⟩,⟨powerIntervalFromScaled (218930035233600863/250000000000000000:ℚ) (8233007648644,8235360680462), powerIntervalFromScaled (462170255919337537/500000000000000000:ℚ) (8911275877348,8912785678911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (22944083735272,23032880649198), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23126357116650,23216713906405)⟩,⟨powerIntervalFromScaled (118650683166625863/250000000000000000:ℚ) (3355723408883,3361113055575), powerIntervalFromScaled (258987841959587537/500000000000000000:ℚ) (3814433174895,3819840184102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30365347351948,30522624453058), powerIntervalFromScaled (1695690209/1007744000:ℚ) (30612022693470,30771735410998)⟩,⟨powerIntervalFromScaled (304182273583525863/250000000000000000:ℚ) (13324027185300,13329656547337), powerIntervalFromScaled (636738917189237537/500000000000000000:ℚ) (14242902958780,14250319283283)⟩⟩])

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292), powerIntervalFromScaled (103/128:ℚ) (6253956712887,6267561416853)⟩ ![
    ⟨⟨powerIntervalFromScaled (3207470607/2015488000:ℚ) (27153905810211,27280362185600), powerIntervalFromScaled (109425798659/68526592000:ℚ) (27353334170551,27481654611643)⟩,⟨powerIntervalFromScaled (880913947604004043/1000000000000000000:ℚ) (8304646567566,8306914298393), powerIntervalFromScaled (929929537679010457/1000000000000000000:ℚ) (8990330217235,8991736691755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23126357116650,23216713906405), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23309402173946,23401332225523)⟩,⟨powerIntervalFromScaled (478159078247904043/1000000000000000000:ℚ) (3392628571439,3398022867008), powerIntervalFromScaled (521897299067010457/1000000000000000000:ℚ) (3856819002688,3862223365787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (30612022693470,30771735410998), powerIntervalFromScaled (34722010651/20557977600:ℚ) (30859765850856,31021934125641)⟩,⟨powerIntervalFromScaled (1226725635929904043/1000000000000000000:ℚ) (13484480498058,13490415339103), powerIntervalFromScaled (1283957489078810457/1000000000000000000:ℚ) (14414698827966,14422459124834)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6253956712887,6267561416853), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (109425798659/68526592000:ℚ) (27353334170551,27481654611643), powerIntervalFromScaled (2744939917/1713164800:ℚ) (27553543297472,27683741968366)⟩,⟨powerIntervalFromScaled (443010534894149/500000000000000:ℚ) (8375281666105,8377464402951), powerIntervalFromScaled (935431752281045897/1000000000000000000:ℚ) (9068372824740,9069676293713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23309402173946,23401332225523), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23493219331728,23586736067285)⟩,⟨powerIntervalFromScaled (240813935063899/500000000000000:ℚ) (3428748374935,3434146648999), powerIntervalFromScaled (525731162172945897/1000000000000000000:ℚ) (3898399841080,3903800943076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (30859765850856,31021934125641), powerIntervalFromScaled (21782463149/12848736000:ℚ) (31108577424767,31273221249669)⟩,⟨powerIntervalFromScaled (618332118909399/500000000000000:ℚ) (13644605055437,13650847556610), powerIntervalFromScaled (1294379680411345897/1000000000000000000:ℚ) (14586197748628,14594304435294)⟩⟩])

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264)⟩ ![
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (27553543297472,27683741968366), powerIntervalFromScaled (110169394701/68526592000:ℚ) (27754533588323,27886624687306)⟩,⟨powerIntervalFromScaled (111380163554095373/125000000000000000:ℚ) (8444899922025,8446998032703), powerIntervalFromScaled (470423469496569913/500000000000000000:ℚ) (9145389802544,9146590653150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23493219331728,23586736067285), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23677809013243,23772925891014)⟩,⟨powerIntervalFromScaled (60626113982295373/125000000000000000:ℚ) (3464071098444,3469472722244), powerIntervalFromScaled (264738529681969913/500000000000000000:ℚ) (3939163084300,3944560356581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (31108577424767,31273221249669), powerIntervalFromScaled (58303119043/34263296000:ℚ) (31358458013960,31525597433719)⟩,⟨powerIntervalFromScaled (155818090145282873/125000000000000000:ℚ) (13804384905920,13810937167245), powerIntervalFromScaled (652372106817219913/500000000000000000:ℚ) (14757383093912,14765838502922)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264), powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931)⟩ ![
    ⟨⟨powerIntervalFromScaled (110169394701/68526592000:ℚ) (27754533588323,27886624687306), powerIntervalFromScaled (55270596361/34263296000:ℚ) (27956305439315,28090303198776)⟩,⟨powerIntervalFromScaled (895974466312378061/1000000000000000000:ℚ) (8513488537572,8515502449767), powerIntervalFromScaled (11827186039397941/12500000000000000:ℚ) (9221367477507,9222466161688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23677809013243,23772925891014), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23863171640429,23959902154624)⟩,⟨powerIntervalFromScaled (488302008804378061/1000000000000000000:ℚ) (3498585319679,3503989705119), powerIntervalFromScaled (6664184734207941/12500000000000000:ℚ) (3979096420137,3984489339517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (31358458013960,31525597433719), powerIntervalFromScaled (87779504533/51394944000:ℚ) (31609408215293,31779063326391)⟩,⟨powerIntervalFromScaled (1256366908876078061/1000000000000000000:ℚ) (13963804266238,13970668307088), powerIntervalFromScaled (16438136198916691/12500000000000000:ℚ) (14928238405048,14937044784483)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931), powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343)⟩ ![
    ⟨⟨powerIntervalFromScaled (55270596361/34263296000:ℚ) (27956305439315,28090303198776), powerIntervalFromScaled (110912990743/68526592000:ℚ) (28158859245521,28294777931868)⟩,⟨powerIntervalFromScaled (900820347999080233/1000000000000000000:ℚ) (8581034937425,8582965137761), powerIntervalFromScaled (237853843011095571/250000000000000000:ℚ) (9296292398604,9297289432143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23863171640429,23959902154624), powerIntervalFromScaled (309198516421/205579776000:ℚ) (24049307633922,24147665314636)⟩,⟨powerIntervalFromScaled (491506968110480233/1000000000000000000:ℚ) (3532279911278,3537686509955), powerIntervalFromScaled (134176027580295571/250000000000000000:ℚ) (4018187826326,4023575914083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (31609408215293,31779063326391), powerIntervalFromScaled (176208661003/102789888000:ℚ) (31861428623746,32033619574264)⟩,⟨powerIntervalFromScaled (1266130625596880233/1000000000000000000:ℚ) (14122847518678,14130025278221), powerIntervalFromScaled (331324884070995571/250000000000000000:ℚ) (15098747388697,15107906902604)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (110912990743/68526592000:ℚ) (28158859245521,28294777931868), powerIntervalFromScaled (27821197191/17131648000:ℚ) (28362195400887,28500049314466)⟩,⟨powerIntervalFromScaled (905578759828046507/1000000000000000000:ℚ) (8647526766707,8649373799805), powerIntervalFromScaled (956568194874290079/1000000000000000000:ℚ) (9370151334988,9371047296578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (24049307633922,24147665314636), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24236217413066,24336215826185)⟩,⟨powerIntervalFromScaled (494623598668146507/1000000000000000000:ℚ) (3565144037305,3570552339530), powerIntervalFromScaled (540184846046190079/1000000000000000000:ℚ) (4056425567139,4061808388040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (31861428623746,32033619574264), powerIntervalFromScaled (2947638549/1713164800:ℚ) (32114519832430,32289266821913)⟩,⟨powerIntervalFromScaled (1275835697650546507/1000000000000000000:ℚ) (14281499208491,14288992546137), powerIntervalFromScaled (1335489945618990079/1000000000000000000:ℚ) (15268893914418,15278408643234)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825)⟩ ![
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (28362195400887,28500049314466), powerIntervalFromScaled (22331317357/13705318400:ℚ) (28566314298239,28706117773248)⟩,⟨powerIntervalFromScaled (36409980394688743/40000000000000000:ℚ) (8712951889113,8714716356653), powerIntervalFromScaled (38465325709049217/40000000000000000:ℚ) (9442931274100,9443726804411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24236217413066,24336215826185), powerIntervalFromScaled (311429304547/205579776000:ℚ) (24423901395922,24525554143026)⟩,⟨powerIntervalFromScaled (19906068443404743/40000000000000000:ℚ) (3597167149967,3602576683783), powerIntervalFromScaled (21743071188161217/40000000000000000:ℚ) (4093798190163,4099175351486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (32114519832430,32289266821913), powerIntervalFromScaled (177507964877/102789888000:ℚ) (32368682432598,32546005711918)⟩,⟨powerIntervalFromScaled (51419278120860743/40000000000000000:ℚ) (14439744041386,14447554737234), powerIntervalFromScaled (53824877463729217/40000000000000000:ℚ) (15438662012183,15448533953172)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (22331317357/13705318400:ℚ) (28566314298239,28706117773248), powerIntervalFromScaled (56014192403/34263296000:ℚ) (28771216329288,28912983733700)⟩,⟨powerIntervalFromScaled (914832407885863649/1000000000000000000:ℚ) (8777298385093,8778980944864), powerIntervalFromScaled (60413125533315191/62500000000000000:ℚ) (9514619419882,9515315220622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (24423901395922,24525554143026), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24612359999274,24715680717550)⟩,⟨powerIntervalFromScaled (500591117654163649/1000000000000000000:ℚ) (3628338986519,3633749316708), powerIntervalFromScaled (34179981682377691/62500000000000000:ℚ) (4130294523269,4135665673812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (32368682432598,32546005711918), powerIntervalFromScaled (89078808407/51394944000:ℚ) (32623917013663,32803836884879)⟩,⟨powerIntervalFromScaled (1295069221321763649/1000000000000000000:ℚ) (14597566881086,14605696636376), powerIntervalFromScaled (84730957728183941/62500000000000000:ℚ) (15608035869994,15618266937674)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (56014192403/34263296000:ℚ) (28771216329288,28912983733700), powerIntervalFromScaled (7048248803/4282912000:ℚ) (29183371353791,29329109855612)⟩,⟨powerIntervalFromScaled (180633067946357127/200000000000000000:ℚ) (8613782396512,8615671730844), powerIntervalFromScaled (992344810591843287/1000000000000000000:ℚ) (9888042518359,9888206141711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24612359999274,24715680717550), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24991602728281,25098300442414)⟩,⟨powerIntervalFromScaled (97455941346077127/200000000000000000:ℚ) (3487859173427,3493262754450), powerIntervalFromScaled (569263869272043287/1000000000000000000:ℚ) (4380321647037,4385639088838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (32623917013663,32803836884879), powerIntervalFromScaled (11216057543/6424368000:ℚ) (33137604466986,33322778632256)⟩,⟨powerIntervalFromScaled (257687081633857127/200000000000000000:ℚ) (14488305088318,14496213686968), powerIntervalFromScaled (1391711688256243287/1000000000000000000:ℚ) (16218372545509,16229920001480)⟩⟩])

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (29183371353791,29329109855612), powerIntervalFromScaled (11351557689/6852659200:ℚ) (29598663586065,29748431060434)⟩,⟨powerIntervalFromScaled (182311271179482979/200000000000000000:ℚ) (8731285428744,8733026630039), powerIntervalFromScaled (1002016089875872417/1000000000000000000:ℚ) (10029508408001,10029551905159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24991602728281,25098300442414), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25373948909177,25484078592869)⟩,⟨powerIntervalFromScaled (98475898669282979/200000000000000000:ℚ) (3541470741054,3546877861236), powerIntervalFromScaled (575580843119372417/1000000000000000000:ℚ) (4451720406318,4457018607606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (33137604466986,33322778632256), powerIntervalFromScaled (30126037427/17131648000:ℚ) (33655586871296,33846097149757)⟩,⟨powerIntervalFromScaled (261395933443382979/200000000000000000:ℚ) (14794387642930,14802918820204), powerIntervalFromScaled (1411782698808172417/1000000000000000000:ℚ) (16561696641355,16573999560585)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (11351557689/6852659200:ℚ) (29598663586065,29748431060434), powerIntervalFromScaled (28564793233/17131648000:ℚ) (30017096120389,30170950709726)⟩,⟨powerIntervalFromScaled (459796051984284473/500000000000000000:ℚ) (8844286122850,8845882677201), powerIntervalFromScaled (1011331968790361819/1000000000000000000:ℚ) (10166216498910,10166463175889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25373948909177,25484078592869), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25759401831178,25873018739687)⟩,⟨powerIntervalFromScaled (248560318139884473/500000000000000000:ℚ) (3591544318149,3596953666148), powerIntervalFromScaled (581538771786461819/1000000000000000000:ℚ) (4519395867283,4524674277694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (33655586871296,33846097149757), powerIntervalFromScaled (45513882109/25697472000:ℚ) (34177868876784,34373797492261)⟩,⟨powerIntervalFromScaled (662642216245834473/500000000000000000:ℚ) (15098495652849,15107654643295), powerIntervalFromScaled (1431616647043861819/1000000000000000000:ℚ) (16903192949143,16916257725926)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (28564793233/17131648000:ℚ) (30017096120389,30170950709726), powerIntervalFromScaled (57501384487/34263296000:ℚ) (30438672033858,30596672146605)⟩,⟨powerIntervalFromScaled (92727114578721849/100000000000000000:ℚ) (8952700779419,8954156564853), powerIntervalFromScaled (15942044790704593/15625000000000000:ℚ) (10298237120406,10298682583128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25759401831178,25873018739687), powerIntervalFromScaled (160733925557/102789888000:ℚ) (26147964763885,26265124432594)⟩,⟨powerIntervalFromScaled (50150171686611849/100000000000000000:ℚ) (3638013022606,3643423519755), powerIntervalFromScaled (18348002975124811/31250000000000000:ℚ) (4583269787974,4588528152932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (34177868876784,34373797492261), powerIntervalFromScaled (18335483231/10278988800:ℚ) (34704455105313,34905884684213)⟩,⟨powerIntervalFromScaled (134334842142671849/100000000000000000:ℚ) (15400516113598,15410307550176), powerIntervalFromScaled (22675189380717093/15625000000000000:ℚ) (17242741292053,17256573672503)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (57501384487/34263296000:ℚ) (30438672033858,30596672146605), powerIntervalFromScaled (14468295627/8565824000:ℚ) (30863394386593,31025598695958)⟩,⟨powerIntervalFromScaled (934592066905892653/1000000000000000000:ℚ) (9056449008969,9057768279759), powerIntervalFromScaled (514445614393113199/500000000000000000:ℚ) (10425480229530,10426119645942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (26147964763885,26265124432594), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26539640957533,26660399200541)⟩,⟨powerIntervalFromScaled (505521339908592653/1000000000000000000:ℚ) (3680814313115,3686225096631), powerIntervalFromScaled (296185639622263199/500000000000000000:ℚ) (4643268079766,4648506423932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (34704455105313,34905884684213), powerIntervalFromScaled (7693922341/4282912000:ℚ) (35235350150794,35442363720028)⟩,⟨powerIntervalFromScaled (1361170374051392653/1000000000000000000:ℚ) (15700338298465,15710766219968), powerIntervalFromScaled (735283865596613199/500000000000000000:ℚ) (17580223767465,17594828856655)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (30863394386593,31025598695958), powerIntervalFromScaled (58244980529/34263296000:ℚ) (31291266221941,31457733664664)⟩,⟨powerIntervalFromScaled (188310695163182583/200000000000000000:ℚ) (9155453694572,9156641065427), powerIntervalFromScaled (1037131526135623361/1000000000000000000:ℚ) (10547858995532,10548687111162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26539640957533,26660399200541), powerIntervalFromScaled (162964713683/102789888000:ℚ) (26934433643245,27058846551967)⟩,⟨powerIntervalFromScaled (101835626581982583/200000000000000000:ℚ) (3719889937806,3725300343786), powerIntervalFromScaled (597242814865923361/1000000000000000000:ℚ) (4699320752801,4704539363319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (35235350150794,35442363720028), powerIntervalFromScaled (92976720029/51394944000:ℚ) (35770558579548,35983239564480)⟩,⟨powerIntervalFromScaled (275749810447202583/200000000000000000:ℚ) (15997853699739,16008921558246), powerIntervalFromScaled (1489682116117223361/1000000000000000000:ℚ) (17915524689318,17930906958465)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (58244980529/34263296000:ℚ) (31291266221941,31457733664664), powerIntervalFromScaled (1172335571/685265920:ℚ) (31722290566677,31893080341804)⟩,⟨powerIntervalFromScaled (948154003213757883/1000000000000000000:ℚ) (9249640958316,9250701388446), powerIntervalFromScaled (1045010253971726617/1000000000000000000:ℚ) (10665289764594,10666300918231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (26934433643245,27058846551967), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27332346033269,27460469975058)⟩,⟨powerIntervalFromScaled (512470745344157883/1000000000000000000:ℚ) (3755185891739,3760595437957), powerIntervalFromScaled (601749217297126617/1000000000000000000:ℚ) (4751361869053,4756561278594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (35770558579548,35983239564480), powerIntervalFromScaled (46813185983/25697472000:ℚ) (36310084930667,36528517153082)⟩,⟨powerIntervalFromScaled (1396083238974457883/1000000000000000000:ℚ) (16292955973424,16304666641800), powerIntervalFromScaled (1508553935099526617/1000000000000000000:ℚ) (18248530533799,18264693827508)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172335571/685265920:ℚ) (31722290566677,31893080341804), powerIntervalFromScaled (927505853/535364000:ℚ) (32593808809706,32773421889963)⟩,⟨powerIntervalFromScaled (458424528333737231/500000000000000000:ℚ) (8805660863607,8807307100121), powerIntervalFromScaled (548351960229322269/500000000000000000:ℚ) (11445882981197,11448158316766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27332346033269,27460469975058), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (238927301663337231/500000000000000000:ℚ) (3389463939508,3394857859657), powerIntervalFromScaled (323343810193672269/500000000000000000:ℚ) (5280140750598,5285099086379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (36310084930667,36528517153082), powerIntervalFromScaled (296642737/160609200:ℚ) (37402109422315,37632297160741)⟩,⟨powerIntervalFromScaled (687814246533237231/500000000000000000:ℚ) (15944909966641,15955863345141), powerIntervalFromScaled (791295723768222269/500000000000000000:ℚ) (19573531607367,19592889789213)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T13Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T13Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T13Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T13Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T13Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T13Pack4Fast.wy smallRowParametersB5T13Pack4Fast.wz smallRowParametersB5T13Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB5T14Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(7879194273129/8000000000000:ℚ),(3331138273129/8000000000000:ℚ),(643/40000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1851535555624,1866049292571), powerIntervalFromScaled (31885837/160609200:ℚ) (304303669934,309263677616)⟩,⟨powerIntervalFromScaled (15215183496587231/500000000000000000:ℚ) (59960973292,60413582896), powerIntervalFromScaled (177126246893024853/250000000000000000:ℚ) (6035801711360,6040282112224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (3978399/2141456000:ℚ) (12619385,13438422)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (140986125754924853/250000000000000000:ℚ) (4320483518888,4325815769846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (994636483669,1005321169876), powerIntervalFromScaled (44982853/535364000:ℚ) (47500624387,48691745128)⟩,⟨powerIntervalFromScaled (2375031219237231/500000000000000000:ℚ) (3945430068,3991141737), powerIntervalFromScaled (155608043825649853/250000000000000000:ℚ) (4992532351128,4997631987670)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (304303669934,309263677616), powerIntervalFromScaled (12240313/200761500:ℚ) (23759763731,24433798994)⟩,⟨powerIntervalFromScaled (517711420162394543/1000000000000000000:ℚ) (3811582295789,3816989458216), powerIntervalFromScaled (453144331101563229/500000000000000000:ℚ) (8657460570255,8659295113687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/2141456000:ℚ) (12619385,13438422), powerIntervalFromScaled (747574441/3212184000:ℚ) (428948057345,435247379465)⟩,⟨powerIntervalFromScaled (476630062115294543/1000000000000000000:ℚ) (3376745854301,3382138221862), powerIntervalFromScaled (437680516251513229/500000000000000000:ℚ) (8228061701686,8230420589001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44982853/535364000:ℚ) (47500624387,48691745128), powerIntervalFromScaled (18788821/107072800:ℚ) (233085897133,237177667451)⟩,⟨powerIntervalFromScaled (496437033316694543/1000000000000000000:ℚ) (3584310684228,3589719774144), powerIntervalFromScaled (440115734477163229/500000000000000000:ℚ) (8295221801788,8297500806746)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB5T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (23759763731,24433798994), powerIntervalFromScaled (306312941/1606092000:ℚ) (279031375955,283693308014)⟩,⟨powerIntervalFromScaled (845237885652981199/1000000000000000000:ℚ) (7816560221860,7819390739211), powerIntervalFromScaled (49488236362301061/50000000000000000:ℚ) (9850398952600,9850617174305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (428948057345,435247379465), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1023911446719,1034771638126)⟩,⟨powerIntervalFromScaled (770130052641781199/1000000000000000000:ℚ) (6820295223678,6824132291018), powerIntervalFromScaled (47462294894231061/50000000000000000:ℚ) (9265251396832,9266290651644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (233085897133,237177667451), powerIntervalFromScaled (5106487/16730125:ℚ) (770523301413,779721565921)⟩,⟨powerIntervalFromScaled (795635059862281199/1000000000000000000:ℚ) (7153759512995,7157282030131), powerIntervalFromScaled (48441605695291061/50000000000000000:ℚ) (9546682770371,9547333708978)⟩⟩]

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB5T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (279031375955,283693308014), powerIntervalFromScaled (1433642201/6424368000:ℚ) (391740425940,397660347360)⟩,⟨powerIntervalFromScaled (951038620264706601/1000000000000000000:ℚ) (9290899440849,9291903820701), powerIntervalFromScaled (987462496383919341/1000000000000000000:ℚ) (9816847778313,9817114484835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1023911446719,1034771638126), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1216083591857,1228003795647)⟩,⟨powerIntervalFromScaled (868004275436006601/1000000000000000000:ℚ) (8126946160400,8129423797767), powerIntervalFromScaled (912974489307519341/1000000000000000000:ℚ) (8751194036922,8752909909131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (770523301413,779721565921), powerIntervalFromScaled (144618763/428291200:ℚ) (958359961181,968821585404)⟩,⟨powerIntervalFromScaled (893922496460306601/1000000000000000000:ℚ) (8484937392710,8486986452841), powerIntervalFromScaled (938313303838119341/1000000000000000000:ℚ) (9109329678483,9110578695048)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658)⟩ ![
    ⟨⟨powerIntervalFromScaled (1433642201/6424368000:ℚ) (391740425940,397660347360), powerIntervalFromScaled (3075674839/12848736000:ℚ) (455840418085,462404476798)⟩,⟨powerIntervalFromScaled (967919314143731053/1000000000000000000:ℚ) (9533507595331,9534176987430), powerIntervalFromScaled (246732442453203721/250000000000000000:ℚ) (9809089356231,9809367250516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1216083591857,1228003795647), powerIntervalFromScaled (13412577549/34263296000:ℚ) (1318850331909,1331277775467)⟩,⟨powerIntervalFromScaled (881031984276831053/1000000000000000000:ℚ) (8306276952877,8308542731804), powerIntervalFromScaled (226123863305278721/250000000000000000:ℚ) (8632374824338,8634240875548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/428291200:ℚ) (958359961181,968821585404), powerIntervalFromScaled (1515651109/4282912000:ℚ) (1060566232454,1071640688010)⟩,⟨powerIntervalFromScaled (906995693022531053/1000000000000000000:ℚ) (8667357789459,8669179872582), powerIntervalFromScaled (232566954072178721/250000000000000000:ℚ) (8995122130717,8996522309133)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (3075674839/12848736000:ℚ) (455840418085,462404476798), powerIntervalFromScaled (821016319/3212184000:ℚ) (525183375173,532396824168)⟩,⟨powerIntervalFromScaled (485862881257155499/500000000000000000:ℚ) (9588487290485,9589079500103), powerIntervalFromScaled (39627231531579221/40000000000000000:ℚ) (9863759117192,9863957985397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13412577549/34263296000:ℚ) (1318850331909,1331277775467), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1426107017662,1439024140029)⟩,⟨powerIntervalFromScaled (440531515464105499/500000000000000000:ℚ) (8306705802616,8308971068046), powerIntervalFromScaled (36175191876283221/40000000000000000:ℚ) (8630757666434,8632625745132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1515651109/4282912000:ℚ) (1060566232454,1071640688010), powerIntervalFromScaled (396278647/1070728000:ℚ) (1168354041823,1180025113641)⟩,⟨powerIntervalFromScaled (453481466783505499/500000000000000000:ℚ) (8666899133943,8668721794867), powerIntervalFromScaled (37208328274103221/40000000000000000:ℚ) (8994277669509,8995678957737)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB5T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (19/64:ℚ) (725703193546,734570186553)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (525183375173,532396824168), powerIntervalFromScaled (3492455713/12848736000:ℚ) (599824614870,607689285062)⟩,⟨powerIntervalFromScaled (121803285049095243/125000000000000000:ℚ) (9627553923797,9628091008922), powerIntervalFromScaled (496667419524855563/500000000000000000:ℚ) (9902499187038,9902641786451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1426107017662,1439024140029), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1537879733794,1551267243712)⟩,⟨powerIntervalFromScaled (110008560565970243/125000000000000000:ℚ) (8292971552605,8295253247041), powerIntervalFromScaled (451621237400405563/500000000000000000:ℚ) (8614860248745,8616748234900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1168354041823,1180025113641), powerIntervalFromScaled (1654578067/4282912000:ℚ) (1281763563245,1294012407667)⟩,⟨powerIntervalFromScaled (113224246016532743/125000000000000000:ℚ) (8650537836395,8652381085476), powerIntervalFromScaled (464508886192355563/500000000000000000:ℚ) (8977418568643,8978841989135)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (725703193546,734570186553), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (3492455713/12848736000:ℚ) (599824614870,607689285062), powerIntervalFromScaled (74016923/256974720:ℚ) (679816577345,688331024284)⟩,⟨powerIntervalFromScaled (976020152204204743/1000000000000000000:ℚ) (9650635081031,9651139488378), powerIntervalFromScaled (497445536342337381/500000000000000000:ℚ) (9925237288413,9925346757772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1537879733794,1551267243712), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1654193797020,1668030715468)⟩,⟨powerIntervalFromScaled (878050183085804743/1000000000000000000:ℚ) (8265121882871,8267436788721), powerIntervalFromScaled (450542780396137381/500000000000000000:ℚ) (8584736608102,8586662198255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1654578067/4282912000:ℚ) (1281763563245,1294012407667), powerIntervalFromScaled (862020773/2141456000:ℚ) (1400833517240,1413638741242)⟩,⟨powerIntervalFromScaled (903489380508404743/1000000000000000000:ℚ) (8618310690607,8620194359621), powerIntervalFromScaled (463348588923587381/500000000000000000:ℚ) (8944582863960,8946049256982)⟩⟩])

private theorem firstLRLRRLChecked : firstLRLRRL.check smallRowParametersB5T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) false)=true :=
  by decide +kernel

private def firstLRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (35/128:ℚ) (607593950766,615523814851)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/256974720:ℚ) (679816577345,688331024284), powerIntervalFromScaled (7610082737/25697472000:ℚ) (721834757452,730672564106)⟩,⟨powerIntervalFromScaled (7847013674151887/8000000000000000:ℚ) (9721071865460,9721476049950), powerIntervalFromScaled (495595290015784473/500000000000000000:ℚ) (9871196593095,9871384675881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1654193797020,1668030715468), powerIntervalFromScaled (90857961089/205579776000:ℚ) (1714061547150,1728114786333)⟩,⟨powerIntervalFromScaled (7049059896370287/8000000000000000:ℚ) (8307665230670,8309929347178), powerIntervalFromScaled (446876429032034473/500000000000000000:ℚ) (8482578404014,8484630361882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1400833517240,1413638741242), powerIntervalFromScaled (3517546571/8565824000:ℚ) (1462502886641,1475577501676)⟩,⟨powerIntervalFromScaled (7251089724095887/8000000000000000:ℚ) (8658825935818,8660658761282), powerIntervalFromScaled (459544443021034473/500000000000000000:ℚ) (8837196216952,8838801909357)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/128:ℚ) (607593950766,615523814851), powerIntervalFromScaled (17/64:ℚ) (570717154093,578333349968)⟩ ![
    ⟨⟨powerIntervalFromScaled (7610082737/25697472000:ℚ) (721834757452,730672564106), powerIntervalFromScaled (3909236587/12848736000:ℚ) (765209134300,774368770624)⟩,⟨powerIntervalFromScaled (980841117860667581/1000000000000000000:ℚ) (9720555076374,9720959998926), powerIntervalFromScaled (991147321504886483/1000000000000000000:ℚ) (9870565414816,9870754413221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90857961089/205579776000:ℚ) (1714061547150,1728114786333), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1775073803956,1789337504264)⟩,⟨powerIntervalFromScaled (879344244496667581/1000000000000000000:ℚ) (8282974656220,8285268288020), powerIntervalFromScaled (891924642535086483/1000000000000000000:ℚ) (8457168489507,8459251599314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3517546571/8565824000:ℚ) (1462502886641,1475577501676), powerIntervalFromScaled (71740201/171316480:ℚ) (1525601281365,1538939016304)⟩,⟨powerIntervalFromScaled (904384093292667581/1000000000000000000:ℚ) (8630817738684,8632685742075), powerIntervalFromScaled (917080508585986483/1000000000000000000:ℚ) (8808917899062,8810559955764)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (570717154093,578333349968), powerIntervalFromScaled (33/128:ℚ) (535077360054,542379836697)⟩ ![
    ⟨⟨powerIntervalFromScaled (3909236587/12848736000:ℚ) (765209134300,774368770624), powerIntervalFromScaled (8026863611/25697472000:ℚ) (809945583256,819425145044)⟩,⟨powerIntervalFromScaled (61283088247066163/62500000000000000:ℚ) (9716029463209,9716440847372), powerIntervalFromScaled (495414473877035237/500000000000000000:ℚ) (9865920468258,9866116203038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1775073803956,1789337504264), powerIntervalFromScaled (31274796153/68526592000:ℚ) (1837233536621,1851701638393)⟩,⟨powerIntervalFromScaled (54831360163634913/62500000000000000:ℚ) (8254802313737,8257129490970), powerIntervalFromScaled (444921240394235237/500000000000000000:ℚ) (8428258533050,8430376949458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71740201/171316480:ℚ) (1525601281365,1538939016304), powerIntervalFromScaled (3656473529/8565824000:ℚ) (1590133179846,1603727464827)⟩,⟨powerIntervalFromScaled (56381198748422413/62500000000000000:ℚ) (8598888725861,8600796668908), powerIntervalFromScaled (457394866523785237/500000000000000000:ℚ) (8776698513097,8778381839661)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/128:ℚ) (535077360054,542379836697), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (8026863611/25697472000:ℚ) (809945583256,819425145044), powerIntervalFromScaled (257351689/803046000:ℚ) (856049849557,865847065292)⟩,⟨powerIntervalFromScaled (979941661666316007/1000000000000000000:ℚ) (9707497821871,9707921378985), powerIntervalFromScaled (247558884008345163/250000000000000000:ℚ) (9857264679711,9857472959061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31274796153/68526592000:ℚ) (1837233536621,1851701638393), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1900543674528,1915209920298)⟩,⟨powerIntervalFromScaled (875005376165716007/1000000000000000000:ℚ) (8223164229984,8225528911106), powerIntervalFromScaled (221876685174220163/250000000000000000:ℚ) (8395865172334,8398022976532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3656473529/8565824000:ℚ) (1590133179846,1603727464827), powerIntervalFromScaled (232871063/535364000:ℚ) (1656102988242,1669946958697)⟩,⟨powerIntervalFromScaled (899531672325816007/1000000000000000000:ℚ) (8563055642299,8565008201281), powerIntervalFromScaled (228054194093595163/250000000000000000:ℚ) (8740555017011,8742284433185)⟩⟩]))

private theorem firstLRLRRRChecked : firstLRLRRR.check smallRowParametersB5T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) true)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split firstLRLRRL firstLRLRRR

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB5T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  SmallRowFastTree.check_split firstLRLRRLChecked firstLRLRRRChecked

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB5T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB5T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (31/128:ℚ) (467485047189,474161411442)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (856049849557,865847065292), powerIntervalFromScaled (1688728897/5139494400:ℚ) (903527554459,913639791876)⟩,⟨powerIntervalFromScaled (244769491064828061/250000000000000000:ℚ) (9694964916846,9695406335957), powerIntervalFromScaled (989367193757843659/1000000000000000000:ℚ) (9844602969764,9844829579246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1900543674528,1915209920298), powerIntervalFromScaled (96790815829/205579776000:ℚ) (1965007108414,1979865045094)⟩,⟨powerIntervalFromScaled (218113859734378061/250000000000000000:ℚ) (8188078118186,8190484181507), powerIntervalFromScaled (884917811260743659/1000000000000000000:ℚ) (8360006745882,8362207937134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1656102988242,1669946958697), powerIntervalFromScaled (3795400487/8565824000:ℚ) (1723515042943,1737601543492)⟩,⟨powerIntervalFromScaled (224170447274428061/250000000000000000:ℚ) (8523337293597,8525339048836), powerIntervalFromScaled (909361879889343659/1000000000000000000:ℚ) (8700506444967,8702286674185)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/128:ℚ) (467485047189,474161411442), powerIntervalFromScaled (15/64:ℚ) (435520272999,441885003489)⟩ ![
    ⟨⟨powerIntervalFromScaled (1688728897/5139494400:ℚ) (903527554459,913639791876), powerIntervalFromScaled (4326017461/12848736000:ℚ) (952384200953,962808473323)⟩,⟨powerIntervalFromScaled (488969222230398551/500000000000000000:ℚ) (9678437486139,9678902423919), powerIntervalFromScaled (988224058888275769/1000000000000000000:ℚ) (9827942258772,9828192951251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96790815829/205579776000:ℚ) (1965007108414,1979865045094), powerIntervalFromScaled (16379004919/34263296000:ℚ) (2030626691468,2045669672473)⟩,⟨powerIntervalFromScaled (434826162272898551/500000000000000000:ℚ) (8149563390514,8152014625756), powerIntervalFromScaled (882076103492775769/1000000000000000000:ℚ) (8320703306308,8322951793526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3795400487/8565824000:ℚ) (1723515042943,1737601543492), powerIntervalFromScaled (1932431983/4282912000:ℚ) (1792373612949,1806695201177)⟩,⟨powerIntervalFromScaled (446774885837698551/500000000000000000:ℚ) (8479754561982,8481809987336), powerIntervalFromScaled (906225310039875769/1000000000000000000:ℚ) (8656573923849,8658409582732)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (435520272999,441885003489), powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978)⟩ ![
    ⟨⟨powerIntervalFromScaled (4326017461/12848736000:ℚ) (952384200953,962808473323), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1054255770904,1065293765056)⟩,⟨powerIntervalFromScaled (971329693535948959/1000000000000000000:ℚ) (9582761860204,9583362129015), powerIntervalFromScaled (495069108512200999/500000000000000000:ℚ) (9855845368100,9856055703350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16379004919/34263296000:ℚ) (2030626691468,2045669672473), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2165345536360,2180737902593)⟩,⟨powerIntervalFromScaled (859785279782248959/1000000000000000000:ℚ) (8014450092293,8017057673550), powerIntervalFromScaled (441156983986450999/500000000000000000:ℚ) (8323990936058,8326235477520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1932431983/4282912000:ℚ) (1792373612949,1806695201177), powerIntervalFromScaled (1000947731/2141456000:ℚ) (1934447051298,1949215357708)⟩,⟨powerIntervalFromScaled (882937534270748959/1000000000000000000:ℚ) (8332611477371,8334845663557), powerIntervalFromScaled (453069637912400999/500000000000000000:ℚ) (8655369876514,8657207049944)⟩⟩])

private theorem firstLRRLLLChecked : firstLRRLLL.check smallRowParametersB5T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false) false)=true :=
  by decide +kernel

private def firstLRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978), powerIntervalFromScaled (13/64:ℚ) (319719332193,324856277453)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1054255770904,1065293765056), powerIntervalFromScaled (948559667/2569747200:ℚ) (1161706411372,1173342073140)⟩,⟨powerIntervalFromScaled (483697214323992959/500000000000000000:ℚ) (9525934115935,9526614103552), powerIntervalFromScaled (986209993537527583/1000000000000000000:ℚ) (9798609908689,9798902900199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2165345536360,2180737902593), powerIntervalFromScaled (52103442127/102789888000:ℚ) (2304722322635,2320435216657)⟩,⟨powerIntervalFromScaled (426342557148142959/500000000000000000:ℚ) (7917669517334,7920387035720), powerIntervalFromScaled (875101016991927583/1000000000000000000:ℚ) (8224481135736,8226844259353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1000947731/2141456000:ℚ) (1934447051298,1949215357708), powerIntervalFromScaled (2071358941/4282912000:ℚ) (2082356190227,2097538090259)⟩,⟨powerIntervalFromScaled (437487413468042959/500000000000000000:ℚ) (8222743603055,8225108781588), powerIntervalFromScaled (898190865498127583/1000000000000000000:ℚ) (8544361738541,8546337486078)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (319719332193,324856277453), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (948559667/2569747200:ℚ) (1161706411372,1173342073140), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1274776387649,1286991029322)⟩,⟨powerIntervalFromScaled (962357179515702643/1000000000000000000:ℚ) (9453349797257,9454130883215), powerIntervalFromScaled (122648669276383599/125000000000000000:ℚ) (9725611860953,9726009559836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52103442127/102789888000:ℚ) (2304722322635,2320435216657), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2448778625851,2464781713557)⟩,⟨powerIntervalFromScaled (844578111092202643/1000000000000000000:ℚ) (7807622526910,7810462940955), powerIntervalFromScaled (108360970385596099/125000000000000000:ℚ) (8111634891625,8114130350100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2071358941/4282912000:ℚ) (2082356190227,2097538090259), powerIntervalFromScaled (107041121/214145600:ℚ) (2236132971338,2251693169084)⟩,⟨powerIntervalFromScaled (865886965539502643/1000000000000000000:ℚ) (8097918268456,8100429655971), powerIntervalFromScaled (111140547040696099/125000000000000000:ℚ) (8418295239915,8420425790401)⟩⟩])

private theorem firstLRRLLRChecked : firstLRRLLR.check smallRowParametersB5T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false) true)=true :=
  by decide +kernel

private def firstLRRLL : SmallRowFastTree := .split firstLRRLLL firstLRRLLR

private theorem firstLRRLLChecked : firstLRRLL.check smallRowParametersB5T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRRLLLChecked firstLRRLLRChecked

private def firstLRRLR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1274776387649,1286991029322), powerIntervalFromScaled (144618763/321218400:ℚ) (1784006089005,1798299775478)⟩,⟨powerIntervalFromScaled (458509013662879441/500000000000000000:ℚ) (8808038613196,8809681798475), powerIntervalFromScaled (790063282777973/800000000000000:ℚ) (9818546258241,9818810514328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2448778625851,2464781713557), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3072213194696,3089045181307)⟩,⟨powerIntervalFromScaled (393971743371429441/500000000000000000:ℚ) (7052664781548,7056285120228), powerIntervalFromScaled (696143103721813/800000000000000:ℚ) (8156793847459,8159236622809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2236132971338,2251693169084), powerIntervalFromScaled (151167271/267682000:ℚ) (2910525345186,2927204064306)⟩,⟨powerIntervalFromScaled (402063799221479441/500000000000000000:ℚ) (7265910919373,7269322463125), powerIntervalFromScaled (713154756082853/800000000000000:ℚ) (8450484469880,8452575755531)⟩⟩]

private theorem firstLRRLRChecked : firstLRRLR.check smallRowParametersB5T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split firstLRRLL firstLRRLR

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB5T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split firstLRRLLChecked firstLRRLRChecked

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1784006089005,1798299775478), powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364)⟩,⟨powerIntervalFromScaled (804820364500483307/1000000000000000000:ℚ) (7275083906537,7278486260672), powerIntervalFromScaled (474644695549862769/500000000000000000:ℚ) (9265873377251,9266911787556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3072213194696,3089045181307), powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918)⟩,⟨powerIntervalFromScaled (658161222245083307/1000000000000000000:ℚ) (5417958596619,5422840987078), powerIntervalFromScaled (410234340265312769/500000000000000000:ℚ) (7483260233256,7486449508925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2910525345186,2927204064306), powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918)⟩,⟨powerIntervalFromScaled (658161222245083307/1000000000000000000:ℚ) (5417958596619,5422840987078), powerIntervalFromScaled (418318732740812769/500000000000000000:ℚ) (7700308949364,7703267013681)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB5T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB5T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB5T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T14Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364), powerIntervalFromScaled (674132563/803046000:ℚ) (6852523696021,6864525097303)⟩,⟨powerIntervalFromScaled (4412374902697/10000000000000:ℚ) (3015808473883,3021126357067), powerIntervalFromScaled (219162799575971939/250000000000000000:ℚ) (8245835356594,8248173181393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8457094479210,8463658298202)⟩,⟨powerIntervalFromScaled (1406620850899/5000000000000:ℚ) (1559639685616,1563904786238), powerIntervalFromScaled (182492453109071939/250000000000000000:ℚ) (6305590807196,6309865937833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918), powerIntervalFromScaled (510724979/535364000:ℚ) (9032374579271,9036631243571)⟩,⟨powerIntervalFromScaled (2240268756429/10000000000000:ℚ) (1117156797464,1120761339445), powerIntervalFromScaled (182492453109071939/250000000000000000:ℚ) (6305590807196,6309865937833)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6852523696021,6864525097303), powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (696520413943518801/1000000000000000000:ℚ) (5886807383800,5891393605251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8457094479210,8463658298202), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (536063335624618801/1000000000000000000:ℚ) (4011161114641,4016550112244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9032374579271,9036631243571), powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (478535325618518801/1000000000000000000:ℚ) (3396540482129,3401935235771)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB5T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181), powerIntervalFromScaled (1090913437/803046000:ℚ) (19322228600814,19381514685692)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (279066881505363229/500000000000000000:ℚ) (4255417282714,4260764254126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20208274944144,20274507266056)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (323716510523563229/500000000000000000:ℚ) (5289060018218,5294013597441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181), powerIntervalFromScaled (157715779/107072800:ℚ) (22994362255048,23083588770954)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (464170585768463229/500000000000000000:ℚ) (8967840928601,8969276901718)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19322228600814,19381514685692), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23508990603830,23602643789841)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (156696109324774853/250000000000000000:ℚ) (5043761925308,5048838135407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20208274944144,20274507266056), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23997807552675,24095714350581)⟩,⟨powerIntervalFromScaled (9374240243477127/200000000000000000:ℚ) (112907519649,113654026473), powerIntervalFromScaled (169022873343274853/250000000000000000:ℚ) (5635575198223,5640327234077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22994362255048,23083588770954), powerIntervalFromScaled (429021187/267682000:ℚ) (27570718180465,27701078293554)⟩,⟨powerIntervalFromScaled (65095986461557127/200000000000000000:ℚ) (1931040109950,1935713077536), powerIntervalFromScaled (259156971917599853/250000000000000000:ℚ) (10540366372599,10541182874746)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23508990603830,23602643789841), powerIntervalFromScaled (4988825059/3212184000:ℚ) (25767684834845,25881376978944)⟩,⟨powerIntervalFromScaled (241623923903092653/1000000000000000000:ℚ) (1248039335927,1251862322081), powerIntervalFromScaled (615310681726872417/1000000000000000000:ℚ) (4909065783700,4914201930427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23997807552675,24095714350581), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26023649464128,26139672708302)⟩,⟨powerIntervalFromScaled (290505618787592653/1000000000000000000:ℚ) (1634778706802,1639135930579), powerIntervalFromScaled (641140254662672417/1000000000000000000:ℚ) (5213912807327,5218905767008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (27570718180465,27701078293554), powerIntervalFromScaled (1785548227/1070728000:ℚ) (30026085281556,30180027976100)⟩,⟨powerIntervalFromScaled (647796681566592653/1000000000000000000:ℚ) (5293413218204,5298364467883), powerIntervalFromScaled (1045175781442472417/1000000000000000000:ℚ) (10667761326206,10668776352793)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (4988825059/3212184000:ℚ) (25767684834845,25881376978944), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (160694241742137231/500000000000000000:ℚ) (1895579846131,1900218763598), powerIntervalFromScaled (718684048594223361/1000000000000000000:ℚ) (6163274299939,6167659872562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26023649464128,26139672708302), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (173492473206287231/500000000000000000:ℚ) (2120809334522,2125648657232), powerIntervalFromScaled (718684048594223361/1000000000000000000:ℚ) (6163274299939,6167659872562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (30026085281556,30180027976100), powerIntervalFromScaled (927505853/535364000:ℚ) (32593808809706,32773421889963)⟩,⟨powerIntervalFromScaled (373614264077687231/500000000000000000:ℚ) (6525211323831,6529306802260), powerIntervalFromScaled (1168700348665523361/1000000000000000000:ℚ) (12561665815487,12565883291638)⟩⟩])))

private theorem firstRRChecked : firstRR.check smallRowParametersB5T14Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T14Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T14Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1851535555624,1866049292571), powerIntervalFromScaled (322836769/535364000:ℚ) (3353675734376,3370681599604)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (168534079980312769/500000000000000000:ℚ) (2032598301239,2037363546561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1401547611763,1414356026348)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (120117697441299853/250000000000000000:ℚ) (3416686444854,3422083452823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (994636483669,1005321169876), powerIntervalFromScaled (221487453/428291200:ℚ) (2406564755801,2422486984624)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (105609102487024853/250000000000000000:ℚ) (2829416302897,2834671293753)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3353675734376,3370681599604), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4285655930988,4302500454455)⟩,⟨powerIntervalFromScaled (89904754616294543/1000000000000000000:ℚ) (293204035734,294728938813), powerIntervalFromScaled (383729760851180397/1000000000000000000:ℚ) (2457813715713,2462888143853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1401547611763,1414356026348), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2136775328574,2152096934480)⟩,⟨powerIntervalFromScaled (304945106613794543/1000000000000000000:ℚ) (1755192564563,1759686913384), powerIntervalFromScaled (578942573112480397/1000000000000000000:ℚ) (4489866085470,4495153315942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2406564755801,2422486984624), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3364844316718,3381854761116)⟩,⟨powerIntervalFromScaled (181969323950194543/1000000000000000000:ℚ) (823780086335,826808146687), powerIntervalFromScaled (478440858708680397/1000000000000000000:ℚ) (3395558158353,3400952797591)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4285655930988,4302500454455), powerIntervalFromScaled (1524218139/2141456000:ℚ) (4797887003889,4814227794229)⟩,⟨powerIntervalFromScaled (23574963445351787/100000000000000000:ℚ) (1203837271531,1207588855889), powerIntervalFromScaled (373696804061095433/1000000000000000000:ℚ) (2364237981761,2369254373299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2136775328574,2152096934480), powerIntervalFromScaled (13692872393/25697472000:ℚ) (2567231212106,2583443349378)⟩,⟨powerIntervalFromScaled (45882807893861787/100000000000000000:ℚ) (3193580654354,3198942717222), powerIntervalFromScaled (588584864302495433/1000000000000000000:ℚ) (4599848735051,4605101682531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3364844316718,3381854761116), powerIntervalFromScaled (5545143123/8565824000:ℚ) (3909040810384,3926076597090)⟩,⟨powerIntervalFromScaled (32456475416741787/100000000000000000:ℚ) (1923090229680,1927755647466), powerIntervalFromScaled (465777965488095433/1000000000000000000:ℚ) (3264702130224,3270077746921)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (1524218139/2141456000:ℚ) (4797887003889,4814227794229), powerIntervalFromScaled (120138137/160609200:ℚ) (5341295730234,5356825747006)⟩,⟨powerIntervalFromScaled (132351015913929061/500000000000000000:ℚ) (1426501676854,1430590288619), powerIntervalFromScaled (197786797026313229/500000000000000000:ℚ) (2569751631651,2574888617657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/25697472000:ℚ) (2567231212106,2583443349378), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3040365870688,3057170854360)⟩,⟨powerIntervalFromScaled (247333760546229061/500000000000000000:ℚ) (3565607878816,3571016201889), powerIntervalFromScaled (309319586615463229/500000000000000000:ℚ) (4948021341099,4953140705089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5545143123/8565824000:ℚ) (3909040810384,3926076597090), powerIntervalFromScaled (739617643/1070728000:ℚ) (4497267304274,4513936241841)⟩,⟨powerIntervalFromScaled (174495491172179061/500000000000000000:ℚ) (2138797410344,2143651169035), powerIntervalFromScaled (242229106701563229/500000000000000000:ℚ) (3458309959967,3463711073701)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5341295730234,5356825747006), powerIntervalFromScaled (3281307341/4282912000:ℚ) (5624769881137,5639773750407)⟩,⟨powerIntervalFromScaled (309629841413681199/1000000000000000000:ℚ) (1794839062320,1799375857522), powerIntervalFromScaled (374066304359541439/1000000000000000000:ℚ) (2367663754343,2372682365344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3040365870688,3057170854360), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3293107393505,3310085410189)⟩,⟨powerIntervalFromScaled (542598675435481199/1000000000000000000:ℚ) (4083010189877,4088389036573), powerIntervalFromScaled (604159290314141439/1000000000000000000:ℚ) (4779268595999,4784457363608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4497267304274,4513936241841), powerIntervalFromScaled (12205680309/17131648000:ℚ) (4808036459270,4824364619079)⟩,⟨powerIntervalFromScaled (391170754546481199/1000000000000000000:ℚ) (2527955031202,2533069514634), powerIntervalFromScaled (458469146955541439/1000000000000000000:ℚ) (3189921058507,3195282361409)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (3281307341/4282912000:ℚ) (5624769881137,5639773750407), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5916130971350,5930525266141)⟩,⟨powerIntervalFromScaled (313473958799639571/1000000000000000000:ℚ) (1827580729963,1832151606355), powerIntervalFromScaled (94027076856661877/250000000000000000:ℚ) (2386624280350,2391655043813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3293107393505,3310085410189), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3556717884004,3573780654388)⟩,⟨powerIntervalFromScaled (549148419974939571/1000000000000000000:ℚ) (4155422606182,4160789342526), powerIntervalFromScaled (152318639047461877/250000000000000000:ℚ) (4838670900308,4843836220073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12205680309/17131648000:ℚ) (4808036459270,4824364619079), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5129983641019,5145860821935)⟩,⟨powerIntervalFromScaled (391940403220239571/1000000000000000000:ℚ) (2535245680213,2540364161505), powerIntervalFromScaled (114445412403336877/250000000000000000:ℚ) (3182915199084,3188275029897)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (27/64:ℚ) (1550233033006,1563670161470)⟩ ![
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5916130971350,5930525266141), powerIntervalFromScaled (1359097149/1713164800:ℚ) (6064778379333,6078835930391)⟩,⟨powerIntervalFromScaled (82282983725449551/250000000000000000:ℚ) (1962867407444,1967570120345), powerIntervalFromScaled (180629336982973193/500000000000000000:ℚ) (2249843807434,2254781826852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3556717884004,3573780654388), powerIntervalFromScaled (3812355067/6046464000:ℚ) (3692618497368,3709689169854)⟩,⟨powerIntervalFromScaled (141511652738874551/250000000000000000:ℚ) (4344099127989,4349425678922), powerIntervalFromScaled (298599991350273193/500000000000000000:ℚ) (4698826989240,4704045777896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5129983641019,5145860821935), powerIntervalFromScaled (25526754681/34263296000:ℚ) (5295165857359,5310775011682)⟩,⟨powerIntervalFromScaled (101484506693174551/250000000000000000:ℚ) (2668996386319,2674182828203), powerIntervalFromScaled (219936703499523193/500000000000000000:ℚ) (3002158500442,3007472365721)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1550233033006,1563670161470), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (1359097149/1713164800:ℚ) (6064778379333,6078835930391), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6215408562940,6229107712301)⟩,⟨powerIntervalFromScaled (32844570833108957/100000000000000000:ℚ) (1956874330451,1961571500707), powerIntervalFromScaled (72015912246847413/200000000000000000:ℚ) (2239093236211,2244023457190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3812355067/6046464000:ℚ) (3692618497368,3709689169854), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3831259529104,3848314403476)⟩,⟨powerIntervalFromScaled (56652503921358957/100000000000000000:ℚ) (4349479617550,4354804843389), powerIntervalFromScaled (119459109886147413/200000000000000000:ℚ) (4699928692541,4705147083624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25526754681/34263296000:ℚ) (5295165857359,5310775011682), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5463162651218,5478474784810)⟩,⟨powerIntervalFromScaled (40350900108018957/100000000000000000:ℚ) (2645630243106,2650805537149), powerIntervalFromScaled (87408162686327413/200000000000000000:ℚ) (2973876466206,2979181715744)⟩⟩])

private theorem secondLRLLRLChecked : secondLRLLRL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true) false)=true :=
  by decide +kernel

private def secondLRLLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (25/64:ℚ) (1312809391618,1325208078172)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6215408562940,6229107712301), powerIntervalFromScaled (20852199361/25697472000:ℚ) (6368025128799,6381343955958)⟩,⟨powerIntervalFromScaled (163482492913987971/500000000000000000:ℚ) (1943962459411,1948647596374), powerIntervalFromScaled (179052470711314879/500000000000000000:ℚ) (2221126279011,2226043297153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3831259529104,3848314403476), powerIntervalFromScaled (13408164853/20557977600:ℚ) (3972648471646,3989663318076)⟩,⟨powerIntervalFromScaled (283066524808087971/500000000000000000:ℚ) (4345071076095,4350397388383), powerIntervalFromScaled (298259922403114879/500000000000000000:ℚ) (4690988656948,4696210263266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5463162651218,5478474784810), powerIntervalFromScaled (26270350723/34263296000:ℚ) (5633980542123,5648966189977)⟩,⟨powerIntervalFromScaled (200101381213037971/500000000000000000:ℚ) (2613930725526,2619090410322), powerIntervalFromScaled (216664766297414879/500000000000000000:ℚ) (2936950061688,2942243466309)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1312809391618,1325208078172), powerIntervalFromScaled (49/128:ℚ) (1256753196240,1268878788084)⟩ ![
    ⟨⟨powerIntervalFromScaled (20852199361/25697472000:ℚ) (6368025128799,6381343955958), powerIntervalFromScaled (8387453957/10278988800:ℚ) (6445079422812,6458199787216)⟩,⟨powerIntervalFromScaled (83106907877755433/250000000000000000:ℚ) (1991730882686,1996459914174), powerIntervalFromScaled (4364558574166393/12500000000000000:ℚ) (2140357273832,2145212273849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (3972648471646,3989663318076), powerIntervalFromScaled (135197042593/205579776000:ℚ) (4044375721852,4061361304351)⟩,⟨powerIntervalFromScaled (143027869949380433/250000000000000000:ℚ) (4412461918811,4417770909435), powerIntervalFromScaled (7358779395607643/12500000000000000:ℚ) (4601194030916,4606446534940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26270350723/34263296000:ℚ) (5633980542123,5648966189977), powerIntervalFromScaled (52912499467/68526592000:ℚ) (5720449414895,5735260624666)⟩,⟨powerIntervalFromScaled (101180386941505433/250000000000000000:ℚ) (2657286247855,2662467140669), powerIntervalFromScaled (5282114307511393/12500000000000000:ℚ) (2830718940626,2835974432318)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/128:ℚ) (1256753196240,1268878788084), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (8387453957/10278988800:ℚ) (6445079422812,6458199787216), powerIntervalFromScaled (878544601/1070728000:ℚ) (6522631649479,6535547973503)⟩,⟨powerIntervalFromScaled (82761252649063851/250000000000000000:ℚ) (1979605703307,1984323754159), powerIntervalFromScaled (17381638066896061/50000000000000000:ℚ) (2126613001650,2131457006411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (135197042593/205579776000:ℚ) (4044375721852,4061361304351), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4116792711685,4133742777040)⟩,⟨powerIntervalFromScaled (142806382560638851/250000000000000000:ℚ) (4402454434403,4407766093457), powerIntervalFromScaled (29385156571696061/50000000000000000:ℚ) (4589756387077,4595012642893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52912499467/68526592000:ℚ) (5720449414895,5735260624666), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5807625971448,5822255202473)⟩,⟨powerIntervalFromScaled (100593571924813851/250000000000000000:ℚ) (2634737182143,2639907175629), powerIntervalFromScaled (21004788106481061/50000000000000000:ℚ) (2806476845377,2811722871646)⟩⟩]))

private theorem secondLRLLRRChecked : secondLRLLRR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true) true)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split secondLRLLRL secondLRLLRR

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondLRLLRLChecked secondLRLLRRChecked

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (47/128:ℚ) (1148570978888,1160136150376)⟩ ![
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6522631649479,6535547973503), powerIntervalFromScaled (42403011911/51394944000:ℚ) (6600682250166,6613388923952)⟩,⟨powerIntervalFromScaled (329465762605506601/1000000000000000000:ℚ) (1965784954161,1970490355584), powerIntervalFromScaled (43237954291734891/125000000000000000:ℚ) (2111133262147,2115964726807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4116792711685,4133742777040), powerIntervalFromScaled (137427830719/205579776000:ℚ) (4189900348485,4206808579029)⟩,⟨powerIntervalFromScaled (570123797097806601/1000000000000000000:ℚ) (4390019575542,4395334503692), powerIntervalFromScaled (73310941014159891/125000000000000000:ℚ) (4575854089863,4581114849536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5807625971448,5822255202473), powerIntervalFromScaled (53656095509/68526592000:ℚ) (5895511005075,5909950659159)⟩,⟨powerIntervalFromScaled (399809589084806601/1000000000000000000:ℚ) (2610169140393,2615326935550), powerIntervalFromScaled (52175525267122391/125000000000000000:ℚ) (2780171682442,2785407089364)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/128:ℚ) (1148570978888,1160136150376), powerIntervalFromScaled (23/64:ℚ) (1096436240891,1107714659929)⟩ ![
    ⟨⟨powerIntervalFromScaled (42403011911/51394944000:ℚ) (6600682250166,6613388923952), powerIntervalFromScaled (21317941487/25697472000:ℚ) (6679231664192,6691723045779)⟩,⟨powerIntervalFromScaled (40961287735043607/125000000000000000:ℚ) (1950283810501,1954974854395), powerIntervalFromScaled (343977756534362821/1000000000000000000:ℚ) (2093934464300,2098751800402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137427830719/205579776000:ℚ) (4189900348485,4206808579029), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4263699533380,4280559547362)⟩,⟨powerIntervalFromScaled (71100831465256107/125000000000000000:ℚ) (4375168100182,4380486864921), powerIntervalFromScaled (585055946702462821/1000000000000000000:ℚ) (4559498928946,4564764907654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53656095509/68526592000:ℚ) (5895511005075,5909950659159), powerIntervalFromScaled (5402789353/6852659200:ℚ) (5984105304432,5998347726132)⟩,⟨powerIntervalFromScaled (49628479230631107/125000000000000000:ℚ) (2583604601006,2588748823835), powerIntervalFromScaled (414494881043462821/1000000000000000000:ℚ) (2751826899603,2757050454066)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1096436240891,1107714659929), powerIntervalFromScaled (45/128:ℚ) (1045599809180,1056587503482)⟩ ![
    ⟨⟨powerIntervalFromScaled (21317941487/25697472000:ℚ) (6679231664192,6691723045779), powerIntervalFromScaled (14289584679/17131648000:ℚ) (6758280328859,6770550744305)⟩,⟨powerIntervalFromScaled (325719051083966599/1000000000000000000:ℚ) (1933118978528,1937793912414), powerIntervalFromScaled (17092779434969029/50000000000000000:ℚ) (2075034529721,2079836100101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4263699533380,4280559547362), powerIntervalFromScaled (27931723769/41115955200:ℚ) (4338191161370,4354996513328)⟩,⟨powerIntervalFromScaled (567274474181666599/1000000000000000000:ℚ) (4357912145569,4363235274994), powerIntervalFromScaled (29170440089029029/50000000000000000:ℚ) (4540704071268,4545975941073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5402789353/6852659200:ℚ) (5984105304432,5998347726132), powerIntervalFromScaled (54399691551/68526592000:ℚ) (6073409653597,6087447130507)⟩,⟨powerIntervalFromScaled (394029412463766599/1000000000000000000:ℚ) (2555067793015,2560196988246), powerIntervalFromScaled (20568411233769029/50000000000000000:ℚ) (2721467678446,2726678061848)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/128:ℚ) (1045599809180,1056587503482), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (14289584679/17131648000:ℚ) (6758280328859,6770550744305), powerIntervalFromScaled (431016251/513949440:ℚ) (6837828679464,6849872422974)⟩,⟨powerIntervalFromScaled (161776220761219171/500000000000000000:ℚ) (1914308708411,1918965730403), powerIntervalFromScaled (339537601093519341/1000000000000000000:ℚ) (2054452905581,2059237019327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27931723769/41115955200:ℚ) (4338191161370,4354996513328), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4413376121427,4430120302545)⟩,⟨powerIntervalFromScaled (282763826782669171/500000000000000000:ℚ) (4338265231685,4343593208311), powerIntervalFromScaled (581546517842419341/1000000000000000000:ℚ) (4519484064682,4524762448325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54399691551/68526592000:ℚ) (6073409653597,6087447130507), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6163424832129,6177249595159)⟩,⟨powerIntervalFromScaled (195407362151969171/500000000000000000:ℚ) (2524584720029,2529697344890), powerIntervalFromScaled (408024668619719341/1000000000000000000:ℚ) (2689120957501,2694316759497)⟩⟩]))

private theorem secondLRLRLLChecked : secondLRLRLL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (43/128:ℚ) (947803546933,958199069438)⟩ ![
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6837828679464,6849872422974), powerIntervalFromScaled (43334496163/51394944000:ℚ) (6917877149324,6929688483368)⟩,⟨powerIntervalFromScaled (321190913486731053/1000000000000000000:ℚ) (1893872809811,1898510063650), powerIntervalFromScaled (337024273869512523/1000000000000000000:ℚ) (2032210579928,2036975487397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4413376121427,4430120302545), powerIntervalFromScaled (141889406971/205579776000:ℚ) (4489255296577,4505931735046)⟩,⟨powerIntervalFromScaled (563566588318931053/1000000000000000000:ℚ) (4316242265988,4321575520583), powerIntervalFromScaled (579469529673212523/1000000000000000000:ℚ) (4495854842803,4501140307539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6163424832129,6177249595159), powerIntervalFromScaled (55143287593/68526592000:ℚ) (6254151615123,6267755838772)⟩,⟨powerIntervalFromScaled (387384177946331053/1000000000000000000:ℚ) (2492183187168,2497277605209), powerIntervalFromScaled (404464658603012523/1000000000000000000:ℚ) (2654815458217,2659995170518)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/128:ℚ) (947803546933,958199069438), powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658)⟩ ![
    ⟨⟨powerIntervalFromScaled (43334496163/51394944000:ℚ) (6917877149324,6929688483368), powerIntervalFromScaled (7261227871/8565824000:ℚ) (6998426169792,7009999325233)⟩,⟨powerIntervalFromScaled (159317458307623089/500000000000000000:ℚ) (1871832670033,1876448240175), powerIntervalFromScaled (83579024368603721/250000000000000000:ℚ) (2008330099467,2013073987360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (141889406971/205579776000:ℚ) (4489255296577,4505931735046), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4565829563988,4582431625359)⟩,⟨powerIntervalFromScaled (280695843301323089/500000000000000000:ℚ) (4291859549439,4297198454902), powerIntervalFromScaled (144294570687278721/250000000000000000:ℚ) (4469833731155,4475126782624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55143287593/68526592000:ℚ) (6254151615123,6267755838772), powerIntervalFromScaled (27757542807/34263296000:ℚ) (6345590773270,6358966575899)⟩,⟨powerIntervalFromScaled (191869095774323089/500000000000000000:ℚ) (2457892831162,2462967306125), powerIntervalFromScaled (100172162723628721/250000000000000000:ℚ) (2618581713932,2623743724156)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658), powerIntervalFromScaled (41/128:ℚ) (855144675719,864935768379)⟩ ![
    ⟨⟨powerIntervalFromScaled (7261227871/8565824000:ℚ) (6998426169792,7009999325233), powerIntervalFromScaled (43800238289/51394944000:ℚ) (7079476170279,7090805346491)⟩,⟨powerIntervalFromScaled (157942455141005499/500000000000000000:ℚ) (1848211274962,1852803181732), powerIntervalFromScaled (331413573084644089/1000000000000000000:ℚ) (1982835589969,1987556576474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4565829563988,4582431625359), powerIntervalFromScaled (144120195097/205579776000:ℚ) (4643099795056,4659620782590)⟩,⟨powerIntervalFromScaled (279501683336055499/500000000000000000:ℚ) (4265134783873,4270479649137), powerIntervalFromScaled (574673233665044089/1000000000000000000:ℚ) (4441439454598,4446740530729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27757542807/34263296000:ℚ) (6345590773270,6358966575899), powerIntervalFromScaled (11177376727/13705318400:ℚ) (6437743072904,6450882517006)⟩,⟨powerIntervalFromScaled (189938596615255499/500000000000000000:ℚ) (2421745153855,2426797843609), powerIntervalFromScaled (396697112736844089/1000000000000000000:ℚ) (2580452102048,2585594687626)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/128:ℚ) (855144675719,864935768379), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (43800238289/51394944000:ℚ) (7079476170279,7090805346491), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7161027578273,7172106943261)⟩,⟨powerIntervalFromScaled (312941364009568549/1000000000000000000:ℚ) (1823033232916,1827599427726), powerIntervalFromScaled (13132688522803221/40000000000000000:ℚ) (1955752779438,1960448909440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144120195097/205579776000:ℚ) (4643099795056,4659620782590), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4721066855484,4737500010495)⟩,⟨powerIntervalFromScaled (556402057286168549/1000000000000000000:ℚ) (4236087080734,4241438144710), powerIntervalFromScaled (22878194023695221/40000000000000000:ℚ) (4410692146106,4416001611058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11177376727/13705318400:ℚ) (6437743072904,6450882517006), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6530609276064,6543504368529)⟩,⟨powerIntervalFromScaled (375801621482768549/1000000000000000000:ℚ) (2383773559331,2388802509860), powerIntervalFromScaled (15699620912303221/40000000000000000:ℚ) (2540460879635,2545582201786)⟩⟩]))

private theorem secondLRLRLRChecked : secondLRLRLR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false) true)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split secondLRLRLL secondLRLRLR

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLRLLChecked secondLRLRLRChecked

private def secondLRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (39/128:ℚ) (767584182548,776761104075)⟩ ![
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7161027578273,7172106943261), powerIntervalFromScaled (2951065361/3426329600:ℚ) (7243080819357,7253904509876)⟩,⟨powerIntervalFromScaled (38725594738920243/125000000000000000:ℚ) (1796324801637,1800863162275), powerIntervalFromScaled (81256885372736147/250000000000000000:ℚ) (1927109024225,1931778264589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4721066855484,4737500010495), powerIntervalFromScaled (146350983223/205579776000:ℚ) (4799731605369,4816070107562)⟩,⟨powerIntervalFromScaled (69198524767845243/125000000000000000:ℚ) (4204736971220,4210094396768), powerIntervalFromScaled (142255903442461147/250000000000000000:ℚ) (4377613356911,4382931495053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6530609276064,6543504368529), powerIntervalFromScaled (56630479677/68526592000:ℚ) (6624190140540,6636832832919)⟩,⟨powerIntervalFromScaled (46438990700882743/125000000000000000:ℚ) (2344013394968,2349016534432), powerIntervalFromScaled (97017342927961147/250000000000000000:ℚ) (2498644222713,2503742320482)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/128:ℚ) (767584182548,776761104075), powerIntervalFromScaled (19/64:ℚ) (725703193546,734570186553)⟩ ![
    ⟨⟨powerIntervalFromScaled (2951065361/3426329600:ℚ) (7243080819357,7253904509876), powerIntervalFromScaled (22249425739/25697472000:ℚ) (7325636317227,7336198438898)⟩,⟨powerIntervalFromScaled (12259023326590653/40000000000000000:ℚ) (1768113918604,1772622244607), powerIntervalFromScaled (160772547315655563/500000000000000000:ℚ) (1896933338295,1901573573228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (146350983223/205579776000:ℚ) (4799731605369,4816070107562), powerIntervalFromScaled (73733188643/102789888000:ℚ) (4879094899272,4895331867082)⟩,⟨powerIntervalFromScaled (22022489613854653/40000000000000000:ℚ) (4171106417891,4176470285831), powerIntervalFromScaled (282940008015055563/500000000000000000:ℚ) (4342226068087,4347553078015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56630479677/68526592000:ℚ) (6624190140540,6636832832919), powerIntervalFromScaled (28501138849/34263296000:ℚ) (6718486419927,6730868608692)⟩,⟨powerIntervalFromScaled (14680342647414653/40000000000000000:ℚ) (2302501996717,2307477129577), powerIntervalFromScaled (191717081256505563/500000000000000000:ℚ) (2455040269534,2460113053901)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (725703193546,734570186553), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (22249425739/25697472000:ℚ) (7325636317227,7336198438898), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7492255768786,7502276945683)⟩,⟨powerIntervalFromScaled (294625560064304743/1000000000000000000:ℚ) (1668858265993,1673255582887), powerIntervalFromScaled (161154951224487381/500000000000000000:ℚ) (1903547497654,1908194150282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73733188643/102789888000:ℚ) (4879094899272,4895331867082), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5039920510201,5055933521105)⟩,⟨powerIntervalFromScaled (539259902522104743/1000000000000000000:ℚ) (4046253355203,4051637629140), powerIntervalFromScaled (283482022122237381/500000000000000000:ℚ) (4354418606204,4359742607071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28501138849/34263296000:ℚ) (6718486419927,6730868608692), powerIntervalFromScaled (2887293687/3426329600:ℚ) (6909228217142,6921064869061)⟩,⟨powerIntervalFromScaled (352746767726504743/1000000000000000000:ℚ) (2172604813128,2177485102638), powerIntervalFromScaled (191512446089487381/500000000000000000:ℚ) (2451201939292,2456272441146)⟩⟩])

private theorem secondLRLRRLChecked : secondLRLRRL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) false)=true :=
  by decide +kernel

private def secondLRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (17/64:ℚ) (570717154093,578333349968)⟩ ![
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7492255768786,7502276945683), powerIntervalFromScaled (267237269/302323200:ℚ) (7660889285476,7670345569400)⟩,⟨powerIntervalFromScaled (2295275269916687/8000000000000000:ℚ) (1605214466854,1609536063505), powerIntervalFromScaled (314105220371486483/1000000000000000000:ℚ) (1832975337001,1837551745477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5039920510201,5055933521105), powerIntervalFromScaled (75963976769/102789888000:ℚ) (5203550417059,5219311217721)⟩,⟨powerIntervalFromScaled (4256102751259887/8000000000000000:ℚ) (3966834047825,3972228366788), powerIntervalFromScaled (559338746229986483/1000000000000000000:ℚ) (4268884406858,4274228450736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2887293687/3426329600:ℚ) (6909228217142,6921064869061), powerIntervalFromScaled (1720278523/2015488000:ℚ) (7102840614464,7114098660855)⟩,⟨powerIntervalFromScaled (2740272796752687/8000000000000000:ℚ) (2081071400880,2085878034438), powerIntervalFromScaled (372407975535886483/1000000000000000000:ℚ) (2352301114766,2357309715632)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (570717154093,578333349968), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (267237269/302323200:ℚ) (7660889285476,7670345569400), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7831540190780,7840407388607)⟩,⟨powerIntervalFromScaled (17401949224797413/62500000000000000:ℚ) (1536197755419,1540433036907), powerIntervalFromScaled (76285291452845163/250000000000000000:ℚ) (1756846152668,1761342297983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75963976769/102789888000:ℚ) (5203550417059,5219311217721), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5369991264922,5385471123467)⟩,⟨powerIntervalFromScaled (32745300881922413/62500000000000000:ℚ) (3878791140233,3884193861738), powerIntervalFromScaled (137718763163270163/250000000000000000:ℚ) (4174579044967,4179942266070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1720278523/2015488000:ℚ) (7102840614464,7114098660855), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7299329494667,7309975435292)⟩,⟨powerIntervalFromScaled (20717148933016163/62500000000000000:ℚ) (1983368655898,1988090126164), powerIntervalFromScaled (90236508228145163/250000000000000000:ℚ) (2246991707387,2251927665277)⟩⟩])

private theorem secondLRLRRRChecked : secondLRLRRR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true) true)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split secondLRLRRL secondLRLRRR

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondLRLRRLChecked secondLRLRRRChecked

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978)⟩ ![
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7831540190780,7840407388607), powerIntervalFromScaled (11706890527/12848736000:ℚ) (8178907319190,8186522794666)⟩,⟨powerIntervalFromScaled (62947415995078061/250000000000000000:ℚ) (1325717148980,1329660075949), powerIntervalFromScaled (151111309020850999/500000000000000000:ℚ) (1732281926515,1736751147882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5369991264922,5385471123467), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5711331958791,5726161848077)⟩,⟨powerIntervalFromScaled (124456439659803061/250000000000000000:ℚ) (3599010511221,3604420103142), powerIntervalFromScaled (274188755313750999/500000000000000000:ℚ) (4146878649815,4152246912180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7299329494667,7309975435292), powerIntervalFromScaled (15180064477/17131648000:ℚ) (7700959923765,7710279445349)⟩,⟨powerIntervalFromScaled (74853499728003061/250000000000000000:ℚ) (1708746863155,1713189807929), powerIntervalFromScaled (177721843826500999/500000000000000000:ℚ) (2196984509423,2201883450328)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (11706890527/12848736000:ℚ) (8178907319190,8186522794666), powerIntervalFromScaled (397992053/428291200:ℚ) (8534383181327,8540647266983)⟩,⟨powerIntervalFromScaled (115331954631842959/500000000000000000:ℚ) (1165980030373,1169668565567), powerIntervalFromScaled (34933657928658599/125000000000000000:ℚ) (1544596348920,1548842373877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5711331958791,5726161848077), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6063994161309,6078053533449)⟩,⟨powerIntervalFromScaled (238461641308542959/500000000000000000:ℚ) (3379789860228,3385182605792), powerIntervalFromScaled (65778349933646099/125000000000000000:ℚ) (3903785686996,3909186318763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15180064477/17131648000:ℚ) (7700959923765,7710279445349), powerIntervalFromScaled (7775931249/8565824000:ℚ) (8114165342227,8122019361107)⟩,⟨powerIntervalFromScaled (136263349925642959/500000000000000000:ℚ) (1488704902846,1492878149143), powerIntervalFromScaled (40908000371471099/125000000000000000:ℚ) (1946567695887,1951255270948)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8534383181327,8540647266983), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9269763074522,9273017816369)⟩,⟨powerIntervalFromScaled (84773111618329441/500000000000000000:ℚ) (742706933285,745550497676), powerIntervalFromScaled (209294739283733/800000000000000:ℚ) (1402220730898,1406275231766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6063994161309,6078053533449), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6803483406951,6815625543848)⟩,⟨powerIntervalFromScaled (207642725244379441/500000000000000000:ℚ) (2759520091879,2764746905535), powerIntervalFromScaled (406925860885173/800000000000000:ℚ) (3714316723381,3719727220242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7775931249/8565824000:ℚ) (8114165342227,8122019361107), powerIntervalFromScaled (814772927/856582400:ℚ) (8975479870483,8979972419844)⟩,⟨powerIntervalFromScaled (99425381444579441/500000000000000000:ℚ) (938125349723,941393865701), powerIntervalFromScaled (242912166411733/800000000000000:ℚ) (1744199488614,1748681835945)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9269763074522,9273017816369), powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723)⟩,⟨powerIntervalFromScaled (30898609964583307/1000000000000000000:ℚ) (61317573723,61778392094), powerIntervalFromScaled (100356846274012769/500000000000000000:ℚ) (951029985896,954324300383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6803483406951,6815625543848), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (272074580149683307/1000000000000000000:ℚ) (1485087828382,1489256259562), powerIntervalFromScaled (223670829652562769/500000000000000000:ℚ) (3077131216985,3082466035923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (814772927/856582400:ℚ) (8975479870483,8979972419844), powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723)⟩,⟨powerIntervalFromScaled (30898609964583307/1000000000000000000:ℚ) (61317573723,61778392094), powerIntervalFromScaled (115071006475962769/500000000000000000:ℚ) (1162116902221,1165798902810)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14351958422744,14376096752234)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1549598376117/5000000000000:ℚ) (1797301120759,1801840509104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12205041333516,12216358322753)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15109053785832,15138084632858)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1930592316429/5000000000000:ℚ) (2480262105243,2485349669216)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14351958422744,14376096752234), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16309754132956,16346905110848)⟩,⟨powerIntervalFromScaled (170620497275106601/1000000000000000000:ℚ) (749611799789,752471566254), powerIntervalFromScaled (112635151360945163/250000000000000000:ℚ) (3109424070306,3114767083233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12205041333516,12216358322753), powerIntervalFromScaled (894817157/755808000:ℚ) (14376198439807,14400490567843)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (63974787785820163/250000000000000000:ℚ) (1357538106205,1361528209777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15109053785832,15138084632858), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17532710950450,17578558341266)⟩,⟨powerIntervalFromScaled (246330033583906601/1000000000000000000:ℚ) (1283814236855,1287693320513), powerIntervalFromScaled (143426482121395163/250000000000000000:ℚ) (4430490609901,4435794709186)⟩⟩]

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16309754132956,16346905110848), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16820166098999,16860896151956)⟩,⟨powerIntervalFromScaled (170347397359687971/500000000000000000:ℚ) (2064719592402,2069512451726), powerIntervalFromScaled (21142515940736061/50000000000000000:ℚ) (2833478970244,2838735520196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14376198439807,14400490567843), powerIntervalFromScaled (61962960739/51394944000:ℚ) (14948764242131,14976744135016)⟩,⟨powerIntervalFromScaled (73669612702237971/500000000000000000:ℚ) (604630043361,607128466814), powerIntervalFromScaled (11721755856036061/50000000000000000:ℚ) (1194015471638,1197750868954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17532710950450,17578558341266), powerIntervalFromScaled (22616024897/17131648000:ℚ) (18168824582539,18219355215733)⟩,⟨powerIntervalFromScaled (231495238234387971/500000000000000000:ℚ) (3236116723350,3241487169008), powerIntervalFromScaled (27934811259621061/50000000000000000:ℚ) (4261701787059,4267047400103)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16820166098999,16860896151956), powerIntervalFromScaled (331943657/256974720:ℚ) (17338999792955,17383442330076)⟩,⟨powerIntervalFromScaled (90913034460199551/250000000000000000:ℚ) (2271716432347,2276670085266), powerIntervalFromScaled (89904326435027413/200000000000000000:ℚ) (3099126083647,3104466537353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61962960739/51394944000:ℚ) (14948764242131,14976744135016), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15533306613768,15565157319557)⟩,⟨powerIntervalFromScaled (44127988038499551/250000000000000000:ℚ) (787837227562,790785016809), powerIntervalFromScaled (53538626224647413/200000000000000000:ℚ) (1450180244532,1454301535012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22616024897/17131648000:ℚ) (18168824582539,18219355215733), powerIntervalFromScaled (11493911459/8565824000:ℚ) (18817078907855,18872489529511)⟩,⟨powerIntervalFromScaled (124629496548699551/250000000000000000:ℚ) (3606344953742,3611754763116), powerIntervalFromScaled (119685270423727413/200000000000000000:ℚ) (4712970927528,4718184583245)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17338999792955,17383442330076), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17866273084266,17914563009248)⟩,⟨powerIntervalFromScaled (385046464709239571/1000000000000000000:ℚ) (2470179734236,2475261435563), powerIntervalFromScaled (118665399116286877/250000000000000000:ℚ) (3356333210859,3361722939197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15533306613768,15565157319557), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16129857649973,16165764882733)⟩,⟨powerIntervalFromScaled (204477146790539571/1000000000000000000:ℚ) (977269713992,980615694449), powerIntervalFromScaled (74945445953411877/250000000000000000:ℚ) (1711822929059,1716269335176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (18817078907855,18872489529511), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19477503658633,19537993513547)⟩,⟨powerIntervalFromScaled (532854376199239571/1000000000000000000:ℚ) (3976030588135,3981423862651), powerIntervalFromScaled (159251161723761877/250000000000000000:ℚ) (5164712316872,5169730199353)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (31/64:ℚ) (2089260121866,2104460107868)⟩ ![
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17866273084266,17914563009248), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18133080105046,18183344775788)⟩,⟨powerIntervalFromScaled (105404861630608377/250000000000000000:ℚ) (2821402940561,2826654831039), powerIntervalFromScaled (471150354961741439/1000000000000000000:ℚ) (3320019969773,3325404551251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16129857649973,16165764882733), powerIntervalFromScaled (129502891793/102789888000:ℚ) (16432646315691,16470652278591)⟩,⟨powerIntervalFromScaled (61994475773283377/250000000000000000:ℚ) (1296416659924,1300315153387), powerIntervalFromScaled (299881105242041439/1000000000000000000:ℚ) (1712653931136,1717101270943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19477503658633,19537993513547), powerIntervalFromScaled (47091039899/34263296000:ℚ) (19812289123547,19875394084790)⟩,⟨powerIntervalFromScaled (145685625989783377/250000000000000000:ℚ) (4533108239773,4538382458025), powerIntervalFromScaled (640355285861941439/1000000000000000000:ℚ) (5204562809548,5209560558212)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2089260121866,2104460107868), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18133080105046,18183344775788), powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606)⟩,⟨powerIntervalFromScaled (431535226958981199/1000000000000000000:ℚ) (2919149731097,2924437182590), powerIntervalFromScaled (241066978988946523/500000000000000000:ℚ) (3434028304206,3439427112845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129502891793/102789888000:ℚ) (16432646315691,16470652278591), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214)⟩,⟨powerIntervalFromScaled (261491848023481199/1000000000000000000:ℚ) (1401226876129,1405279967678), powerIntervalFromScaled (157283166319346523/500000000000000000:ℚ) (1836919078506,1841499516443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47091039899/34263296000:ℚ) (19812289123547,19875394084790), powerIntervalFromScaled (296642737/214145600:ℚ) (20150128161099,20215898963799)⟩,⟨powerIntervalFromScaled (599456128809081199/1000000000000000000:ℚ) (4724857945337,4730067238931), powerIntervalFromScaled (329148060848596523/500000000000000000:ℚ) (5419585667117,5424467129952)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (33/64:ℚ) (2391340209053,2407232436253)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18673045835602,18727363019334)⟩,⟨powerIntervalFromScaled (441049168446185443/1000000000000000000:ℚ) (3013922824323,3019240157877), powerIntervalFromScaled (246359298187463229/500000000000000000:ℚ) (3545044761291,3550452074798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16738448967128,16778601073214), powerIntervalFromScaled (131733679919/102789888000:ℚ) (17047269484017,17089615470262)⟩,⟨powerIntervalFromScaled (274693702108985443/1000000000000000000:ℚ) (1506080199898,1510276396778), powerIntervalFromScaled (164471920733863229/500000000000000000:ℚ) (1961224137388,1965925333207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20150128161099,20215898963799), powerIntervalFromScaled (47834635941/34263296000:ℚ) (20491024375577,20559512059179)⟩,⟨powerIntervalFromScaled (615861621506085443/1000000000000000000:ℚ) (4915507046683,4920640449642), powerIntervalFromScaled (337966750179713229/500000000000000000:ℚ) (5633645812098,5638399058624)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2391340209053,2407232436253), powerIntervalFromScaled (67/128:ℚ) (2470290563613,2486333554500)⟩ ![
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18673045835602,18727363019334), powerIntervalFromScaled (68950313093/51394944000:ℚ) (18809362119257,18864714026983)⟩,⟨powerIntervalFromScaled (918466469905579/2000000000000000:ℚ) (3197713140879,3203076054505), powerIntervalFromScaled (489112358663602243/1000000000000000000:ℚ) (3507095056747,3512500045990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131733679919/102789888000:ℚ) (17047269484017,17089615470262), powerIntervalFromScaled (264582753901/205579776000:ℚ) (17202812646736,17246273575111)⟩,⟨powerIntervalFromScaled (593311199588579/2000000000000000:ℚ) (1685732348228,1690149136380), powerIntervalFromScaled (327268313476402243/1000000000000000000:ℚ) (1946605259972,1951292870149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47834635941/34263296000:ℚ) (20491024375577,20559512059179), powerIntervalFromScaled (96041069903/68526592000:ℚ) (20662620043952,20732485402426)⟩,⟨powerIntervalFromScaled (1282062177900579/2000000000000000:ℚ) (5212612183014,5217605810338), powerIntervalFromScaled (675889496207902243/1000000000000000000:ℚ) (5633108477583,5637862061108)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (67/128:ℚ) (2470290563613,2486333554500), powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209)⟩ ![
    ⟨⟨powerIntervalFromScaled (68950313093/51394944000:ℚ) (18809362119257,18864714026983), powerIntervalFromScaled (1017399767/755808000:ℚ) (18946208882749,19002604198124)⟩,⟨powerIntervalFromScaled (463790278206620279/1000000000000000000:ℚ) (3244310439987,3249682405676), powerIntervalFromScaled (493998223244325603/1000000000000000000:ℚ) (3558541856600,3563949852467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (264582753901/205579776000:ℚ) (17202812646736,17246273575111), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17359111718027,17403699643349)⟩,⟨powerIntervalFromScaled (303135330954520279/1000000000000000000:ℚ) (1739952055104,1744429738109), powerIntervalFromScaled (334107767766825603/1000000000000000000:ℚ) (2006496779968,2011239036973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96041069903/68526592000:ℚ) (20662620043952,20732485402426), powerIntervalFromScaled (1417836293/1007744000:ℚ) (20834981347348,20906237253898)⟩,⟨powerIntervalFromScaled (649116070676120279/1000000000000000000:ℚ) (5309216513366,5314159262004), powerIntervalFromScaled (684361528821725603/1000000000000000000:ℚ) (5736859757649,5741546884045)⟩⟩]))

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209), powerIntervalFromScaled (69/128:ℚ) (2632331019539,2648647177127)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (18946208882749,19002604198124), powerIntervalFromScaled (23138685073/17131648000:ℚ) (19083586394438,19141033823698)⟩,⟨powerIntervalFromScaled (468245594757465337/1000000000000000000:ℚ) (3290073906568,3295453804656), powerIntervalFromScaled (124695636143196557/250000000000000000:ℚ) (3609149312923,3614559199645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17359111718027,17403699643349), powerIntervalFromScaled (266813542027/205579776000:ℚ) (17516167175035,17561894192061)⟩,⟨powerIntervalFromScaled (309535878285265337/1000000000000000000:ℚ) (1794041101420,1798577055110), powerIntervalFromScaled (85217145352271557/250000000000000000:ℚ) (2066262840308,2071057007732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (20834981347348,20906237253898), powerIntervalFromScaled (19356933189/13705318400:ℚ) (21008108729627,21080768095018)⟩,⟨powerIntervalFromScaled (657122841217365337/1000000000000000000:ℚ) (5405439505233,5410329009044), powerIntervalFromScaled (173188992926196557/250000000000000000:ℚ) (5840251778743,5844869936316)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (69/128:ℚ) (2632331019539,2648647177127), powerIntervalFromScaled (35/64:ℚ) (2715427625452,2731865737151)⟩ ![
    ⟨⟨powerIntervalFromScaled (23138685073/17131648000:ℚ) (19083586394438,19141033823698), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19221494921917,19280003193824)⟩,⟨powerIntervalFromScaled (472598872131018881/1000000000000000000:ℚ) (3334985329025,3340372101981), powerIntervalFromScaled (503464982640006509/1000000000000000000:ℚ) (3658898189328,3664308918133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (266813542027/205579776000:ℚ) (17516167175035,17561894192061), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17673979493208,17720857736510)⟩,⟨powerIntervalFromScaled (315856950190718881/1000000000000000000:ℚ) (1847971599003,1852563263404), powerIntervalFromScaled (347550436908606509/1000000000000000000:ℚ) (2125875191425,2130718602258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19356933189/13705318400:ℚ) (21008108729627,21080768095018), powerIntervalFromScaled (48578231983/34263296000:ℚ) (21182002633203,21256078405655)⟩,⟨powerIntervalFromScaled (665051105649918881/1000000000000000000:ℚ) (5501257906821,5506091889304), powerIntervalFromScaled (701072503823106509/1000000000000000000:ℚ) (5943260472196,5947807243052)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2715427625452,2731865737151), powerIntervalFromScaled (71/128:ℚ) (2799912753794,2816462771337)⟩ ![
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19221494921917,19280003193824), powerIntervalFromScaled (13976359469/10278988800:ℚ) (19359934732016,19419512597806)⟩,⟨powerIntervalFromScaled (476849801930797847/1000000000000000000:ℚ) (3379026954439,3384419605645), powerIntervalFromScaled (127011300471500853/250000000000000000:ℚ) (3707769702872,3713180290792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17673979493208,17720857736510), powerIntervalFromScaled (269044330153/205579776000:ℚ) (17832549146306,17880590790152)⟩,⟨powerIntervalFromScaled (322098259059897847/1000000000000000000:ℚ) (1901716446248,1906361325603), powerIntervalFromScaled (88538255280150853/250000000000000000:ℚ) (2185306328537,2190196385116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (21182002633203,21256078405655), powerIntervalFromScaled (97528261987/68526592000:ℚ) (21356663499044,21432168664133)⟩,⟨powerIntervalFromScaled (672900573059397847/1000000000000000000:ℚ) (5596648865835,5601425139462), powerIntervalFromScaled (177327702129675853/250000000000000000:ℚ) (6045862164234,6050335223645)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2799912753794,2816462771337), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (13976359469/10278988800:ℚ) (19359934732016,19419512597806), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19498906090811,19559562324136)⟩,⟨powerIntervalFromScaled (240499039865029061/500000000000000000:ℚ) (3422181480822,3427579073333), powerIntervalFromScaled (256261435540502207/500000000000000000:ℚ) (3755745516518,3761155045165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (269044330153/205579776000:ℚ) (17832549146306,17880590790152), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17991876606415,18041093864653)⟩,⟨powerIntervalFromScaled (164129760579529061/500000000000000000:ℚ) (1955249290916,1959944953618), powerIntervalFromScaled (180338012566352207/500000000000000000:ℚ) (2244529458220,2249463632088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97528261987/68526592000:ℚ) (21356663499044,21432168664133), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21532091766690,21609039347239)⟩,⟨powerIntervalFromScaled (340335478216429061/500000000000000000:ℚ) (5691589919455,5696306384989), powerIntervalFromScaled (358735286695652207/500000000000000000:ℚ) (6148033566303,6152430682057)⟩⟩]))

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (73/128:ℚ) (2973061160566,2989803971961)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19498906090811,19559562324136), powerIntervalFromScaled (70347539471/51394944000:ℚ) (19638409263623,19700152660499)⟩,⟨powerIntervalFromScaled (485043404967029991/1000000000000000000:ℚ) (3464432049812,3469833705100), powerIntervalFromScaled (516897663209795433/1000000000000000000:ℚ) (3802807732011,3808215346346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17991876606415,18041093864653), powerIntervalFromScaled (271275118279/205579776000:ℚ) (18151962343962,18202367469899)⟩,⟨powerIntervalFromScaled (334340456527429991/1000000000000000000:ℚ) (2008544495953,2013288574408), powerIntervalFromScaled (367119144149795433/1000000000000000000:ℚ) (2303518467563,2308494299274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21532091766690,21609039347239), powerIntervalFromScaled (98271858029/68526592000:ℚ) (21708287874256,21786690930235)⟩,⟨powerIntervalFromScaled (688361972554929991/1000000000000000000:ℚ) (5786058984831,5790713630632), powerIntervalFromScaled (725551490183395433/1000000000000000000:ℚ) (6249751765863,6254070797598)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (2973061160566,2989803971961), powerIntervalFromScaled (147/256:ℚ) (3017220973724,3034005364151)⟩ ![
    ⟨⟨powerIntervalFromScaled (70347539471/51394944000:ℚ) (19638409263623,19700152660499), powerIntervalFromScaled (9395196667/6852659200:ℚ) (19708360362993,19770650647125)⟩,⟨powerIntervalFromScaled (494009175452355881/1000000000000000000:ℚ) (3558657447251,3564065448636), powerIntervalFromScaled (257052965348316373/500000000000000000:ℚ) (3772753935604,3778162871861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (271275118279/205579776000:ℚ) (18151962343962,18202367469899), powerIntervalFromScaled (31980331213/24185856000:ℚ) (18232289713332,18283293380407)⟩,⟨powerIntervalFromScaled (345364483486255881/1000000000000000000:ℚ) (2106313946043,2111141472562), powerIntervalFromScaled (182685102012416373/500000000000000000:ℚ) (2287458307423,2292423020025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98271858029/68526592000:ℚ) (21708287874256,21786690930235), powerIntervalFromScaled (196915514079/137053184000:ℚ) (21796674004534,21875809707297)⟩,⟨powerIntervalFromScaled (700997036515655881/1000000000000000000:ℚ) (5942323165096,5946870597412), powerIntervalFromScaled (362310918356916373/500000000000000000:ℚ) (6238022839527,6242350999744)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (147/256:ℚ) (3017220973724,3034005364151), powerIntervalFromScaled (37/64:ℚ) (3061730638561,3078553906815)⟩ ![
    ⟨⟨powerIntervalFromScaled (9395196667/6852659200:ℚ) (19708360362993,19770650647125), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19778444515024,19841283893779)⟩,⟨powerIntervalFromScaled (99196118156335853/200000000000000000:ℚ) (3579483356428,3584892262179), powerIntervalFromScaled (129047349348004561/250000000000000000:ℚ) (3795175883715,3800583866915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31980331213/24185856000:ℚ) (18232289713332,18283293380407), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18312806827725,18364412114010)⟩,⟨powerIntervalFromScaled (69674705163115853/200000000000000000:ℚ) (2133255555595,2138104890583), powerIntervalFromScaled (92125554853779561/250000000000000000:ℚ) (2316244196049,2321228721306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (196915514079/137053184000:ℚ) (21796674004534,21875809707297), powerIntervalFromScaled (1972873121/1370531840:ℚ) (21885252258446,21965123886871)⟩,⟨powerIntervalFromScaled (140962390987155853/200000000000000000:ℚ) (5989763331427,5994277013208), powerIntervalFromScaled (182143349175304561/250000000000000000:ℚ) (6287925776581,6292214874438)⟩⟩]))

private theorem secondRRLLRLLChecked : secondRRLLRLL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3061730638561,3078553906815), powerIntervalFromScaled (149/256:ℚ) (3106590534789,3123449953169)⟩ ![
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19778444515024,19841283893779), powerIntervalFromScaled (141393692131/102789888000:ℚ) (19848661752671,19912052436196)⟩,⟨powerIntervalFromScaled (497926123733485039/1000000000000000000:ℚ) (3600073627828,3605483252629), powerIntervalFromScaled (518246941239714591/1000000000000000000:ℚ) (3817360204286,3822767052924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18312806827725,18364412114010), powerIntervalFromScaled (545896418747/411159552000:ℚ) (18393513745483,18445723733948)⟩,⟨powerIntervalFromScaled (351362355003585039/1000000000000000000:ℚ) (2160123550403,2164994135820), powerIntervalFromScaled (371614071014914591/1000000000000000000:ℚ) (2344957686375,2349961450275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (21885252258446,21965123886871), powerIntervalFromScaled (197659110121/137053184000:ℚ) (21974022690361,22054633527940)⟩,⟨powerIntervalFromScaled (708606898075685039/1000000000000000000:ℚ) (6037073742141,6041553216120), powerIntervalFromScaled (732505050414114591/1000000000000000000:ℚ) (6337702420647,6341951975582)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (149/256:ℚ) (3106590534789,3123449953169), powerIntervalFromScaled (75/128:ℚ) (3151801039967,3168693854408)⟩ ![
    ⟨⟨powerIntervalFromScaled (141393692131/102789888000:ℚ) (19848661752671,19912052436196), powerIntervalFromScaled (23604427199/17131648000:ℚ) (19919012108845,19982956310064)⟩,⟨powerIntervalFromScaled (62480717249920531/125000000000000000:ℚ) (3620426301259,3625836466706), powerIntervalFromScaled (520278522988779259/1000000000000000000:ℚ) (3839304834133,3844710374051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (545896418747/411159552000:ℚ) (18393513745483,18445723733948), powerIntervalFromScaled (54701181281/41115955200:ℚ) (18474410524847,18527228303355)⟩,⟨powerIntervalFromScaled (44291367160070531/125000000000000000:ℚ) (2186914971243,2191806257058), powerIntervalFromScaled (374705722317879259/1000000000000000000:ℚ) (2373595751271,2378618188215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (197659110121/137053184000:ℚ) (21974022690361,22054633527940), powerIntervalFromScaled (99015454071/68526592000:ℚ) (22062985354562,22144338689394)⟩,⟨powerIntervalFromScaled (89047728971045531/125000000000000000:ℚ) (6084251764356,6088696584020), powerIntervalFromScaled (736416760921779259/1000000000000000000:ℚ) (6387350051118,6391559593713)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3151801039967,3168693854408), powerIntervalFromScaled (151/256:ℚ) (3197362529535,3214285959730)⟩ ![
    ⟨⟨powerIntervalFromScaled (23604427199/17131648000:ℚ) (19919012108845,19982956310064), powerIntervalFromScaled (141859434257/102789888000:ℚ) (19989495616407,20053995551019)⟩,⟨powerIntervalFromScaled (50173939749170763/100000000000000000:ℚ) (3640539442668,3645949977189), powerIntervalFromScaled (522284103625861377/1000000000000000000:ℚ) (3861007736146,3866411800454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54701181281/41115955200:ℚ) (18474410524847,18527228303355), powerIntervalFromScaled (548127206873/411159552000:ℚ) (18555497223955,18608925885254)⟩,⟨powerIntervalFromScaled (35727923909190763/100000000000000000:ℚ) (2213626896522,2218538340685), powerIntervalFromScaled (377777137049361377/1000000000000000000:ℚ) (2402155400488,2407195953257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99015454071/68526592000:ℚ) (22062985354562,22144338689394), powerIntervalFromScaled (198402706163/137053184000:ℚ) (22152140305242,22234239430031)⟩,⟨powerIntervalFromScaled (71613672206340763/100000000000000000:ℚ) (6131294786898,6135704516443), powerIntervalFromScaled (740308491527061377/1000000000000000000:ℚ) (6436865969032,6441035040973)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (151/256:ℚ) (3197362529535,3214285959730), powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358)⟩ ![
    ⟨⟨powerIntervalFromScaled (141859434257/102789888000:ℚ) (19989495616407,20053995551019), powerIntervalFromScaled (3552307633/2569747200:ℚ) (20060112308176,20125170194649)⟩,⟨powerIntervalFromScaled (251803533170312349/500000000000000000:ℚ) (3660411143976,3665821882746), powerIntervalFromScaled (104852728874353517/200000000000000000:ℚ) (3882466899122,3887869328114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548127206873/411159552000:ℚ) (18555497223955,18608925885254), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18636773900847,18690816542564)⟩,⟨powerIntervalFromScaled (180103613547712349/500000000000000000:ℚ) (2240256441547,2245187509968), powerIntervalFromScaled (76165655832653517/200000000000000000:ℚ) (2430633679950,2435691799688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (198402706163/137053184000:ℚ) (22152140305242,22234239430031), powerIntervalFromScaled (24846813023/17131648000:ℚ) (22241487596512,22324335808556)⟩,⟨powerIntervalFromScaled (359935767612062349/500000000000000000:ℚ) (6178200220061,6182574434343), powerIntervalFromScaled (148836041152493517/200000000000000000:ℚ) (6486247496831,6490375650864)⟩⟩]))

private theorem secondRRLLRLRChecked : secondRRLLRLR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLLRL : SmallRowFastTree := .split secondRRLLRLL secondRRLLRLR

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLRLLChecked secondRRLLRLRChecked

private def secondRRLLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358), powerIntervalFromScaled (153/256:ℚ) (3289539953133,3306516169567)⟩ ![
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (20060112308176,20125170194649), powerIntervalFromScaled (2790689733/2015488000:ℚ) (20130862216924,20196480276494)⟩,⟨powerIntervalFromScaled (505448708891698977/1000000000000000000:ℚ) (3680039522909,3685450307767), powerIntervalFromScaled (526217106679319423/1000000000000000000:ℚ) (3903680337604,3909080978673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18636773900847,18690816542564), powerIntervalFromScaled (550357994999/411159552000:ℚ) (18718240613460,18772900338092)⟩,⟨powerIntervalFromScaled (363114868158798977/1000000000000000000:ℚ) (2266800757829,2271750924350), powerIntervalFromScaled (383859112839119423/1000000000000000000:ℚ) (2459027671093,2464102817275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (22241487596512,22324335808556), powerIntervalFromScaled (2342897673/1612390400:ℚ) (22331027282394,22414627883582)⟩,⟨powerIntervalFromScaled (723586237725298977/1000000000000000000:ℚ) (6224965495386,6229303779877), powerIntervalFromScaled (748031867388119423/1000000000000000000:ℚ) (6535491978149,6539578778028)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (153/256:ℚ) (3289539953133,3306516169567), powerIntervalFromScaled (77/128:ℚ) (3336156627658,3353154962706)⟩ ![
    ⟨⟨powerIntervalFromScaled (2790689733/2015488000:ℚ) (20130862216924,20196480276494), powerIntervalFromScaled (71279023723/51394944000:ℚ) (20201745375376,20267925832043)⟩,⟨powerIntervalFromScaled (253632144851503543/500000000000000000:ℚ) (3699422722836,3704833402206), powerIntervalFromScaled (528144452229444723/1000000000000000000:ℚ) (3924646091711,3930044799273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (550357994999/411159552000:ℚ) (18718240613460,18772900338092), powerIntervalFromScaled (275736694531/205579776000:ℚ) (18799897419634,18855177334541)⟩,⟨powerIntervalFromScaled (183001064678303543/500000000000000000:ℚ) (2293257032402,2298225778768), powerIntervalFromScaled (386869602479244723/1000000000000000000:ℚ) (2487334490213,2492426130619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2342897673/1612390400:ℚ) (22331027282394,22414627883582), powerIntervalFromScaled (99759050113/68526592000:ℚ) (22420759416824,22505115713629)⟩,⟨powerIntervalFromScaled (363640398125003543/500000000000000000:ℚ) (6271588065429,6275890016167), powerIntervalFromScaled (751863440388044723/1000000000000000000:ℚ) (6584596777574,6588641798022)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3336156627658,3353154962706), powerIntervalFromScaled (155/256:ℚ) (3383125767612,3400143337221)⟩ ![
    ⟨⟨powerIntervalFromScaled (71279023723/51394944000:ℚ) (20201745375376,20267925832043), powerIntervalFromScaled (142790918509/102789888000:ℚ) (20272761816213,20339506896739)⟩,⟨powerIntervalFromScaled (509053773542525051/1000000000000000000:ℚ) (3718558912615,3723969341416), powerIntervalFromScaled (265022821464767499/500000000000000000:ℚ) (3945362227001,3950758862406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (275736694531/205579776000:ℚ) (18799897419634,18855177334541), powerIntervalFromScaled (4420710265/3289276416:ℚ) (18881744377106,18937647594506)⟩,⟨powerIntervalFromScaled (368868977968325051/1000000000000000000:ℚ) (2319622487174,2324609303005), powerIntervalFromScaled (194929856353117499/500000000000000000:ℚ) (2515551287846,2520658898529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99759050113/68526592000:ℚ) (22420759416824,22505115713629), powerIntervalFromScaled (199889898247/137053184000:ℚ) (22510684053655,22595799357127)⟩,⟨powerIntervalFromScaled (730955177687325051/1000000000000000000:ℚ) (6318065403545,6322330627089), powerIntervalFromScaled (377837444484167499/500000000000000000:ℚ) (6633559280452,6637562107113)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (155/256:ℚ) (3383125767612,3400143337221), powerIntervalFromScaled (39/64:ℚ) (3430447738199,3447481632681)⟩ ![
    ⟨⟨powerIntervalFromScaled (142790918509/102789888000:ℚ) (20272761816213,20339506896739), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20343911572070,20411223505973)⟩,⟨powerIntervalFromScaled (510817125385496311/1000000000000000000:ℚ) (3737446286442,3742856326007), powerIntervalFromScaled (132980160227365593/250000000000000000:ℚ) (3965826834306,3971221265755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4420710265/3289276416:ℚ) (18881744377106,18937647594506), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18963781543517,19020311180478)⟩,⟨powerIntervalFromScaled (371715381474796311/1000000000000000000:ℚ) (2345894378293,2350898761054), powerIntervalFromScaled (98207352089990593/250000000000000000:ℚ) (2543675248164,2548798313424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (199889898247/137053184000:ℚ) (22510684053655,22595799357127), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22600801246651,22686678872412)⟩,⟨powerIntervalFromScaled (734609349129696311/1000000000000000000:ℚ) (6364395003675,6368623117056), powerIntervalFromScaled (189866544388340593/250000000000000000:ℚ) (6682376892661,6686337122050)⟩⟩]))

private theorem secondRRLLRRLChecked : secondRRLLRRL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3430447738199,3447481632681), powerIntervalFromScaled (157/256:ℚ) (3478122902651,3495170186795)⟩ ![
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20343911572070,20411223505973), powerIntervalFromScaled (28651332127/20557977600:ℚ) (20415194675537,20483075695090)⟩,⟨powerIntervalFromScaled (102510862082462929/200000000000000000:ℚ) (3756083063708,3761492581698), powerIntervalFromScaled (533769408520036969/1000000000000000000:ℚ) (3986038029598,3991430132061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18963781543517,19020311180478), powerIntervalFromScaled (554819571251/411159552000:ℚ) (19046008976408,19103168154838)⟩,⟨powerIntervalFromScaled (74908261511402929/200000000000000000:ℚ) (2372069995550,2377091450516), powerIntervalFromScaled (395778654494836969/1000000000000000000:ℚ) (2571703588394,2576841600741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22600801246651,22686678872412), powerIntervalFromScaled (200633494289/137053184000:ℚ) (22691111049496,22777754317731)⟩,⟨powerIntervalFromScaled (147648655574082929/200000000000000000:ℚ) (6410574380136,6414765010808), powerIntervalFromScaled (763237270784136969/1000000000000000000:ℚ) (6731047040416,6734964279879)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (157/256:ℚ) (3478122902651,3495170186795), powerIntervalFromScaled (79/128:ℚ) (3526151622248,3543209335439)⟩ ![
    ⟨⟨powerIntervalFromScaled (28651332127/20557977600:ℚ) (20415194675537,20483075695090), powerIntervalFromScaled (71744765849/51394944000:ℚ) (20486611159159,20555063499387)⟩,⟨powerIntervalFromScaled (514265294005579409/1000000000000000000:ℚ) (3774467488851,3779876359170), powerIntervalFromScaled (535591908329649381/1000000000000000000:ℚ) (4005993953849,4011383608978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (554819571251/411159552000:ℚ) (19046008976408,19103168154838), powerIntervalFromScaled (277967482657/205579776000:ℚ) (19128426733221,19186218579866)⟩,⟨powerIntervalFromScaled (377346724092679409/1000000000000000000:ℚ) (2398146661784,2403184702013), powerIntervalFromScaled (398707416377549381/1000000000000000000:ℚ) (2599633558260,2604786018384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (200633494289/137053184000:ℚ) (22691111049496,22777754317731), powerIntervalFromScaled (20100529231/13705318400:ℚ) (22781613515784,22869025751240)⟩,⟨powerIntervalFromScaled (741856931401479409/1000000000000000000:ℚ) (6456601067423,6460753853214), powerIntervalFromScaled (766988133514949381/1000000000000000000:ℚ) (6779567170067,6783441037727)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3526151622248,3543209335439), powerIntervalFromScaled (159/256:ℚ) (3574534256345,3591599412674)⟩ ![
    ⟨⟨powerIntervalFromScaled (71744765849/51394944000:ℚ) (20486611159159,20555063499387), powerIntervalFromScaled (47907467587/34263296000:ℚ) (20558161055436,20627186954110)⟩,⟨powerIntervalFromScaled (257975020874032847/500000000000000000:ℚ) (3792597831228,3798005933937), powerIntervalFromScaled (67173512890214411/125000000000000000:ℚ) (4025692772889,4031079868933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (277967482657/205579776000:ℚ) (19128426733221,19186218579866), powerIntervalFromScaled (557050359377/411159552000:ℚ) (19211034871300,19269462517733)⟩,⟨powerIntervalFromScaled (190065799577132847/500000000000000000:ℚ) (2424121732325,2429175878618), powerIntervalFromScaled (50201957435501911/125000000000000000:ℚ) (2627462439437,2632628856174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20100529231/13705318400:ℚ) (22781613515784,22869025751240), powerIntervalFromScaled (201377090331/137053184000:ℚ) (22872308699028,22960493231003)⟩,⟨powerIntervalFromScaled (372725138705282847/500000000000000000:ℚ) (6502472619998,6506587209064), powerIntervalFromScaled (96339841351376911/125000000000000000:ℚ) (6827934747898,6831764872613)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (159/256:ℚ) (3574534256345,3591599412674), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (47907467587/34263296000:ℚ) (20558161055436,20627186954110), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20629844396824,20699446094460)⟩,⟨powerIntervalFromScaled (51760851942001787/100000000000000000:ℚ) (3810472384977,3815879606208), powerIntervalFromScaled (107831591178446139/200000000000000000:ℚ) (4045132677280,4050517109003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (557050359377/411159552000:ℚ) (19211034871300,19269462517733), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19293833447891,19352900030508)⟩,⟨powerIntervalFromScaled (38289590100641787/100000000000000000:ℚ) (2449992594440,2455062375311), powerIntervalFromScaled (80900669899406139/200000000000000000:ℚ) (2655187545029,2660367435325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (201377090331/137053184000:ℚ) (22872308699028,22960493231003), powerIntervalFromScaled (6304652761/4282912000:ℚ) (22963196652656,23052156814997)⟩,⟨powerIntervalFromScaled (74902328377921787/100000000000000000:ℚ) (6548186612107,6552262662881), powerIntervalFromScaled (154885805589186139/200000000000000000:ℚ) (6876147259945,6879933281255)⟩⟩]))

private theorem secondRRLLRRRChecked : secondRRLLRRR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split secondRRLLRRL secondRRLLRRR

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLLRRLChecked secondRRLLRRRChecked

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (161/256:ℚ) (3672362695939,3689433680224)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20629844396824,20699446094460), powerIntervalFromScaled (144188144887/102789888000:ℚ) (20701661215733,20771840955589)⟩,⟨powerIntervalFromScaled (16226271656163117/31250000000000000:ℚ) (3828089468895,3833495700765), powerIntervalFromScaled (540901429847680397/1000000000000000000:ℚ) (4064311882196,4069693550786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19293833447891,19352900030508), powerIntervalFromScaled (559281147503/411159552000:ℚ) (19376822520146,19436531180155)⟩,⟨powerIntervalFromScaled (3012809360186873/7812500000000000:ℚ) (2475756666816,2480841618453), powerIntervalFromScaled (407370452304280397/1000000000000000000:ℚ) (2682806219069,2687999107946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (22963196652656,23052156814997), powerIntervalFromScaled (202120686373/137053184000:ℚ) (23054277430013,23144016561106)⟩,⟨powerIntervalFromScaled (23517997455638117/31250000000000000:ℚ) (6593740637587,6597777818729), powerIntervalFromScaled (778118990399380397/1000000000000000000:ℚ) (6924202211801,6927943779887)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (161/256:ℚ) (3672362695939,3689433680224), powerIntervalFromScaled (81/128:ℚ) (3721809210702,3738878529783)⟩ ![
    ⟨⟨powerIntervalFromScaled (144188144887/102789888000:ℚ) (20701661215733,20771840955589), powerIntervalFromScaled (962806773/685265920:ℚ) (20773611544529,20844371572602)⟩,⟨powerIntervalFromScaled (520846528648200873/1000000000000000000:ℚ) (3845447426307,3850852566831), powerIntervalFromScaled (542618488401854909/1000000000000000000:ℚ) (4083228627287,4088607440273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559281147503/411159552000:ℚ) (19376822520146,19436531180155), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19460002145114,19520356028534)⟩,⟨powerIntervalFromScaled (388362659089500873/1000000000000000000:ℚ) (2501411399047,2506511065277), powerIntervalFromScaled (410216933995054909/1000000000000000000:ℚ) (2710315836021,2715521256538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (202120686373/137053184000:ℚ) (23054277430013,23144016561106), powerIntervalFromScaled (101246242197/68526592000:ℚ) (23145551084360,23236072527126)⟩,⟨powerIntervalFromScaled (756108150076200873/1000000000000000000:ℚ) (6639132309678,6643130300028), powerIntervalFromScaled (781788583854254909/1000000000000000000:ℚ) (6972097128439,6975793904066)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3721809210702,3738878529783), powerIntervalFromScaled (163/256:ℚ) (3771611058540,3788675626461)⟩ ![
    ⟨⟨powerIntervalFromScaled (962806773/685265920:ℚ) (20773611544529,20844371572602), powerIntervalFromScaled (144653887013/102789888000:ℚ) (20845695415533,20917037980554)⟩,⟨powerIntervalFromScaled (522425992732519491/1000000000000000000:ℚ) (3862544624956,3867948577960), powerIntervalFromScaled (272154547586873081/500000000000000000:ℚ) (4101881176574,4107257047736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19460002145114,19520356028534), powerIntervalFromScaled (561511935629/411159552000:ℚ) (19543372379753,19604374637401)⟩,⟨powerIntervalFromScaled (391065052791019491/1000000000000000000:ℚ) (2526954271138,2532068203387), powerIntervalFromScaled (206521380429223081/500000000000000000:ℚ) (2737713800313,2742931293529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101246242197/68526592000:ℚ) (23145551084360,23236072527126), powerIntervalFromScaled (40572856483/27410636800:ℚ) (23237017668873,23328324770763)⟩,⟨powerIntervalFromScaled (759619946715619491/1000000000000000000:ℚ) (6684359260846,6688317749371), powerIntervalFromScaled (392718887097323081/500000000000000000:ℚ) (7019829554029,7023481208507)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (163/256:ℚ) (3771611058540,3788675626461), powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564)⟩ ![
    ⟨⟨powerIntervalFromScaled (144653887013/102789888000:ℚ) (20845695415533,20917037980554), powerIntervalFromScaled (36221689519/25697472000:ℚ) (20917912861023,20989840214454)⟩,⟨powerIntervalFromScaled (130994762949460821/250000000000000000:ℚ) (3879379456880,3884782131911), powerIntervalFromScaled (27298660699245137/50000000000000000:ℚ) (4120267818322,4125640667608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (561511935629/411159552000:ℚ) (19543372379753,19604374637401), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19626933280922,19688587068409)⟩,⟨powerIntervalFromScaled (98436687054960821/250000000000000000:ℚ) (2552382793033,2557510550290), powerIntervalFromScaled (20792394969020137/50000000000000000:ℚ) (2764997545874,2770226660808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40572856483/27410636800:ℚ) (23237017668873,23328324770763), powerIntervalFromScaled (50809020109/34263296000:ℚ) (23328677236648,23420773349635)⟩,⟨powerIntervalFromScaled (190777819282960821/250000000000000000:ℚ) (6729419142596,6733337828342), powerIntervalFromScaled (39453326375150137/50000000000000000:ℚ) (7067397051767,7071003266893)⟩⟩]))

private theorem secondRRLRLLLChecked : secondRRLRLLL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564), powerIntervalFromScaled (165/256:ℚ) (3872282151802,3889327860704)⟩ ![
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (20917912861023,20989840214454), powerIntervalFromScaled (48373209713/34263296000:ℚ) (20990263913232,21062778309266)⟩,⟨powerIntervalFromScaled (4105513067020083/7812500000000000:ℚ) (3895950338308,3901351650549), powerIntervalFromScaled (136902702214544163/250000000000000000:ℚ) (4138386864948,4143756618384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19626933280922,19688587068409), powerIntervalFromScaled (112748544751/82231910400:ℚ) (19710684905383,19772993383108)⟩,⟨powerIntervalFromScaled (12387741080264707/31250000000000000:ℚ) (2577694504157,2582835652932), powerIntervalFromScaled (104658079060594163/250000000000000000:ℚ) (2792164535699,2797404829295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (23328677236648,23420773349635), powerIntervalFromScaled (203607878457/137053184000:ℚ) (23420529840697,23513418321271)⟩,⟨powerIntervalFromScaled (23955690941908457/31250000000000000:ℚ) (6774309625312,6778188217352), powerIntervalFromScaled (198168702514669163/250000000000000000:ℚ) (7114797203708,7118357671723)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (165/256:ℚ) (3872282151802,3889327860704), powerIntervalFromScaled (83/128:ℚ) (3923152091933,3940183643819)⟩ ![
    ⟨⟨powerIntervalFromScaled (48373209713/34263296000:ℚ) (20990263913232,21062778309266), powerIntervalFromScaled (72676250101/51394944000:ℚ) (21062748604349,21135852299903)⟩,⟨powerIntervalFromScaled (527005821993375189/1000000000000000000:ℚ) (3912255709552,3917655579731), powerIntervalFromScaled (274610922006870131/500000000000000000:ℚ) (4156236652895,4161603242496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112748544751/82231910400:ℚ) (19710684905383,19772993383108), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19794627309806,19857593642948)⟩,⟨powerIntervalFromScaled (399047921208475189/1000000000000000000:ℚ) (2602886972968,2608041087252), powerIntervalFromScaled (210697989159120131/500000000000000000:ℚ) (2819212261417,2824463298499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (203607878457/137053184000:ℚ) (23420529840697,23513418321271), powerIntervalFromScaled (101989838239/68526592000:ℚ) (23512575533949,23606259743111)⟩,⟨powerIntervalFromScaled (770032414739875189/1000000000000000000:ℚ) (6819028398081,6822866615469), powerIntervalFromScaled (398131294167270131/500000000000000000:ℚ) (7162027610587,7165542034126)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3923152091933,3940183643819), powerIntervalFromScaled (167/256:ℚ) (3974378754588,3991392965194)⟩ ![
    ⟨⟨powerIntervalFromScaled (72676250101/51394944000:ℚ) (21062748604349,21135852299903), powerIntervalFromScaled (29117074253/20557977600:ℚ) (21135366966520,21209062221233)⟩,⟨powerIntervalFromScaled (264239733571468907/500000000000000000:ℚ) (3928294034899,3933692389204), powerIntervalFromScaled (550806283868107523/1000000000000000000:ℚ) (4173815542543,4179178906226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19794627309806,19857593642948), powerIntervalFromScaled (565973511881/411159552000:ℚ) (19878760550762,19942387909272)⟩,⟨powerIntervalFromScaled (200833668844318907/500000000000000000:ℚ) (2627957796529,2633124457755), powerIntervalFromScaled (424138852672007523/1000000000000000000:ℚ) (2846138242873,2851399596104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101989838239/68526592000:ℚ) (23512575533949,23606259743111), powerIntervalFromScaled (204351474499/137053184000:ℚ) (23604814369253,23699297672508)⟩,⟨powerIntervalFromScaled (386731080051468907/500000000000000000:ℚ) (6863573168527,6867370740240), powerIntervalFromScaled (799829828995607523/1000000000000000000:ℚ) (7209085891671,7212553983710)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (167/256:ℚ) (3974378754588,3991392965194), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (29117074253/20557977600:ℚ) (21135366966520,21209062221233), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21208119031845,21282408108077)⟩,⟨powerIntervalFromScaled (529926575308016649/1000000000000000000:ℚ) (3944063802518,3949460572503), powerIntervalFromScaled (138091023257891457/250000000000000000:ℚ) (4191121918107,4196481999601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (565973511881/411159552000:ℚ) (19878760550762,19942387909272), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19963084684730,20027376243327)⟩,⟨powerIntervalFromScaled (404265933732216649/1000000000000000000:ℚ) (2652904600086,2658083397085), powerIntervalFromScaled (106715226639141457/250000000000000000:ℚ) (2872940027734,2878211277579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (204351474499/137053184000:ℚ) (23604814369253,23699297672508), powerIntervalFromScaled (5118081813/3426329600:ℚ) (23697246399373,23792532166726)⟩,⟨powerIntervalFromScaled (776871315581316649/1000000000000000000:ℚ) (6907941662652,6911698327544), powerIntervalFromScaled (200844124724116457/250000000000000000:ℚ) (7255969684592,7259391168401)⟩⟩]))

private theorem secondRRLRLLRChecked : secondRRLRLLR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLRLL : SmallRowFastTree := .split secondRRLRLLL secondRRLRLLR

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLLChecked secondRRLRLLRChecked

private def secondRRLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (169/256:ℚ) (4077903617607,4094873495704)⟩ ![
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21208119031845,21282408108077), powerIntervalFromScaled (146051113391/102789888000:ℚ) (21281004832384,21355889995210)⟩,⟨powerIntervalFromScaled (66418389243431953/125000000000000000:ℚ) (3959563524361,3964958646860), powerIntervalFromScaled (553895236305907861/1000000000000000000:ℚ) (4208154187540,4213510936299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19963084684730,20027376243327), powerIntervalFromScaled (568204300007/411159552000:ℚ) (20047599768092,20112558706255)⟩,⟨powerIntervalFromScaled (50855459904494453/125000000000000000:ℚ) (2677725036677,2682915565633), powerIntervalFromScaled (429562107410407861/1000000000000000000:ℚ) (2899615191094,2904895925772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (23697246399373,23792532166726), powerIntervalFromScaled (205095070541/137053184000:ℚ) (23789871676994,23885963282943)⟩,⟨powerIntervalFromScaled (97532481337531953/125000000000000000:ℚ) (6952131624672,6955847131421), powerIntervalFromScaled (806902565079207861/1000000000000000000:ℚ) (7302676645193,7306051254284)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (169/256:ℚ) (4077903617607,4094873495704), powerIntervalFromScaled (85/128:ℚ) (4130202498755,4147145337302)⟩ ![
    ⟨⟨powerIntervalFromScaled (146051113391/102789888000:ℚ) (21281004832384,21355889995210), powerIntervalFromScaled (4302470131/3023232000:ℚ) (21354024400151,21429507917357)⟩,⟨powerIntervalFromScaled (266370525348095381/500000000000000000:ℚ) (3974791736073,3980185153109), powerIntervalFromScaled (555399678681776217/1000000000000000000:ℚ) (4224910782436,4230264153547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (568204300007/411159552000:ℚ) (20047599768092,20112558706255), powerIntervalFromScaled (56931969407/41115955200:ℚ) (20132305857138,20197935359097)⟩,⟨powerIntervalFromScaled (204700272133495381/500000000000000000:ℚ) (2702416786724,2707618651137), powerIntervalFromScaled (432242422855776217/1000000000000000000:ℚ) (2926161335095,2931451150539)⟩⟩,
    ⟨⟨powerIntervalFromScaled (205095070541/137053184000:ℚ) (23789871676994,23885963282943), powerIntervalFromScaled (6043143193/4030976000:ℚ) (23882690254719,23979591078249)⟩,⟨powerIntervalFromScaled (391813867578595381/500000000000000000:ℚ) (6996140816869,6999814923926), powerIntervalFromScaled (810407994770976217/1000000000000000000:ℚ) (7349204447368,7352531925448)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4130202498755,4147145337302), powerIntervalFromScaled (171/256:ℚ) (4182859464033,4199771982120)⟩ ![
    ⟨⟨powerIntervalFromScaled (4302470131/3023232000:ℚ) (21354024400151,21429507917357), powerIntervalFromScaled (48838951839/34263296000:ℚ) (21427177767116,21503261909202)⟩,⟨powerIntervalFromScaled (13352708834085243/25000000000000000:ℚ) (3989746996907,3995138655599), powerIntervalFromScaled (111375477067619481/200000000000000000:ℚ) (4241390157962,4246740112054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (20132305857138,20197935359097), powerIntervalFromScaled (570435088133/411159552000:ℚ) (20217203008064,20283506262796)⟩,⟨powerIntervalFromScaled (10298412476552743/25000000000000000:ℚ) (2726977557674,2732190368310), powerIntervalFromScaled (86980364139499481/200000000000000000:ℚ) (2952576088576,2957874588387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6043143193/4030976000:ℚ) (23882690254719,23979591078249), powerIntervalFromScaled (205838666583/137053184000:ℚ) (23975702185070,24073415609647)⟩,⟨powerIntervalFromScaled (19674373470505243/25000000000000000:ℚ) (7039967019440,7043599494976), powerIntervalFromScaled (162778551076519481/200000000000000000:ℚ) (7395550782931,7398830883847)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (171/256:ℚ) (4182859464033,4199771982120), powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442)⟩ ![
    ⟨⟨powerIntervalFromScaled (48838951839/34263296000:ℚ) (21427177767116,21503261909202), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21500464965208,21577152005377)⟩,⟨powerIntervalFromScaled (267724494965079051/500000000000000000:ℚ) (4004427889629,4009817742106), powerIntervalFromScaled (558328321638162623/1000000000000000000:ℚ) (4257590792746,4262937295905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (570435088133/411159552000:ℚ) (20217203008064,20283506262796), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20302291276970,20369271478193)⟩,⟨powerIntervalFromScaled (207225757012479051/500000000000000000:ℚ) (2751405083620,2756628458468), powerIntervalFromScaled (437540268919762623/1000000000000000000:ℚ) (2978857106704,2984163902107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (205838666583/137053184000:ℚ) (23975702185070,24073415609647), powerIntervalFromScaled (51552616151/34263296000:ℚ) (24068907520489,24167436934054)⟩,⟨powerIntervalFromScaled (395150715862779051/500000000000000000:ℚ) (7083608030341,7087198652198), powerIntervalFromScaled (817356814505862623/1000000000000000000:ℚ) (7441713361453,7444945849143)⟩⟩]))

private theorem secondRRLRLRLChecked : secondRRLRLRL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442), powerIntervalFromScaled (173/256:ℚ) (4289248990103,4306090929003)⟩ ![
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21500464965208,21577152005377), powerIntervalFromScaled (146982597643/102789888000:ℚ) (21573886026311,21651178240471)⟩,⟨powerIntervalFromScaled (536762928548060693/1000000000000000000:ℚ) (4018833020449,4024221023758), powerIntervalFromScaled (279876226564361727/500000000000000000:ℚ) (4273511188816,4278854212488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20302291276970,20369271478193), powerIntervalFromScaled (572665876259/411159552000:ℚ) (20387570719866,20455231066028)⟩,⟨powerIntervalFromScaled (416945559724260693/1000000000000000000:ℚ) (2775697124947,2780930689174), powerIntervalFromScaled (220078867842211727/500000000000000000:ℚ) (3005002070634,3010316780435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (24068907520489,24167436934054), powerIntervalFromScaled (1652658101/1096425472:ℚ) (24162306313335,24261655108301)⟩,⟨powerIntervalFromScaled (793607184076160693/1000000000000000000:ℚ) (7127061665150,7130610220786), powerIntervalFromScaled (410400069955861727/500000000000000000:ℚ) (7487689910126,7490874558570)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (173/256:ℚ) (4289248990103,4306090929003), powerIntervalFromScaled (87/128:ℚ) (4342982218355,4359783851005)⟩ ![
    ⟨⟨powerIntervalFromScaled (146982597643/102789888000:ℚ) (21573886026311,21651178240471), powerIntervalFromScaled (24535911451/17131648000:ℚ) (21647440982267,21725340649027)⟩,⟨powerIntervalFromScaled (107610027507423431/200000000000000000:ℚ) (4032961018936,4038347134948), powerIntervalFromScaled (561149745537774793/1000000000000000000:ℚ) (4289149871514,4294489392418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (572665876259/411159552000:ℚ) (20387570719866,20455231066028), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20473041392666,20541385086944)⟩,⟨powerIntervalFromScaled (83883721378523431/200000000000000000:ℚ) (2799851467998,2805094853903), powerIntervalFromScaled (442754189329474793/1000000000000000000:ℚ) (3031008687187,3036330937724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1652658101/1096425472:ℚ) (24162306313335,24261655108301), powerIntervalFromScaled (103477030323/68526592000:ℚ) (24255898615890,24356070189131)⟩,⟨powerIntervalFromScaled (159378433247903431/200000000000000000:ℚ) (7170325756923,7173832043359), powerIntervalFromScaled (824222699548174793/1000000000000000000:ℚ) (7533478173622,7536614766787)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4342982218355,4359783851005), powerIntervalFromScaled (175/256:ℚ) (4397074865692,4413832816138)⟩ ![
    ⟨⟨powerIntervalFromScaled (24535911451/17131648000:ℚ) (21647440982267,21725340649027), powerIntervalFromScaled (147448339769/102789888000:ℚ) (21721129864875,21799639265541)⟩,⟨powerIntervalFromScaled (269655292691816939/500000000000000000:ℚ) (4046810537945,4052194733265), powerIntervalFromScaled (112504032954485001/200000000000000000:ℚ) (4304505389423,4309841389457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20473041392666,20541385086944), powerIntervalFromScaled (114979332877/82231910400:ℚ) (20558703351195,20627733601485)⟩,⟨powerIntervalFromScaled (210935313211766939/500000000000000000:ℚ) (2823865924724,2829118771690), powerIntervalFromScaled (89065919673365001/200000000000000000:ℚ) (3056874688517,3062204113616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103477030323/68526592000:ℚ) (24255898615890,24356070189131), powerIntervalFromScaled (207325858667/137053184000:ℚ) (24349684480354,24450682233204)⟩,⟨powerIntervalFromScaled (400078174372966939/500000000000000000:ℚ) (7213398156052,7216861979823), powerIntervalFromScaled (165524892307745001/200000000000000000:ℚ) (7579075913963,7582164245752)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (175/256:ℚ) (4397074865692,4413832816138), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (147448339769/102789888000:ℚ) (21721129864875,21799639265541), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21794952705891,21874074124464)⟩,⟨powerIntervalFromScaled (135136060184805457/250000000000000000:ℚ) (4060380253550,4065762499424), powerIntervalFromScaled (140965919229294713/250000000000000000:ℚ) (4319576314295,4324908780446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114979332877/82231910400:ℚ) (20558703351195,20627733601485), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20644556651184,20714276670093)⟩,⟨powerIntervalFromScaled (106075397342805457/250000000000000000:ℚ) (2847738332383,2853000286832), powerIntervalFromScaled (111970982870019713/250000000000000000:ℚ) (3082597831802,3087934072727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (207325858667/137053184000:ℚ) (24349684480354,24450682233204), powerIntervalFromScaled (12981103543/8565824000:ℚ) (24443663958849,24545491297092)⟩,⟨powerIntervalFromScaled (200849925571780457/250000000000000000:ℚ) (7256276730137,7259697907235), powerIntervalFromScaled (207751348544994713/250000000000000000:ℚ) (7624480910376,7627520784579)⟩⟩]))

private theorem secondRRLRLRRChecked : secondRRLRLRR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split secondRRLRLRL secondRRLRLRR

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLRLChecked secondRRLRLRRChecked

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (177/256:ℚ) (4506339734869,4523000099060)⟩ ![
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21794952705891,21874074124464), powerIntervalFromScaled (9860938793/6852659200:ℚ) (21868909537029,21948645260200)⟩,⟨powerIntervalFromScaled (27087553620910143/50000000000000000:ℚ) (4073668864969,4079049137196), powerIntervalFromScaled (28259012411591021/50000000000000000:ℚ) (4334361240984,4339690165234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20644556651184,20714276670093), powerIntervalFromScaled (577127452511/411159552000:ℚ) (20730601348271,20801014353114)⟩,⟨powerIntervalFromScaled (21335573347375143/50000000000000000:ℚ) (2871466553207,2876737268550), powerIntervalFromScaled (22520857876161021/50000000000000000:ℚ) (3108175898941,3113518604351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (24443663958849,24545491297092), powerIntervalFromScaled (208069454709/137053184000:ℚ) (24537837103416,24640497437284)⟩,⟨powerIntervalFromScaled (40331109885700143/50000000000000000:ℚ) (7298959363846,7302337719673), powerIntervalFromScaled (41718273297011021/50000000000000000:ℚ) (7669690959175,7672682189415)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (177/256:ℚ) (4506339734869,4523000099060), powerIntervalFromScaled (89/128:ℚ) (4561512611403,4578119024790)⟩ ![
    ⟨⟨powerIntervalFromScaled (9860938793/6852659200:ℚ) (21868909537029,21948645260200), powerIntervalFromScaled (74073476479/51394944000:ℚ) (21943000389961,22023352707109)⟩,⟨powerIntervalFromScaled (54293104939635649/100000000000000000:ℚ) (4086675094506,4092053373339), powerIntervalFromScaled (566469845149457739/1000000000000000000:ℚ) (4348858787374,4354184166609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (577127452511/411159552000:ℚ) (20730601348271,20801014353114), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20816837498005,20887946710796)⟩,⟨powerIntervalFromScaled (42910023052055649/100000000000000000:ℚ) (2895048474110,2900327610699), powerIntervalFromScaled (452929245518157739/1000000000000000000:ℚ) (3133606696261,3138955522156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (208069454709/137053184000:ℚ) (24537837103416,24640497437284), powerIntervalFromScaled (20844125273/13705318400:ℚ) (24632203966017,24735700710183)⟩,⟨powerIntervalFromScaled (80982380603505649/100000000000000000:ℚ) (7341443958791,7344779328097), powerIntervalFromScaled (837704645456857739/1000000000000000000:ℚ) (7714703873620,7717646283300)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4561512611403,4578119024790), powerIntervalFromScaled (179/256:ℚ) (4617046216443,4633595209563)⟩ ![
    ⟨⟨powerIntervalFromScaled (74073476479/51394944000:ℚ) (21943000389961,22023352707109), powerIntervalFromScaled (148379824021/102789888000:ℚ) (22017225296314,22098196499505)⟩,⟨powerIntervalFromScaled (544084140808890053/1000000000000000000:ℚ) (4099397687485,4104773957541), powerIntervalFromScaled (567732434275195093/1000000000000000000:ℚ) (4363067594330,4368389430245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20816837498005,20887946710796), powerIntervalFromScaled (579358240637/411159552000:ℚ) (20903265155842,20975073803288)⟩,⟨powerIntervalFromScaled (431467851613290053/1000000000000000000:ℚ) (2918482006386,2923769231466), powerIntervalFromScaled (455420164653495093/1000000000000000000:ℚ) (3158888054228,3164242663905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20844125273/13705318400:ℚ) (24632203966017,24735700710183), powerIntervalFromScaled (208813050751/137053184000:ℚ) (24726764598536,24831101172107)⟩,⟨powerIntervalFromScaled (813004498414490053/1000000000000000000:ℚ) (7383728433393,7387020660231), powerIntervalFromScaled (841022901535395093/1000000000000000000:ℚ) (7759517483803,7762410906057)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (179/256:ℚ) (4617046216443,4633595209563), powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724)⟩ ![
    ⟨⟨powerIntervalFromScaled (148379824021/102789888000:ℚ) (22017225296314,22098196499505), powerIntervalFromScaled (12384391257/8565824000:ℚ) (22091584287675,22173176671657)⟩,⟨powerIntervalFromScaled (136302578987224561/250000000000000000:ℚ) (4111835412193,4117209662361), powerIntervalFromScaled (568967982383639333/1000000000000000000:ℚ) (4376986325622,4382304624632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (579358240637/411159552000:ℚ) (20903265155842,20975073803288), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20989884377147,21062395690644)⟩,⟨powerIntervalFromScaled (108453575475424561/250000000000000000:ℚ) (2941765085432,2947060073091), powerIntervalFromScaled (457889884282339333/1000000000000000000:ℚ) (3184017827176,3189377891179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (208813050751/137053184000:ℚ) (24726764598536,24831101172107), powerIntervalFromScaled (52296212193/34263296000:ℚ) (24821519052779,24926698879291)⟩,⟨powerIntervalFromScaled (204041061542774561/250000000000000000:ℚ) (7425810722768,7429059660436), powerIntervalFromScaled (844320203147039333/1000000000000000000:ℚ) (7804129636520,7806973914154)⟩⟩]))

private theorem secondRRLRRLLChecked : secondRRLRRLL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724), powerIntervalFromScaled (91/128:ℚ) (4785814629929,4802170314495)⟩ ![
    ⟨⟨powerIntervalFromScaled (12384391257/8565824000:ℚ) (22091584287675,22173176671657), powerIntervalFromScaled (14907843721/10278988800:ℚ) (22240704651558,22323546292075)⟩,⟨powerIntervalFromScaled (107986496914442669/200000000000000000:ℚ) (4053649377857,4059032599043), powerIntervalFromScaled (577701759846372187/1000000000000000000:ℚ) (4475774501219,4481065840154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20989884377147,21062395690644), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21163697731175,21237624089669)⟩,⟨powerIntervalFromScaled (85952498703882669/200000000000000000:ℚ) (2901597179988,2906878604957), powerIntervalFromScaled (469109539605772187/1000000000000000000:ℚ) (3298971576990,3304352908295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (24821519052779,24926698879291), powerIntervalFromScaled (104964222407/68526592000:ℚ) (25011609633264,25118486253956)⟩,⟨powerIntervalFromScaled (162585192216522669/200000000000000000:ℚ) (7382683421467,7385976718814), powerIntervalFromScaled (857195756034472187/1000000000000000000:ℚ) (7979109709064,7981757634916)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4785814629929,4802170314495), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (14907843721/10278988800:ℚ) (22240704651558,22323546292075), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22390361733463,22474461841612)⟩,⟨powerIntervalFromScaled (270984550766452347/500000000000000000:ℚ) (4076071087144,4081450995784), powerIntervalFromScaled (580064654158736599/1000000000000000000:ℚ) (4502621361486,4507904817067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21163697731175,21237624089669), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21338278001210,21413632386355)⟩,⟨powerIntervalFromScaled (217134204747302347/500000000000000000:ℚ) (2946277829165,2951574289961), powerIntervalFromScaled (473981708633036599/1000000000000000000:ℚ) (3349292028223,3354680803907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104964222407/68526592000:ℚ) (25011609633264,25118486253956), powerIntervalFromScaled (26334005107/17131648000:ℚ) (25202476120348,25311063282376)⟩,⟨powerIntervalFromScaled (409529799851752347/500000000000000000:ℚ) (7464438340426,7467647234420), powerIntervalFromScaled (863724798235136599/1000000000000000000:ℚ) (8068309442194,8070855097925)⟩⟩])

private theorem secondRRLRRLRChecked : secondRRLRRLR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) true)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split secondRRLRRLL secondRRLRRLR

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRRLLChecked secondRRLRRLRChecked

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (93/128:ℚ) (5015908834064,5031956807754)⟩ ![
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22390361733463,22474461841612), powerIntervalFromScaled (25001653577/17131648000:ℚ) (22540555784574,22625923592802)⟩,⟨powerIntervalFromScaled (271948718046344587/500000000000000000:ℚ) (4097336835953,4102713435341), powerIntervalFromScaled (582318873229063229/1000000000000000000:ℚ) (4528280926256,4533556627279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21338278001210,21413632386355), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21513625626939,21590421057650)⟩,⟨powerIntervalFromScaled (219344531433694587/500000000000000000:ℚ) (2990323077966,2995633385617), powerIntervalFromScaled (478768619713863229/1000000000000000000:ℚ) (3398966800936,3404361835365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (25202476120348,25311063282376), powerIntervalFromScaled (105707818449/68526592000:ℚ) (25394118925670,25504430411417)⟩,⟨powerIntervalFromScaled (412554437390594587/500000000000000000:ℚ) (7545348187349,7548472256014), powerIntervalFromScaled (870169555090563229/1000000000000000000:ℚ) (8156665788376,8159108713642)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5015908834064,5031956807754), powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594)⟩ ![
    ⟨⟨powerIntervalFromScaled (25001653577/17131648000:ℚ) (22540555784574,22625923592802), powerIntervalFromScaled (37618915897/25697472000:ℚ) (22691287055411,22777931817465)⟩,⟨powerIntervalFromScaled (272858625260664107/500000000000000000:ℚ) (4117438011266,4122811333500), powerIntervalFromScaled (36529009902371049/62500000000000000:ℚ) (4552743452701,4558011561988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21513625626939,21590421057650), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21689741046627,21767990578977)⟩,⟨powerIntervalFromScaled (221512117378914107/500000000000000000:ℚ) (3033717599926,3039040617011), powerIntervalFromScaled (30216877161821049/62500000000000000:ℚ) (3447979751458,3453379915259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105707818449/68526592000:ℚ) (25394118925670,25504430411417), powerIntervalFromScaled (10607961647/6852659200:ℚ) (25586538459633,25698588086623)⟩,⟨powerIntervalFromScaled (415536782315464107/500000000000000000:ℚ) (7625397305953,7628436198056), powerIntervalFromScaled (54783111584608549/62500000000000000:ℚ) (8244162221743,8246502031676)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594), powerIntervalFromScaled (95/128:ℚ) (5251815407755,5267497238841)⟩ ![
    ⟨⟨powerIntervalFromScaled (37618915897/25697472000:ℚ) (22691287055411,22777931817465), powerIntervalFromScaled (75470702857/51394944000:ℚ) (22842555795835,22930486786712)⟩,⟨powerIntervalFromScaled (547428309414239271/1000000000000000000:ℚ) (4136366364030,4141736468477), powerIntervalFromScaled (36656265855806339/62500000000000000:ℚ) (4575999557119,4581260269986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21689741046627,21767990578977), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21866624697126,21946341424245)⟩,⟨powerIntervalFromScaled (447273708535839271/1000000000000000000:ℚ) (3076446426368,3081781066171), powerIntervalFromScaled (30505357340387589/62500000000000000:ℚ) (3496315086443,3501719305663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (25586538459633,25698588086623), powerIntervalFromScaled (106451414491/68526592000:ℚ) (25779735131416,25893536752225)⟩,⟨powerIntervalFromScaled (836953449836439271/1000000000000000000:ℚ) (7704570293975,7707523728147), powerIntervalFromScaled (55175328140262589/62500000000000000:ℚ) (8330782469728,8333018854072)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5251815407755,5267497238841), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (75470702857/51394944000:ℚ) (22842555795835,22930486786712), powerIntervalFromScaled (157715779/107072800:ℚ) (22994362255048,23083588770954)⟩,⟨powerIntervalFromScaled (549030379645294543/1000000000000000000:ℚ) (4154114008171,4159480979917), powerIntervalFromScaled (117685381075655281/200000000000000000:ℚ) (4598040213808,4603293756528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21866624697126,21946341424245), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22044277013885,22125474065856)⟩,⟨powerIntervalFromScaled (451437269774394543/1000000000000000000:ℚ) (3118494939308,3123840164960), powerIntervalFromScaled (98523086973695281/200000000000000000:ℚ) (3543957356128,3549364611376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (106451414491/68526592000:ℚ) (25779735131416,25893536752225), powerIntervalFromScaled (3338225391/2141456000:ℚ) (25973709348980,26089276851144)⟩,⟨powerIntervalFromScaled (842748313203394543/1000000000000000000:ℚ) (7782851999875,7785719763726), powerIntervalFromScaled (177799142679455281/200000000000000000:ℚ) (8416510509827,8418643232070)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22994362255048,23083588770954), powerIntervalFromScaled (38084658023/25697472000:ℚ) (23299589323401,23391434862556)⟩,⟨powerIntervalFromScaled (107334438017206679/200000000000000000:ℚ) (4017837697812,4023225831332), powerIntervalFromScaled (151415886142649853/250000000000000000:ℚ) (4796712938657,4801894932367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22044277013885,22125474065856), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22401889381017,22486086620266)⟩,⟨powerIntervalFromScaled (88332733193946679/200000000000000000:ℚ) (3020077115084,3025396236091), powerIntervalFromScaled (128782180085399853/250000000000000000:ℚ) (3783755769856,3789164262874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (25973709348980,26089276851144), powerIntervalFromScaled (53783404277/34263296000:ℚ) (26363992047259,26483133114152)⟩,⟨powerIntervalFromScaled (166921379895846679/200000000000000000:ℚ) (7672942733977,7675930450345), powerIntervalFromScaled (228708342432549853/250000000000000000:ℚ) (8777311905704,8778994448191)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (38084658023/25697472000:ℚ) (23299589323401,23391434862556), powerIntervalFromScaled (19158764543/12848736000:ℚ) (23606970241110,23701472241611)⟩,⟨powerIntervalFromScaled (33687629891607539/62500000000000000:ℚ) (4043419337777,4048804009847), powerIntervalFromScaled (152269243102608821/250000000000000000:ℚ) (4836372087179,4841538334368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22401889381017,22486086620266), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22762581603920,22849831991741)⟩,⟨powerIntervalFromScaled (28077005251707539/62500000000000000:ℚ) (3096201820398,3101541538213), powerIntervalFromScaled (130978236855858821/250000000000000000:ℚ) (3878662425953,3884065157608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53783404277/34263296000:ℚ) (26363992047259,26483133114152), powerIntervalFromScaled (27077601149/17131648000:ℚ) (26757389794115,26880160393231)⟩,⟨powerIntervalFromScaled (52840146915720039/62500000000000000:ℚ) (7819330684009,7822158130584), powerIntervalFromScaled (231736446893108821/250000000000000000:ℚ) (8948098788554,8949560588684)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292)⟩ ![
    ⟨⟨powerIntervalFromScaled (19158764543/12848736000:ℚ) (23606970241110,23701472241611), powerIntervalFromScaled (755890199/503872000:ℚ) (23916506978549,24013703046449)⟩,⟨powerIntervalFromScaled (135222845812575863/250000000000000000:ℚ) (4064201281435,4069582966341), powerIntervalFromScaled (122409754466988707/200000000000000000:ℚ) (4870984451926,4876136565811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22762581603920,22849831991741), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23126357116650,23216713906405)⟩,⟨powerIntervalFromScaled (114113129882825863/250000000000000000:ℚ) (3169384732367,3174741655916), powerIntervalFromScaled (106469971666108707/200000000000000000:ℚ) (3970516240114,3975910144649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (26757389794115,26880160393231), powerIntervalFromScaled (3207470607/2015488000:ℚ) (27153905810211,27280362185600)⟩,⟨powerIntervalFromScaled (213983334637700863/250000000000000000:ℚ) (7961898922834,7964566413387), powerIntervalFromScaled (187742937250008707/200000000000000000:ℚ) (9115039363850,9116280767856)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (755890199/503872000:ℚ) (23916506978549,24013703046449), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24228201495938,24328129404510)⟩,⟨powerIntervalFromScaled (271169175294049/500000000000000:ℚ) (4080140460210,4085519748186), powerIntervalFromScaled (614577016965710457/1000000000000000000:ℚ) (4900492371924,4905632151379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23126357116650,23216713906405), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23493219331728,23586736067285)⟩,⟨powerIntervalFromScaled (231661682199099/500000000000000:ℚ) (3239526256080,3244897337947), powerIntervalFromScaled (540437683243210457/1000000000000000000:ℚ) (4059207594791,4064590011765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3207470607/2015488000:ℚ) (27153905810211,27280362185600), powerIntervalFromScaled (2744939917/1713164800:ℚ) (27553543297472,27683741968366)⟩,⟨powerIntervalFromScaled (433039116877149/500000000000000:ℚ) (8100539162077,8103047508597), powerIntervalFromScaled (950138273351310457/1000000000000000000:ℚ) (9278015582596,9279037494298)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931)⟩ ![
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24228201495938,24328129404510), powerIntervalFromScaled (1560645691/1027898880:ℚ) (24542055743459,24644753432465)⟩,⟨powerIntervalFromScaled (543341257073878061/1000000000000000000:ℚ) (4091199667534,4096577238639), powerIntervalFromScaled (308329906754519913/500000000000000000:ℚ) (4924843791694,4929973195495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23493219331728,23586736067285), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23863171640429,23959902154624)⟩,⟨powerIntervalFromScaled (469843040652878061/1000000000000000000:ℚ) (3306531806684,3311914328049), powerIntervalFromScaled (274087342862469913/500000000000000000:ℚ) (4144631677605,4150000337004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (27553543297472,27683741968366), powerIntervalFromScaled (55270596361/34263296000:ℚ) (27956305439315,28090303198776)⟩,⟨powerIntervalFromScaled (875875437227278061/1000000000000000000:ℚ) (8235146813588,8237497311502), powerIntervalFromScaled (480607395070069913/500000000000000000:ℚ) (9436913054741,9437716921091)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (1560645691/1027898880:ℚ) (24542055743459,24644753432465), powerIntervalFromScaled (6541502223/4282912000:ℚ) (24858071661365,24963577236338)⟩,⟨powerIntervalFromScaled (543898409621846507/1000000000000000000:ℚ) (4097347580940,4102724178615), powerIntervalFromScaled (154573825622845571/250000000000000000:ℚ) (4943992266444,4949113387181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23863171640429,23959902154624), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24236217413066,24336215826185)⟩,⟨powerIntervalFromScaled (476009999318846507/1000000000000000000:ℚ) (3370311673354,3375703228645), powerIntervalFromScaled (138889790369020571/250000000000000000:ℚ) (4226688352992,4232041360059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55270596361/34263296000:ℚ) (27956305439315,28090303198776), powerIntervalFromScaled (27821197191/17131648000:ℚ) (28362195400887,28500049314466)⟩,⟨powerIntervalFromScaled (885323379207446507/1000000000000000000:ℚ) (8365620917598,8367815330842), powerIntervalFromScaled (242985627576045571/250000000000000000:ℚ) (9591620977935,9592208774407)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (6541502223/4282912000:ℚ) (24858071661365,24963577236338), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25496596220362,25607832543381)⟩,⟨powerIntervalFromScaled (102370174587897127/200000000000000000:ℚ) (3748532937293,3753942682998), powerIntervalFromScaled (26072184789581217/40000000000000000:ℚ) (5341465490813,5346390677656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24236217413066,24336215826185), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24991602728281,25098300442414)⟩,⟨powerIntervalFromScaled (89933089621917127/200000000000000000:ℚ) (3100578864342,3105919682132), powerIntervalFromScaled (24034056385713217/40000000000000000:ℚ) (4740979242927,4746182550384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (28362195400887,28500049314466), powerIntervalFromScaled (7048248803/4282912000:ℚ) (29183371353791,29329109855612)⟩,⟨powerIntervalFromScaled (172452649378337127/200000000000000000:ℚ) (8048314399411,8050883106506), powerIntervalFromScaled (40957294038505217/40000000000000000:ℚ) (10352052832821,10352580044399)⟩⟩])

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25496596220362,25607832543381), powerIntervalFromScaled (4018049759/2569747200:ℚ) (26143790500502,26260911965225)⟩,⟨powerIntervalFromScaled (254692683699134473/500000000000000000:ℚ) (3722108315933,3727518682324), powerIntervalFromScaled (653264180354972417/1000000000000000000:ℚ) (5358998773539,5363914292170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24991602728281,25098300442414), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25759401831178,25873018739687)⟩,⟨powerIntervalFromScaled (229443009095084473/500000000000000000:ℚ) (3194171515767,3199533700758), powerIntervalFromScaled (614474857801172417/1000000000000000000:ℚ) (4899298944428,4904439227817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (29183371353791,29329109855612), powerIntervalFromScaled (28564793233/17131648000:ℚ) (30017096120389,30170950709726)⟩,⟨powerIntervalFromScaled (439031440370584473/500000000000000000:ℚ) (8265296999350,8267611696798), powerIntervalFromScaled (1044268054805072417/1000000000000000000:ℚ) (10654209899160,10655203700970)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (4018049759/2569747200:ℚ) (26143790500502,26260911965225), powerIntervalFromScaled (3387186643/2141456000:ℚ) (26799669677322,26922831978333)⟩,⟨powerIntervalFromScaled (505103913570292653/1000000000000000000:ℚ) (3676362130810,3681772918772), powerIntervalFromScaled (10201669527779593/15625000000000000:ℚ) (5354704577845,5359622472186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25759401831178,25873018739687), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26539640957533,26660399200541)⟩,⟨powerIntervalFromScaled (466665046637892653/1000000000000000000:ℚ) (3273815779541,3279192967372), powerIntervalFromScaled (9791618312479593/15625000000000000:ℚ) (5042337004833,5047413876897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28564793233/17131648000:ℚ) (30017096120389,30170950709726), powerIntervalFromScaled (14468295627/8565824000:ℚ) (30863394386593,31025598695958)⟩,⟨powerIntervalFromScaled (892434475558992653/1000000000000000000:ℚ) (8464252098800,8466326535526), powerIntervalFromScaled (33224485048137311/31250000000000000:ℚ) (10937721598209,10939164693762)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3387186643/2141456000:ℚ) (26799669677322,26922831978333), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (212293483865987231/500000000000000000:ℚ) (2850544970842,2855807976665), powerIntervalFromScaled (718684048594223361/1000000000000000000:ℚ) (6163274299939,6167659872562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26539640957533,26660399200541), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (199292047876537231/500000000000000000:ℚ) (2598455587833,2603607447555), powerIntervalFromScaled (718684048594223361/1000000000000000000:ℚ) (6163274299939,6167659872562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (30863394386593,31025598695958), powerIntervalFromScaled (927505853/535364000:ℚ) (32593808809706,32773421889963)⟩,⟨powerIntervalFromScaled (415479719329537231/500000000000000000:ℚ) (7623863163383,7626903699533), powerIntervalFromScaled (1168700348665523361/1000000000000000000:ℚ) (12561665815487,12565883291638)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T14Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T14Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T14Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T14Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T14Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T14Pack4Fast.wy smallRowParametersB5T14Pack4Fast.wz smallRowParametersB5T14Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB5T15Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)],![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)]⟩,(6757260273129/8000000000000:ℚ),(6483180273129/8000000000000:ℚ),(-6287/25000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (232871063/803046000:ℚ) (689811167926,698403601442)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (442417719125863229/500000000000000000:ℚ) (8358866623913,8361069190962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1018019962400,1028845150951)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (437681147220763229/500000000000000000:ℚ) (8228079080525,8230437947273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1415553502340,1428424154457)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (437681147220763229/500000000000000000:ℚ) (8228079080525,8230437947273)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB5T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (689811167926,698403601442), powerIntervalFromScaled (51477517/151161600:ℚ) (976113678737,986685253905)⟩,⟨powerIntervalFromScaled (774938691063881199/1000000000000000000:ℚ) (6882778355744,6886558272212), powerIntervalFromScaled (217401044686936877/250000000000000000:ℚ) (8148902372078,8151354380266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1018019962400,1028845150951), powerIntervalFromScaled (3346182189/8565824000:ℚ) (1312942608796,1325341930903)⟩,⟨powerIntervalFromScaled (741073023364081199/1000000000000000000:ℚ) (6446607644918,6450768688748), powerIntervalFromScaled (209195824825086877/250000000000000000:ℚ) (7702275561828,7705231489761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1415553502340,1428424154457), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1825642499063,1840073236740)⟩,⟨powerIntervalFromScaled (689599892780381199/1000000000000000000:ℚ) (5801310474829,5805954926820), powerIntervalFromScaled (199257486326586877/250000000000000000:ℚ) (7172142159559,7175646662962)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/151161600:ℚ) (976113678737,986685253905), powerIntervalFromScaled (837540147/2141456000:ℚ) (1316316706432,1328732104746)⟩,⟨powerIntervalFromScaled (201035579366574551/250000000000000000:ℚ) (7266105777282,7269517125999), powerIntervalFromScaled (44726466787271061/50000000000000000:ℚ) (8493377794219,8495416478441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/8565824000:ℚ) (1312942608796,1325341930903), powerIntervalFromScaled (371798021/856582400:ℚ) (1648473318710,1662289045994)⟩,⟨powerIntervalFromScaled (192696655835374551/250000000000000000:ℚ) (6828815992430,6832645315482), powerIntervalFromScaled (43042322136976061/50000000000000000:ℚ) (8028946570530,8031537536375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1825642499063,1840073236740), powerIntervalFromScaled (649651937/1284873600:ℚ) (2292196878254,2307882602927)⟩,⟨powerIntervalFromScaled (176556816912049551/250000000000000000:ℚ) (6007393789452,6011894787448), powerIntervalFromScaled (40478822685641061/50000000000000000:ℚ) (7338158861904,7341497568022)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB5T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/2141456000:ℚ) (1316316706432,1328732104746), powerIntervalFromScaled (10700133701/25697472000:ℚ) (1507014441412,1520275952888)⟩,⟨powerIntervalFromScaled (838777059711906601/1000000000000000000:ℚ) (7729177996547,7732104625702), powerIntervalFromScaled (883733963336219341/1000000000000000000:ℚ) (8343625892149,8345846828414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1648473318710,1662289045994), powerIntervalFromScaled (7807758441/17131648000:ℚ) (1831685081648,1846135340302)⟩,⟨powerIntervalFromScaled (806191120970506601/1000000000000000000:ℚ) (7293245058028,7296629168015), powerIntervalFromScaled (850518302108419341/1000000000000000000:ℚ) (7888208671868,7890959312242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2292196878254,2307882602927), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2546952248753,2563130428369)⟩,⟨powerIntervalFromScaled (734491612163806601/1000000000000000000:ℚ) (6362900594860,6367129913017), powerIntervalFromScaled (786145946154019341/1000000000000000000:ℚ) (7029104612213,7032747443638)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (10700133701/25697472000:ℚ) (1507014441412,1520275952888), powerIntervalFromScaled (5674892819/12848736000:ℚ) (1711630735530,1725675383000)⟩,⟨powerIntervalFromScaled (841592223523531053/1000000000000000000:ℚ) (7767214551417,7770099521422), powerIntervalFromScaled (35422535438271221/40000000000000000:ℚ) (8368943832158,8371134231031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7807758441/17131648000:ℚ) (1831685081648,1846135340302), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2025303541948,2040331883161)⟩,⟨powerIntervalFromScaled (810126573507431053/1000000000000000000:ℚ) (7345465661963,7348796943317), powerIntervalFromScaled (34123852877327221/40000000000000000:ℚ) (7923264395765,7925975605787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2546952248753,2563130428369), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2816178098656,2832748292900)⟩,⟨powerIntervalFromScaled (730884932533531053/1000000000000000000:ℚ) (6317175849936,6321441781146), powerIntervalFromScaled (31262784208907221/40000000000000000:ℚ) (6969236116674,6972935581588)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/12848736000:ℚ) (1711630735530,1725675383000), powerIntervalFromScaled (159992501/342632960:ℚ) (1930297537700,1945053501833)⟩,⟨powerIntervalFromScaled (105086232339457743/125000000000000000:ℚ) (7755015965060,7757914325294), powerIntervalFromScaled (441855230309337381/500000000000000000:ℚ) (8343300789307,8345522116964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2025303541948,2040331883161), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2229406471430,2244951173534)⟩,⟨powerIntervalFromScaled (101337511443195243/125000000000000000:ℚ) (7353085699598,7356409226526), powerIntervalFromScaled (426171589988437381/500000000000000000:ℚ) (7913018125039,7915740883566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2816178098656,2832748292900), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3099982569429,3116836852356)⟩,⟨powerIntervalFromScaled (90438940457920243/125000000000000000:ℚ) (6224023799522,6228362812621), powerIntervalFromScaled (386627862153037381/500000000000000000:ℚ) (6860889422964,6864689455554)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (159992501/342632960:ℚ) (1930297537700,1945053501833), powerIntervalFromScaled (1581136189/3212184000:ℚ) (2163140591911,2178527559717)⟩,⟨powerIntervalFromScaled (6688729677663087/8000000000000000:ℚ) (7692943944822,7695910003390), powerIntervalFromScaled (219550085147245163/250000000000000000:ℚ) (8267192817203,8269505258148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2229406471430,2244951173534), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2444068725200,2460062959663)⟩,⟨powerIntervalFromScaled (6463501357706287/8000000000000000:ℚ) (7316405895884,7319766642875), powerIntervalFromScaled (212072361803995163/250000000000000000:ℚ) (7857940671125,7860725172711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3099982569429,3116836852356), powerIntervalFromScaled (649651937/1070728000:ℚ) (3398469746859,3415492943537)⟩,⟨powerIntervalFromScaled (5699157370607087/8000000000000000:ℚ) (6084412428260,6088857128989), powerIntervalFromScaled (190307959354020163/250000000000000000:ℚ) (6705150735319,6709090913336)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB5T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB5T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/3212184000:ℚ) (2163140591911,2178527559717), powerIntervalFromScaled (13298741449/25697472000:ℚ) (2410280042946,2426209525220)⟩,⟨powerIntervalFromScaled (206955247731228061/250000000000000000:ℚ) (7581712891996,7584798420423), powerIntervalFromScaled (434531288964300999/500000000000000000:ℚ) (8141467628605,8143928325002)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2444068725200,2460062959663), powerIntervalFromScaled (371798021/685265920:ℚ) (2669362471135,2685734456615)⟩,⟨powerIntervalFromScaled (200467124446353061/250000000000000000:ℚ) (7236023473804,7239464841118), powerIntervalFromScaled (420484882299850999/500000000000000000:ℚ) (7758799211513,7761693421939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3398469746859,3415492943537), powerIntervalFromScaled (649651937/1027898880:ℚ) (3711739980148,3728809886248)⟩,⟨powerIntervalFromScaled (174390238705528061/250000000000000000:ℚ) (5899696645270,5904273929208), powerIntervalFromScaled (372764831216900999/500000000000000000:ℚ) (6503487188270,6507600927133)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (13298741449/25697472000:ℚ) (2410280042946,2426209525220), powerIntervalFromScaled (2324732231/4282912000:ℚ) (2671830955375,2688206577245)⟩,⟨powerIntervalFromScaled (407953989118742959/500000000000000000:ℚ) (7422394855750,7425647320333), powerIntervalFromScaled (107041498881708599/125000000000000000:ℚ) (7967332556315,7969993875972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2669362471135,2685734456615), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2905357392620,2922030538405)⟩,⟨powerIntervalFromScaled (396262791060742959/500000000000000000:ℚ) (7112834879854,7116397250981), powerIntervalFromScaled (103802968529346099/125000000000000000:ℚ) (7616663434844,7619711680450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3711739980148,3728809886248), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4039890163819,4056877750028)⟩,⟨powerIntervalFromScaled (339520430479592959/500000000000000000:ℚ) (5671630887632,5676360120769), powerIntervalFromScaled (90773249666683599/125000000000000000:ℚ) (6257761008417,6262073788077)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/4282912000:ℚ) (2671830955375,2688206577245), powerIntervalFromScaled (762384863/1284873600:ℚ) (3238604652912,3255553201676)⟩,⟨powerIntervalFromScaled (385646342352979441/500000000000000000:ℚ) (6835385802515,6839209143791), powerIntervalFromScaled (678298917359893/800000000000000:ℚ) (7852298161793,7855088956820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2905357392620,2922030538405), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3409718134274,3426745252154)⟩,⟨powerIntervalFromScaled (377086739829079441/500000000000000000:ℚ) (6614258181569,6618277704674), powerIntervalFromScaled (659616802380293/800000000000000:ℚ) (7537473183430,7540605564372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4039890163819,4056877750028), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4741202162267,4757611662767)⟩,⟨powerIntervalFromScaled (310543419298429441/500000000000000000:ℚ) (4976730298678,4981837005765), powerIntervalFromScaled (568854180684373/800000000000000:ℚ) (6067815224583,6072272178799)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/1284873600:ℚ) (3238604652912,3255553201676), powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918)⟩,⟨powerIntervalFromScaled (658161222245083307/1000000000000000000:ℚ) (5417958596619,5422840987078), powerIntervalFromScaled (401914767354512769/500000000000000000:ℚ) (7261965357195,7265380848433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3409718134274,3426745252154), powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918)⟩,⟨powerIntervalFromScaled (658161222245083307/1000000000000000000:ℚ) (5417958596619,5422840987078), powerIntervalFromScaled (393359093286412769/500000000000000000:ℚ) (7036602189532,7040237875628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4741202162267,4757611662767), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (480816956657683307/1000000000000000000:ℚ) (3420293630629,3425691023781), powerIntervalFromScaled (326784891886762769/500000000000000000:ℚ) (5362672208505,5367585690843)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB5T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB5T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T15Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7902094243073,7910712854405)⟩,⟨powerIntervalFromScaled (673237429119/2000000000000:ℚ) (2028628688518,2033390469643), powerIntervalFromScaled (182492453109071939/250000000000000000:ℚ) (6305590807196,6309865937833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918), powerIntervalFromScaled (371798021/428291200:ℚ) (7367272145804,7377700716744)⟩,⟨powerIntervalFromScaled (487399910407/1250000000000:ℚ) (2516120562265,2521228490341), powerIntervalFromScaled (182492453109071939/250000000000000000:ℚ) (6305590807196,6309865937833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (649651937/642436800:ℚ) (10243024325289,10244168360016)⟩,⟨powerIntervalFromScaled (64545727499/625000000000:ℚ) (359233648913,360994185063), powerIntervalFromScaled (138076541996346939/250000000000000000:ℚ) (4190477996874,4195838202373)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7902094243073,7910712854405), powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (591563359238318801/1000000000000000000:ℚ) (4633992684711,4639234198784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7367272145804,7377700716744), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10918443037618,10922906204930)⟩,⟨powerIntervalFromScaled (22964821287004837/250000000000000000:ℚ) (302590102081,304149734492), powerIntervalFromScaled (645045568965218801/1000000000000000000:ℚ) (5260509265523,5265477992563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10243024325289,10244168360016), powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (357470351016718801/1000000000000000000:ℚ) (2215361940708,2220274677775)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB5T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181), powerIntervalFromScaled (453519761/377904000:ℚ) (14801702175504,14828724917209)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (31325561668818213/100000000000000000:ℚ) (1825716006915,1830284965617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10918443037618,10922906204930), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12968783527450,12984473785118)⟩,⟨powerIntervalFromScaled (40785163523336771/500000000000000000:ℚ) (254254186227,255630063224), powerIntervalFromScaled (44636328236178213/100000000000000000:ℚ) (3067276051090,3072608270395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18005550813363,18054869277045)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (212734611073013229/500000000000000000:ℚ) (2859227313245,2864493545787)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (453519761/377904000:ℚ) (14801702175504,14828724917209), powerIntervalFromScaled (16069323811/12848736000:ℚ) (16175025434584,16211244063194)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (37849632049469543/250000000000000000:ℚ) (629191558498,631754500685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12968783527450,12984473785118), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14064964357902,14087296416575)⟩,⟨powerIntervalFromScaled (127553024053719603/1000000000000000000:ℚ) (489477770353,491653011404), powerIntervalFromScaled (83672598250819543/250000000000000000:ℚ) (2011625267618,2016372080645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18005550813363,18054869277045), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19527462224835,19588340619531)⟩,⟨powerIntervalFromScaled (42246583897005457/250000000000000000:ℚ) (739116321196,741951422997), powerIntervalFromScaled (422551396241880397/1000000000000000000:ℚ) (2830544749901,2835800174672)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (16069323811/12848736000:ℚ) (16175025434584,16211244063194), powerIntervalFromScaled (32788299559/25697472000:ℚ) (16886173970037,16927372223813)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (32299410082247653/500000000000000000:ℚ) (180651125906,181719961118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14064964357902,14087296416575), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14630926707368,14656846547691)⟩,⟨powerIntervalFromScaled (8199981150953979/50000000000000000:ℚ) (707381141539,710140316027), powerIntervalFromScaled (137802463916347653/500000000000000000:ℚ) (1513405613863,1517611398092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19527462224835,19588340619531), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20313230899297,20380298255566)⟩,⟨powerIntervalFromScaled (135322429430302347/500000000000000000:ℚ) (1473668091737,1477821235518), powerIntervalFromScaled (20417277388421021/50000000000000000:ℚ) (2692219924250,2697417147884)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (32788299559/25697472000:ℚ) (16886173970037,16927372223813), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17613712901052,17660150722730)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85741586221863229/1000000000000000000:ℚ) (273527830010,274978473036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14630926707368,14656846547691), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15208847681367,15238536863511)⟩,⟨powerIntervalFromScaled (156419799700036771/1000000000000000000:ℚ) (659999627972,662641505945), powerIntervalFromScaled (272132529201405457/1000000000000000000:ℚ) (1485551279686,1489720328545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20313230899297,20380298255566), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21115602643835,21189136779611)⟩,⟨powerIntervalFromScaled (296097889991494543/1000000000000000000:ℚ) (1681091189088,1685502646621), powerIntervalFromScaled (438640191909963229/1000000000000000000:ℚ) (2989835018214,2995145177682)⟩⟩])))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB5T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17613712901052,17660150722730), powerIntervalFromScaled (34087603433/25697472000:ℚ) (18357690537750,18409631913096)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (26870812406149853/250000000000000000:ℚ) (380891797380,382725544494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15208847681367,15238536863511), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15798759646591,15832402415809)⟩,⟨powerIntervalFromScaled (37559925026025147/250000000000000000:ℚ) (622148236645,624692824235), powerIntervalFromScaled (16879505371104961/62500000000000000:ℚ) (1469100990992,1473247984475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21115602643835,21189136779611), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21934622395592,22014904931045)⟩,⟨powerIntervalFromScaled (20037713144320039/62500000000000000:ℚ) (1888799574206,1893431870449), powerIntervalFromScaled (117002637854874853/250000000000000000:ℚ) (3287654542155,3293034044425)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (34087603433/25697472000:ℚ) (18357690537750,18409631913096), powerIntervalFromScaled (3473725537/2569747200:ℚ) (19118154398834,19175867300421)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (25653039546428707/200000000000000000:ℚ) (493487021040,495674136400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15798759646591,15832402415809), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16400694482075,16438477734415)⟩,⟨powerIntervalFromScaled (29094751773691293/200000000000000000:ℚ) (593447325862,595915890700), powerIntervalFromScaled (134718191303851/500000000000000:ℚ) (1464037376495,1468177526619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21934622395592,22014904931045), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22770334414665,22857650723487)⟩,⟨powerIntervalFromScaled (172074946146199/500000000000000:ℚ) (2095469881675,2100288487521), powerIntervalFromScaled (99288708007748707/200000000000000000:ℚ) (3584379514129,3589788606602)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB5T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931)⟩ ![
    ⟨⟨powerIntervalFromScaled (3473725537/2569747200:ℚ) (19118154398834,19175867300421), powerIntervalFromScaled (70124162677/51394944000:ℚ) (19504583303556,19565283688929)⟩,⟨powerIntervalFromScaled (32336547363478061/1000000000000000000:ℚ) (65543239424,66029347094), powerIntervalFromScaled (54356419577719913/500000000000000000:ℚ) (387292750046,389147781804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16400694482075,16438477734415), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16706180308904,16746104708072)⟩,⟨powerIntervalFromScaled (86602529465130087/500000000000000000:ℚ) (766306835379,769205390784), powerIntervalFromScaled (239409444312421939/1000000000000000000:ℚ) (1231316729983,1235112978790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22770334414665,22857650723487), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23194463675986,23285405046640)⟩,⟨powerIntervalFromScaled (397554548946578061/1000000000000000000:ℚ) (2588627875334,2593774695319), powerIntervalFromScaled (240362487463269913/500000000000000000:ℚ) (3419335029432,3424732320769)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (70124162677/51394944000:ℚ) (19504583303556,19565283688929), powerIntervalFromScaled (11795635769/8565824000:ℚ) (19895151239276,19958907572067)⟩,⟨powerIntervalFromScaled (40151165631546507/1000000000000000000:ℚ) (90002679786,90627942366), powerIntervalFromScaled (29457084016070571/250000000000000000:ℚ) (435785606445,437796993434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16706180308904,16746104708072), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17014683594915,17056796843947)⟩,⟨powerIntervalFromScaled (43095684186929429/250000000000000000:ℚ) (760982369542,763868612937), powerIntervalFromScaled (239689133833653493/1000000000000000000:ℚ) (1233424847136,1237224484881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23194463675986,23285405046640), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23622782305918,23717421468059)⟩,⟨powerIntervalFromScaled (409139202874546507/1000000000000000000:ℚ) (2699889702456,2705090422029), powerIntervalFromScaled (123419931415870571/250000000000000000:ℚ) (3555180924073,3560588757071)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (11795635769/8565824000:ℚ) (19895151239276,19958907572067), powerIntervalFromScaled (71423466551/51394944000:ℚ) (20289863935335,20356745162506)⟩,⟨powerIntervalFromScaled (47716101989563649/1000000000000000000:ℚ) (115901890563,116663707028), powerIntervalFromScaled (5067835266081217/40000000000000000:ℚ) (484666195578,486827122109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17014683594915,17056796843947), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17326208194707,17370558318792)⟩,⟨powerIntervalFromScaled (6876912108774783/40000000000000000:ℚ) (758009479999,760888825192), powerIntervalFromScaled (240330662446536351/1000000000000000000:ℚ) (1238264593280,1242071991186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23622782305918,23717421468059), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24055295656094,24153705795497)⟩,⟨powerIntervalFromScaled (420479208653763649/1000000000000000000:ℚ) (2810230741277,2815478253350), powerIntervalFromScaled (20255677798045217/40000000000000000:ℚ) (3690105507340,3695516256095)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (71423466551/51394944000:ℚ) (20289863935335,20356745162506), powerIntervalFromScaled (9009139811/6424368000:ℚ) (20688727076541,20758802625193)⟩,⟨powerIntervalFromScaled (11006020067297127/200000000000000000:ℚ) (142834462390,143729160904), powerIntervalFromScaled (135314087549943287/1000000000000000000:ℚ) (533723724399,536027413595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17326208194707,17370558318792), powerIntervalFromScaled (1115394063/856582400:ℚ) (17640757935211,17687393279724)⟩,⟨powerIntervalFromScaled (171826846996956713/1000000000000000000:ℚ) (757389713998,760267618944), powerIntervalFromScaled (48267094745262873/200000000000000000:ℚ) (1245857055137,1249676570907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24055295656094,24153705795497), powerIntervalFromScaled (649651937/428291200:ℚ) (24492009039735,24594263795514)⟩,⟨powerIntervalFromScaled (86314654482477127/200000000000000000:ℚ) (2919526802746,2924814381997), powerIntervalFromScaled (518860204582043287/1000000000000000000:ℚ) (3823980310663,3829386783975)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB5T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB5T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (9009139811/6424368000:ℚ) (20688727076541,20758802625193), powerIntervalFromScaled (57037467/40309760:ℚ) (21091746303922,21165086078150)⟩,⟨powerIntervalFromScaled (12418385634482979/200000000000000000:ℚ) (170473212272,171496444909), powerIntervalFromScaled (143681591647472417/1000000000000000000:ℚ) (582766635016,585206391812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17640757935211,17687393279724), powerIntervalFromScaled (44987560541/34263296000:ℚ) (17958336616119,18007305844694)⟩,⟨powerIntervalFromScaled (172096431698127583/1000000000000000000:ℚ) (759131336813,762013287143), powerIntervalFromScaled (48540997192117021/200000000000000000:ℚ) (1256228929489,1260064889177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24492009039735,24594263795514), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24932927732241,25039101194102)⟩,⟨powerIntervalFromScaled (88484024898362979/200000000000000000:ℚ) (3027658638339,3032979935981), powerIntervalFromScaled (531083103242672417/1000000000000000000:ℚ) (3956681401909,3962076837512)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (57037467/40309760:ℚ) (21091746303922,21165086078150), powerIntervalFromScaled (36686211181/25697472000:ℚ) (21498927215445,21575601593249)⟩,⟨powerIntervalFromScaled (34450187877134473/500000000000000000:ℚ) (198545267341,199692252393), powerIntervalFromScaled (151797057142661819/1000000000000000000:ℚ) (631619615353,634188857958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (17958336616119,18007305844694), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18278948010301,18330300102923)⟩,⟨powerIntervalFromScaled (172733091889938181/1000000000000000000:ℚ) (763249448069,766140940422), powerIntervalFromScaled (122220296513015527/500000000000000000:ℚ) (1269412538982,1273269218592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24932927732241,25039101194102), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25378056971778,25488223677313)⟩,⟨powerIntervalFromScaled (226509259293084473/500000000000000000:ℚ) (3134511650425,3139860688512), powerIntervalFromScaled (543059265549061819/1000000000000000000:ℚ) (4088089142392,4093467200832)⟩⟩])

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB5T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (36686211181/25697472000:ℚ) (21498927215445,21575601593249), powerIntervalFromScaled (74022074299/51394944000:ℚ) (21910275366733,21990355196968)⟩,⟨powerIntervalFromScaled (7545425529281849/100000000000000000:ℚ) (226817298245,228082977958), powerIntervalFromScaled (4989349113793561/31250000000000000:ℚ) (680121290425,682813573271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18278948010301,18330300102923), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18602595864219,18656380115343)⟩,⟨powerIntervalFromScaled (1357330754071141/7812500000000000:ℚ) (769766055801,772672580893), powerIntervalFromScaled (24654366522158151/100000000000000000:ℚ) (1285445823172,1289327429966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25378056971778,25488223677313), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25827401959842,25941636891859)⟩,⟨powerIntervalFromScaled (46336723092611849/100000000000000000:ℚ) (3239975634507,3245346799833), powerIntervalFromScaled (135446128205687/244140625000000:ℚ) (4218087968683,4223442726885)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700)⟩ ![
    ⟨⟨powerIntervalFromScaled (74022074299/51394944000:ℚ) (21910275366733,21990355196968), powerIntervalFromScaled (29738760107/20557977600:ℚ) (22117513882011,22199323153102)⟩,⟨powerIntervalFromScaled (992548992977617/10000000000000000:ℚ) (338941661853,340631858978), powerIntervalFromScaled (73131837250313199/500000000000000000:ℚ) (598174459302,600655683462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18602595864219,18656380115343), powerIntervalFromScaled (91834111187/68526592000:ℚ) (18765559627223,18820578540785)⟩,⟨powerIntervalFromScaled (95805393365536801/500000000000000000:ℚ) (888508921963,891675778883), powerIntervalFromScaled (2315130509536383/10000000000000000:ℚ) (1172274151919,1175973293488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25827401959842,25941636891859), powerIntervalFromScaled (160464028439/102789888000:ℚ) (26053656975149,26169954277370)⟩,⟨powerIntervalFromScaled (4909675586086617/10000000000000000:ℚ) (3526601782467,3532008041395), powerIntervalFromScaled (271663393463713199/500000000000000000:ℚ) (4091040035399,4096417631599)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (29738760107/20557977600:ℚ) (22117513882011,22199323153102), powerIntervalFromScaled (6222643853/4282912000:ℚ) (22325796271749,22409352871125)⟩,⟨powerIntervalFromScaled (102476251721192653/1000000000000000000:ℚ) (355179581188,356926202816), powerIntervalFromScaled (14986527509426927/100000000000000000:ℚ) (619877879305,622416525462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91834111187/68526592000:ℚ) (18765559627223,18820578540785), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18929283898318,18985549915020)⟩,⟨powerIntervalFromScaled (19251502051623073/100000000000000000:ℚ) (894658858387,897838532944), powerIntervalFromScaled (232719173757607347/1000000000000000000:ℚ) (1181232804705,1184946956975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (26053656975149,26169954277370), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26280967861813,26399346445706)⟩,⟨powerIntervalFromScaled (496090561034992653/1000000000000000000:ℚ) (3580646210926,3586055161916), powerIntervalFromScaled (54886463255236927/100000000000000000:ℚ) (4152276752671,4157644053896)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB5T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB5T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042)⟩ ![
    ⟨⟨powerIntervalFromScaled (6222643853/4282912000:ℚ) (22325796271749,22409352871125), powerIntervalFromScaled (149993104409/102789888000:ℚ) (22535123218795,22620445091903)⟩,⟨powerIntervalFromScaled (52816726091842851/500000000000000000:ℚ) (371326245677,373127888636), powerIntervalFromScaled (153402668859523361/1000000000000000000:ℚ) (641431893837,644026458170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18929283898318,18985549915020), powerIntervalFromScaled (92577707229/68526592000:ℚ) (19093769138559,19151294737896)⟩,⟨powerIntervalFromScaled (193512366541176639/1000000000000000000:ℚ) (901457673641,904651445776), powerIntervalFromScaled (117008892579707149/500000000000000000:ℚ) (1190902600527,1194632842828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26280967861813,26399346445706), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26509335259953,26629814091903)⟩,⟨powerIntervalFromScaled (250575305595042851/500000000000000000:ℚ) (3634281972815,3639692410056), powerIntervalFromScaled (554339568859523361/1000000000000000000:ℚ) (4213100997677,4218456759483)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (149993104409/102789888000:ℚ) (22535123218795,22620445091903), powerIntervalFromScaled (75321378173/51394944000:ℚ) (22745495403476,22832600553602)⟩,⟨powerIntervalFromScaled (21745271807222583/200000000000000000:ℚ) (387363319383,389218584927), powerIntervalFromScaled (6275028049175029/40000000000000000:ℚ) (662819888486,665468885070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92577707229/68526592000:ℚ) (19093769138559,19151294737896), powerIntervalFromScaled (371798021/274106368:ℚ) (19259015807423,19317813507570)⟩,⟨powerIntervalFromScaled (7784120134952971/40000000000000000:ℚ) (908911120455,912120260814), powerIntervalFromScaled (47081809797497417/200000000000000000:ℚ) (1201290036679,1205037434378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26509335259953,26629814091903), powerIntervalFromScaled (649651937/411159552:ℚ) (26738759807497,26861357908649)⟩,⟨powerIntervalFromScaled (101229512630382583/200000000000000000:ℚ) (3687496686842,3692907448832), powerIntervalFromScaled (22390057469363029/40000000000000000:ℚ) (4273499819793,4278842845981)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528)⟩ ![
    ⟨⟨powerIntervalFromScaled (75321378173/51394944000:ℚ) (22745495403476,22832600553602), powerIntervalFromScaled (50430802761/34263296000:ℚ) (22956913503618,23045819991707)⟩,⟨powerIntervalFromScaled (873084623803531/7812500000000000:ℚ) (403273306959,405180802330), powerIntervalFromScaled (160284218962026617/1000000000000000000:ℚ) (684025853415,686727814776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19259015807423,19317813507570), powerIntervalFromScaled (93321303271/68526592000:ℚ) (19425024362824,19485106720521)⟩,⟨powerIntervalFromScaled (195787108156573383/1000000000000000000:ℚ) (917025355017,920251123758), powerIntervalFromScaled (7402910242451501/31250000000000000:ℚ) (1212401961933,1216167565207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26738759807497,26861357908649), powerIntervalFromScaled (163062636187/102789888000:ℚ) (26969242140199,27093978586295)⟩,⟨powerIntervalFromScaled (15971289757779749/31250000000000000:ℚ) (3740278195367,3745688164461), powerIntervalFromScaled (565100078420826617/1000000000000000000:ℚ) (4333460485832,4338789627990)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (50430802761/34263296000:ℚ) (22956913503618,23045819991707), powerIntervalFromScaled (7597103011/5139494400:ℚ) (23169378194569,23260104139042)⟩,⟨powerIntervalFromScaled (114718731381457883/1000000000000000000:ℚ) (419039494282,420997834055), powerIntervalFromScaled (163628070118531389/1000000000000000000:ℚ) (705034350588,707787828150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (93321303271/68526592000:ℚ) (19425024362824,19485106720521), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19591795261118,19653174871565)⟩,⟨powerIntervalFromScaled (197064856629168611/1000000000000000000:ℚ) (925806933598,929050579185), powerIntervalFromScaled (238470182697942117/1000000000000000000:ℚ) (1224245573172,1228030415774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (26969242140199,27093978586295), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27200782891656,27327676812881)⟩,⟨powerIntervalFromScaled (515951595039557883/1000000000000000000:ℚ) (3792614559632,3798022661573), powerIntervalFromScaled (570385337502431389/1000000000000000000:ℚ) (4392970475588,4398284632632)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB5T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977)⟩ ![
    ⟨⟨powerIntervalFromScaled (7597103011/5139494400:ℚ) (23169378194569,23260104139042), powerIntervalFromScaled (152591712157/102789888000:ℚ) (23382890149215,23475453725795)⟩,⟨powerIntervalFromScaled (117617919583649687/1000000000000000000:ℚ) (434645896006,436653703205), powerIntervalFromScaled (83453552020922269/500000000000000000:ℚ) (725830484107,728634048538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19591795261118,19653174871565), powerIntervalFromScaled (94064899313/68526592000:ℚ) (19759328957121,19822018453861)⟩,⟨powerIntervalFromScaled (99218211575777731/500000000000000000:ℚ) (935262808741,938525566724), powerIntervalFromScaled (240140373761450313/1000000000000000000:ℚ) (1236828411730,1240633509740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27200782891656,27327676812881), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27433382693321,27562453274143)⟩,⟨powerIntervalFromScaled (520758389292349687/1000000000000000000:ℚ) (3844494055217,3849899258676), powerIntervalFromScaled (287803529438322269/500000000000000000:ℚ) (4452017477586,4457315595286)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (152591712157/102789888000:ℚ) (23382890149215,23475453725795), powerIntervalFromScaled (25540227349/17131648000:ℚ) (23597450038002,23691869479533)⟩,⟨powerIntervalFromScaled (30113064888814691/250000000000000000:ℚ) (450077208984,452133116032), powerIntervalFromScaled (42530292833772323/250000000000000000:ℚ) (746399873263,749252114741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (94064899313/68526592000:ℚ) (19759328957121,19822018453861), powerIntervalFromScaled (47218348667/34263296000:ℚ) (19927625904115,19991637958929)⟩,⟨powerIntervalFromScaled (49975495181327677/250000000000000000:ℚ) (945400324998,948683416776), powerIntervalFromScaled (60475964913535309/250000000000000000:ℚ) (1250158359433,1253984710001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27433382693321,27562453274143), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27667042174523,27798308653539)⟩,⟨powerIntervalFromScaled (131375378491464691/250000000000000000:ℚ) (3895905167717,3901306483814), powerIntervalFromScaled (145191272183922323/250000000000000000:ℚ) (4510589385037,4515870455550)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885)⟩ ![
    ⟨⟨powerIntervalFromScaled (25540227349/17131648000:ℚ) (23597450038002,23691869479533), powerIntervalFromScaled (153891016031/102789888000:ℚ) (23813058528951,23909352125229)⟩,⟨powerIntervalFromScaled (24644323107626087/200000000000000000:ℚ) (465318770778,467421420287), powerIntervalFromScaled (173270123841816579/1000000000000000000:ℚ) (766728628022,769628156423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (19927625904115,19991637958929), powerIntervalFromScaled (1115394063/806195200:ℚ) (20096686553864,20162033876661)⟩,⟨powerIntervalFromScaled (201461701014983421/1000000000000000000:ℚ) (956227214274,959531845844), powerIntervalFromScaled (48752159570113913/200000000000000000:ℚ) (1264243634380,1268092214456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27667042174523,27798308653539), powerIntervalFromScaled (649651937/403097600:ℚ) (27901761962478,28035243632261)⟩,⟨powerIntervalFromScaled (106036165838046087/200000000000000000:ℚ) (3946836588632,3952233070459), powerIntervalFromScaled (585859274545016579/1000000000000000000:ℚ) (4568674291976,4573937353362)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (153891016031/102789888000:ℚ) (23813058528951,23909352125229), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24029716287685,24127902385276)⟩,⟨powerIntervalFromScaled (62962926447437231/500000000000000000:ℚ) (480356522560,482504567977), powerIntervalFromScaled (44088453656466537/250000000000000000:ℚ) (786803326666,789748771682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/806195200:ℚ) (20096686553864,20162033876661), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (50778938592208463/250000000000000000:ℚ) (967751590787,971078951479), powerIntervalFromScaled (122855672306912769/500000000000000000:ℚ) (1279092786474,1282964551525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (27901761962478,28035243632261), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (267398098123787231/500000000000000000:ℚ) (3997277211438,4002667953573), powerIntervalFromScaled (147722366255816537/250000000000000000:ℚ) (4626260489575,4631504625315)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB5T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB5T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB5T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB5T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB5T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T15Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T15Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (296642737/642436800:ℚ) (1884131229997,1898747062942)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (433046117968013229/500000000000000000:ℚ) (8100731040543,8103239164380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (1018019962400,1028845150951)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (437681147220763229/500000000000000000:ℚ) (8228079080525,8230437947273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1415553502340,1428424154457)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (437681147220763229/500000000000000000:ℚ) (8228079080525,8230437947273)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB5T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1884131229997,1898747062942), powerIntervalFromScaled (12981103543/25697472000:ℚ) (2287651258610,2303327044788)⟩,⟨powerIntervalFromScaled (643274511975581199/1000000000000000000:ℚ) (5239361499634,5244341300105), powerIntervalFromScaled (187543043135161877/250000000000000000:ℚ) (6562907386310,6566970927108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1018019962400,1028845150951), powerIntervalFromScaled (3346182189/8565824000:ℚ) (1312942608796,1325341930903)⟩,⟨powerIntervalFromScaled (741073023364081199/1000000000000000000:ℚ) (6446607644918,6450768688748), powerIntervalFromScaled (209195824825086877/250000000000000000:ℚ) (7702275561828,7705231489761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1415553502340,1428424154457), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1825642499063,1840073236740)⟩,⟨powerIntervalFromScaled (689599892780381199/1000000000000000000:ℚ) (5801310474829,5805954926820), powerIntervalFromScaled (199257486326586877/250000000000000000:ℚ) (7172142159559,7175646662962)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (12981103543/25697472000:ℚ) (2287651258610,2303327044788), powerIntervalFromScaled (7048248803/12848736000:ℚ) (2733486743574,2749949787006)⟩,⟨powerIntervalFromScaled (165505137310074551/250000000000000000:ℚ) (5464568508117,5469424041996), powerIntervalFromScaled (38168778887906061/50000000000000000:ℚ) (6732834176115,6736749827158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/8565824000:ℚ) (1312942608796,1325341930903), powerIntervalFromScaled (371798021/856582400:ℚ) (1648473318710,1662289045994)⟩,⟨powerIntervalFromScaled (192696655835374551/250000000000000000:ℚ) (6828815992430,6832645315482), powerIntervalFromScaled (43042322136976061/50000000000000000:ℚ) (8028946570530,8031537536375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1825642499063,1840073236740), powerIntervalFromScaled (649651937/1284873600:ℚ) (2292196878254,2307882602927)⟩,⟨powerIntervalFromScaled (176556816912049551/250000000000000000:ℚ) (6007393789452,6011894787448), powerIntervalFromScaled (40478822685641061/50000000000000000:ℚ) (7338158861904,7341497568022)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB5T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/12848736000:ℚ) (2733486743574,2749949787006), powerIntervalFromScaled (1172335571/2055797760:ℚ) (2972449990990,2989192205712)⟩,⟨powerIntervalFromScaled (691885434429506601/1000000000000000000:ℚ) (5829502389411,5834127843530), powerIntervalFromScaled (742016959622019341/1000000000000000000:ℚ) (6458641744331,6462792841020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1648473318710,1662289045994), powerIntervalFromScaled (7807758441/17131648000:ℚ) (1831685081648,1846135340302)⟩,⟨powerIntervalFromScaled (806191120970506601/1000000000000000000:ℚ) (7293245058028,7296629168015), powerIntervalFromScaled (850518302108419341/1000000000000000000:ℚ) (7888208671868,7890959312242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2292196878254,2307882602927), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2546952248753,2563130428369)⟩,⟨powerIntervalFromScaled (734491612163806601/1000000000000000000:ℚ) (6362900594860,6367129913017), powerIntervalFromScaled (786145946154019341/1000000000000000000:ℚ) (7029104612213,7032747443638)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172335571/2055797760:ℚ) (2972449990990,2989192205712), powerIntervalFromScaled (894817157/1511616000:ℚ) (3222200022969,3239138873617)⟩,⟨powerIntervalFromScaled (690245874461831053/1000000000000000000:ℚ) (5809274191567,5813913297345), powerIntervalFromScaled (29560793239959221/40000000000000000:ℚ) (6420456427178,6424638973250)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7807758441/17131648000:ℚ) (1831685081648,1846135340302), powerIntervalFromScaled (4089778231/8565824000:ℚ) (2025303541948,2040331883161)⟩,⟨powerIntervalFromScaled (810126573507431053/1000000000000000000:ℚ) (7345465661963,7348796943317), powerIntervalFromScaled (34123852877327221/40000000000000000:ℚ) (7923264395765,7925975605787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2546952248753,2563130428369), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2816178098656,2832748292900)⟩,⟨powerIntervalFromScaled (730884932533531053/1000000000000000000:ℚ) (6317175849936,6321441781146), powerIntervalFromScaled (31262784208907221/40000000000000000:ℚ) (6969236116674,6972935581588)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/1511616000:ℚ) (3222200022969,3239138873617), powerIntervalFromScaled (31539177401/51394944000:ℚ) (3482801508484,3499849942885)⟩,⟨powerIntervalFromScaled (85651276826307743/125000000000000000:ℚ) (5747286121426,5751966416064), powerIntervalFromScaled (366326765937387381/500000000000000000:ℚ) (6339584708401,6343832756739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (2025303541948,2040331883161), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2229406471430,2244951173534)⟩,⟨powerIntervalFromScaled (101337511443195243/125000000000000000:ℚ) (7353085699598,7356409226526), powerIntervalFromScaled (426171589988437381/500000000000000000:ℚ) (7913018125039,7915740883566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2816178098656,2832748292900), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3099982569429,3116836852356)⟩,⟨powerIntervalFromScaled (90438940457920243/125000000000000000:ℚ) (6224023799522,6228362812621), powerIntervalFromScaled (386627862153037381/500000000000000000:ℚ) (6860889422964,6864689455554)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/51394944000:ℚ) (3482801508484,3499849942885), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3754317153905,3771383718755)⟩,⟨powerIntervalFromScaled (5414444750432687/8000000000000000:ℚ) (5644298297398,5649044847487), powerIntervalFromScaled (180737485877645163/250000000000000000:ℚ) (6216947092359,6221291574150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2229406471430,2244951173534), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2444068725200,2460062959663)⟩,⟨powerIntervalFromScaled (6463501357706287/8000000000000000:ℚ) (7316405895884,7319766642875), powerIntervalFromScaled (212072361803995163/250000000000000000:ℚ) (7857940671125,7860725172711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3099982569429,3116836852356), powerIntervalFromScaled (649651937/1070728000:ℚ) (3398469746859,3415492943537)⟩,⟨powerIntervalFromScaled (5699157370607087/8000000000000000:ℚ) (6084412428260,6088857128989), powerIntervalFromScaled (190307959354020163/250000000000000000:ℚ) (6705150735319,6709090913336)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB5T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3754317153905,3771383718755), powerIntervalFromScaled (33769965527/51394944000:ℚ) (4036807828956,4053796778694)⟩,⟨powerIntervalFromScaled (166265566394378061/250000000000000000:ℚ) (5501393158341,5506227060710), powerIntervalFromScaled (354972460864600999/500000000000000000:ℚ) (6053782631919,6058249894198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2444068725200,2460062959663), powerIntervalFromScaled (371798021/685265920:ℚ) (2669362471135,2685734456615)⟩,⟨powerIntervalFromScaled (200467124446353061/250000000000000000:ℚ) (7236023473804,7239464841118), powerIntervalFromScaled (420484882299850999/500000000000000000:ℚ) (7758799211513,7761693421939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3398469746859,3415492943537), powerIntervalFromScaled (649651937/1027898880:ℚ) (3711739980148,3728809886248)⟩,⟨powerIntervalFromScaled (174390238705528061/250000000000000000:ℚ) (5899696645270,5904273929208), powerIntervalFromScaled (372764831216900999/500000000000000000:ℚ) (6503487188270,6507600927133)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/51394944000:ℚ) (4036807828956,4053796778694), powerIntervalFromScaled (3488535959/5139494400:ℚ) (4330332680615,4347144080114)⟩,⟨powerIntervalFromScaled (325007113975292959/500000000000000000:ℚ) (5319982956524,5324919874000), powerIntervalFromScaled (86709901556583599/125000000000000000:ℚ) (5851658817026,5856269199870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2669362471135,2685734456615), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2905357392620,2922030538405)⟩,⟨powerIntervalFromScaled (396262791060742959/500000000000000000:ℚ) (7112834879854,7116397250981), powerIntervalFromScaled (103802968529346099/125000000000000000:ℚ) (7616663434844,7619711680450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3711739980148,3728809886248), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4039890163819,4056877750028)⟩,⟨powerIntervalFromScaled (339520430479592959/500000000000000000:ℚ) (5671630887632,5676360120769), powerIntervalFromScaled (90773249666683599/125000000000000000:ℚ) (6257761008417,6262073788077)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/5139494400:ℚ) (4330332680615,4347144080114), powerIntervalFromScaled (9279036929/12848736000:ℚ) (4950713498775,4966853714173)⟩,⟨powerIntervalFromScaled (300081316728129441/500000000000000000:ℚ) (4733018834154,4738225107542), powerIntervalFromScaled (545618779340693/800000000000000:ℚ) (5708167151517,5712872934587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2905357392620,2922030538405), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3409718134274,3426745252154)⟩,⟨powerIntervalFromScaled (377086739829079441/500000000000000000:ℚ) (6614258181569,6618277704674), powerIntervalFromScaled (659616802380293/800000000000000:ℚ) (7537473183430,7540605564372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4039890163819,4056877750028), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4741202162267,4757611662767)⟩,⟨powerIntervalFromScaled (310543419298429441/500000000000000000:ℚ) (4976730298678,4981837005765), powerIntervalFromScaled (568854180684373/800000000000000:ℚ) (6067815224583,6072272178799)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/12848736000:ℚ) (4950713498775,4966853714173), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (480816956657683307/1000000000000000000:ℚ) (3420293630629,3425691023781), powerIntervalFromScaled (316309325061362769/500000000000000000:ℚ) (5112695100117,5117738583313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3409718134274,3426745252154), powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918)⟩,⟨powerIntervalFromScaled (658161222245083307/1000000000000000000:ℚ) (5417958596619,5422840987078), powerIntervalFromScaled (393359093286412769/500000000000000000:ℚ) (7036602189532,7040237875628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4741202162267,4757611662767), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (480816956657683307/1000000000000000000:ℚ) (3420293630629,3425691023781), powerIntervalFromScaled (326784891886762769/500000000000000000:ℚ) (5362672208505,5367585690843)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T15Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9628033657546,9629723440019)⟩,⟨powerIntervalFromScaled (1647176559981/10000000000000:ℚ) (711923367580,714693535945), powerIntervalFromScaled (138076541996346939/250000000000000000:ℚ) (4190477996874,4195838202373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4549682441168,4566300683918), powerIntervalFromScaled (371798021/428291200:ℚ) (7367272145804,7377700716744)⟩,⟨powerIntervalFromScaled (487399910407/1250000000000:ℚ) (2516120562265,2521228490341), powerIntervalFromScaled (182492453109071939/250000000000000000:ℚ) (6305590807196,6309865937833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (649651937/642436800:ℚ) (10243024325289,10244168360016)⟩,⟨powerIntervalFromScaled (64545727499/625000000000:ℚ) (359233648913,360994185063), powerIntervalFromScaled (138076541996346939/250000000000000000:ℚ) (4190477996874,4195838202373)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9628033657546,9629723440019), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (418969417791018801/1000000000000000000:ℚ) (2795459285247,2800700908064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7367272145804,7377700716744), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10918443037618,10922906204930)⟩,⟨powerIntervalFromScaled (22964821287004837/250000000000000000:ℚ) (302590102081,304149734492), powerIntervalFromScaled (645045568965218801/1000000000000000000:ℚ) (5260509265523,5265477992563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10243024325289,10244168360016), powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (357470351016718801/1000000000000000000:ℚ) (2215361940708,2220274677775)⟩⟩])

private theorem secondRLChecked : secondRL.check smallRowParametersB5T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099), powerIntervalFromScaled (15971401307/12848736000:ℚ) (15963849509261,15998617350292)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (109922014735363229/500000000000000000:ℚ) (1086729612431,1090280228286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10918443037618,10922906204930), powerIntervalFromScaled (4833374273/4282912000:ℚ) (12968783527450,12984473785118)⟩,⟨powerIntervalFromScaled (40785163523336771/500000000000000000:ℚ) (254254186227,255630063224), powerIntervalFromScaled (44636328236178213/100000000000000000:ℚ) (3067276051090,3072608270395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18005550813363,18054869277045)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (212734611073013229/500000000000000000:ℚ) (2859227313245,2864493545787)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (15971401307/12848736000:ℚ) (15963849509261,15998617350292), powerIntervalFromScaled (33058196677/25697472000:ℚ) (17186436147516,17229779376878)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (186695271976580397/1000000000000000000:ℚ) (855313961854,858410540490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (12968783527450,12984473785118), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14064964357902,14087296416575)⟩,⟨powerIntervalFromScaled (127553024053719603/1000000000000000000:ℚ) (489477770353,491653011404), powerIntervalFromScaled (83672598250819543/250000000000000000:ℚ) (2011625267618,2016372080645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18005550813363,18054869277045), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19527462224835,19588340619531)⟩,⟨powerIntervalFromScaled (42246583897005457/250000000000000000:ℚ) (739116321196,741951422997), powerIntervalFromScaled (422551396241880397/1000000000000000000:ℚ) (2830544749901,2835800174672)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (33058196677/25697472000:ℚ) (17186436147516,17229779376878), powerIntervalFromScaled (67231787417/51394944000:ℚ) (17815854602283,17863773448713)⟩,⟨powerIntervalFromScaled (18271125564352347/500000000000000000:ℚ) (78402154003,78962838310), powerIntervalFromScaled (7834653354156021/50000000000000000:ℚ) (661689633839,664335779678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14064964357902,14087296416575), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14630926707368,14656846547691)⟩,⟨powerIntervalFromScaled (8199981150953979/50000000000000000:ℚ) (707381141539,710140316027), powerIntervalFromScaled (137802463916347653/500000000000000000:ℚ) (1513405613863,1517611398092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19527462224835,19588340619531), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20313230899297,20380298255566)⟩,⟨powerIntervalFromScaled (135322429430302347/500000000000000000:ℚ) (1473668091737,1477821235518), powerIntervalFromScaled (20417277388421021/50000000000000000:ℚ) (2692219924250,2697417147884)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (67231787417/51394944000:ℚ) (17815854602283,17863773448713), powerIntervalFromScaled (100510561/75580800:ℚ) (18457397143707,18510086959955)⟩,⟨powerIntervalFromScaled (46360260290094543/1000000000000000000:ℚ) (111108834976,111846089266), powerIntervalFromScaled (170735209944363229/1000000000000000000:ℚ) (750350310130,753211803927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14630926707368,14656846547691), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15208847681367,15238536863511)⟩,⟨powerIntervalFromScaled (156419799700036771/1000000000000000000:ℚ) (659999627972,662641505945), powerIntervalFromScaled (272132529201405457/1000000000000000000:ℚ) (1485551279686,1489720328545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20313230899297,20380298255566), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21115602643835,21189136779611)⟩,⟨powerIntervalFromScaled (296097889991494543/1000000000000000000:ℚ) (1681091189088,1685502646621), powerIntervalFromScaled (438640191909963229/1000000000000000000:ℚ) (2989835018214,2995145177682)⟩⟩])))

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (100510561/75580800:ℚ) (18457397143707,18510086959955), powerIntervalFromScaled (69462575543/51394944000:ℚ) (19111093733651,19168752387538)⟩,⟨powerIntervalFromScaled (3423928768520039/62500000000000000:ℚ) (141895238288,142785438087), powerIntervalFromScaled (45848824267199853/250000000000000000:ℚ) (833255238200,836304070424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15208847681367,15238536863511), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15798759646591,15832402415809)⟩,⟨powerIntervalFromScaled (37559925026025147/250000000000000000:ℚ) (622148236645,624692824235), powerIntervalFromScaled (16879505371104961/62500000000000000:ℚ) (1469100990992,1473247984475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21115602643835,21189136779611), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21934622395592,22014904931045)⟩,⟨powerIntervalFromScaled (20037713144320039/62500000000000000:ℚ) (1888799574206,1893431870449), powerIntervalFromScaled (117002637854874853/250000000000000000:ℚ) (3287654542155,3293034044425)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292)⟩ ![
    ⟨⟨powerIntervalFromScaled (69462575543/51394944000:ℚ) (19111093733651,19168752387538), powerIntervalFromScaled (140040545149/102789888000:ℚ) (19442509046687,19502727097716)⟩,⟨powerIntervalFromScaled (22825933126100863/250000000000000000:ℚ) (299912678703,301462448770), powerIntervalFromScaled (32190235492328707/200000000000000000:ℚ) (688200045287,690912317199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15798759646591,15832402415809), powerIntervalFromScaled (8551354483/6852659200:ℚ) (16098222231725,16133911716135)⟩,⟨powerIntervalFromScaled (35186072139291293/200000000000000000:ℚ) (784036914381,786976077078), powerIntervalFromScaled (59982419050399137/250000000000000000:ℚ) (1235238814007,1239041363578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21934622395592,22014904931045), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22350389131302,22434152648995)⟩,⟨powerIntervalFromScaled (93414149674625863/250000000000000000:ℚ) (2363865318125,2368881467784), powerIntervalFromScaled (90818746517908707/200000000000000000:ℚ) (3145417524680,3150769089787)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (140040545149/102789888000:ℚ) (19442509046687,19502727097716), powerIntervalFromScaled (35288984803/25697472000:ℚ) (19776973921172,19839801766161)⟩,⟨powerIntervalFromScaled (47469278700949/500000000000000:ℚ) (317566401916,319180563922), powerIntervalFromScaled (165744253130810457/1000000000000000000:ℚ) (718433555935,721219406995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/6852659200:ℚ) (16098222231725,16133911716135), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16400694482075,16438477734415)⟩,⟨powerIntervalFromScaled (174388150043789543/1000000000000000000:ℚ) (773987890979,776904111725), powerIntervalFromScaled (119745062047151/500000000000000:ℚ) (1231924724053,1235721950796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22350389131302,22434152648995), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22770334414665,22857650723487)⟩,⟨powerIntervalFromScaled (192863282931699/500000000000000:ℚ) (2476574716133,2481660142986), powerIntervalFromScaled (467529148863410457/1000000000000000000:ℚ) (3282701099977,3288079783676)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB5T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931)⟩ ![
    ⟨⟨powerIntervalFromScaled (35288984803/25697472000:ℚ) (19776973921172,19839801766161), powerIntervalFromScaled (5690853331/4111595520:ℚ) (20114491988234,20179980330240)⟩,⟨powerIntervalFromScaled (98218499597278061/1000000000000000000:ℚ) (333768995015,335440979441), powerIntervalFromScaled (85091251643269913/500000000000000000:ℚ) (746794156649,749647322959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16400694482075,16438477734415), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16706180308904,16746104708072)⟩,⟨powerIntervalFromScaled (86602529465130087/500000000000000000:ℚ) (766306835379,769205390784), powerIntervalFromScaled (239409444312421939/1000000000000000000:ℚ) (1231316729983,1235112978790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22770334414665,22857650723487), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23194463675986,23285405046640)⟩,⟨powerIntervalFromScaled (397554548946578061/1000000000000000000:ℚ) (2588627875334,2593774695319), powerIntervalFromScaled (240362487463269913/500000000000000000:ℚ) (3419335029432,3424732320769)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (5690853331/4111595520:ℚ) (20114491988234,20179980330240), powerIntervalFromScaled (71693363669/51394944000:ℚ) (20455066854695,20523266701272)⟩,⟨powerIntervalFromScaled (101142034099346507/1000000000000000000:ℚ) (348424921510,350148207575), powerIntervalFromScaled (43566062246195571/250000000000000000:ℚ) (773182340919,776096714304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16706180308904,16746104708072), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17014683594915,17056796843947)⟩,⟨powerIntervalFromScaled (43095684186929429/250000000000000000:ℚ) (760982369542,763868612937), powerIntervalFromScaled (239689133833653493/1000000000000000000:ℚ) (1233424847136,1237224484881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23194463675986,23285405046640), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23622782305918,23717421468059)⟩,⟨powerIntervalFromScaled (409139202874546507/1000000000000000000:ℚ) (2699889702456,2705090422029), powerIntervalFromScaled (123419931415870571/250000000000000000:ℚ) (3555180924073,3560588757071)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (71693363669/51394944000:ℚ) (20455066854695,20523266701272), powerIntervalFromScaled (144502121401/102789888000:ℚ) (20798702103419,20869664764904)⟩,⟨powerIntervalFromScaled (103707663531463649/1000000000000000000:ℚ) (361450187720,363218302979), powerIntervalFromScaled (7119513675673217/40000000000000000:ℚ) (797507324041,800476942524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17014683594915,17056796843947), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17326208194707,17370558318792)⟩,⟨powerIntervalFromScaled (6876912108774783/40000000000000000:ℚ) (758009479999,760888825192), powerIntervalFromScaled (240330662446536351/1000000000000000000:ℚ) (1238264593280,1242071991186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23622782305918,23717421468059), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24055295656094,24153705795497)⟩,⟨powerIntervalFromScaled (420479208653763649/1000000000000000000:ℚ) (2810230741277,2815478253350), powerIntervalFromScaled (20255677798045217/40000000000000000:ℚ) (3690105507340,3695516256095)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (144502121401/102789888000:ℚ) (20798702103419,20869664764904), powerIntervalFromScaled (18202189433/12848736000:ℚ) (21145401293658,21219178381471)⟩,⟨powerIntervalFromScaled (21182783428977127/200000000000000000:ℚ) (372771595020,374578111976), powerIntervalFromScaled (181351663177743287/1000000000000000000:ℚ) (819686612137,822705649034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17326208194707,17370558318792), powerIntervalFromScaled (1115394063/856582400:ℚ) (17640757935211,17687393279724)⟩,⟨powerIntervalFromScaled (171826846996956713/1000000000000000000:ℚ) (757389713998,760267618944), powerIntervalFromScaled (48267094745262873/200000000000000000:ℚ) (1245857055137,1249676570907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24055295656094,24153705795497), powerIntervalFromScaled (649651937/428291200:ℚ) (24492009039735,24594263795514)⟩,⟨powerIntervalFromScaled (86314654482477127/200000000000000000:ℚ) (2919526802746,2924814381997), powerIntervalFromScaled (518860204582043287/1000000000000000000:ℚ) (3823980310663,3829386783975)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB5T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB5T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (18202189433/12848736000:ℚ) (21145401293658,21219178381471), powerIntervalFromScaled (146732909527/102789888000:ℚ) (21495167961387,21571811386362)⟩,⟨powerIntervalFromScaled (21551869976822979/200000000000000000:ℚ) (382326160094,384164690491), powerIntervalFromScaled (184354122468672417/1000000000000000000:ℚ) (839645648029,842708399884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17640757935211,17687393279724), powerIntervalFromScaled (44987560541/34263296000:ℚ) (17958336616119,18007305844694)⟩,⟨powerIntervalFromScaled (172096431698127583/1000000000000000000:ℚ) (759131336813,762013287143), powerIntervalFromScaled (48540997192117021/200000000000000000:ℚ) (1256228929489,1260064889177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24492009039735,24594263795514), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24932927732241,25039101194102)⟩,⟨powerIntervalFromScaled (88484024898362979/200000000000000000:ℚ) (3027658638339,3032979935981), powerIntervalFromScaled (531083103242672417/1000000000000000000:ℚ) (3956681401909,3962076837512)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876)⟩ ![
    ⟨⟨powerIntervalFromScaled (146732909527/102789888000:ℚ) (21495167961387,21571811386362), powerIntervalFromScaled (294581213117/205579776000:ℚ) (21671202698018,21749298851251)⟩,⟨powerIntervalFromScaled (31518253129361089/250000000000000000:ℚ) (481179196119,483329704798), powerIntervalFromScaled (169166782942861819/1000000000000000000:ℚ) (740272943686,743110774290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (17958336616119,18007305844694), powerIntervalFromScaled (90346919103/68526592000:ℚ) (18118262989282,18168417507685)⟩,⟨powerIntervalFromScaled (188921351413738181/1000000000000000000:ℚ) (870297178309,873425709093), powerIntervalFromScaled (56902530502338911/250000000000000000:ℚ) (1143433487628,1147083616655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24932927732241,25039101194102), powerIntervalFromScaled (52621806897/34263296000:ℚ) (25154965707684,25263126446295)⟩,⟨powerIntervalFromScaled (117462247400711089/250000000000000000:ℚ) (3306593145246,3311975676163), powerIntervalFromScaled (520549542447261819/1000000000000000000:ℚ) (3842235335090,3847640686265)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (294581213117/205579776000:ℚ) (21671202698018,21749298851251), powerIntervalFromScaled (14784830359/10278988800:ℚ) (21848005619633,21927567590364)⟩,⟨powerIntervalFromScaled (63423007581934473/500000000000000000:ℚ) (485507880622,487671316242), powerIntervalFromScaled (170271797484932123/1000000000000000000:ℚ) (747368318490,750222831007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90346919103/68526592000:ℚ) (18118262989282,18168417507685), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18278948010301,18330300102923)⟩,⟨powerIntervalFromScaled (189454951259167877/1000000000000000000:ℚ) (873900967266,877037126306), powerIntervalFromScaled (114223977854865527/500000000000000000:ℚ) (1149605412469,1153266119381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (25154965707684,25263126446295), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25378056971778,25488223677313)⟩,⟨powerIntervalFromScaled (237611158065234473/500000000000000000:ℚ) (3362143772665,3367534270802), powerIntervalFromScaled (526337406179832123/1000000000000000000:ℚ) (3904987917669,3910388442980)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB5T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130)⟩ ![
    ⟨⟨powerIntervalFromScaled (14784830359/10278988800:ℚ) (21848005619633,21927567590364), powerIntervalFromScaled (296812001243/205579776000:ℚ) (22025577161825,22106618076261)⟩,⟨powerIntervalFromScaled (12752815179700403/100000000000000000:ℚ) (489337937312,491512763344), powerIntervalFromScaled (2676335305792093/15625000000000000:ℚ) (753895977709,756765749717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18278948010301,18330300102923), powerIntervalFromScaled (18218103029/13705318400:ℚ) (18440392146660,18492954137144)⟩,⟨powerIntervalFromScaled (5940029198156439/31250000000000000:ℚ) (878134708771,881279801553), powerIntervalFromScaled (22937760913619597/100000000000000000:ℚ) (1156466061576,1160138469517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25378056971778,25488223677313), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25602202173568,25714393591770)⟩,⟨powerIntervalFromScaled (48053328701150403/100000000000000000:ℚ) (3417337599656,3422734677571), powerIntervalFromScaled (16626969097549811/31250000000000000:ℚ) (3967382102033,3972776359631)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (296812001243/205579776000:ℚ) (22025577161825,22106618076261), powerIntervalFromScaled (148963697653/102789888000:ℚ) (22203917758797,22286450780009)⟩,⟨powerIntervalFromScaled (12811924993081849/100000000000000000:ℚ) (492664548154,494849231501), powerIntervalFromScaled (43051895324344749/250000000000000000:ℚ) (759849776421,762733393802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18218103029/13705318400:ℚ) (18440392146660,18492954137144), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18602595864219,18656380115343)⟩,⟨powerIntervalFromScaled (47699871292305251/250000000000000000:ℚ) (883002517979,886157845323), powerIntervalFromScaled (23039925158568151/100000000000000000:ℚ) (1164020499396,1167705722339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25602202173568,25714393591770), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25827401959842,25941636891859)⟩,⟨powerIntervalFromScaled (48578175110511849/100000000000000000:ℚ) (3472161297403,3477563613706), powerIntervalFromScaled (134431548120594749/250000000000000000:ℚ) (4029404018597,4034790616633)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700)⟩ ![
    ⟨⟨powerIntervalFromScaled (148963697653/102789888000:ℚ) (22203917758797,22286450780009), powerIntervalFromScaled (299042789369/205579776000:ℚ) (22383027843364,22467066171190)⟩,⟨powerIntervalFromScaled (1286191385041617/10000000000000000:ℚ) (495483423341,497676433571), powerIntervalFromScaled (86518988154713199/500000000000000000:ℚ) (765224035887,768120091911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18602595864219,18656380115343), powerIntervalFromScaled (91834111187/68526592000:ℚ) (18765559627223,18820578540785)⟩,⟨powerIntervalFromScaled (95805393365536801/500000000000000000:ℚ) (888508921963,891675778883), powerIntervalFromScaled (2315130509536383/10000000000000000:ℚ) (1172274151919,1175973293488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25827401959842,25941636891859), powerIntervalFromScaled (160464028439/102789888000:ℚ) (26053656975149,26169954277370)⟩,⟨powerIntervalFromScaled (4909675586086617/10000000000000000:ℚ) (3526601782467,3532008041395), powerIntervalFromScaled (271663393463713199/500000000000000000:ℚ) (4091040035399,4096417631599)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (299042789369/205579776000:ℚ) (22383027843364,22467066171190), powerIntervalFromScaled (37519772929/25697472000:ℚ) (22562907846968,22648464717910)⟩,⟨powerIntervalFromScaled (129027647856492653/1000000000000000000:ℚ) (497790797979,499990606532), powerIntervalFromScaled (17377645977276927/100000000000000000:ℚ) (770013539893,772920634284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91834111187/68526592000:ℚ) (18765559627223,18820578540785), powerIntervalFromScaled (11525738651/8565824000:ℚ) (18929283898318,18985549915020)⟩,⟨powerIntervalFromScaled (19251502051623073/100000000000000000:ℚ) (894658858387,897838532944), powerIntervalFromScaled (232719173757607347/1000000000000000000:ℚ) (1181232804705,1184946956975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (26053656975149,26169954277370), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26280967861813,26399346445706)⟩,⟨powerIntervalFromScaled (496090561034992653/1000000000000000000:ℚ) (3580646210926,3586055161916), powerIntervalFromScaled (54886463255236927/100000000000000000:ℚ) (4152276752671,4157644053896)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB5T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB5T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042)⟩ ![
    ⟨⟨powerIntervalFromScaled (37519772929/25697472000:ℚ) (22562907846968,22648464717910), powerIntervalFromScaled (60254715499/41115955200:ℚ) (22743558199685,22830646886812)⟩,⟨powerIntervalFromScaled (64672304852792851/500000000000000000:ℚ) (499583429785,501788509165), powerIntervalFromScaled (174422848350423361/1000000000000000000:ℚ) (774213531797,777130269782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (18929283898318,18985549915020), powerIntervalFromScaled (92577707229/68526592000:ℚ) (19093769138559,19151294737896)⟩,⟨powerIntervalFromScaled (193512366541176639/1000000000000000000:ℚ) (901457673641,904651445776), powerIntervalFromScaled (117008892579707149/500000000000000000:ℚ) (1190902600527,1194632842828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26280967861813,26399346445706), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26509335259953,26629814091903)⟩,⟨powerIntervalFromScaled (250575305595042851/500000000000000000:ℚ) (3634281972815,3639692410056), powerIntervalFromScaled (554339568859523361/1000000000000000000:ℚ) (4213100997677,4218456759483)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (60254715499/41115955200:ℚ) (22743558199685,22830646886812), powerIntervalFromScaled (151194485779/102789888000:ℚ) (22924979330233,23013613143084)⟩,⟨powerIntervalFromScaled (25913971425022583/200000000000000000:ℚ) (500858597777,503067420726), powerIntervalFromScaled (6999078407103029/40000000000000000:ℚ) (777819712235,780744703577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92577707229/68526592000:ℚ) (19093769138559,19151294737896), powerIntervalFromScaled (371798021/274106368:ℚ) (19259015807423,19317813507570)⟩,⟨powerIntervalFromScaled (7784120134952971/40000000000000000:ℚ) (908911120455,912120260814), powerIntervalFromScaled (47081809797497417/200000000000000000:ℚ) (1201290036679,1205037434378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26509335259953,26629814091903), powerIntervalFromScaled (649651937/411159552:ℚ) (26738759807497,26861357908649)⟩,⟨powerIntervalFromScaled (101229512630382583/200000000000000000:ℚ) (3687496686842,3692907448832), powerIntervalFromScaled (22390057469363029/40000000000000000:ℚ) (4273499819793,4278842845981)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528)⟩ ![
    ⟨⟨powerIntervalFromScaled (151194485779/102789888000:ℚ) (22924979330233,23013613143084), powerIntervalFromScaled (303504365621/205579776000:ℚ) (23107171665985,23197363950471)⟩,⟨powerIntervalFromScaled (4053225766329749/31250000000000000:ℚ) (501614101922,503825140580), powerIntervalFromScaled (175438614838426617/1000000000000000000:ℚ) (780828237492,783760095505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19259015807423,19317813507570), powerIntervalFromScaled (93321303271/68526592000:ℚ) (19425024362824,19485106720521)⟩,⟨powerIntervalFromScaled (195787108156573383/1000000000000000000:ℚ) (917025355017,920251123758), powerIntervalFromScaled (7402910242451501/31250000000000000:ℚ) (1212401961933,1216167565207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26738759807497,26861357908649), powerIntervalFromScaled (163062636187/102789888000:ℚ) (26969242140199,27093978586295)⟩,⟨powerIntervalFromScaled (15971289757779749/31250000000000000:ℚ) (3740278195367,3745688164461), powerIntervalFromScaled (565100078420826617/1000000000000000000:ℚ) (4333460485832,4338789627990)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (303504365621/205579776000:ℚ) (23107171665985,23197363950471), powerIntervalFromScaled (76154939921/51394944000:ℚ) (23290135632975,23381899771282)⟩,⟨powerIntervalFromScaled (129744547618157883/1000000000000000000:ℚ) (501848263740,504059988797), powerIntervalFromScaled (175807633342531389/1000000000000000000:ℚ) (783235718492,786173059049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (93321303271/68526592000:ℚ) (19425024362824,19485106720521), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19591795261118,19653174871565)⟩,⟨powerIntervalFromScaled (197064856629168611/1000000000000000000:ℚ) (925806933598,929050579185), powerIntervalFromScaled (238470182697942117/1000000000000000000:ℚ) (1224245573172,1228030415774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (26969242140199,27093978586295), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27200782891656,27327676812881)⟩,⟨powerIntervalFromScaled (515951595039557883/1000000000000000000:ℚ) (3792614559632,3798022661573), powerIntervalFromScaled (570385337502431389/1000000000000000000:ℚ) (4392970475588,4398284632632)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB5T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977)⟩ ![
    ⟨⟨powerIntervalFromScaled (76154939921/51394944000:ℚ) (23290135632975,23381899771282), powerIntervalFromScaled (305735153747/205579776000:ℚ) (23473871655909,23567221066401)⟩,⟨powerIntervalFromScaled (129693663424249687/1000000000000000000:ℚ) (501559927860,503770807696), powerIntervalFromScaled (88041919051222269/500000000000000000:ℚ) (785039220423,787980660941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19591795261118,19653174871565), powerIntervalFromScaled (94064899313/68526592000:ℚ) (19759328957121,19822018453861)⟩,⟨powerIntervalFromScaled (99218211575777731/500000000000000000:ℚ) (935262808741,938525566724), powerIntervalFromScaled (240140373761450313/1000000000000000000:ℚ) (1236828411730,1240633509740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27200782891656,27327676812881), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27433382693321,27562453274143)⟩,⟨powerIntervalFromScaled (520758389292349687/1000000000000000000:ℚ) (3844494055217,3849899258676), powerIntervalFromScaled (287803529438322269/500000000000000000:ℚ) (4452017477586,4457315595286)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (305735153747/205579776000:ℚ) (23473871655909,23567221066401), powerIntervalFromScaled (30685054781/20557977600:ℚ) (23658380158172,23753328295297)⟩,⟨powerIntervalFromScaled (32387602556164691/250000000000000000:ℚ) (500748464521,502956964336), powerIntervalFromScaled (44066763227872323/250000000000000000:ℚ) (786236262960,789180421384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (94064899313/68526592000:ℚ) (19759328957121,19822018453861), powerIntervalFromScaled (47218348667/34263296000:ℚ) (19927625904115,19991637958929)⟩,⟨powerIntervalFromScaled (49975495181327677/250000000000000000:ℚ) (945400324998,948683416776), powerIntervalFromScaled (60475964913535309/250000000000000000:ℚ) (1250158359433,1253984710001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27433382693321,27562453274143), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27667042174523,27798308653539)⟩,⟨powerIntervalFromScaled (131375378491464691/250000000000000000:ℚ) (3895905167717,3901306483814), powerIntervalFromScaled (145191272183922323/250000000000000000:ℚ) (4510589385037,4515870455550)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885)⟩ ![
    ⟨⟨powerIntervalFromScaled (30685054781/20557977600:ℚ) (23658380158172,23753328295297), powerIntervalFromScaled (307965941873/205579776000:ℚ) (23843661561840,23940221916033)⟩,⟨powerIntervalFromScaled (25862925511026087/200000000000000000:ℚ) (499413773033,501618353982), powerIntervalFromScaled (176357102922216579/1000000000000000000:ℚ) (786824821112,789770314884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (19927625904115,19991637958929), powerIntervalFromScaled (1115394063/806195200:ℚ) (20096686553864,20162033876661)⟩,⟨powerIntervalFromScaled (201461701014983421/1000000000000000000:ℚ) (956227214274,959531845844), powerIntervalFromScaled (48752159570113913/200000000000000000:ℚ) (1264243634380,1268092214456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27667042174523,27798308653539), powerIntervalFromScaled (649651937/403097600:ℚ) (27901761962478,28035243632261)⟩,⟨powerIntervalFromScaled (106036165838046087/200000000000000000:ℚ) (3946836588632,3952233070459), powerIntervalFromScaled (585859274545016579/1000000000000000000:ℚ) (4568674291976,4573937353362)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (307965941873/205579776000:ℚ) (23843661561840,23940221916033), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24029716287685,24127902385276)⟩,⟨powerIntervalFromScaled (64493078091887231/500000000000000000:ℚ) (497556286212,499755404533), powerIntervalFromScaled (44088453656466537/250000000000000000:ℚ) (786803326666,789748771682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/806195200:ℚ) (20096686553864,20162033876661), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (50778938592208463/250000000000000000:ℚ) (967751590787,971078951479), powerIntervalFromScaled (122855672306912769/500000000000000000:ℚ) (1279092786474,1282964551525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (27901761962478,28035243632261), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (267398098123787231/500000000000000000:ℚ) (3997277211438,4002667953573), powerIntervalFromScaled (147722366255816537/250000000000000000:ℚ) (4626260489575,4631504625315)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB5T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB5T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB5T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T15Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T15Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T15Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T15Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T15Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T15Pack4Fast.wy smallRowParametersB5T15Pack4Fast.wz smallRowParametersB5T15Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7127025273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3206177273129/8000000000000:ℚ)):ℝ)*|v|^p+(((23757/200000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7879194273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3331138273129/8000000000000:ℚ)):ℝ)*|v|^p+(((643/40000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6757260273129/8000000000000:ℚ)):ℝ)*|u|^p+(((6483180273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-6287/25000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB5T13Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB5T14Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB5T15Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
