-- Prove2me | solution 1 for Hlawka310.small_row_band_0_packet_15_16_17_18
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T07:47:13.828663+00:00
-- url     : https://prove2.me/submissions/da01f023-8c05-434e-b2d1-a0958c67a840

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

def smallRowParametersB0T15Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(31/10:ℚ), (311/100:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(747574441/1606092000:ℚ)],![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(9263193273129/8000000000000:ℚ),(5721769273129/8000000000000:ℚ),(-489631/1000000:ℚ)⟩

private def firstL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1925250890024,1940342463551), powerIntervalFromScaled (85987307/1606092000:ℚ) (20772123201,21389185676)⟩,⟨powerIntervalFromScaled (1038606159937231/500000000000000000:ℚ) (1096707558,1112102505), powerIntervalFromScaled (265124555869257311/250000000000000000:ℚ) (10904354622282,10905800235865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (18788821/107072800:ℚ) (254275770434,258739524196)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (227931016364082311/250000000000000000:ℚ) (8724705180447,8726525092380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1925250890024,1940342463551), powerIntervalFromScaled (3978399/1070728000:ℚ) (74603904,78897144)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (265124555869257311/250000000000000000:ℚ) (10904354622282,10905800235865)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (20772123201,21389185676), powerIntervalFromScaled (477677323/3212184000:ℚ) (179318535215,182768707465)⟩,⟨powerIntervalFromScaled (211592533924185241/250000000000000000:ℚ) (7817452484906,7820395804301), powerIntervalFromScaled (267329172501062333/250000000000000000:ℚ) (11038265145961,11039934833801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (254275770434,258739524196), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1281848013342,1294388952171)⟩,⟨powerIntervalFromScaled (183802027806535241/250000000000000000:ℚ) (6350327773355,6354737725147), powerIntervalFromScaled (260437548598312333/250000000000000000:ℚ) (10621414397279,10622394896117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (74603904,78897144), powerIntervalFromScaled (1507084079/6424368000:ℚ) (469189107709,476041539087)⟩,⟨powerIntervalFromScaled (204260713133635241/250000000000000000:ℚ) (7420901402867,7424286275368), powerIntervalFromScaled (266792577761562333/250000000000000000:ℚ) (11005623494880,11007238332201)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (179318535215,182768707465), powerIntervalFromScaled (1605006583/6424368000:ℚ) (535838507471,543322207358)⟩,⟨powerIntervalFromScaled (506000415734385161/500000000000000000:ℚ) (10177386262824,10177660267949), powerIntervalFromScaled (219148133866471027/200000000000000000:ℚ) (11442650541160,11445011894629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1281848013342,1294388952171), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2114530305407,2130158660371)⟩,⟨powerIntervalFromScaled (426658593083735161/500000000000000000:ℚ) (7912358660919,7915191687973), powerIntervalFromScaled (197097544303931027/200000000000000000:ℚ) (9786513239257,9786836118060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (469189107709,476041539087), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1091565100337,1103084160150)⟩,⟨powerIntervalFromScaled (478012318094785161/500000000000000000:ℚ) (9357689867498,9358639656727), powerIntervalFromScaled (213350722416591027/200000000000000000:ℚ) (10999290034162,11000894246021)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (535838507471,543322207358), powerIntervalFromScaled (18788821/53536400:ℚ) (1097686365252,1109240622965)⟩,⟨powerIntervalFromScaled (250613480891278823/250000000000000000:ℚ) (10036190228448,10036245741752), powerIntervalFromScaled (537053074626562769/500000000000000000:ℚ) (11111214127878,11113006932534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2114530305407,2130158660371), powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581)⟩,⟨powerIntervalFromScaled (198711929650878823/250000000000000000:ℚ) (7125249726791,7128942832169), powerIntervalFromScaled (458118484729762769/500000000000000000:ℚ) (8788531077383,8790266348819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1091565100337,1103084160150), powerIntervalFromScaled (747574441/1606092000:ℚ) (1991752150007,2007041970487)⟩,⟨powerIntervalFromScaled (228168447203228823/250000000000000000:ℚ) (8738124624998,8739926800212), powerIntervalFromScaled (509266744983262769/500000000000000000:ℚ) (10274367193284,10274793013017)⟩⟩])))

private theorem firstLChecked : firstL.check smallRowParametersB0T15Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1097686365252,1109240622965), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1872831243134,1887758869722)⟩,⟨powerIntervalFromScaled (4694570565139/5000000000000:ℚ) (9111514396281,9112810607472), powerIntervalFromScaled (258058344403296177/250000000000000000:ℚ) (10478707253093,10479457527550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581), powerIntervalFromScaled (51477517/75580800:ℚ) (4446977008705,4464088779587)⟩,⟨powerIntervalFromScaled (6812811220413/10000000000000:ℚ) (5674896597659,5679813900037), powerIntervalFromScaled (206300579388246177/250000000000000000:ℚ) (7530560721194,7533826655330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1991752150007,2007041970487), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3178712583267,3196025677635)⟩,⟨powerIntervalFromScaled (1616174864473/2000000000000:ℚ) (7301143784239,7304655719462), powerIntervalFromScaled (235706699784421177/250000000000000000:ℚ) (9167620807125,9168838948164)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1872831243134,1887758869722), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2867357881683,2884383997688)⟩,⟨powerIntervalFromScaled (170653815475468973/200000000000000000:ℚ) (7911700159861,7914533958185), powerIntervalFromScaled (500881911741014839/500000000000000000:ℚ) (10026008450606,10026048325506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4446977008705,4464088779587), powerIntervalFromScaled (837540147/1070728000:ℚ) (5955508656550,5970154846968)⟩,⟨powerIntervalFromScaled (108938398489868973/200000000000000000:ℚ) (4078576432195,4084172407340), powerIntervalFromScaled (372174623462464839/500000000000000000:ℚ) (6467226396171,6471537053192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3178712583267,3196025677635), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4659574733740,4676469435600)⟩,⟨powerIntervalFromScaled (134812106717228973/200000000000000000:ℚ) (5586334634143,5591309648648), powerIntervalFromScaled (435587844734364839/500000000000000000:ℚ) (8158018300970,8160557819283)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2867357881683,2884383997688), powerIntervalFromScaled (1401204777/2141456000:ℚ) (4086223126953,4103591796283)⟩,⟨powerIntervalFromScaled (194460762233762667/250000000000000000:ℚ) (6901377326578,6905291405072), powerIntervalFromScaled (984719947652867169/1000000000000000000:ℚ) (9775260146024,9775599848183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5955508656550,5970154846968), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7697124378560,7706678322829)⟩,⟨powerIntervalFromScaled (104383599070112667/250000000000000000:ℚ) (2754669649765,2760104696165), powerIntervalFromScaled (675904870166167169/1000000000000000000:ℚ) (5608913042726,5613873546212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4659574733740,4676469435600), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6440286979051,6453731340733)⟩,⟨powerIntervalFromScaled (135707273622512667/250000000000000000:ℚ) (4058001658102,4063600822594), powerIntervalFromScaled (805498262447167169/1000000000000000000:ℚ) (7266637050346,7270185042596)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (4086223126953,4103591796283), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5533626283629,5549166916542)⟩,⟨powerIntervalFromScaled (357567920269550139/500000000000000000:ℚ) (6096067338609,6100681827012), powerIntervalFromScaled (245527670215364759/250000000000000000:ℚ) (9737047926224,9737444607869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7697124378560,7706678322829), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9674969279015,9676484517537)⟩,⟨powerIntervalFromScaled (151202040219800139/500000000000000000:ℚ) (1710993781828,1715618240345), powerIntervalFromScaled (155255138925189759/250000000000000000:ℚ) (4949769912653,4955094431650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6440286979051,6453731340733), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8525969746488,8532415888722)⟩,⟨powerIntervalFromScaled (208405471660550139/500000000000000000:ℚ) (2747626762994,2753058688321), powerIntervalFromScaled (186676073912914759/250000000000000000:ℚ) (6497454469172,6501738922605)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB0T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5533626283629,5549166916542), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6344188449370,6357885189518)⟩,⟨powerIntervalFromScaled (188281875981567689/250000000000000000:ℚ) (6580129857706,6584341548654), powerIntervalFromScaled (113898187907091869/125000000000000000:ℚ) (8717098336314,8718928288357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9674969279015,9676484517537), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10749673837626,10753374938275)⟩,⟨powerIntervalFromScaled (78394632262642689/250000000000000000:ℚ) (1805141422981,1809872125481), powerIntervalFromScaled (62131400464766869/125000000000000000:ℚ) (3563118280514,3568744115109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8525969746488,8532415888722), powerIntervalFromScaled (25310114221/25697472000:ℚ) (9684602822947,9686073883844)⟩,⟨powerIntervalFromScaled (105077158623417689/250000000000000000:ℚ) (2781730978991,2787177762089), powerIntervalFromScaled (76493894621354369/125000000000000000:ℚ) (4843433181148,4848804298913)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6344188449370,6357885189518), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7213220127995,7224396264830)⟩,⟨powerIntervalFromScaled (370087954645474981/500000000000000000:ℚ) (6413771618976,6418128085044), powerIntervalFromScaled (456775114037989663/500000000000000000:ℚ) (8750514477908,8752300249296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10749673837626,10753374938275), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11882120187747,11891881660585)⟩,⟨powerIntervalFromScaled (136713684857724981/500000000000000000:ℚ) (1474590736267,1478912403666), powerIntervalFromScaled (236500844625189663/500000000000000000:ℚ) (3311581151926,3317181088240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/25697472000:ℚ) (9684602822947,9686073883844), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10916568419305,10921128160476)⟩,⟨powerIntervalFromScaled (185251359863174981/500000000000000000:ℚ) (2309159712899,2314339858857), powerIntervalFromScaled (289754395359139663/500000000000000000:ℚ) (4469217290654,4474723479917)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7213220127995,7224396264830), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8141114161890,8149053033250)⟩,⟨powerIntervalFromScaled (365546538790784743/500000000000000000:ℚ) (6297928902470,6302382298982), powerIntervalFromScaled (459887859359011233/500000000000000000:ℚ) (8838684386291,8840352651855)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11882120187747,11891881660585), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13074106965983,13090805698405)⟩,⟨powerIntervalFromScaled (118458905533034743/500000000000000000:ℚ) (1193402924720,1197287704517), powerIntervalFromScaled (226442856371411233/500000000000000000:ℚ) (3105801371161,3111358477026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10916568419305,10921128160476), powerIntervalFromScaled (28276541591/25697472000:ℚ) (12224338532925,12236035473170)⟩,⟨powerIntervalFromScaled (161197416794784743/500000000000000000:ℚ) (1880559835087,1885370203787), powerIntervalFromScaled (274720444793511233/500000000000000000:ℚ) (4131177189889,4136764291848)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8141114161890,8149053033250), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9128243250162,9132190092707)⟩,⟨powerIntervalFromScaled (725958616609083653/1000000000000000000:ℚ) (6232745859021,6237252369673), powerIntervalFromScaled (929915785711166889/1000000000000000000:ℚ) (8982904292093,8984377464233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13074106965983,13090805698405), powerIntervalFromScaled (762384863/642436800:ℚ) (14325905922681,14350450447646)⟩,⟨powerIntervalFromScaled (204132581115183653/1000000000000000000:ℚ) (957853629741,961294721829), powerIntervalFromScaled (436616505301866889/1000000000000000000:ℚ) (2942518946401,2948027290376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28276541591/25697472000:ℚ) (12224338532925,12236035473170), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13609801889061,13629790893215)⟩,⟨powerIntervalFromScaled (276198536558283653/1000000000000000000:ℚ) (1496705355739,1501057674785), powerIntervalFromScaled (521593348607666889/1000000000000000000:ℚ) (3825852798489,3831476700928)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB0T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9128243250162,9132190092707), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10174125642576,10174962024128)⟩,⟨powerIntervalFromScaled (72476045584082423/100000000000000000:ℚ) (6217566469575,6222085200002), powerIntervalFromScaled (9440189076035279/10000000000000000:ℚ) (9184737252916,9185931472500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14325905922681,14350450447646), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15637778127433,15671107509620)⟩,⟨powerIntervalFromScaled (17514590729162423/100000000000000000:ℚ) (764036798322,767046674247), powerIntervalFromScaled (4242526403516279/10000000000000000:ℚ) (2820349389862,2825812225696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13609801889061,13629790893215), powerIntervalFromScaled (10414322987/8565824000:ℚ) (15073356863950,15102839260163)⟩,⟨powerIntervalFromScaled (23197273223732423/100000000000000000:ℚ) (1156815371980,1160636301480), powerIntervalFromScaled (4958630437136279/10000000000000000:ℚ) (3550552221741,3556177423324)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10174125642576,10174962024128), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11275163093856,11281608812492)⟩,⟨powerIntervalFromScaled (363584956490936829/500000000000000000:ℚ) (6248103793816,6252597883487), powerIntervalFromScaled (962212788649591609/1000000000000000000:ℚ) (9447240984787,9448062289951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15637778127433,15671107509620), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17009974818601,17053057624420)⟩,⟨powerIntervalFromScaled (75012515894536829/500000000000000000:ℚ) (607940029939,610548257915), powerIntervalFromScaled (415847540163891609/1000000000000000000:ℚ) (2738256971562,2743684701828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10414322987/8565824000:ℚ) (15073356863950,15102839260163), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16615384335493,16655606086801)⟩,⟨powerIntervalFromScaled (94885092775486829/500000000000000000:ℚ) (860056577131,863288460749), powerIntervalFromScaled (472289666512191609/1000000000000000000:ℚ) (3304224956684,3309823706356)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB0T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289)⟩ ![
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11275163093856,11281608812492), powerIntervalFromScaled (27858540253/25697472000:ℚ) (11847936148510,11857506859084)⟩,⟨powerIntervalFromScaled (792737825046783139/1000000000000000000:ℚ) (7097347143815,7101068383476), powerIntervalFromScaled (917260760622490241/1000000000000000000:ℚ) (8803031403205,8804747346698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17009974818601,17053057624420), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17718770856828,17767102543007)⟩,⟨powerIntervalFromScaled (201778256654483139/1000000000000000000:ℚ) (941590695987,944998103113), powerIntervalFromScaled (343779588147990241/1000000000000000000:ℚ) (2067574088195,2072562406273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16615384335493,16655606086801), powerIntervalFromScaled (22311859659/17131648000:ℚ) (17415939882348,17462012033876)⟩,⟨powerIntervalFromScaled (232287307567583139/1000000000000000000:ℚ) (1159131882847,1162956906947), powerIntervalFromScaled (383238636458790241/1000000000000000000:ℚ) (2427288103733,2432547699903)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (27858540253/25697472000:ℚ) (11847936148510,11857506859084), powerIntervalFromScaled (950273073/856582400:ℚ) (12435592449715,12448507155650)⟩,⟨powerIntervalFromScaled (799024017466746313/1000000000000000000:ℚ) (7180583794162,7184220612995), powerIntervalFromScaled (927654140432955417/1000000000000000000:ℚ) (8950672208947,8952189291797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17718770856828,17767102543007), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18442738153819,18496571495851)⟩,⟨powerIntervalFromScaled (194217583446646313/1000000000000000000:ℚ) (889976071301,893273683465), powerIntervalFromScaled (340570669601155417/1000000000000000000:ℚ) (2039148187263,2044111186291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22311859659/17131648000:ℚ) (17415939882348,17462012033876), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18236249231210,18288499260252)⟩,⟨powerIntervalFromScaled (215024807006546313/1000000000000000000:ℚ) (1034251070729,1037844855580), powerIntervalFromScaled (370853767049155417/1000000000000000000:ℚ) (2312390204249,2317572643810)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001)⟩ ![
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12435592449715,12448507155650), powerIntervalFromScaled (29157844127/25697472000:ℚ) (13038166348529,13054648048754)⟩,⟨powerIntervalFromScaled (80634760735874531/100000000000000000:ℚ) (7277950742247,7281486940028), powerIntervalFromScaled (939086719426428769/1000000000000000000:ℚ) (9113987162148,9115279943657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18442738153819,18496571495851), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19181905669712,19241496872944)⟩,⟨powerIntervalFromScaled (18766272493974531/100000000000000000:ℚ) (845994521482,849194965315), powerIntervalFromScaled (338372149016028769/1000000000000000000:ℚ) (2019746223009,2024691592971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18236249231210,18288499260252), powerIntervalFromScaled (69902006347/51394944000:ℚ) (19076355726862,19135116240890)⟩,⟨powerIntervalFromScaled (19830078814514531/100000000000000000:ℚ) (917734442256,921091655812), powerIntervalFromScaled (359021041276928769/1000000000000000000:ℚ) (2204307795605,2209409687575)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (29157844127/25697472000:ℚ) (13038166348529,13054648048754), powerIntervalFromScaled (232871063/200761500:ℚ) (13655691498464,13675967114847)⟩,⟨powerIntervalFromScaled (814714371289421271/1000000000000000000:ℚ) (7389703023526,7393121283721), powerIntervalFromScaled (475781682573662769/500000000000000000:ℚ) (9293300022528,9294341387682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19181905669712,19241496872944), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (182120030353021271/1000000000000000000:ℚ) (809369997748,812486860382), powerIntervalFromScaled (168594716514512769/500000000000000000:ℚ) (2009333525249,2014269316568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69902006347/51394944000:ℚ) (19076355726862,19135116240890), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (182120030353021271/1000000000000000000:ℚ) (809369997748,812486860382), powerIntervalFromScaled (173872213657012769/500000000000000000:ℚ) (2102871065007,2107889990817)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB0T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB0T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB0T15Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB0T15Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB0T15Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1925250890024,1940342463551), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3816773810817,3834236569501)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (168484722029882311/250000000000000000:ℚ) (5584846480701,5589822446742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (519/1000:ℚ) (2506127286349,2522617774579)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (205466528712757311/250000000000000000:ℚ) (7485661050213,7488975980162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1925250890024,1940342463551), powerIntervalFromScaled (739617643/1070728000:ℚ) (4581232113654,4598212263357)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (168484722029882311/250000000000000000:ℚ) (5584846480701,5589822446742)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB0T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3816773810817,3834236569501), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4395943696425,4413100496191)⟩,⟨powerIntervalFromScaled (105834239206035241/250000000000000000:ℚ) (2811368014699,2816827189776), powerIntervalFromScaled (301825043362499861/500000000000000000:ℚ) (4746760278099,4752170665522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2506127286349,2522617774579), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3302315775220,3319701844426)⟩,⟨powerIntervalFromScaled (133169205500160241/250000000000000000:ℚ) (3946466919120,3952080576639), powerIntervalFromScaled (367357369585899861/500000000000000000:ℚ) (6344038023210,6348453224921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4581232113654,4598212263357), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5433608585487,5449339375899)⟩,⟨powerIntervalFromScaled (79928267213335241/250000000000000000:ℚ) (1857513604021,1862300128349), powerIntervalFromScaled (263602128220649861/500000000000000000:ℚ) (3886761674401,3892381118509)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4395943696425,4413100496191), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4701702788548,4718548956662)⟩,⟨powerIntervalFromScaled (512069368512632831/1000000000000000000:ℚ) (3723179195868,3728807245568), powerIntervalFromScaled (295597871186730749/500000000000000000:ℚ) (4602903984395,4608367218758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3302315775220,3319701844426), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3743877354654,3761350334245)⟩,⟨powerIntervalFromScaled (607789230754332831/1000000000000000000:ℚ) (4794885480548,4800276691266), powerIntervalFromScaled (350279267246980749/500000000000000000:ℚ) (5913526357372,5918277735085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5433608585487,5449339375899), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5888556151433,5903353992245)⟩,⟨powerIntervalFromScaled (393588864954332831/1000000000000000000:ℚ) (2524678275049,2529996738053), powerIntervalFromScaled (243714626733630749/500000000000000000:ℚ) (3461768817967,3467387595709)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4701702788548,4718548956662), powerIntervalFromScaled (2316775433/3212184000:ℚ) (5018295572775,5034720918434)⟩,⟨powerIntervalFromScaled (526184347963067579/1000000000000000000:ℚ) (3875667053915,3881287419475), powerIntervalFromScaled (149251873145462333/250000000000000000:ℚ) (4669855982510,4675295463387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3743877354654,3761350334245), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4214675068297,4231968899026)⟩,⟨powerIntervalFromScaled (606459549903867579/1000000000000000000:ℚ) (4779408412676,4784805871504), powerIntervalFromScaled (173197508992812333/250000000000000000:ℚ) (5816981042814,5821801356879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5888556151433,5903353992245), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6362785114712,6376433549147)⟩,⟨powerIntervalFromScaled (392013084891767579/1000000000000000000:ℚ) (2509771394739,2515081225519), powerIntervalFromScaled (119580539073337333/250000000000000000:ℚ) (3366715742897,3372323781452)⟩⟩]))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB0T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (5018295572775,5034720918434), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5345758921783,5361649556107)⟩,⟨powerIntervalFromScaled (265084048296935161/500000000000000000:ℚ) (3919060485539,3924676971983), powerIntervalFromScaled (592882587024969033/1000000000000000000:ℚ) (4622304483246,4627760986825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4214675068297,4231968899026), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4714890097466,4731720705123)⟩,⟨powerIntervalFromScaled (296580490846135161/500000000000000000:ℚ) (4625508846284,4630964226157), powerIntervalFromScaled (673244637472769033/1000000000000000000:ℚ) (5576355793094,5581337176552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6362785114712,6376433549147), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6856373505825,6868648174346)⟩,⟨powerIntervalFromScaled (189734117384985161/500000000000000000:ℚ) (2392118959583,2397355841172), powerIntervalFromScaled (458433632831269033/1000000000000000000:ℚ) (3162128787185,3167699632930)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5345758921783,5361649556107), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5684128723112,5699367148121)⟩,⟨powerIntervalFromScaled (524218741544333071/1000000000000000000:ℚ) (3854313960508,3859935962762), powerIntervalFromScaled (115819326135111027/200000000000000000:ℚ) (4464525850624,4470033437344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4714890097466,4731720705123), powerIntervalFromScaled (157715779/214145600:ℚ) (5244695017064,5260761083203)⟩,⟨powerIntervalFromScaled (568079348036133071/1000000000000000000:ℚ) (4339711975457,4345253949003), powerIntervalFromScaled (128436702621451027/200000000000000000:ℚ) (5200777468032,5205978275729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6856373505825,6868648174346), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7369396890148,7380065755626)⟩,⟨powerIntervalFromScaled (356148880793833071/1000000000000000000:ℚ) (2178325694962,2183407029741), powerIntervalFromScaled (85607034454271027/200000000000000000:ℚ) (2857547671211,2863025204623)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (1/16:ℚ) (28794320649,29603839191)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5684128723112,5699367148121), powerIntervalFromScaled (10112598677/12848736000:ℚ) (6033439933436,6047905126378)⟩,⟨powerIntervalFromScaled (127146868305953823/250000000000000000:ℚ) (3685868037593,3691496528256), powerIntervalFromScaled (556030020943532919/1000000000000000000:ℚ) (4204520266636,4210093290321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5244695017064,5260761083203), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5804254620316,5819238282896)⟩,⟨powerIntervalFromScaled (132863539393003823/250000000000000000:ℚ) (3933102292227,3938717365730), powerIntervalFromScaled (599973391548332919/1000000000000000000:ℚ) (4704143450244,4709570197140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7369396890148,7380065755626), powerIntervalFromScaled (22983844519/25697472000:ℚ) (7901928527695,7910752086721)⟩,⟨powerIntervalFromScaled (80575694297378823/250000000000000000:ℚ) (1879767213418,1884576769254), powerIntervalFromScaled (387503204239932919/1000000000000000000:ℚ) (2467265671044,2472550141295)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (28794320649,29603839191), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (6033439933436,6047905126378), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (483622192477970121/1000000000000000000:ℚ) (3421929745857,3427544514726), powerIntervalFromScaled (262173003328312769/500000000000000000:ℚ) (3855695334930,3861317236764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5804254620316,5819238282896), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (483622192477970121/1000000000000000000:ℚ) (3421929745857,3427544514726), powerIntervalFromScaled (273632268984312769/500000000000000000:ℚ) (4107044026873,4112635327731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/25697472000:ℚ) (7901928527695,7910752086721), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (278274504738370121/1000000000000000000:ℚ) (1513341532422,1517716579684), powerIntervalFromScaled (168748573615362769/500000000000000000:ℚ) (2012040987144,2016979276984)⟩⟩]))

private theorem secondLRRChecked : secondLRR.check smallRowParametersB0T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB0T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB0T15Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7147358641316,7158743931151)⟩,⟨powerIntervalFromScaled (4118156068849/10000000000000:ℚ) (2699155746379,2704565438914), powerIntervalFromScaled (125657337824596177/250000000000000000:ℚ) (3622304165540,3627932074445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7663006996442,7672680129830)⟩,⟨powerIntervalFromScaled (360421987017/1000000000000:ℚ) (2217017020953,2222128797534), powerIntervalFromScaled (125657337824596177/250000000000000000:ℚ) (3622304165540,3627932074445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9617273920649,9619052790602)⟩,⟨powerIntervalFromScaled (828923604699/5000000000000:ℚ) (704529248651,707392385358), powerIntervalFromScaled (74149515595371177/250000000000000000:ℚ) (1662722928036,1667289865179)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7147358641316,7158743931151), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7945281403280,7953947117739)⟩,⟨powerIntervalFromScaled (69262553074448973/200000000000000000:ℚ) (2090103469406,2095111429267), powerIntervalFromScaled (237155541831914839/500000000000000000:ℚ) (3325122802680,3330724858132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7663006996442,7672680129830), powerIntervalFromScaled (510724979/535364000:ℚ) (9053677970485,9057944674380)⟩,⟨powerIntervalFromScaled (47182601941628973/200000000000000000:ℚ) (1185938902850,1189810798129), powerIntervalFromScaled (211373124075614839/500000000000000000:ℚ) (2805579023119,2811035815387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9617273920649,9619052790602), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10855386824439,10859630370220)⟩,⟨powerIntervalFromScaled (11148888024828973/200000000000000000:ℚ) (140979082799,141900617976), powerIntervalFromScaled (113659777865264839/500000000000000000:ℚ) (1122724938104,1126484781075)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB0T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7945281403280,7953947117739), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8360928841354,8368025388848)⟩,⟨powerIntervalFromScaled (87849922419637667/250000000000000000:ℚ) (2135582303690,2140628785282), powerIntervalFromScaled (431195419865532421/1000000000000000000:ℚ) (2888746574570,2894235863651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9053677970485,9057944674380), powerIntervalFromScaled (6361570811/6424368000:ℚ) (9794869319061,9795831509523)⟩,⟨powerIntervalFromScaled (52154769402762667/250000000000000000:ℚ) (989092452671,992597068247), powerIntervalFromScaled (320355763145032421/1000000000000000000:ℚ) (1863028358688,1867820628384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10855386824439,10859630370220), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11502965244134,11510637527318)⟩,⟨powerIntervalFromScaled (9284618957887667/250000000000000000:ℚ) (77408369919,77985808975), powerIntervalFromScaled (140184877749632421/1000000000000000000:ℚ) (550007218953,552451475067)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8360928841354,8368025388848), powerIntervalFromScaled (355453673/377904000:ℚ) (8787740054988,8793123778532)⟩,⟨powerIntervalFromScaled (172638755065419251/500000000000000000:ℚ) (2080886678384,2085886647916), powerIntervalFromScaled (435362851685767169/1000000000000000000:ℚ) (2930055391722,2935559453896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6361570811/6424368000:ℚ) (9794869319061,9795831509523), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10564039883665,10566800511069)⟩,⟨powerIntervalFromScaled (83954918438569251/500000000000000000:ℚ) (717901362654,720798122408), powerIntervalFromScaled (291968803915067169/1000000000000000000:ℚ) (1624556277214,1629076217922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11502965244134,11510637527318), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12170224038343,12181611838604)⟩,⟨powerIntervalFromScaled (3214352061819251/500000000000000000:ℚ) (5812630204,5879215516), powerIntervalFromScaled (121159211407767169/1000000000000000000:ℚ) (443465157628,445582585859)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB0T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8787740054988,8793123778532), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9225744060753,9229268322998)⟩,⟨powerIntervalFromScaled (173562849946750139/500000000000000000:ℚ) (2097350161574,2102364360138), powerIntervalFromScaled (8952738844621597/20000000000000000:ℚ) (3052812760088,3058355514906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10564039883665,10566800511069), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11362679025696,11369593377499)⟩,⟨powerIntervalFromScaled (66546597221700139/500000000000000000:ℚ) (509433154060,511757049951), powerIntervalFromScaled (5400139187267597/20000000000000000:ℚ) (1447441861387,1451725204372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12170224038343,12181611838604), powerIntervalFromScaled (567930197/503872000:ℚ) (12857216127925,12872612373160)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2187770877911597/20000000000000000:ℚ) (381363728420,383273029093)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822)⟩ ![
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9225744060753,9229268322998), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9448952264631,9451490891037)⟩,⟨powerIntervalFromScaled (379625846727430453/1000000000000000000:ℚ) (2393585796567,2398823641264), powerIntervalFromScaled (217409231256381559/500000000000000000:ℚ) (2924648508449,2930150687914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11362679025696,11369593377499), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11773443327620,11782599972677)⟩,⟨powerIntervalFromScaled (146514938563430453/1000000000000000000:ℚ) (587060439760,589610590581), powerIntervalFromScaled (110562483009231559/500000000000000000:ℚ) (1077855472738,1081532489435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12857216127925,12872612373160), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13208128353470,13225640554860)⟩,⟨powerIntervalFromScaled (2210880345130453/1000000000000000000:ℚ) (1202465140,1219173046), powerIntervalFromScaled (35835627897781559/500000000000000000:ℚ) (204301338163,205520193153)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9448952264631,9451490891037), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9674969279015,9676484517537)⟩,⟨powerIntervalFromScaled (388010567899930961/1000000000000000000:ℚ) (2472035883372,2477323255163), powerIntervalFromScaled (111459441773414759/250000000000000000:ℚ) (3034717118331,3040254651296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11773443327620,11782599972677), powerIntervalFromScaled (882523/803046:ℚ) (12191854745236,12203365977318)⟩,⟨powerIntervalFromScaled (135322421921830961/1000000000000000000:ℚ) (522079108970,524441032000), powerIntervalFromScaled (53347165198689759/250000000000000000:ℚ) (1022654933360,1026226114333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13208128353470,13225640554860), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13563993186310,13583696823002)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (17480039552439759/250000000000000000:ℚ) (196975889384,198162102956)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB0T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB0T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB0T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9674969279015,9676484517537), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9903798567464,9904252308693)⟩,⟨powerIntervalFromScaled (99622698002192689/250000000000000000:ℚ) (2571232127931,2576576685961), powerIntervalFromScaled (114737418262117481/250000000000000000:ℚ) (3167384666555,3172956715672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12191854745236,12203365977318), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12617926006314,12631905598734)⟩,⟨powerIntervalFromScaled (31431365751167689/250000000000000000:ℚ) (468357165739,470554157668), powerIntervalFromScaled (51815281606592481/250000000000000000:ℚ) (979603133448,983088614753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13563993186310,13583696823002), powerIntervalFromScaled (20057201139/17131648000:ℚ) (13924816900637,13946788184824)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (17511820579742481/250000000000000000:ℚ) (197504783689,198693367787)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9903798567464,9904252308693), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10134797339712,10135443559369)⟩,⟨powerIntervalFromScaled (411018505933711297/1000000000000000000:ℚ) (2691447055853,2696853090457), powerIntervalFromScaled (59271034359154369/125000000000000000:ℚ) (3323645019837,3329246848135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12617926006314,12631905598734), powerIntervalFromScaled (429003239/377904000:ℚ) (13051669651080,13068232837200)⟩,⟨powerIntervalFromScaled (117739578150611297/1000000000000000000:ℚ) (425113216001,427170618701), powerIntervalFromScaled (25344441373529369/125000000000000000:ℚ) (948330492571,951751911443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (13924816900637,13946788184824), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14290605700001,14314921569535)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9008305194491869/125000000000000000:ℚ) (205966433542,207192651229)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780)⟩ ![
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10134797339712,10135443559369), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10368122655461,10369907650644)⟩,⟨powerIntervalFromScaled (212812385354774981/500000000000000000:ℚ) (2833825056053,2839293302480), powerIntervalFromScaled (24578577320425691/50000000000000000:ℚ) (3505284544842,3510906900668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13051669651080,13068232837200), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13493098037949,13512361492257)⟩,⟨powerIntervalFromScaled (55689693274124981/500000000000000000:ℚ) (391653809945,393598606489), powerIntervalFromScaled (9994215763585691/50000000000000000:ℚ) (928573319403,931953454268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14290605700001,14314921569535), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14661365718964,14688103830142)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3799535518980691/50000000000000000:ℚ) (222735435804,224034677231)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10368122655461,10369907650644), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10604231271081,10607194204435)⟩,⟨powerIntervalFromScaled (221184902848856233/500000000000000000:ℚ) (2999935335188,3005462366928), powerIntervalFromScaled (255578403733439663/500000000000000000:ℚ) (3713388690840,3719016911802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13493098037949,13512361492257), powerIntervalFromScaled (1254321021/1070728000:ℚ) (13942223349010,13964305168724)⟩,⟨powerIntervalFromScaled (53329354634406233/500000000000000000:ℚ) (367398543532,369258987355), powerIntervalFromScaled (99329634609039663/500000000000000000:ℚ) (920184566177,923546978160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14661365718964,14688103830142), powerIntervalFromScaled (1040238779/856582400:ℚ) (15037103024705,15066341745207)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (40916250558289663/500000000000000000:ℚ) (248468567464,249876143358)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB0T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182)⟩ ![
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10604231271081,10607194204435), powerIntervalFromScaled (26707340599/25697472000:ℚ) (10843126172600,10847306551768)⟩,⟨powerIntervalFromScaled (230633862864884743/500000000000000000:ℚ) (3191028774906,3196606072886), powerIntervalFromScaled (266445402327771979/500000000000000000:ℚ) (3948807411173,3954420813590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (13942223349010,13964305168724), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14399057595250,14424077282444)⟩,⟨powerIntervalFromScaled (51795326331084743/500000000000000000:ℚ) (351905133541,353710419510), powerIntervalFromScaled (99545798431321979/500000000000000000:ℚ) (923142213611,926510887520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15037103024705,15066341745207), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15417823618559,15449642020543)⟩,⟨powerIntervalFromScaled (517089426134743/500000000000000000:ℚ) (391718906,397843326), powerIntervalFromScaled (44801814646571979/500000000000000000:ℚ) (284075009248,285625810157)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (26707340599/25697472000:ℚ) (10843126172600,10847306551768), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11084810317521,11090247992200)⟩,⟨powerIntervalFromScaled (96466397324172487/200000000000000000:ℚ) (3408462146139,3414075399829), powerIntervalFromScaled (278392557128761233/500000000000000000:ℚ) (4212951703658,4218522982942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14399057595250,14424077282444), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14863612621547,14891691065777)⟩,⟨powerIntervalFromScaled (20437535852632487/200000000000000000:ℚ) (344892343632,346672322088), powerIntervalFromScaled (100595985996261233/500000000000000000:ℚ) (937554818074,940953799439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15417823618559,15449642020543), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15803533437512,15838011290851)⟩,⟨powerIntervalFromScaled (1511131351152487/200000000000000000:ℚ) (7377779280,7459574074), powerIntervalFromScaled (49657684830811233/500000000000000000:ℚ) (330677964412,332405970511)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273)⟩ ![
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11084810317521,11090247992200), powerIntervalFromScaled (27271005229/25697472000:ℚ) (11329286635390,11336021794440)⟩,⟨powerIntervalFromScaled (505575446435783653/1000000000000000000:ℚ) (3653689826632,3659318234072), powerIntervalFromScaled (582850816616720937/1000000000000000000:ℚ) (4507316763990,4512811326343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14863612621547,14891691065777), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15335900111454,15367159572840)⟩,⟨powerIntervalFromScaled (102461668595783653/1000000000000000000:ℚ) (346258304010,348043228916), powerIntervalFromScaled (204970586214120937/1000000000000000000:ℚ) (963663947227,967116971124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15803533437512,15838011290851), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16194238355636,16231456121306)⟩,⟨powerIntervalFromScaled (16032013749183653/1000000000000000000:ℚ) (22398580401,22608488341), powerIntervalFromScaled (110978504617620937/1000000000000000000:ℚ) (389574669408,391512327700)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (27271005229/25697472000:ℚ) (11329286635390,11336021794440), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11576558028348,11584631196961)⟩,⟨powerIntervalFromScaled (66376302308852271/125000000000000000:ℚ) (3928255513723,3933871083602), powerIntervalFromScaled (611098538361166889/1000000000000000000:ℚ) (4833474779689,4838850079912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15335900111454,15367159572840), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15815931591763,15850495684540)⟩,⟨powerIntervalFromScaled (13052996214114771/125000000000000000:ℚ) (356091984999,357912277831), powerIntervalFromScaled (210437190754766889/1000000000000000000:ℚ) (1001843475847,1005373583225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16194238355636,16231456121306), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16589944185485,16629983009085)⟩,⟨powerIntervalFromScaled (3309404657302271/125000000000000000:ℚ) (46968990170,47355518972), powerIntervalFromScaled (124603366336566889/1000000000000000000:ℚ) (462199710037,464377213720)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB0T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB0T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627)⟩ ![
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11576558028348,11584631196961), powerIntervalFromScaled (27834669859/25697472000:ℚ) (11826627371664,11836079408581)⟩,⟨powerIntervalFromScaled (55864871739552423/100000000000000000:ℚ) (4233784158857,4239351017583), powerIntervalFromScaled (641538489388817163/1000000000000000000:ℚ) (5193068019525,5198272907124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15815931591763,15850495684540), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16303718436882,16341712113375)⟩,⟨powerIntervalFromScaled (10808544691612423/100000000000000000:ℚ) (374676432368,376562437403), powerIntervalFromScaled (217601133047317163/1000000000000000000:ℚ) (1052595965708,1056225103641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16589944185485,16629983009085), powerIntervalFromScaled (13230439789/10278988800:ℚ) (16990656679435,17033598384842)⟩,⟨powerIntervalFromScaled (3889681976942423/100000000000000000:ℚ) (82879021650,83488553297), powerIntervalFromScaled (140199873675117163/1000000000000000000:ℚ) (550094073780,552538582494)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (27834669859/25697472000:ℚ) (11826627371664,11836079408581), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12079497514261,12090369609039)⟩,⟨powerIntervalFromScaled (147125424921971881/250000000000000000:ℚ) (4571974288163,4577447994583), powerIntervalFromScaled (6741804954533279/10000000000000000:ℚ) (5587802316472,5592776391936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16303718436882,16341712113375), powerIntervalFromScaled (548302621/428291200:ℚ) (16799271873026,16840821408046)⟩,⟨powerIntervalFromScaled (28364129946796881/250000000000000000:ℚ) (402483653952,404465360497), powerIntervalFromScaled (2264713889315279/10000000000000000:ℚ) (1116546566876,1120295170532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13230439789/10278988800:ℚ) (16990656679435,17033598384842), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17396381530989,17442308614145)⟩,⟨powerIntervalFromScaled (13326949794321881/250000000000000000:ℚ) (131977724239,132853820563), powerIntervalFromScaled (1577775646762279/10000000000000000:ℚ) (654880461423,657615296165)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396)⟩ ![
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12079497514261,12090369609039), powerIntervalFromScaled (28398334489/25697472000:ℚ) (12335171279216,12347504949545)⟩,⟨powerIntervalFromScaled (310290149638286829/500000000000000000:ℚ) (4944590818379,4949917688439), powerIntervalFromScaled (177258506756553881/250000000000000000:ℚ) (6019441005318,6024113988148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16799271873026,16840821408046), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17302602982236,17347835957876)⟩,⟨powerIntervalFromScaled (60273599221736829/500000000000000000:ℚ) (440162352219,442269065020), powerIntervalFromScaled (59264147787428881/250000000000000000:ℚ) (1194435019285,1198321575064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17396381530989,17442308614145), powerIntervalFromScaled (67647347827/51394944000:ℚ) (17807124376028,17856119998850)⟩,⟨powerIntervalFromScaled (34859397173036829/500000000000000000:ℚ) (196139060701,197321519115), powerIntervalFromScaled (44336406338353881/250000000000000000:ℚ) (778244296807,781288134855)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (28398334489/25697472000:ℚ) (12335171279216,12347504949545), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12593651464249,12607488553323)⟩,⟨powerIntervalFromScaled (20465470597592381/31250000000000000:ℚ) (5353458431203,5358574874468), powerIntervalFromScaled (746108224985591609/1000000000000000000:ℚ) (6489799346036,6494090455761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17302602982236,17347835957876), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17813722706234,17862767997046)⟩,⟨powerIntervalFromScaled (2021361167979003/15625000000000000:ℚ) (488520607609,490780556041), powerIntervalFromScaled (249365054683591609/1000000000000000000:ℚ) (1287106389399,1291146980359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67647347827/51394944000:ℚ) (17807124376028,17856119998850), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18222890794038,18275038778450)⟩,⟨powerIntervalFromScaled (1377188072035253/15625000000000000:ℚ) (277252048096,278775962842), powerIntervalFromScaled (198912915304391609/1000000000000000000:ℚ) (921919443023,925285529847)⟩⟩]))

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB0T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289)⟩ ![
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12593651464249,12607488553323), powerIntervalFromScaled (1703647007/1511616000:ℚ) (12854940842204,12870323516128)⟩,⟨powerIntervalFromScaled (691456159342383139/1000000000000000000:ℚ) (5800455532654,5805287402189), powerIntervalFromScaled (785411923583190241/1000000000000000000:ℚ) (7000739440705,7004556791849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17813722706234,17862767997046), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18332641850117,18385629608665)⟩,⟨powerIntervalFromScaled (139925550088683139/1000000000000000000:ℚ) (548505920371,550945806916), powerIntervalFromScaled (263404799384690241/1000000000000000000:ℚ) (1395501153735,1399708989852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18222890794038,18275038778450), powerIntervalFromScaled (23047498903/17131648000:ℚ) (18643686309278,18699071131364)⟩,⟨powerIntervalFromScaled (108581397818783139/1000000000000000000:ℚ) (377217077843,379111954778), powerIntervalFromScaled (222487990604290241/1000000000000000000:ℚ) (1087677589073,1091372977328)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (1703647007/1511616000:ℚ) (12854940842204,12870323516128), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13119042161506,13136012906759)⟩,⟨powerIntervalFromScaled (730273442355846313/1000000000000000000:ℚ) (6287508796610,6291970753386), powerIntervalFromScaled (826953671063555417/1000000000000000000:ℚ) (7554165634618,7557405646273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18332641850117,18385629608665), powerIntervalFromScaled (8690281441/6424368000:ℚ) (18859371085917,18916432728676)⟩,⟨powerIntervalFromScaled (152231460164146313/1000000000000000000:ℚ) (621184771283,623829267535), powerIntervalFromScaled (279183570272255417/1000000000000000000:ℚ) (1520645159637,1525030096438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23047498903/17131648000:ℚ) (18643686309278,18699071131364), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19069516391930,19128223176196)⟩,⟨powerIntervalFromScaled (131052415412146313/1000000000000000000:ℚ) (497944291881,500233223034), powerIntervalFromScaled (248079124356155417/1000000000000000000:ℚ) (1277320402061,1281345222890)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001)⟩ ![
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13119042161506,13136012906759), powerIntervalFromScaled (29525663749/25697472000:ℚ) (13385958146616,13404559767549)⟩,⟨powerIntervalFromScaled (77135643547924531/100000000000000000:ℚ) (6816588272391,6820583165000), powerIntervalFromScaled (870741748247328769/1000000000000000000:ℚ) (8152020380266,8154567200697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (18859371085917,18916432728676), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19393920956007,19455189149613)⟩,⟨powerIntervalFromScaled (16629349727284531/100000000000000000:ℚ) (707723292500,710594495446), powerIntervalFromScaled (296708855806228769/1000000000000000000:ℚ) (1663639879998,1668207929607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19069516391930,19128223176196), powerIntervalFromScaled (4155155623/3023232000:ℚ) (19500386459199,19562500972950)⟩,⟨powerIntervalFromScaled (15556231493914531/100000000000000000:ℚ) (641352759153,644051653199), powerIntervalFromScaled (275694325204928769/1000000000000000000:ℚ) (1492673721816,1497020490379)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (29525663749/25697472000:ℚ) (13385958146616,13404559767549), powerIntervalFromScaled (232871063/200761500:ℚ) (13655691498464,13675967114847)⟩,⟨powerIntervalFromScaled (814714371289421271/1000000000000000000:ℚ) (7389703023526,7393121283721), powerIntervalFromScaled (458392092669312769/500000000000000000:ℚ) (8796280535189,8798005481669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19393920956007,19455189149613), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (182120030353021271/1000000000000000000:ℚ) (809369997748,812486860382), powerIntervalFromScaled (157993952199762769/500000000000000000:ℚ) (1825653256705,1830406095475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4155155623/3023232000:ℚ) (19500386459199,19562500972950), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (182120030353021271/1000000000000000000:ℚ) (809369997748,812486860382), powerIntervalFromScaled (152670677040162769/500000000000000000:ℚ) (1735583248202,1740236203317)⟩⟩]))

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB0T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB0T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB0T15Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB0T15Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB0T15Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB0T15Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB0T15Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB0T15Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB0T15Pack4Fast.wy smallRowParametersB0T15Pack4Fast.wz smallRowParametersB0T15Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB0T16Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(31/10:ℚ), (311/100:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)],![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)]⟩,(9009220273129/8000000000000:ℚ),(7434500273129/8000000000000:ℚ),(-10157/15625:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1925250890024,1940342463551), powerIntervalFromScaled (85987307/1606092000:ℚ) (20772123201,21389185676)⟩,⟨powerIntervalFromScaled (1038606159937231/500000000000000000:ℚ) (1096707558,1112102505), powerIntervalFromScaled (265124555869257311/250000000000000000:ℚ) (10904354622282,10905800235865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (733857042165,742998120388)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (216615994280482311/250000000000000000:ℚ) (8092969401658,8095587752674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (18788821/107072800:ℚ) (254275770434,258739524196)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (227931016364082311/250000000000000000:ℚ) (8724705180447,8726525092380)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB0T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (20772123201,21389185676), powerIntervalFromScaled (477677323/3212184000:ℚ) (179318535215,182768707465)⟩,⟨powerIntervalFromScaled (211592533924185241/250000000000000000:ℚ) (7817452484906,7820395804301), powerIntervalFromScaled (267329172501062333/250000000000000000:ℚ) (11038265145961,11039934833801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (733857042165,742998120388), powerIntervalFromScaled (232871063/535364000:ℚ) (1726489823145,1740922182891)⟩,⟨powerIntervalFromScaled (172638697038535241/250000000000000000:ℚ) (5789296959201,5794136590704), powerIntervalFromScaled (248448016805037333/250000000000000000:ℚ) (9908494687232,9908633941186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (254275770434,258739524196), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1281848013342,1294388952171)⟩,⟨powerIntervalFromScaled (183802027806535241/250000000000000000:ℚ) (6350327773355,6354737725147), powerIntervalFromScaled (260437548598312333/250000000000000000:ℚ) (10621414397279,10622394896117)⟩⟩]

private theorem firstLRLChecked : firstLRL.check smallRowParametersB0T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (179318535215,182768707465), powerIntervalFromScaled (853453743/4282912000:ℚ) (332521832013,337929228022)⟩,⟨powerIntervalFromScaled (516270064701185161/500000000000000000:ℚ) (10483297387770,10484055021151), powerIntervalFromScaled (1076780290780969033/1000000000000000000:ℚ) (11152011544801,11153873524307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1726489823145,1740922182891), powerIntervalFromScaled (3027323819/6424368000:ℚ) (2044146732130,2059585294349)⟩,⟨powerIntervalFromScaled (430187261384835161/500000000000000000:ℚ) (8009148959453,8011867714262), powerIntervalFromScaled (922063161987969033/1000000000000000000:ℚ) (8871152375241,8872777031047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1281848013342,1294388952171), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1670920914596,1685150014757)⟩,⟨powerIntervalFromScaled (448909025364435161/500000000000000000:ℚ) (8528979342683,8531054341893), powerIntervalFromScaled (966527342968269033/1000000000000000000:ℚ) (9509841118361,9510571837257)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (5/32:ℚ) (199049116787,202778569330)⟩ ![
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (332521832013,337929228022), powerIntervalFromScaled (1154074879/5139494400:ℚ) (427830434905,434268711542)⟩,⟨powerIntervalFromScaled (1050728585202233071/1000000000000000000:ℚ) (10756615405395,10757816732594), powerIntervalFromScaled (1071991246947746797/1000000000000000000:ℚ) (11078982680673,11080720997088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (2044146732130,2059585294349), powerIntervalFromScaled (2095839567/4282912000:ℚ) (2213583174655,2229459853289)⟩,⟨powerIntervalFromScaled (871209471027533071/1000000000000000000:ℚ) (8158485288218,8161024237719), powerIntervalFromScaled (900828756936046797/1000000000000000000:ℚ) (8571233156547,8573253661945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1670920914596,1685150014757), powerIntervalFromScaled (11655488347/25697472000:ℚ) (1885864798222,1900833832452)⟩,⟨powerIntervalFromScaled (904072073111233071/1000000000000000000:ℚ) (8616826837108,8618788184644), powerIntervalFromScaled (938151338689446797/1000000000000000000:ℚ) (9100589454117,9101900805741)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (199049116787,202778569330), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (1154074879/5139494400:ℚ) (427830434905,434268711542), powerIntervalFromScaled (1605006583/6424368000:ℚ) (535838507471,543322207358)⟩,⟨powerIntervalFromScaled (105049064277942523/100000000000000000:ℚ) (10753025263614,10754220693084), powerIntervalFromScaled (214177895872671027/200000000000000000:ℚ) (11062203499450,11063913507047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/4282912000:ℚ) (2213583174655,2229459853289), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2390131242858,2406398883098)⟩,⟨powerIntervalFromScaled (86418297520542523/100000000000000000:ℚ) (8061538777071,8064194933151), powerIntervalFromScaled (178462841077671027/200000000000000000:ℚ) (8451909882357,8454083452073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/25697472000:ℚ) (1885864798222,1900833832452), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2114530305407,2130158660371)⟩,⟨powerIntervalFromScaled (89180699747812523/100000000000000000:ℚ) (8444818895478,8447001480686), powerIntervalFromScaled (185017208606331027/200000000000000000:ℚ) (8914118035935,8915684703124)⟩⟩]))

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB0T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (1/16:ℚ) (28794320649,29603839191)⟩ ![
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (535838507471,543322207358), powerIntervalFromScaled (3859665103/12848736000:ℚ) (790540726890,800105685616)⟩,⟨powerIntervalFromScaled (258341854325003823/250000000000000000:ℚ) (10495679878395,10496457378809), powerIntervalFromScaled (1070859042507632919/1000000000000000000:ℚ) (11061740082638,11063449308939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2390131242858,2406398883098), powerIntervalFromScaled (232871063/428291200:ℚ) (2764675412557,2781572515275)⟩,⟨powerIntervalFromScaled (208805183583528823/250000000000000000:ℚ) (7665911043181,7669026815206), powerIntervalFromScaled (885429768968932919/1000000000000000000:ℚ) (8355826508289,8358121463039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2114530305407,2130158660371), powerIntervalFromScaled (6802222079/12848736000:ℚ) (2613351011141,2630024787883)⟩,⟨powerIntervalFromScaled (212593876768328823/250000000000000000:ℚ) (7872126224183,7875006219624), powerIntervalFromScaled (912989862714032919/1000000000000000000:ℚ) (8742592175790,8744388439179)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (28794320649,29603839191), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3859665103/12848736000:ℚ) (790540726890,800105685616), powerIntervalFromScaled (18788821/53536400:ℚ) (1097686365252,1109240622965)⟩,⟨powerIntervalFromScaled (1013427542361770121/1000000000000000000:ℚ) (10198541325949,10198848326964), powerIntervalFromScaled (524317963655612769/500000000000000000:ℚ) (10725054011328,10726203553838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/428291200:ℚ) (2764675412557,2781572515275), powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581)⟩,⟨powerIntervalFromScaled (805821337400170121/1000000000000000000:ℚ) (7270939898485,7274483408205), powerIntervalFromScaled (425611229372262769/500000000000000000:ℚ) (7883702937845,7886569450436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/12848736000:ℚ) (2613351011141,2630024787883), powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581)⟩,⟨powerIntervalFromScaled (805821337400170121/1000000000000000000:ℚ) (7270939898485,7274483408205), powerIntervalFromScaled (433177449443062769/500000000000000000:ℚ) (8091465481179,8094085645378)⟩⟩])

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB0T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB0T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB0T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB0T16Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1097686365252,1109240622965), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1872831243134,1887758869722)⟩,⟨powerIntervalFromScaled (4694570565139/5000000000000:ℚ) (9111514396281,9112810607472), powerIntervalFromScaled (258058344403296177/250000000000000000:ℚ) (10478707253093,10479457527550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581), powerIntervalFromScaled (698613189/1070728000:ℚ) (4061781707001,4079162468539)⟩,⟨powerIntervalFromScaled (7197737531461/10000000000000:ℚ) (6154518817853,6159087695724), powerIntervalFromScaled (206300579388246177/250000000000000000:ℚ) (7530560721194,7533826655330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581), powerIntervalFromScaled (51477517/75580800:ℚ) (4446977008705,4464088779587)⟩,⟨powerIntervalFromScaled (6812811220413/10000000000000:ℚ) (5674896597659,5679813900037), powerIntervalFromScaled (206300579388246177/250000000000000000:ℚ) (7530560721194,7533826655330)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1872831243134,1887758869722), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2867357881683,2884383997688)⟩,⟨powerIntervalFromScaled (170653815475468973/200000000000000000:ℚ) (7911700159861,7914533958185), powerIntervalFromScaled (500881911741014839/500000000000000000:ℚ) (10026008450606,10026048325506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (4061781707001,4079162468539), powerIntervalFromScaled (232871063/321218400:ℚ) (5073000258176,5089343138917)⟩,⟨powerIntervalFromScaled (126554632650888973/200000000000000000:ℚ) (5088669756832,5093928160157), powerIntervalFromScaled (391434388547664839/500000000000000000:ℚ) (6967302613350,6971152756672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4446977008705,4464088779587), powerIntervalFromScaled (837540147/1070728000:ℚ) (5955508656550,5970154846968)⟩,⟨powerIntervalFromScaled (108938398489868973/200000000000000000:ℚ) (4078576432195,4084172407340), powerIntervalFromScaled (372174623462464839/500000000000000000:ℚ) (6467226396171,6471537053192)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB0T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2867357881683,2884383997688), powerIntervalFromScaled (310303069/513949440:ℚ) (3448470947970,3465915057527)⟩,⟨powerIntervalFromScaled (210402680702662667/250000000000000000:ℚ) (7752646029681,7755663652296), powerIntervalFromScaled (938987772025232421/1000000000000000000:ℚ) (9112569611419,9113864359171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (5073000258176,5089343138917), powerIntervalFromScaled (1630097441/2141456000:ℚ) (5623080558847,5638443868853)⟩,⟨powerIntervalFromScaled (156089460419512667/250000000000000000:ℚ) (4989085942935,4994392344897), powerIntervalFromScaled (718423534375932421/1000000000000000000:ℚ) (6137483487597,6142065746304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5955508656550,5970154846968), powerIntervalFromScaled (10700133701/12848736000:ℚ) (6796976443874,6809425563762)⟩,⟨powerIntervalFromScaled (126814918046787667/250000000000000000:ℚ) (3671671600681,3677300107792), powerIntervalFromScaled (630172694538532421/1000000000000000000:ℚ) (5057829017313,5063102606708)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (310303069/513949440:ℚ) (3448470947970,3465915057527), powerIntervalFromScaled (1401204777/2141456000:ℚ) (4086223126953,4103591796283)⟩,⟨powerIntervalFromScaled (407115354177869251/500000000000000000:ℚ) (7383227939390,7386653103873), powerIntervalFromScaled (926608641024167169/1000000000000000000:ℚ) (8935784797951,8937322102568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/2141456000:ℚ) (5623080558847,5638443868853), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6203023837386,6217078802268)⟩,⟨powerIntervalFromScaled (301441003878619251/500000000000000000:ℚ) (4737847180022,4743261037482), powerIntervalFromScaled (709147679936467169/1000000000000000000:ℚ) (6020865394343,6025537303367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10700133701/12848736000:ℚ) (6796976443874,6809425563762), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7697124378560,7706678322829)⟩,⟨powerIntervalFromScaled (226961027850569251/500000000000000000:ℚ) (3116298424825,3121858208817), powerIntervalFromScaled (591758091433767169/1000000000000000000:ℚ) (4609368668698,4614829674069)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (4086223126953,4103591796283), powerIntervalFromScaled (9056880599/12848736000:ℚ) (4781118181022,4797868012005)⟩,⟨powerIntervalFromScaled (395132865496400139/500000000000000000:ℚ) (7064699555563,7068453501170), powerIntervalFromScaled (18355772700691597/20000000000000000:ℚ) (8810510892472,8812216852057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6203023837386,6217078802268), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6812983349708,6825385697265)⟩,⟨powerIntervalFromScaled (293756981233400139/500000000000000000:ℚ) (4560651164787,4566128625095), powerIntervalFromScaled (14122171279825597/20000000000000000:ℚ) (5982814208452,5987514625954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7697124378560,7706678322829), powerIntervalFromScaled (159992501/171316480:ℚ) (8656334358238,8662256074265)⟩,⟨powerIntervalFromScaled (201913462383400139/500000000000000000:ℚ) (2622220514252,2627592174376), powerIntervalFromScaled (11133970197477597/20000000000000000:ℚ) (4211984395045,4217555875770)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (9056880599/12848736000:ℚ) (4781118181022,4797868012005), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5533626283629,5549166916542)⟩,⟨powerIntervalFromScaled (769858244176930453/1000000000000000000:ℚ) (6797052945935,6801066230447), powerIntervalFromScaled (228155293863639759/250000000000000000:ℚ) (8737381032296,8739184191154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6812983349708,6825385697265), powerIntervalFromScaled (232871063/267682000:ℚ) (7453106268706,7463496783846)⟩,⟨powerIntervalFromScaled (578425257446530453/1000000000000000000:ℚ) (4456887302808,4462397148727), powerIntervalFromScaled (177358664646489759/250000000000000000:ℚ) (6024462523723,6029131718686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159992501/171316480:ℚ) (8656334358238,8662256074265), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9674969279015,9676484517537)⟩,⟨powerIntervalFromScaled (357126484077430453/1000000000000000000:ℚ) (2187158118526,2192246494485), powerIntervalFromScaled (131274889433239759/250000000000000000:ℚ) (3863877879505,3869499170994)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB0T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB0T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5533626283629,5549166916542), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6344188449370,6357885189518)⟩,⟨powerIntervalFromScaled (188281875981567689/250000000000000000:ℚ) (6580129857706,6584341548654), powerIntervalFromScaled (113898187907091869/125000000000000000:ℚ) (8717098336314,8718928288357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7453106268706,7463496783846), powerIntervalFromScaled (232871063/256974720:ℚ) (8123534175328,8131539212461)⟩,⟨powerIntervalFromScaled (143940525407992689/250000000000000000:ℚ) (4426628854712,4432147453009), powerIntervalFromScaled (89904688093629369/125000000000000000:ℚ) (6147751299389,6152325501616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9674969279015,9676484517537), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10749673837626,10753374938275)⟩,⟨powerIntervalFromScaled (78394632262642689/250000000000000000:ℚ) (1805141422981,1809872125481), powerIntervalFromScaled (62131400464766869/125000000000000000:ℚ) (3563118280514,3568744115109)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6344188449370,6357885189518), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7213220127995,7224396264830)⟩,⟨powerIntervalFromScaled (370087954645474981/500000000000000000:ℚ) (6413771618976,6418128085044), powerIntervalFromScaled (456775114037989663/500000000000000000:ℚ) (8750514477908,8752300249296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8123534175328,8131539212461), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8824403491496,8829635449249)⟩,⟨powerIntervalFromScaled (289825995424524981/500000000000000000:ℚ) (4470847648003,4476353349862), powerIntervalFromScaled (367807827740089663/500000000000000000:ℚ) (6355524864525,6359930471237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10749673837626,10753374938275), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11882120187747,11891881660585)⟩,⟨powerIntervalFromScaled (136713684857724981/500000000000000000:ℚ) (1474590736267,1478912403666), powerIntervalFromScaled (236500844625189663/500000000000000000:ℚ) (3311581151926,3317181088240)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB0T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7213220127995,7224396264830), powerIntervalFromScaled (7553774919/8565824000:ℚ) (7669785610736,7679435120032)⟩,⟨powerIntervalFromScaled (389027434451684743/500000000000000000:ℚ) (6904151804363,6908063211457), powerIntervalFromScaled (435995959482071979/500000000000000000:ℚ) (8169304052021,8171829812340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8824403491496,8829635449249), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9186294994642,9189990822491)⟩,⟨powerIntervalFromScaled (313499649328734743/500000000000000000:ℚ) (5020275577026,5025567269681), powerIntervalFromScaled (355436791307021979/500000000000000000:ℚ) (6042509139605,6047164668773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11882120187747,11891881660585), powerIntervalFromScaled (1679202277/1511616000:ℚ) (12470653777916,12483772264614)⟩,⟨powerIntervalFromScaled (148810577222584743/500000000000000000:ℚ) (1671196470540,1675773658556), powerIntervalFromScaled (202550956494471979/500000000000000000:ℚ) (2634451140100,2639829074585)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (7553774919/8565824000:ℚ) (7669785610736,7679435120032), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8141114161890,8149053033250)⟩,⟨powerIntervalFromScaled (155290296503172487/200000000000000000:ℚ) (6883159144007,6887090721484), powerIntervalFromScaled (437059585221961233/500000000000000000:ℚ) (8198740534258,8201230297831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9186294994642,9189990822491), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9555845863761,9557903626177)⟩,⟨powerIntervalFromScaled (127113284644632487/200000000000000000:ℚ) (5121864234292,5127105973459), powerIntervalFromScaled (361234116026661233/500000000000000000:ℚ) (6188559789838,6193101713778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1679202277/1511616000:ℚ) (12470653777916,12483772264614), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13074106965983,13090805698405)⟩,⟨powerIntervalFromScaled (56455243200072487/200000000000000000:ℚ) (1545576885265,1549995178085), powerIntervalFromScaled (197016176862961233/500000000000000000:ℚ) (2528878811348,2534199682434)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273)⟩ ![
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8141114161890,8149053033250), powerIntervalFromScaled (1409448743/1511616000:ℚ) (8627251758347,8633291274904)⟩,⟨powerIntervalFromScaled (775848498389383653/1000000000000000000:ℚ) (6875269789969,6879208922512), powerIntervalFromScaled (877220432179820937/1000000000000000000:ℚ) (8241716317236,8244153237739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9555845863761,9557903626177), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9933071864558,9933388000707)⟩,⟨powerIntervalFromScaled (645838825809083653/1000000000000000000:ℚ) (5244536090942,5249713411133), powerIntervalFromScaled (735747261992720937/1000000000000000000:ℚ) (6357203431744,6361607633685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13074106965983,13090805698405), powerIntervalFromScaled (9948580861/8565824000:ℚ) (13692513365324,13713019494092)⟩,⟨powerIntervalFromScaled (267875676470583653/1000000000000000000:ℚ) (1430607697082,1434866885637), powerIntervalFromScaled (383921151770520937/1000000000000000000:ℚ) (2433672074587,2438935710024)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (1409448743/1511616000:ℚ) (8627251758347,8633291274904), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9128243250162,9132190092707)⟩,⟨powerIntervalFromScaled (97031816112027271/125000000000000000:ℚ) (6880581911372,6884515958399), powerIntervalFromScaled (881302026065466889/1000000000000000000:ℚ) (8298387409065,8300754123903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9933071864558,9933388000707), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10316457852719,10317988504985)⟩,⟨powerIntervalFromScaled (82209335958552271/125000000000000000:ℚ) (5387034529014,5392131520498), powerIntervalFromScaled (750720015444366889/1000000000000000000:ℚ) (6549102719688,6553341904649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9948580861/8565824000:ℚ) (13692513365324,13713019494092), powerIntervalFromScaled (762384863/642436800:ℚ) (14325905922681,14350450447646)⟩,⟨powerIntervalFromScaled (31803561675289771/125000000000000000:ℚ) (1325872661607,1329974613120), powerIntervalFromScaled (374775865367766889/1000000000000000000:ℚ) (2348581947418,2353789612858)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB0T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB0T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9128243250162,9132190092707), powerIntervalFromScaled (5051986501/5139494400:ℚ) (9644132417642,9645788763737)⟩,⟨powerIntervalFromScaled (77767778187992423/100000000000000000:ℚ) (6899212861846,6903129023206), powerIntervalFromScaled (886369967207417163/1000000000000000000:ℚ) (8368927582069,8371206084737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10316457852719,10317988504985), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10707126863101,10710611044007)⟩,⟨powerIntervalFromScaled (67119555385292423/100000000000000000:ℚ) (5551319809764,5556317052129), powerIntervalFromScaled (767548506951717163/1000000000000000000:ℚ) (6766971108840,6771012546679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14325905922681,14350450447646), powerIntervalFromScaled (31145046457/25697472000:ℚ) (14974316945472,15003134648879)⟩,⟨powerIntervalFromScaled (24194319336572423/100000000000000000:ℚ) (1230959042785,1234907576700), powerIntervalFromScaled (366603699955517163/1000000000000000000:ℚ) (2273377363332,2278531639688)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (5051986501/5139494400:ℚ) (9644132417642,9645788763737), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10174125642576,10174962024128)⟩,⟨powerIntervalFromScaled (195010614544746881/250000000000000000:ℚ) (6930203326510,6934089566984), powerIntervalFromScaled (8924299908555279/10000000000000000:ℚ) (8453528882620,8455700392662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10707126863101,10710611044007), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11105408494584,11110954499968)⟩,⟨powerIntervalFromScaled (171610802648746881/250000000000000000:ℚ) (5738485481321,5743360041155), powerIntervalFromScaled (7861305463096279/10000000000000000:ℚ) (7010197115041,7014005146547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31145046457/25697472000:ℚ) (14974316945472,15003134648879), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15637778127433,15671107509620)⟩,⟨powerIntervalFromScaled (57606977407446881/250000000000000000:ℚ) (1145461129548,1149261886584), powerIntervalFromScaled (3594115380725279/10000000000000000:ℚ) (2207847969872,2212952626453)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396)⟩ ![
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10174125642576,10174962024128), powerIntervalFromScaled (8853078793/8565824000:ℚ) (10717238205904,10720773864881)⟩,⟨powerIntervalFromScaled (391626703871486829/500000000000000000:ℚ) (6972356352038,6976201554748), powerIntervalFromScaled (224892803548678881/250000000000000000:ℚ) (8553575957511,8555619273783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11105408494584,11110954499968), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11511315998964,11519033658491)⟩,⟨powerIntervalFromScaled (351713714190986829/500000000000000000:ℚ) (5949309784925,5954034998396), powerIntervalFromScaled (201610732248478881/250000000000000000:ℚ) (7279220827626,7282755699671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15637778127433,15671107509620), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16316320572721,16354403790206)⟩,⟨powerIntervalFromScaled (109945207605236829/500000000000000000:ℚ) (1068983997102,1072644302545), powerIntervalFromScaled (88301491427253881/250000000000000000:ℚ) (2151806835564,2156866699454)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (8853078793/8565824000:ℚ) (10717238205904,10720773864881), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11275163093856,11281608812492)⟩,⟨powerIntervalFromScaled (3076105598461157/3906250000000000:ℚ) (7028008136725,7031798564279), powerIntervalFromScaled (907901532316791609/1000000000000000000:ℚ) (8670760710267,8672651603107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11511315998964,11519033658491), powerIntervalFromScaled (232871063/214145600:ℚ) (11924862423960,11934863080013)⟩,⟨powerIntervalFromScaled (22567425201686131/31250000000000000:ℚ) (6184632381887,6189177430208), powerIntervalFromScaled (828493753010791609/1000000000000000000:ℚ) (7574942691155,7578159792611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16316320572721,16354403790206), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17009974818601,17053057624420)⟩,⟨powerIntervalFromScaled (410816703150891/1953125000000000:ℚ) (1001147528763,1004676251249), powerIntervalFromScaled (347993295635091609/1000000000000000000:ℚ) (2105093036434,2110113858533)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB0T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289)⟩ ![
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11275163093856,11281608812492), powerIntervalFromScaled (27858540253/25697472000:ℚ) (11847936148510,11857506859084)⟩,⟨powerIntervalFromScaled (792737825046783139/1000000000000000000:ℚ) (7097347143815,7101068383476), powerIntervalFromScaled (917260760622490241/1000000000000000000:ℚ) (8803031403205,8804747346698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11924862423960,11934863080013), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12346060619735,12358457106943)⟩,⟨powerIntervalFromScaled (742642800260883139/1000000000000000000:ℚ) (6445351841859,6449681326578), powerIntervalFromScaled (852290827612090241/1000000000000000000:ℚ) (7898313957834,7901163416611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17009974818601,17053057624420), powerIntervalFromScaled (2249576947/1713164800:ℚ) (17718770856828,17767102543007)⟩,⟨powerIntervalFromScaled (201778256654483139/1000000000000000000:ℚ) (941590695987,944998103113), powerIntervalFromScaled (343779588147990241/1000000000000000000:ℚ) (2067574088195,2072562406273)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289), powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546)⟩ ![
    ⟨⟨powerIntervalFromScaled (27858540253/25697472000:ℚ) (11847936148510,11857506859084), powerIntervalFromScaled (56366732443/51394944000:ℚ) (12139901729648,12151116811020)⟩,⟨powerIntervalFromScaled (828763051929746313/1000000000000000000:ℚ) (7578577660312,7581790744652), powerIntervalFromScaled (446751692962397937/500000000000000000:ℚ) (8468542668114,8470695055250)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12346060619735,12358457106943), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12559533094857,12573170271508)⟩,⟨powerIntervalFromScaled (786557705880946313/1000000000000000000:ℚ) (7015820842643,7019623323260), powerIntervalFromScaled (421845469401147937/500000000000000000:ℚ) (7780949841161,7783935113659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (17718770856828,17767102543007), powerIntervalFromScaled (4008056491/3023232000:ℚ) (18078856276320,18129906977887)⟩,⟨powerIntervalFromScaled (230884035243046313/1000000000000000000:ℚ) (1148809833086,1152616557427), powerIntervalFromScaled (153209957546497937/500000000000000000:ℚ) (1744640820601,1749304137701)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (56366732443/51394944000:ℚ) (12139901729648,12151116811020), powerIntervalFromScaled (950273073/856582400:ℚ) (12435592449715,12448507155650)⟩,⟨powerIntervalFromScaled (832673322295473841/1000000000000000000:ℚ) (7631421420580,7634575805601), powerIntervalFromScaled (898457582319155417/1000000000000000000:ℚ) (8537949225541,8540012683160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12559533094857,12573170271508), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12774923245111,12789829870484)⟩,⟨powerIntervalFromScaled (798541050812073841/1000000000000000000:ℚ) (7174177646367,7177821015047), powerIntervalFromScaled (856494445798255417/1000000000000000000:ℚ) (7955887308188,7958669166996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4008056491/3023232000:ℚ) (18078856276320,18129906977887), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18442738153819,18496571495851)⟩,⟨powerIntervalFromScaled (227866888275373841/1000000000000000000:ℚ) (1126717751720,1130484830455), powerIntervalFromScaled (304562127651955417/1000000000000000000:ℚ) (1729048906922,1733694341760)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB0T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346)⟩ ![
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12435592449715,12448507155650), powerIntervalFromScaled (57666036317/51394944000:ℚ) (12735012580080,12749682661443)⟩,⟨powerIntervalFromScaled (83684414608984531/100000000000000000:ℚ) (7687916706477,7691007718076), powerIntervalFromScaled (451835574865220037/500000000000000000:ℚ) (8611186536736,8613155222574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12774923245111,12789829870484), powerIntervalFromScaled (232871063/205579776:ℚ) (12992232623923,13008437638336)⟩,⟨powerIntervalFromScaled (81096864840054531/100000000000000000:ℚ) (7339604652787,7343076105737), powerIntervalFromScaled (434869035095420037/500000000000000000:ℚ) (8138153029938,8140716707250)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18442738153819,18496571495851), powerIntervalFromScaled (23145421407/17131648000:ℚ) (18810420093671,18867100128313)⟩,⟨powerIntervalFromScaled (22510239940284531/100000000000000000:ℚ) (1106597557280,1110327952133), powerIntervalFromScaled (151478289660020037/500000000000000000:ℚ) (1715610394133,1720240243826)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346), powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001)⟩ ![
    ⟨⟨powerIntervalFromScaled (57666036317/51394944000:ℚ) (12735012580080,12749682661443), powerIntervalFromScaled (29157844127/25697472000:ℚ) (13038166348529,13054648048754)⟩,⟨powerIntervalFromScaled (84127623392082211/100000000000000000:ℚ) (7748098016758,7751120822867), powerIntervalFromScaled (909144706389928769/1000000000000000000:ℚ) (8688292825921,8690160705804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (12992232623923,13008437638336), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13211462773484,13228995297125)⟩,⟨powerIntervalFromScaled (82384150908372211/100000000000000000:ℚ) (7512236071667,7515522051704), powerIntervalFromScaled (883422702005628769/1000000000000000000:ℚ) (8327881450744,8330211393511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23145421407/17131648000:ℚ) (18810420093671,18867100128313), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19181905669712,19241496872944)⟩,⟨powerIntervalFromScaled (22259135150182211/100000000000000000:ℚ) (1088423591618,1092120369650), powerIntervalFromScaled (301603955030828769/1000000000000000000:ℚ) (1704315150976,1708931776583)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001), powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368)⟩ ![
    ⟨⟨powerIntervalFromScaled (29157844127/25697472000:ℚ) (13038166348529,13054648048754), powerIntervalFromScaled (1156183141/1007744000:ℚ) (13345057940197,13363407990838)⟩,⟨powerIntervalFromScaled (845970283690321271/1000000000000000000:ℚ) (7812001214313,7814950815507), powerIntervalFromScaled (14294982180855453/15625000000000000:ℚ) (8769307577813,8771068416538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13211462773484,13228995297125), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13432615224921,13451504556693)⟩,⟨powerIntervalFromScaled (837160627104821271/1000000000000000000:ℚ) (7692209037922,7695295208637), powerIntervalFromScaled (28048413033726531/31250000000000000:ℚ) (8525209668702,8527289514071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19181905669712,19241496872944), powerIntervalFromScaled (14147113619/10278988800:ℚ) (19557198425809,19619765694262)⟩,⟨powerIntervalFromScaled (220334513347921271/1000000000000000000:ℚ) (1072172559855,1075838884547), powerIntervalFromScaled (9390778983014031/31250000000000000:ℚ) (1695155336860,1699761154367)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1156183141/1007744000:ℚ) (13345057940197,13363407990838), powerIntervalFromScaled (232871063/200761500:ℚ) (13655691498464,13675967114847)⟩,⟨powerIntervalFromScaled (170185396206214073/200000000000000000:ℚ) (7879663523445,7882534743501), powerIntervalFromScaled (460437102990262769/500000000000000000:ℚ) (8854271530800,8855918882994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13432615224921,13451504556693), powerIntervalFromScaled (232871063/200761500:ℚ) (13655691498464,13675967114847)⟩,⟨powerIntervalFromScaled (170185396206214073/200000000000000000:ℚ) (7879663523445,7882534743501), powerIntervalFromScaled (456059238754062769/500000000000000000:ℚ) (8730277354130,8732089905045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14147113619/10278988800:ℚ) (19557198425809,19619765694262), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (43666528018934073/200000000000000000:ℚ) (1057823642511,1061462764841), powerIntervalFromScaled (149830078709662769/500000000000000000:ℚ) (1688125457380,1692722928638)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB0T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB0T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB0T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB0T16Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB0T16Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB0T16Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1925250890024,1940342463551), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3816773810817,3834236569501)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (168484722029882311/250000000000000000:ℚ) (5584846480701,5589822446742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (733857042165,742998120388)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (216615994280482311/250000000000000000:ℚ) (8092969401658,8095587752674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (519/1000:ℚ) (2506127286349,2522617774579)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (205466528712757311/250000000000000000:ℚ) (7485661050213,7488975980162)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3816773810817,3834236569501), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4395943696425,4413100496191)⟩,⟨powerIntervalFromScaled (105834239206035241/250000000000000000:ℚ) (2811368014699,2816827189776), powerIntervalFromScaled (301825043362499861/500000000000000000:ℚ) (4746760278099,4752170665522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (733857042165,742998120388), powerIntervalFromScaled (232871063/642436800:ℚ) (1175145369297,1187131263467)⟩,⟨powerIntervalFromScaled (186483470024135241/250000000000000000:ℚ) (6487560847075,6491853900617), powerIntervalFromScaled (455970881795099861/500000000000000000:ℚ) (8727780633741,8729596483575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2506127286349,2522617774579), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3302315775220,3319701844426)⟩,⟨powerIntervalFromScaled (133169205500160241/250000000000000000:ℚ) (3946466919120,3952080576639), powerIntervalFromScaled (367357369585899861/500000000000000000:ℚ) (6344038023210,6348453224921)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4395943696425,4413100496191), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4701702788548,4718548956662)⟩,⟨powerIntervalFromScaled (512069368512632831/1000000000000000000:ℚ) (3723179195868,3728807245568), powerIntervalFromScaled (295597871186730749/500000000000000000:ℚ) (4602903984395,4608367218758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1175145369297,1187131263467), powerIntervalFromScaled (2561581693/6424368000:ℚ) (1436911958835,1450184908376)⟩,⟨powerIntervalFromScaled (838905773341232831/1000000000000000000:ℚ) (7715891777010,7718951172668), powerIntervalFromScaled (456637787543130749/500000000000000000:ℚ) (8746631214978,8748422130584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3302315775220,3319701844426), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3743877354654,3761350334245)⟩,⟨powerIntervalFromScaled (607789230754332831/1000000000000000000:ℚ) (4794885480548,4800276691266), powerIntervalFromScaled (350279267246980749/500000000000000000:ℚ) (5913526357372,5918277735085)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4701702788548,4718548956662), powerIntervalFromScaled (2316775433/3212184000:ℚ) (5018295572775,5034720918434)⟩,⟨powerIntervalFromScaled (526184347963067579/1000000000000000000:ℚ) (3875667053915,3881287419475), powerIntervalFromScaled (149251873145462333/250000000000000000:ℚ) (4669855982510,4675295463387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/6424368000:ℚ) (1436911958835,1450184908376), powerIntervalFromScaled (232871063/535364000:ℚ) (1726489823145,1740922182891)⟩,⟨powerIntervalFromScaled (855564221517367579/1000000000000000000:ℚ) (7943135205486,7945932092238), powerIntervalFromScaled (230871643888287333/250000000000000000:ℚ) (8891375693719,8892973094601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3743877354654,3761350334245), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4214675068297,4231968899026)⟩,⟨powerIntervalFromScaled (606459549903867579/1000000000000000000:ℚ) (4779408412676,4784805871504), powerIntervalFromScaled (173197508992812333/250000000000000000:ℚ) (5816981042814,5821801356879)⟩⟩]))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (7/32:ℚ) (404846519697,411046476297)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (5018295572775,5034720918434), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5180666161280,5196838614979)⟩,⟨powerIntervalFromScaled (273324595353335161/500000000000000000:ℚ) (4100228829829,4105821277260), powerIntervalFromScaled (580206305542789007/1000000000000000000:ℚ) (4477160421177,4482664227233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1726489823145,1740922182891), powerIntervalFromScaled (232871063/513949440:ℚ) (1881792446803,1896748589302)⟩,⟨powerIntervalFromScaled (438329096637185161/500000000000000000:ℚ) (8233919705101,8236366237787), powerIntervalFromScaled (909386880505789007/1000000000000000000:ℚ) (8691709464964,8693572853815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4214675068297,4231968899026), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4461094441081,4478193264507)⟩,⟨powerIntervalFromScaled (309256862876935161/500000000000000000:ℚ) (4920303422266,4925641206923), powerIntervalFromScaled (660568355990589007/1000000000000000000:ℚ) (5422060013697,5427136372998)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (404846519697,411046476297), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5180666161280,5196838614979), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5345758921783,5361649556107)⟩,⟨powerIntervalFromScaled (545171744303763607/1000000000000000000:ℚ) (4083880483639,4089475610835), powerIntervalFromScaled (576645528174469033/1000000000000000000:ℚ) (4436658866997,4442174598993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/513949440:ℚ) (1881792446803,1896748589302), powerIntervalFromScaled (3027323819/6424368000:ℚ) (2044146732130,2059585294349)⟩,⟨powerIntervalFromScaled (875378170479563607/1000000000000000000:ℚ) (8216178407197,8218646770509), powerIntervalFromScaled (906532899622169033/1000000000000000000:ℚ) (8651472505185,8653388653524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4461094441081,4478193264507), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4714890097466,4731720705123)⟩,⟨powerIntervalFromScaled (608164629402163607/1000000000000000000:ℚ) (4799257923951,4804647355666), powerIntervalFromScaled (648602700194369033/1000000000000000000:ℚ) (5277701517682,5282860664380)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (5/32:ℚ) (199049116787,202778569330)⟩ ![
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5345758921783,5361649556107), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5513578309902,5529157749039)⟩,⟨powerIntervalFromScaled (541239681452533071/1000000000000000000:ℚ) (4040473945414,4046075701168), powerIntervalFromScaled (570667537970746797/1000000000000000000:ℚ) (4368930678132,4374465087914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (2044146732130,2059585294349), powerIntervalFromScaled (2095839567/4282912000:ℚ) (2213583174655,2229459853289)⟩,⟨powerIntervalFromScaled (871209471027533071/1000000000000000000:ℚ) (8158485288218,8161024237719), powerIntervalFromScaled (900828756936046797/1000000000000000000:ℚ) (8571233156547,8573253661945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4714890097466,4731720705123), powerIntervalFromScaled (9230075677/12848736000:ℚ) (4976083347824,4992570399171)⟩,⟨powerIntervalFromScaled (594898416439333071/1000000000000000000:ℚ) (4645523148922,4650971433503), powerIntervalFromScaled (633754420402446797/1000000000000000000:ℚ) (5100322863585,5105575454444)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (199049116787,202778569330), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5513578309902,5529157749039), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5684128723112,5699367148121)⟩,⟨powerIntervalFromScaled (53488614870312523/100000000000000000:ℚ) (3970653549144,3976264468344), powerIntervalFromScaled (112462938372731027/200000000000000000:ℚ) (4274861185032,4280418869065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/4282912000:ℚ) (2213583174655,2229459853289), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2390131242858,2406398883098)⟩,⟨powerIntervalFromScaled (86418297520542523/100000000000000000:ℚ) (8061538777071,8064194933151), powerIntervalFromScaled (178462841077671027/200000000000000000:ℚ) (8451909882357,8454083452073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/12848736000:ℚ) (4976083347824,4992570399171), powerIntervalFromScaled (157715779/214145600:ℚ) (5244695017064,5260761083203)⟩,⟨powerIntervalFromScaled (57874675519492523/100000000000000000:ℚ) (4460544616423,4466053383139), powerIntervalFromScaled (123212837614291027/200000000000000000:ℚ) (4891565254515,4896915717205)⟩⟩]))

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (3/32:ℚ) (67742215049,69364886574)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5684128723112,5699367148121), powerIntervalFromScaled (19943365039/25697472000:ℚ) (5857414502328,5872281656271)⟩,⟨powerIntervalFromScaled (131537455058628823/250000000000000000:ℚ) (3875291638450,3880912034342), powerIntervalFromScaled (551637905839939319/1000000000000000000:ℚ) (4155585713057,4161168349017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2390131242858,2406398883098), powerIntervalFromScaled (6753260827/12848736000:ℚ) (2573819448967,2590428127487)⟩,⟨powerIntervalFromScaled (213583793278228823/250000000000000000:ℚ) (7926296755111,7929113437535), powerIntervalFromScaled (881037653865339319/1000000000000000000:ℚ) (8294712927269,8297084212113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5244695017064,5260761083203), powerIntervalFromScaled (9695817803/12848736000:ℚ) (5520745467536,5536311072970)⟩,⟨powerIntervalFromScaled (139936719641153823/250000000000000000:ℚ) (4246075564098,4251639741098), powerIntervalFromScaled (595581276444739319/1000000000000000000:ℚ) (4653396951921,4658842408999)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (67742215049,69364886574), powerIntervalFromScaled (1/16:ℚ) (28794320649,29603839191)⟩ ![
    ⟨⟨powerIntervalFromScaled (19943365039/25697472000:ℚ) (5857414502328,5872281656271), powerIntervalFromScaled (10112598677/12848736000:ℚ) (6033439933436,6047905126378)⟩,⟨powerIntervalFromScaled (257538639234068297/500000000000000000:ℚ) (3755508676041,3761135881204), powerIntervalFromScaled (538701443021932919/1000000000000000000:ℚ) (4012533591849,4018139237732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/12848736000:ℚ) (2573819448967,2590428127487), powerIntervalFromScaled (232871063/428291200:ℚ) (2764675412557,2781572515275)⟩,⟨powerIntervalFromScaled (420855269789218297/500000000000000000:ℚ) (7754003395350,7757019470148), powerIntervalFromScaled (867060948358032919/1000000000000000000:ℚ) (8101201762904,8103810181122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/12848736000:ℚ) (5520745467536,5536311072970), powerIntervalFromScaled (4964344433/6424368000:ℚ) (5804254620316,5819238282896)⟩,⟨powerIntervalFromScaled (268971981408168297/500000000000000000:ℚ) (4004207546503,4009814294197), powerIntervalFromScaled (572368346501132919/1000000000000000000:ℚ) (4388165923128,4393695190382)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (28794320649,29603839191), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (6033439933436,6047905126378), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (483622192477970121/1000000000000000000:ℚ) (3421929745857,3427544514726), powerIntervalFromScaled (262173003328312769/500000000000000000:ℚ) (3855695334930,3861317236764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/428291200:ℚ) (2764675412557,2781572515275), powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581)⟩,⟨powerIntervalFromScaled (805821337400170121/1000000000000000000:ℚ) (7270939898485,7274483408205), powerIntervalFromScaled (425611229372262769/500000000000000000:ℚ) (7883702937845,7886569450436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/6424368000:ℚ) (5804254620316,5819238282896), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (483622192477970121/1000000000000000000:ℚ) (3421929745857,3427544514726), powerIntervalFromScaled (273632268984312769/500000000000000000:ℚ) (4107044026873,4112635327731)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7147358641316,7158743931151)⟩,⟨powerIntervalFromScaled (4118156068849/10000000000000:ℚ) (2699155746379,2704565438914), powerIntervalFromScaled (125657337824596177/250000000000000000:ℚ) (3622304165540,3627932074445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581), powerIntervalFromScaled (698613189/1070728000:ℚ) (4061781707001,4079162468539)⟩,⟨powerIntervalFromScaled (7197737531461/10000000000000:ℚ) (6154518817853,6159087695724), powerIntervalFromScaled (206300579388246177/250000000000000000:ℚ) (7530560721194,7533826655330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7663006996442,7672680129830)⟩,⟨powerIntervalFromScaled (360421987017/1000000000000:ℚ) (2217017020953,2222128797534), powerIntervalFromScaled (125657337824596177/250000000000000000:ℚ) (3622304165540,3627932074445)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7147358641316,7158743931151), powerIntervalFromScaled (11239927937/12848736000:ℚ) (7540768100782,7550862363263)⟩,⟨powerIntervalFromScaled (77324248163968973/200000000000000000:ℚ) (2458980564746,2464259961933), powerIntervalFromScaled (446488679511966929/1000000000000000000:ℚ) (3041259821502,3046799261487)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (4061781707001,4079162468539), powerIntervalFromScaled (4424550197/6424368000:ℚ) (4552623036159,4569632814275)⟩,⟨powerIntervalFromScaled (136948839143728973/200000000000000000:ℚ) (5717531037704,5722419802001), powerIntervalFromScaled (755046372943466929/1000000000000000000:ℚ) (6604893638291,6609083224955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7663006996442,7672680129830), powerIntervalFromScaled (1179165737/1284873600:ℚ) (8343100596755,8350266488050)⟩,⟨powerIntervalFromScaled (61336165668228973/200000000000000000:ℚ) (1746834209278,1751500024806), powerIntervalFromScaled (394923843999366929/1000000000000000000:ℚ) (2537329438407,2542655121750)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (11239927937/12848736000:ℚ) (7540768100782,7550862363263), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7945281403280,7953947117739)⟩,⟨powerIntervalFromScaled (365273143923630967/1000000000000000000:ℚ) (2261207812183,2266353094622), powerIntervalFromScaled (217485068858614839/500000000000000000:ℚ) (2926154625610,2931657331048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/6424368000:ℚ) (4552623036159,4569632814275), powerIntervalFromScaled (232871063/321218400:ℚ) (5073000258176,5089343138917)⟩,⟨powerIntervalFromScaled (651733541805830967/1000000000000000000:ℚ) (5315351779202,5320489909025), powerIntervalFromScaled (366892322089764839/500000000000000000:ℚ) (6332186183199,6336611251492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1179165737/1284873600:ℚ) (8343100596755,8350266488050), powerIntervalFromScaled (510724979/535364000:ℚ) (9053677970485,9057944674380)⟩,⟨powerIntervalFromScaled (254873388259530967/1000000000000000000:ℚ) (1329296526140,1333403812895), powerIntervalFromScaled (177368444059964839/500000000000000000:ℚ) (2165589032484,2170660117097)⟩⟩]))

private theorem secondRLLChecked : secondRLL.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7945281403280,7953947117739), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8360928841354,8368025388848)⟩,⟨powerIntervalFromScaled (87849922419637667/250000000000000000:ℚ) (2135582303690,2140628785282), powerIntervalFromScaled (431195419865532421/1000000000000000000:ℚ) (2888746574570,2894235863651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (5073000258176,5089343138917), powerIntervalFromScaled (1630097441/2141456000:ℚ) (5623080558847,5638443868853)⟩,⟨powerIntervalFromScaled (156089460419512667/250000000000000000:ℚ) (4989085942935,4994392344897), powerIntervalFromScaled (718423534375932421/1000000000000000000:ℚ) (6137483487597,6142065746304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9053677970485,9057944674380), powerIntervalFromScaled (6361570811/6424368000:ℚ) (9794869319061,9795831509523)⟩,⟨powerIntervalFromScaled (52154769402762667/250000000000000000:ℚ) (989092452671,992597068247), powerIntervalFromScaled (320355763145032421/1000000000000000000:ℚ) (1863028358688,1867820628384)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8360928841354,8368025388848), powerIntervalFromScaled (355453673/377904000:ℚ) (8787740054988,8793123778532)⟩,⟨powerIntervalFromScaled (172638755065419251/500000000000000000:ℚ) (2080886678384,2085886647916), powerIntervalFromScaled (435362851685767169/1000000000000000000:ℚ) (2930055391722,2935559453896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/2141456000:ℚ) (5623080558847,5638443868853), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6203023837386,6217078802268)⟩,⟨powerIntervalFromScaled (301441003878619251/500000000000000000:ℚ) (4737847180022,4743261037482), powerIntervalFromScaled (709147679936467169/1000000000000000000:ℚ) (6020865394343,6025537303367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6361570811/6424368000:ℚ) (9794869319061,9795831509523), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10564039883665,10566800511069)⟩,⟨powerIntervalFromScaled (83954918438569251/500000000000000000:ℚ) (717901362654,720798122408), powerIntervalFromScaled (291968803915067169/1000000000000000000:ℚ) (1624556277214,1629076217922)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8787740054988,8793123778532), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9225744060753,9229268322998)⟩,⟨powerIntervalFromScaled (173562849946750139/500000000000000000:ℚ) (2097350161574,2102364360138), powerIntervalFromScaled (8952738844621597/20000000000000000:ℚ) (3052812760088,3058355514906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6203023837386,6217078802268), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6812983349708,6825385697265)⟩,⟨powerIntervalFromScaled (293756981233400139/500000000000000000:ℚ) (4560651164787,4566128625095), powerIntervalFromScaled (14122171279825597/20000000000000000:ℚ) (5982814208452,5987514625954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10564039883665,10566800511069), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11362679025696,11369593377499)⟩,⟨powerIntervalFromScaled (66546597221700139/500000000000000000:ℚ) (509433154060,511757049951), powerIntervalFromScaled (5400139187267597/20000000000000000:ℚ) (1447441861387,1451725204372)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822)⟩ ![
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9225744060753,9229268322998), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9448952264631,9451490891037)⟩,⟨powerIntervalFromScaled (379625846727430453/1000000000000000000:ℚ) (2393585796567,2398823641264), powerIntervalFromScaled (217409231256381559/500000000000000000:ℚ) (2924648508449,2930150687914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6812983349708,6825385697265), powerIntervalFromScaled (10944939961/12848736000:ℚ) (7129265408835,7140707655523)⟩,⟨powerIntervalFromScaled (610704170278830453/1000000000000000000:ℚ) (4828870882398,4834248105632), powerIntervalFromScaled (338047266808631559/500000000000000000:ℚ) (5611236572234,5616195574511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11362679025696,11369593377499), powerIntervalFromScaled (13887496937/12848736000:ℚ) (11773443327620,11782599972677)⟩,⟨powerIntervalFromScaled (146514938563430453/1000000000000000000:ℚ) (587060439760,589610590581), powerIntervalFromScaled (110562483009231559/500000000000000000:ℚ) (1077855472738,1081532489435)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9448952264631,9451490891037), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9674969279015,9676484517537)⟩,⟨powerIntervalFromScaled (388010567899930961/1000000000000000000:ℚ) (2472035883372,2477323255163), powerIntervalFromScaled (111459441773414759/250000000000000000:ℚ) (3034717118331,3040254651296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10944939961/12848736000:ℚ) (7129265408835,7140707655523), powerIntervalFromScaled (232871063/267682000:ℚ) (7453106268706,7463496783846)⟩,⟨powerIntervalFromScaled (609309341269030961/1000000000000000000:ℚ) (4812598851917,4817982818052), powerIntervalFromScaled (169451613168314759/250000000000000000:ℚ) (5632222994658,5637168371289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13887496937/12848736000:ℚ) (11773443327620,11782599972677), powerIntervalFromScaled (882523/803046:ℚ) (12191854745236,12203365977318)⟩,⟨powerIntervalFromScaled (135322421921830961/1000000000000000000:ℚ) (522079108970,524441032000), powerIntervalFromScaled (53347165198689759/250000000000000000:ℚ) (1022654933360,1026226114333)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9674969279015,9676484517537), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9903798567464,9904252308693)⟩,⟨powerIntervalFromScaled (99622698002192689/250000000000000000:ℚ) (2571232127931,2576576685961), powerIntervalFromScaled (114737418262117481/250000000000000000:ℚ) (3167384666555,3172956715672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7453106268706,7463496783846), powerIntervalFromScaled (11410682087/12848736000:ℚ) (7784523455996,7793768820783)⟩,⟨powerIntervalFromScaled (152384785199942689/250000000000000000:ℚ) (4815278466653,4820661328168), powerIntervalFromScaled (170283993519842481/250000000000000000:ℚ) (5673111907178,5678030393523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12191854745236,12203365977318), powerIntervalFromScaled (4784413021/4282912000:ℚ) (12617926006314,12631905598734)⟩,⟨powerIntervalFromScaled (31431365751167689/250000000000000000:ℚ) (468357165739,470554157668), powerIntervalFromScaled (51815281606592481/250000000000000000:ℚ) (979603133448,983088614753)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9903798567464,9904252308693), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10134797339712,10135443559369)⟩,⟨powerIntervalFromScaled (411018505933711297/1000000000000000000:ℚ) (2691447055853,2696853090457), powerIntervalFromScaled (59271034359154369/125000000000000000:ℚ) (3323645019837,3329246848135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11410682087/12848736000:ℚ) (7784523455996,7793768820783), powerIntervalFromScaled (232871063/256974720:ℚ) (8123534175328,8131539212461)⟩,⟨powerIntervalFromScaled (611408940624511297/1000000000000000000:ℚ) (4837099445783,4842473227298), powerIntervalFromScaled (85761973252504369/125000000000000000:ℚ) (5734198582192,5739076057527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4784413021/4282912000:ℚ) (12617926006314,12631905598734), powerIntervalFromScaled (429003239/377904000:ℚ) (13051669651080,13068232837200)⟩,⟨powerIntervalFromScaled (117739578150611297/1000000000000000000:ℚ) (425113216001,427170618701), powerIntervalFromScaled (25344441373529369/125000000000000000:ℚ) (948330492571,951751911443)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780)⟩ ![
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10134797339712,10135443559369), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10368122655461,10369907650644)⟩,⟨powerIntervalFromScaled (212812385354774981/500000000000000000:ℚ) (2833825056053,2839293302480), powerIntervalFromScaled (24578577320425691/50000000000000000:ℚ) (3505284544842,3510906900668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8123534175328,8131539212461), powerIntervalFromScaled (232871063/251936000:ℚ) (8470155321580,8476823123829)⟩,⟨powerIntervalFromScaled (307466611695524981/500000000000000000:ℚ) (4878315025046,4883671246350), powerIntervalFromScaled (34634893142345691/50000000000000000:ℚ) (5815838614481,5820659729699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13051669651080,13068232837200), powerIntervalFromScaled (14818981189/12848736000:ℚ) (13493098037949,13512361492257)⟩,⟨powerIntervalFromScaled (55689693274124981/500000000000000000:ℚ) (391653809945,393598606489), powerIntervalFromScaled (9994215763585691/50000000000000000:ℚ) (928573319403,931953454268)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780), powerIntervalFromScaled (39/64:ℚ) (3516467239286,3533928263758)⟩ ![
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10368122655461,10369907650644), powerIntervalFromScaled (52569184253/51394944000:ℚ) (10485828863485,10488197910791)⟩,⟨powerIntervalFromScaled (227134717531056233/500000000000000000:ℚ) (3119819564729,3125380234955), powerIntervalFromScaled (244697645414812951/500000000000000000:ℚ) (3482400622772,3488021200589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/251936000:ℚ) (8470155321580,8476823123829), powerIntervalFromScaled (23985719489/25697472000:ℚ) (8646325002625,8652287314178)⟩,⟨powerIntervalFromScaled (318930247361706233/500000000000000000:ℚ) (5149178485827,5154406266170), powerIntervalFromScaled (339596012108862951/500000000000000000:ℚ) (5649227215926,5654161464756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14818981189/12848736000:ℚ) (13493098037949,13512361492257), powerIntervalFromScaled (29870833441/25697472000:ℚ) (13716697823319,13737355609960)⟩,⟨powerIntervalFromScaled (64676832572606233/500000000000000000:ℚ) (488445635420,490705352163), powerIntervalFromScaled (88448876290412951/500000000000000000:ℚ) (775344742844,778381682213)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3516467239286,3533928263758), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (52569184253/51394944000:ℚ) (10485828863485,10488197910791), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10604231271081,10607194204435)⟩,⟨powerIntervalFromScaled (231759536831771467/500000000000000000:ℚ) (3214046724621,3219628875093), powerIntervalFromScaled (249693093332239663/500000000000000000:ℚ) (3587854897705,3593481780654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23985719489/25697472000:ℚ) (8646325002625,8652287314178), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8824403491496,8829635449249)⟩,⟨powerIntervalFromScaled (320637474591071467/500000000000000000:ℚ) (5189919197659,5195125746612), powerIntervalFromScaled (341668286375239663/500000000000000000:ℚ) (5700189155940,5705089587126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29870833441/25697472000:ℚ) (13716697823319,13737355609960), powerIntervalFromScaled (1254321021/1070728000:ℚ) (13942223349010,13964305168724)⟩,⟨powerIntervalFromScaled (63903988617321467/500000000000000000:ℚ) (479854278830,482087327847), powerIntervalFromScaled (88149645340539663/500000000000000000:ℚ) (771475720254,774503428474)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (41/64:ℚ) (3907816772519,3925257515074)⟩ ![
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10604231271081,10607194204435), powerIntervalFromScaled (3125461699/3023232000:ℚ) (10723330250597,10726896946956)⟩,⟨powerIntervalFromScaled (236654343105484743/500000000000000000:ℚ) (3314754489583,3320354930077), powerIntervalFromScaled (254957118804639953/500000000000000000:ℚ) (3700071030570,3705699421125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8824403491496,8829635449249), powerIntervalFromScaled (1630097441/1713164800:ℚ) (9004392817998,9008869350199)⟩,⟨powerIntervalFromScaled (322555722943334743/500000000000000000:ℚ) (5235819028849,5241001072583), powerIntervalFromScaled (343948507783889953/500000000000000000:ℚ) (5756435300688,5761297599840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (13942223349010,13964305168724), powerIntervalFromScaled (30336575567/25697472000:ℚ) (14169676111092,14193211839667)⟩,⟨powerIntervalFromScaled (63338598469934743/500000000000000000:ℚ) (473600323228,475813811730), powerIntervalFromScaled (88057514908189953/500000000000000000:ℚ) (770285741808,773310604871)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3907816772519,3925257515074), powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182)⟩ ![
    ⟨⟨powerIntervalFromScaled (3125461699/3023232000:ℚ) (10723330250597,10726896946956), powerIntervalFromScaled (26707340599/25697472000:ℚ) (10843126172600,10847306551768)⟩,⟨powerIntervalFromScaled (483639934443395111/1000000000000000000:ℚ) (3422115061802,3427729850954), powerIntervalFromScaled (260490453351971979/500000000000000000:ℚ) (3819223278980,3824847577644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1713164800:ℚ) (9004392817998,9008869350199), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9186294994642,9189990822491)⟩,⟨powerIntervalFromScaled (649371507371095111/1000000000000000000:ℚ) (5286938889497,5292092917652), powerIntervalFromScaled (346437324981921979/500000000000000000:ℚ) (5818029844150,5822849422417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30336575567/25697472000:ℚ) (14169676111092,14193211839667), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14399057595250,14424077282444)⟩,⟨powerIntervalFromScaled (125962861375795111/1000000000000000000:ℚ) (469663243999,471864353629), powerIntervalFromScaled (88173160327221979/500000000000000000:ℚ) (771779540291,774807974472)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182), powerIntervalFromScaled (43/64:ℚ) (4320944580369,4338162454595)⟩ ![
    ⟨⟨powerIntervalFromScaled (26707340599/25697472000:ℚ) (10843126172600,10847306551768), powerIntervalFromScaled (53696513513/51394944000:ℚ) (10963619405890,10968423430336)⟩,⟨powerIntervalFromScaled (98902888561452487/200000000000000000:ℚ) (3536306693520,3541931095241), powerIntervalFromScaled (106517524916444711/200000000000000000:ℚ) (3945491430887,3951105194102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9186294994642,9189990822491), powerIntervalFromScaled (24917203741/25697472000:ℚ) (9370112016951,9373001656178)⟩,⟨powerIntervalFromScaled (130811324044612487/200000000000000000:ℚ) (5343343938489,5348466178454), powerIntervalFromScaled (139654148475604711/200000000000000000:ℚ) (5885040908916,5889812878332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14399057595250,14424077282444), powerIntervalFromScaled (10267439231/8565824000:ℚ) (14630369276942,14656903145409)⟩,⟨powerIntervalFromScaled (25133294259992487/200000000000000000:ℚ) (468032797184,470228765604), powerIntervalFromScaled (35398896463444711/200000000000000000:ℚ) (775970681059,779009111079)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4320944580369,4338162454595), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (53696513513/51394944000:ℚ) (10963619405890,10968423430336), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11084810317521,11090247992200)⟩,⟨powerIntervalFromScaled (505933800163631761/1000000000000000000:ℚ) (3657513434135,3663141874073), powerIntervalFromScaled (272367895464261233/500000000000000000:ℚ) (4079060568174,4084656466358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24917203741/25697472000:ℚ) (9370112016951,9373001656178), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9555845863761,9557903626177)⟩,⟨powerIntervalFromScaled (659168236765931761/1000000000000000000:ℚ) (5405103574157,5410189965160), powerIntervalFromScaled (352043264911211233/500000000000000000:ℚ) (5957540523461,5962259672169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10267439231/8565824000:ℚ) (14630369276942,14656903145409), powerIntervalFromScaled (7758797189/6424368000:ℚ) (14863612621547,14891691065777)⟩,⟨powerIntervalFromScaled (125789492805931761/1000000000000000000:ℚ) (468709318528,470907421246), powerIntervalFromScaled (89030401911661233/500000000000000000:ℚ) (782881635303,785936472218)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (45/64:ℚ) (4755965099134,4772746123403)⟩ ![
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11084810317521,11090247992200), powerIntervalFromScaled (54260178143/51394944000:ℚ) (11206699272818,11212780644988)⟩,⟨powerIntervalFromScaled (517899561380983653/1000000000000000000:ℚ) (3785924878886,3791550900974), powerIntervalFromScaled (557426775837932907/1000000000000000000:ℚ) (4220120833174,4225690608930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9555845863761,9557903626177), powerIntervalFromScaled (25382945867/25697472000:ℚ) (9743498497517,9744698492539)⟩,⟨powerIntervalFromScaled (664707776625883653/1000000000000000000:ℚ) (5472291415489,5477337582530), powerIntervalFromScaled (710323221213932907/1000000000000000000:ℚ) (6035604591926,6040265359299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (14863612621547,14891691065777), powerIntervalFromScaled (31268059819/25697472000:ℚ) (15098789084503,15128442669783)⟩,⟨powerIntervalFromScaled (126333358901483653/1000000000000000000:ℚ) (471703927474,473911459664), powerIntervalFromScaled (179546545435332907/1000000000000000000:ℚ) (792543793757,795621412499)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4755965099134,4772746123403), powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273)⟩ ![
    ⟨⟨powerIntervalFromScaled (54260178143/51394944000:ℚ) (11206699272818,11212780644988), powerIntervalFromScaled (27271005229/25697472000:ℚ) (11329286635390,11336021794440)⟩,⟨powerIntervalFromScaled (265206624410121023/500000000000000000:ℚ) (3921735920665,3927352143819), powerIntervalFromScaled (570661921087020937/1000000000000000000:ℚ) (4368867199318,4374401625857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25382945867/25697472000:ℚ) (9743498497517,9744698492539), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9933071864558,9933388000707)⟩,⟨powerIntervalFromScaled (335338314096771023/500000000000000000:ℚ) (5544985274496,5549986502123), powerIntervalFromScaled (716981998617120937/1000000000000000000:ℚ) (6119312856933,6123909308607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31268059819/25697472000:ℚ) (15098789084503,15128442669783), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15335900111454,15367159572840)⟩,⟨powerIntervalFromScaled (63649735490121023/500000000000000000:ℚ) (477038631751,479262889829), powerIntervalFromScaled (181452939918520937/1000000000000000000:ℚ) (804997422080,808104138524)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273), powerIntervalFromScaled (93/128:ℚ) (5096663789109,5112970131409)⟩ ![
    ⟨⟨powerIntervalFromScaled (27271005229/25697472000:ℚ) (11329286635390,11336021794440), powerIntervalFromScaled (109365853231/102789888000:ℚ) (11390842332570,11397908181697)⟩,⟨powerIntervalFromScaled (68710339999652271/125000000000000000:ℚ) (4133861617293,4139448238851), powerIntervalFromScaled (571345865209861521/1000000000000000000:ℚ) (4376598932479,4382131307642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9933071864558,9933388000707), powerIntervalFromScaled (3027323819/3023232000:ℚ) (10028443786986,10028579426960)⟩,⟨powerIntervalFromScaled (85826949433864771/125000000000000000:ℚ) (5740612935419,5745486046565), powerIntervalFromScaled (710967342293061521/1000000000000000000:ℚ) (6043685653577,6048340288969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15335900111454,15367159572840), powerIntervalFromScaled (63234732827/51394944000:ℚ) (15455181535547,15487255513407)⟩,⟨powerIntervalFromScaled (17593498353277271/125000000000000000:ℚ) (553271721576,555725457446), powerIntervalFromScaled (170684517603461521/1000000000000000000:ℚ) (735482401986,738422787971)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5096663789109,5112970131409), powerIntervalFromScaled (47/64:ℚ) (5212988119207,5229107333251)⟩ ![
    ⟨⟨powerIntervalFromScaled (109365853231/102789888000:ℚ) (11390842332570,11397908181697), powerIntervalFromScaled (54823842773/51394944000:ℚ) (11452572767155,11459971844426)⟩,⟨powerIntervalFromScaled (556438494391432821/1000000000000000000:ℚ) (4209080639853,4214652723237), powerIntervalFromScaled (578286971606382019/1000000000000000000:ℚ) (4455314480019,4460824788638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3023232000:ℚ) (10028443786986,10028579426960), powerIntervalFromScaled (8616229331/8565824000:ℚ) (10123973881771,10124567895399)⟩,⟨powerIntervalFromScaled (689978889294132821/1000000000000000000:ℚ) (5782171217953,5787015788976), powerIntervalFromScaled (714526826164782019/1000000000000000000:ℚ) (6088405322288,6093025726178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63234732827/51394944000:ℚ) (15455181535547,15487255513407), powerIntervalFromScaled (6346760389/5139494400:ℚ) (15574947138387,15607843379687)⟩,⟨powerIntervalFromScaled (141651340865332821/1000000000000000000:ℚ) (558521719022,560990638442), powerIntervalFromScaled (171853051308682019/1000000000000000000:ℚ) (742927463616,745886129015)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5212988119207,5229107333251), powerIntervalFromScaled (95/128:ℚ) (5330694220264,5346611582137)⟩ ![
    ⟨⟨powerIntervalFromScaled (54823842773/51394944000:ℚ) (11452572767155,11459971844426), powerIntervalFromScaled (109929517861/102789888000:ℚ) (11514477984123,11522212832821)⟩,⟨powerIntervalFromScaled (563332173932754183/1000000000000000000:ℚ) (4286284673667,4291839698758), powerIntervalFromScaled (585364764790507353/1000000000000000000:ℚ) (4536044726519,4541530196175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8616229331/8565824000:ℚ) (10123973881771,10124567895399), powerIntervalFromScaled (51930247049/51394944000:ℚ) (10219978499242,10221037508764)⟩,⟨powerIntervalFromScaled (693449706338454183/1000000000000000000:ℚ) (5825159357608,5829973926439), powerIntervalFromScaled (718224653328907353/1000000000000000000:ℚ) (6134975548676,6139559771213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6346760389/5139494400:ℚ) (15574947138387,15607843379687), powerIntervalFromScaled (21233491651/17131648000:ℚ) (15695197097984,15728923370632)⟩,⟨powerIntervalFromScaled (142661120151654183/1000000000000000000:ℚ) (564409122757,566894979207), powerIntervalFromScaled (173127327667307353/1000000000000000000:ℚ) (751073760893,754052296441)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5330694220264,5346611582137), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (109929517861/102789888000:ℚ) (11514477984123,11522212832821), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11576558028348,11584631196961)⟩,⟨powerIntervalFromScaled (71295492103606377/125000000000000000:ℚ) (4365499977958,4371035291349), powerIntervalFromScaled (592579403487866889/1000000000000000000:ℚ) (4618815611667,4624273334864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51930247049/51394944000:ℚ) (10219978499242,10221037508764), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10316457852719,10317988504985)⟩,⟨powerIntervalFromScaled (87128525753306377/125000000000000000:ℚ) (5869588611954,5874371663545), powerIntervalFromScaled (722029351975966889/1000000000000000000:ℚ) (6183011025558,6187557362610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21233491651/17131648000:ℚ) (15695197097984,15728923370632), powerIntervalFromScaled (1997917063/1606092000:ℚ) (15815931591763,15850495684540)⟩,⟨powerIntervalFromScaled (17972186008868877/125000000000000000:ℚ) (570941111886,573445649579), powerIntervalFromScaled (174507492101766889/1000000000000000000:ℚ) (759929250969,762929232945)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (97/128:ℚ) (5570258157805,5585726997051)⟩ ![
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11576558028348,11584631196961), powerIntervalFromScaled (110493182491/102789888000:ℚ) (11638812944598,11647226986812)⟩,⟨powerIntervalFromScaled (57753395957242423/100000000000000000:ℚ) (4446753084234,4452265896591), powerIntervalFromScaled (599931044895644219/1000000000000000000:ℚ) (4703653329872,4709080261491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10316457852719,10317988504985), powerIntervalFromScaled (698613189/685265920:ℚ) (10413412154658,10415421121043)⟩,⟨powerIntervalFromScaled (70071454614932423/100000000000000000:ℚ) (5915470484135,5920220448815), powerIntervalFromScaled (725941062458544219/1000000000000000000:ℚ) (6232523380919,6237030071079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (15815931591763,15850495684540), powerIntervalFromScaled (64166217079/51394944000:ℚ) (15937150796567,15972560519069)⟩,⟨powerIntervalFromScaled (14500060634672423/100000000000000000:ℚ) (578125482787,580650435247), powerIntervalFromScaled (175993688554144219/1000000000000000000:ℚ) (769502429252,772525417932)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5570258157805,5585726997051), powerIntervalFromScaled (49/64:ℚ) (5692119168337,5707341017231)⟩ ![
    ⟨⟨powerIntervalFromScaled (110493182491/102789888000:ℚ) (11638812944598,11647226986812), powerIntervalFromScaled (55387507403/51394944000:ℚ) (11701242777542,11710000252225)⟩,⟨powerIntervalFromScaled (116968483395002409/200000000000000000:ℚ) (4530070789536,4535558172963), powerIntervalFromScaled (607419844712322639/1000000000000000000:ℚ) (4790584323867,4795977278637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/685265920:ℚ) (10413412154658,10415421121043), powerIntervalFromScaled (26314430119/25697472000:ℚ) (10510841616667,10513335592980)⟩,⟨powerIntervalFromScaled (140901776579902409/200000000000000000:ℚ) (5962816721009,5967531972848), powerIntervalFromScaled (729959923706322639/1000000000000000000:ℚ) (6283524474155,6287989697138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64166217079/51394944000:ℚ) (15937150796567,15972560519069), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16058854888658,16095118071235)⟩,⟨powerIntervalFromScaled (29266127014802409/200000000000000000:ℚ) (585970639909,588517728505), powerIntervalFromScaled (177586059515422639/1000000000000000000:ℚ) (779802320911,782849859001)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5692119168337,5707341017231), powerIntervalFromScaled (99/128:ℚ) (5815368298505,5830327793289)⟩ ![
    ⟨⟨powerIntervalFromScaled (55387507403/51394944000:ℚ) (11701242777542,11710000252225), powerIntervalFromScaled (6532755713/6046464000:ℚ) (11763847571743,11772951042939)⟩,⟨powerIntervalFromScaled (592289482200295153/1000000000000000000:ℚ) (4615480149809,4620939035229), powerIntervalFromScaled (615045957167207241/1000000000000000000:ℚ) (4879635278443,4884990928424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26314430119/25697472000:ℚ) (10510841616667,10513335592980), powerIntervalFromScaled (52861731301/51394944000:ℚ) (10608746449506,10611732155906)⟩,⟨powerIntervalFromScaled (708411370903595153/1000000000000000000:ℚ) (6011639311236,6016318166397), powerIntervalFromScaled (734086073254707241/1000000000000000000:ℚ) (6336026394034,6340448269083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16058854888658,16095118071235), powerIntervalFromScaled (12926391841/10278988800:ℚ) (16181044043724,16218168537420)⟩,⟨powerIntervalFromScaled (147767732752195153/1000000000000000000:ℚ) (594485585625,597056518081), powerIntervalFromScaled (179284746055607241/1000000000000000000:ℚ) (790838471777,793912082823)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5815368298505,5830327793289), powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627)⟩ ![
    ⟨⟨powerIntervalFromScaled (6532755713/6046464000:ℚ) (11763847571743,11772951042939), powerIntervalFromScaled (27834669859/25697472000:ℚ) (11826627371664,11836079408581)⟩,⟨powerIntervalFromScaled (119975065359202069/200000000000000000:ℚ) (4703008473404,4708435647945), powerIntervalFromScaled (622809535049317163/1000000000000000000:ℚ) (4970833114318,4976147986387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52861731301/51394944000:ℚ) (10608746449506,10611732155906), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10707126863101,10710611044007)⟩,⟨powerIntervalFromScaled (142484432650682069/200000000000000000:ℚ) (6061950483261,6066591198356), powerIntervalFromScaled (738319647273017163/1000000000000000000:ℚ) (6390041456597,6394418040886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12926391841/10278988800:ℚ) (16181044043724,16218168537420), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16303718436882,16341712113375)⟩,⟨powerIntervalFromScaled (29862411263322069/200000000000000000:ℚ) (603679909253,606276378109), powerIntervalFromScaled (181089887851217163/1000000000000000000:ℚ) (802620938697,805722125462)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627), powerIntervalFromScaled (101/128:ℚ) (6066037108214,6080425178028)⟩ ![
    ⟨⟨powerIntervalFromScaled (27834669859/25697472000:ℚ) (11826627371664,11836079408581), powerIntervalFromScaled (111620511751/102789888000:ℚ) (11889582221667,11899385398664)⟩,⟨powerIntervalFromScaled (151900030181346881/250000000000000000:ℚ) (4792683314705,4798075419103), powerIntervalFromScaled (157677682433659883/250000000000000000:ℚ) (5064204982112,5069475455469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10707126863101,10710611044007), powerIntervalFromScaled (53327473427/51394944000:ℚ) (10805983066545,10809972490553)⟩,⟨powerIntervalFromScaled (179135352884121881/250000000000000000:ℚ) (6113762703238,6118363473681), powerIntervalFromScaled (185665195147734883/250000000000000000:ℚ) (6445582202998,6449911490033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16303718436882,16341712113375), powerIntervalFromScaled (21699233777/17131648000:ℚ) (16426878242684,16465748994222)⟩,⟨powerIntervalFromScaled (37740940292396881/250000000000000000:ℚ) (613563775305,616187456353), powerIntervalFromScaled (45750405803209883/250000000000000000:ℚ) (815160279388,818290522204)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6066037108214,6080425178028), powerIntervalFromScaled (51/64:ℚ) (6193459848544,6207538537893)⟩ ![
    ⟨⟨powerIntervalFromScaled (111620511751/102789888000:ℚ) (11889582221667,11899385398664), powerIntervalFromScaled (55951172033/51394944000:ℚ) (11952712166010,11962869062592)⟩,⟨powerIntervalFromScaled (307732016198492283/500000000000000000:ℚ) (4884532467887,4889885993900), powerIntervalFromScaled (638749691212955717/1000000000000000000:ℚ) (5159778256460,5165000560144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53327473427/51394944000:ℚ) (10805983066545,10809972490553), powerIntervalFromScaled (5356034449/5139494400:ℚ) (10905315268106,10909816727905)⟩,⟨powerIntervalFromScaled (360384632932842283/500000000000000000:ℚ) (6167088672879,6171647631243), powerIntervalFromScaled (747109606725155717/1000000000000000000:ℚ) (6502661397286,6506941315311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21699233777/17131648000:ℚ) (16426878242684,16465748994222), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16550523635115,16590279374463)⟩,⟨powerIntervalFromScaled (76361500604942283/500000000000000000:ℚ) (624147911065,626800461736), powerIntervalFromScaled (185020089111255717/1000000000000000000:ℚ) (828467541860,831628296960)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6193459848544,6207538537893), powerIntervalFromScaled (103/128:ℚ) (6322276830601,6336030156474)⟩ ![
    ⟨⟨powerIntervalFromScaled (55951172033/51394944000:ℚ) (11952712166010,11962869062592), powerIntervalFromScaled (112184176381/102789888000:ℚ) (12016017248855,12026530449657)⟩,⟨powerIntervalFromScaled (9741675448355599/15625000000000000:ℚ) (4978583960820,4983895248648), powerIntervalFromScaled (323463284057208253/500000000000000000:ℚ) (5257580530258,5262750740675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/5139494400:ℚ) (10905315268106,10909816727905), powerIntervalFromScaled (17931071851/17131648000:ℚ) (11005123675239,11010143987521)⟩,⟨powerIntervalFromScaled (11329779295443099/15625000000000000:ℚ) (6221941327249,6226456541611), powerIntervalFromScaled (375833128952408253/500000000000000000:ℚ) (6561292024144,6565520434541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16550523635115,16590279374463), powerIntervalFromScaled (65563443457/51394944000:ℚ) (16674654787605,16715303447982)⟩,⟨powerIntervalFromScaled (4830935276945573/31250000000000000:ℚ) (635443593579,638126651302), powerIntervalFromScaled (93572710601958253/500000000000000000:ℚ) (842554253470,845746951288)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6322276830601,6336030156474), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (112184176381/102789888000:ℚ) (12016017248855,12026530449657), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12079497514261,12090369609039)⟩,⟨powerIntervalFromScaled (631609875006144169/1000000000000000000:ℚ) (5074866049085,5080131284809), powerIntervalFromScaled (6552415077342279/10000000000000000:ℚ) (5357639609026,5362753647490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17931071851/17131648000:ℚ) (11005123675239,11010143987521), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11105408494584,11110954499968)⟩,⟨powerIntervalFromScaled (729551385913244169/1000000000000000000:ℚ) (6278333832472,6282803304772), powerIntervalFromScaled (7563308650958279/10000000000000000:ℚ) (6621487286558,6625661982256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65563443457/51394944000:ℚ) (16674654787605,16715303447982), powerIntervalFromScaled (548302621/428291200:ℚ) (16799271873026,16840821408046)⟩,⟨powerIntervalFromScaled (156564695105444169/1000000000000000000:ℚ) (647462636141,650177816657), powerIntervalFromScaled (1893777538592279/10000000000000000:ℚ) (857432409648,860658453093)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (105/128:ℚ) (6584099495401,6597153539396)⟩ ![
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12079497514261,12090369609039), powerIntervalFromScaled (112747841011/102789888000:ℚ) (12143153006188,12154386589811)⟩,⟨powerIntervalFromScaled (319946067624986829/500000000000000000:ℚ) (5173407210145,5178622423175), powerIntervalFromScaled (165923664014511881/250000000000000000:ℚ) (5459983505415,5465037135702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11105408494584,11110954499968), powerIntervalFromScaled (54258957679/51394944000:ℚ) (11206169931982,11212248494924)⟩,⟨powerIntervalFromScaled (367052972369336829/500000000000000000:ℚ) (6336279583417,6340701247807), powerIntervalFromScaled (190275889506436881/250000000000000000:ℚ) (6683260603477,6687379307352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (16799271873026,16840821408046), powerIntervalFromScaled (66029185583/51394944000:ℚ) (16924375063699,16966833447315)⟩,⟨powerIntervalFromScaled (79323724749786829/500000000000000000:ℚ) (660217374357,662966269999), powerIntervalFromScaled (47929305045386881/250000000000000000:ℚ) (873114462368,876375225078)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6584099495401,6597153539396), powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493)⟩ ![
    ⟨⟨powerIntervalFromScaled (112747841011/102789888000:ℚ) (12143153006188,12154386589811), powerIntervalFromScaled (56514836663/51394944000:ℚ) (12206983768498,12218581440935)⟩,⟨powerIntervalFromScaled (648314171903375369/1000000000000000000:ℚ) (5274236137636,5279397198174), powerIntervalFromScaled (672286157785266117/1000000000000000000:ℚ) (5564640433830,5569629259744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54258957679/51394944000:ℚ) (11206169931982,11212248494924), powerIntervalFromScaled (9081971457/8565824000:ℚ) (11307408192475,11314026201190)⟩,⟨powerIntervalFromScaled (738769695877875369/1000000000000000000:ℚ) (6395792201301,6400163922499), powerIntervalFromScaled (765984465205866117/1000000000000000000:ℚ) (6746625607388,6750685970671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66029185583/51394944000:ℚ) (16924375063699,16966833447315), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17049964531396,17093339757842)⟩,⟨powerIntervalFromScaled (160838340212675369/1000000000000000000:ℚ) (673720651873,676504829811), powerIntervalFromScaled (194163952034166117/1000000000000000000:ℚ) (889613308403,892910132969)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493), powerIntervalFromScaled (107/128:ℚ) (6851516926199,6863805950238)⟩ ![
    ⟨⟨powerIntervalFromScaled (56514836663/51394944000:ℚ) (12206983768498,12218581440935), powerIntervalFromScaled (113311505641/102789888000:ℚ) (12270989844952,12282954211264)⟩,⟨powerIntervalFromScaled (26275045841127533/40000000000000000:ℚ) (5377381735804,5382484352319), powerIntervalFromScaled (340508078176294511/500000000000000000:ℚ) (5671638805186,5676558268144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9081971457/8565824000:ℚ) (11307408192475,11314026201190), powerIntervalFromScaled (10944939961/10278988800:ℚ) (11409123480313,11416287846691)⟩,⟨powerIntervalFromScaled (29741711299419533/40000000000000000:ℚ) (6456885531267,6461205102907), powerIntervalFromScaled (385486856977444511/500000000000000000:ℚ) (6811596141891,6815595742579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17049964531396,17093339757842), powerIntervalFromScaled (22164975903/17131648000:ℚ) (17176040447346,17220340531078)⟩,⟨powerIntervalFromScaled (6525500561871533/40000000000000000:ℚ) (687985805852,690806806297), powerIntervalFromScaled (98359040031394511/500000000000000000:ℚ) (906942277426,910276473599)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6851516926199,6863805950238), powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396)⟩ ![
    ⟨⟨powerIntervalFromScaled (113311505641/102789888000:ℚ) (12270989844952,12282954211264), powerIntervalFromScaled (28398334489/25697472000:ℚ) (12335171279216,12347504949545)⟩,⟨powerIntervalFromScaled (665578217296035031/1000000000000000000:ℚ) (5482873114069,5487912830784), powerIntervalFromScaled (172471198489278881/250000000000000000:ℚ) (5781007221804,5785852598427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10944939961/10278988800:ℚ) (11409123480313,11416287846691), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11511315998964,11519033658491)⟩,⟨powerIntervalFromScaled (748425346401435031/1000000000000000000:ℚ) (6519573639895,6523838782883), powerIntervalFromScaled (194017857605253881/250000000000000000:ℚ) (6878186259229,6882122600490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22164975903/17131648000:ℚ) (17176040447346,17220340531078), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17302602982236,17347835957876)⟩,⟨powerIntervalFromScaled (165545116462935031/1000000000000000000:ℚ) (703026652256,705885986635), powerIntervalFromScaled (49844933429428881/250000000000000000:ℚ) (925115120002,928487962871)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396), powerIntervalFromScaled (109/128:ℚ) (7124540747791,7135997831845)⟩ ![
    ⟨⟨powerIntervalFromScaled (28398334489/25697472000:ℚ) (12335171279216,12347504949545), powerIntervalFromScaled (113875170271/102789888000:ℚ) (12399528114856,12412233704415)⟩,⟨powerIntervalFromScaled (21075642000429881/31250000000000000:ℚ) (5590739581729,5595711776128), powerIntervalFromScaled (139778442315545761/200000000000000000:ℚ) (5892774472413,5897540872141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11511315998964,11519033658491), powerIntervalFromScaled (18396813977/17131648000:ℚ) (11613985951118,11622263862793)⟩,⟨powerIntervalFromScaled (23544297755498631/31250000000000000:ℚ) (6583870812694,6588079173561), powerIntervalFromScaled (156255547920585761/200000000000000000:ℚ) (6946410217780,6950280726364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17302602982236,17347835957876), powerIntervalFromScaled (13392133967/10278988800:ℚ) (17429652306218,17475826228495)⟩,⟨powerIntervalFromScaled (5251915362679881/31250000000000000:ℚ) (718857471022,721756620121), powerIntervalFromScaled (40429808255145761/200000000000000000:ℚ) (944145995518,947558723672)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7124540747791,7135997831845), powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764)⟩ ![
    ⟨⟨powerIntervalFromScaled (113875170271/102789888000:ℚ) (12399528114856,12412233704415), powerIntervalFromScaled (57078501293/51394944000:ℚ) (12464060395342,12477140524403)⟩,⟨powerIntervalFromScaled (683403283147343279/1000000000000000000:ℚ) (5701010642799,5705910523139), powerIntervalFromScaled (177009637249199129/250000000000000000:ℚ) (6006969527297,6011651890004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18396813977/17131648000:ℚ) (11613985951118,11622263862793), powerIntervalFromScaled (1630097441/1511616000:ℚ) (11717133538694,11725978684948)⟩,⟨powerIntervalFromScaled (758519467092843279/1000000000000000000:ℚ) (6649791551549,6653940700806), powerIntervalFromScaled (196648191342649129/250000000000000000:ℚ) (7016282479524,7020084504177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13392133967/10278988800:ℚ) (17429652306218,17475826228495), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17557188588908,17604311532605)⟩,⟨powerIntervalFromScaled (170686182327143279/1000000000000000000:ℚ) (735492991200,738433403266), powerIntervalFromScaled (51256532465149129/250000000000000000:ℚ) (964049460090,967503273757)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764), powerIntervalFromScaled (111/128:ℚ) (7403182393152,7413739452822)⟩ ![
    ⟨⟨powerIntervalFromScaled (57078501293/51394944000:ℚ) (12464060395342,12477140524403), powerIntervalFromScaled (114438834901/102789888000:ℚ) (12528768164048,12542225457933)⟩,⟨powerIntervalFromScaled (2770106361380829/4000000000000000:ℚ) (5813715990969,5818538593815), powerIntervalFromScaled (358661972410542059/500000000000000000:ℚ) (6123621533555,6128214627195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1511616000:ℚ) (11717133538694,11725978684948), powerIntervalFromScaled (55656184057/51394944000:ℚ) (11820758962843,11830178349465)⟩,⟨powerIntervalFromScaled (3054925204768029/4000000000000000:ℚ) (6717350572127,6721438002624), powerIntervalFromScaled (396008315242942059/500000000000000000:ℚ) (7087817707495,7091548517377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17557188588908,17604311532605), powerIntervalFromScaled (67426411961/51394944000:ℚ) (17685211999393,17733292059288)⟩,⟨powerIntervalFromScaled (693679720838829/4000000000000000:ℚ) (752948376095,755931464917), powerIntervalFromScaled (104005562732242059/500000000000000000:ℚ) (984840454504,988336513673)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7403182393152,7413739452822), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (114438834901/102789888000:ℚ) (12528768164048,12542225457933), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12593651464249,12607488553323)⟩,⟨powerIntervalFromScaled (21930956873783059/31250000000000000:ℚ) (5928885504707,5933625692473), powerIntervalFromScaled (726748536502391609/1000000000000000000:ℚ) (6242759810500,6247258228754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55656184057/51394944000:ℚ) (11820758962843,11830178349465), powerIntervalFromScaled (232871063/214145600:ℚ) (11924862423960,11934863080013)⟩,⟨powerIntervalFromScaled (24032911477876809/31250000000000000:ℚ) (6786562801267,6790585926550), powerIntervalFromScaled (797549456622891609/1000000000000000000:ℚ) (7161030763219,7164687546316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67426411961/51394944000:ℚ) (17685211999393,17733292059288), powerIntervalFromScaled (4228705189/3212184000:ℚ) (17813722706234,17862767997046)⟩,⟨powerIntervalFromScaled (1377052153037171/7812500000000000:ℚ) (771239208487,774266351448), powerIntervalFromScaled (211104152967891609/1000000000000000000:ℚ) (1006534292206,1010073714728)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (113/128:ℚ) (7687453110036,7697040913564)⟩ ![
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12593651464249,12607488553323), powerIntervalFromScaled (115002499531/102789888000:ℚ) (12658710339127,12672929858784)⟩,⟨powerIntervalFromScaled (711195525076783139/1000000000000000000:ℚ) (6046549242491,6051201701004), powerIntervalFromScaled (184078115089199679/250000000000000000:ℚ) (6364413845159,6368812005105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11924862423960,11934863080013), powerIntervalFromScaled (56121926183/51394944000:ℚ) (12029444121684,12040033099430)⟩,⟨powerIntervalFromScaled (774485201012183139/1000000000000000000:ℚ) (6857443374342,6861399527013), powerIntervalFromScaled (200797841096424679/250000000000000000:ℚ) (7235936704102,7239516565650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (17813722706234,17862767997046), powerIntervalFromScaled (22630718029/17131648000:ℚ) (17942720877467,17992739533800)⟩,⟨powerIntervalFromScaled (179214557575183139/1000000000000000000:ℚ) (790381475986,793454012084), powerIntervalFromScaled (53576334039574679/250000000000000000:ℚ) (1029146647385,1032730507063)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7687453110036,7697040913564), powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637)⟩ ![
    ⟨⟨powerIntervalFromScaled (115002499531/102789888000:ℚ) (12658710339127,12672929858784), powerIntervalFromScaled (57642165923/51394944000:ℚ) (12723944831767,12738549422421)⟩,⟨powerIntervalFromScaled (180185364380887421/250000000000000000:ℚ) (6166737438159,6171296674231), powerIntervalFromScaled (746015851584588853/1000000000000000000:ℚ) (6488613287914,6492905427707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56121926183/51394944000:ℚ) (12029444121684,12040033099430), powerIntervalFromScaled (28177398623/25697472000:ℚ) (12134504254910,12145688629730)⟩,⟨powerIntervalFromScaled (195006884198162421/250000000000000000:ℚ) (6930007632591,6933894062670), powerIntervalFromScaled (808942473328888853/1000000000000000000:ℚ) (7312550780851,7316050741757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22630718029/17131648000:ℚ) (17942720877467,17992739533800), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18072206680609,18123206856898)⟩,⟨powerIntervalFromScaled (45568928518962421/250000000000000000:ℚ) (810391556541,813510784392), powerIntervalFromScaled (217614797750588853/1000000000000000000:ℚ) (1052693543199,1056322867860)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637), powerIntervalFromScaled (115/128:ℚ) (7977363967232,7985912151966)⟩ ![
    ⟨⟨powerIntervalFromScaled (57642165923/51394944000:ℚ) (12723944831767,12738549422421), powerIntervalFromScaled (115566164161/102789888000:ℚ) (12789354985161,12804347292237)⟩,⟨powerIntervalFromScaled (365214283951470909/500000000000000000:ℚ) (6289480496388,6293940835407), powerIntervalFromScaled (377929422144176927/500000000000000000:ℚ) (6615387948246,6619568124817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28177398623/25697472000:ℚ) (12134504254910,12145688629730), powerIntervalFromScaled (18862556103/17131648000:ℚ) (12240043021788,12251829892106)⟩,⟨powerIntervalFromScaled (392840153958020909/500000000000000000:ℚ) (7004271120441,7008084993733), powerIntervalFromScaled (407401450987026927/500000000000000000:ℚ) (7390888434834,7394305430104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18072206680609,18123206856898), powerIntervalFromScaled (68357896213/51394944000:ℚ) (18202180282664,18254170153117)⟩,⟨powerIntervalFromScaled (92723140907470909/500000000000000000:ℚ) (831286204181,834453379992), powerIntervalFromScaled (110516329702076927/500000000000000000:ℚ) (1077191340132,1080867109682)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7977363967232,7985912151966), powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289)⟩ ![
    ⟨⟨powerIntervalFromScaled (115566164161/102789888000:ℚ) (12789354985161,12804347292237), powerIntervalFromScaled (1703647007/1511616000:ℚ) (12854940842204,12870323516128)⟩,⟨powerIntervalFromScaled (2891628928156193/3906250000000000:ℚ) (6414808988309,6419164571841), powerIntervalFromScaled (765841571491990241/1000000000000000000:ℚ) (6744767790610,6748829877375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18862556103/17131648000:ℚ) (12240043021788,12251829892106), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12346060619735,12358457106943)⟩,⟨powerIntervalFromScaled (24732613953952669/31250000000000000:ℚ) (7080249582806,7083987979263), powerIntervalFromScaled (820772767829290241/1000000000000000000:ℚ) (7470965295483,7474296172647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68357896213/51394944000:ℚ) (18202180282664,18254170153117), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18332641850117,18385629608665)⟩,⟨powerIntervalFromScaled (5897699886071419/31250000000000000:ℚ) (853082534993,856298870522), powerIntervalFromScaled (224559041741690241/1000000000000000000:ℚ) (1102656724545,1106379869023)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289), powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546)⟩ ![
    ⟨⟨powerIntervalFromScaled (1703647007/1511616000:ℚ) (12854940842204,12870323516128), powerIntervalFromScaled (58205830553/51394944000:ℚ) (12986639838351,13002811217205)⟩,⟨powerIntervalFromScaled (743593611311246313/1000000000000000000:ℚ) (6457537124656,6461856135319), powerIntervalFromScaled (396401458277697937/500000000000000000:ℚ) (7098207427513,7101927802247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12346060619735,12358457106943), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12559533094857,12573170271508)⟩,⟨powerIntervalFromScaled (786557705880946313/1000000000000000000:ℚ) (7015820842643,7019623323260), powerIntervalFromScaled (421845469401147937/500000000000000000:ℚ) (7780949841161,7783935113659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18332641850117,18385629608665), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18595029544629,18650037739770)⟩,⟨powerIntervalFromScaled (178870959054746313/1000000000000000000:ℚ) (788145542957,791212813841), powerIntervalFromScaled (122516407882047937/500000000000000000:ℚ) (1254234249104,1258221410078)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (58205830553/51394944000:ℚ) (12986639838351,13002811217205), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13119042161506,13136012906759)⟩,⟨powerIntervalFromScaled (763922747184573841/1000000000000000000:ℚ) (6719836405541,6723921545237), powerIntervalFromScaled (813783771448855417/1000000000000000000:ℚ) (7377246156462,7380677691526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12559533094857,12573170271508), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12774923245111,12789829870484)⟩,⟨powerIntervalFromScaled (798541050812073841/1000000000000000000:ℚ) (7174177646367,7177821015047), powerIntervalFromScaled (856494445798255417/1000000000000000000:ℚ) (7955887308188,7958669166996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18595029544629,18650037739770), powerIntervalFromScaled (8690281441/6424368000:ℚ) (18859371085917,18916432728676)⟩,⟨powerIntervalFromScaled (185880764992873841/1000000000000000000:ℚ) (834162873269,837336586825), powerIntervalFromScaled (252944800821055417/1000000000000000000:ℚ) (1314474931617,1318559024857)⟩⟩])

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346)⟩ ![
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13119042161506,13136012906759), powerIntervalFromScaled (58769495183/51394944000:ℚ) (13252148151481,13269928964259)⟩,⟨powerIntervalFromScaled (78481951580824531/100000000000000000:ℚ) (6992945958252,6996770974466), powerIntervalFromScaled (417663089275670037/500000000000000000:ℚ) (7667339742140,7670453909540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12774923245111,12789829870484), powerIntervalFromScaled (232871063/205579776:ℚ) (12992232623923,13008437638336)⟩,⟨powerIntervalFromScaled (81096864840054531/100000000000000000:ℚ) (7339604652787,7343076105737), powerIntervalFromScaled (434869035095420037/500000000000000000:ℚ) (8138153029938,8140716707250)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (18859371085917,18916432728676), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19125667787751,19184816044997)⟩,⟨powerIntervalFromScaled (19333080773444531/100000000000000000:ℚ) (883984051913,887268625633), powerIntervalFromScaled (130646643055120037/500000000000000000:ℚ) (1379019079439,1383202341834)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346), powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001)⟩ ![
    ⟨⟨powerIntervalFromScaled (58769495183/51394944000:ℚ) (13252148151481,13269928964259), powerIntervalFromScaled (29525663749/25697472000:ℚ) (13385958146616,13404559767549)⟩,⟨powerIntervalFromScaled (80628506204132211/100000000000000000:ℚ) (7277117414218,7280654481657), powerIntervalFromScaled (857431149249828769/1000000000000000000:ℚ) (7968734897405,7971501584178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (12992232623923,13008437638336), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13211462773484,13228995297125)⟩,⟨powerIntervalFromScaled (82384150908372211/100000000000000000:ℚ) (7512236071667,7515522051704), powerIntervalFromScaled (883422702005628769/1000000000000000000:ℚ) (8327881450744,8330211393511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19125667787751,19184816044997), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19393920956007,19455189149613)⟩,⟨powerIntervalFromScaled (20122212383492211/100000000000000000:ℚ) (937762241485,941161656538), powerIntervalFromScaled (270079185622828769/1000000000000000000:ℚ) (1448013460243,1452297618103)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001), powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368)⟩ ![
    ⟨⟨powerIntervalFromScaled (29525663749/25697472000:ℚ) (13385958146616,13404559767549), powerIntervalFromScaled (59333159813/51394944000:ℚ) (13520472483797,13539905692864)⟩,⟨powerIntervalFromScaled (828320513487721271/1000000000000000000:ℚ) (7572604619220,7575824303145), powerIntervalFromScaled (27503114992689031/31250000000000000:ℚ) (8281680358797,8284067832385)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13211462773484,13228995297125), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13432615224921,13451504556693)⟩,⟨powerIntervalFromScaled (837160627104821271/1000000000000000000:ℚ) (7692209037922,7695295208637), powerIntervalFromScaled (28048413033726531/31250000000000000:ℚ) (8525209668702,8527289514071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19393920956007,19455189149613), powerIntervalFromScaled (35459738953/25697472000:ℚ) (19664131888760,19727553494774)⟩,⟨powerIntervalFromScaled (209555733296721271/1000000000000000000:ℚ) (995654946208,999172712744), powerIntervalFromScaled (2182057803335539/7812500000000000:ℚ) (1521608733749,1525994971270)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (59333159813/51394944000:ℚ) (13520472483797,13539905692864), powerIntervalFromScaled (232871063/200761500:ℚ) (13655691498464,13675967114847)⟩,⟨powerIntervalFromScaled (170185396206214073/200000000000000000:ℚ) (7879663523445,7882534743501), powerIntervalFromScaled (451666375810262769/500000000000000000:ℚ) (8606426786307,8608401660421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13432615224921,13451504556693), powerIntervalFromScaled (232871063/200761500:ℚ) (13655691498464,13675967114847)⟩,⟨powerIntervalFromScaled (170185396206214073/200000000000000000:ℚ) (7879663523445,7882534743501), powerIntervalFromScaled (456059238754062769/500000000000000000:ℚ) (8730277354130,8732089905045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35459738953/25697472000:ℚ) (19664131888760,19727553494774), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (43666528018934073/200000000000000000:ℚ) (1057823642511,1061462764841), powerIntervalFromScaled (144483405562112769/500000000000000000:ℚ) (1599959174988,1604448102756)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB0T16Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB0T16Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB0T16Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB0T16Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB0T16Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB0T16Pack4Fast.wy smallRowParametersB0T16Pack4Fast.wz smallRowParametersB0T16Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB0T17Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(31/10:ℚ), (311/100:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(747574441/1606092000:ℚ),(232871063/401523000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(9102608273129/8000000000000:ℚ),(2640392273129/8000000000000:ℚ),(-60039/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4529391799277,4546425010387), powerIntervalFromScaled (28611583/66920500:ℚ) (1664843892805,1679050236410)⟩,⟨powerIntervalFromScaled (83242194640137231/500000000000000000:ℚ) (708922894070,711797120778), powerIntervalFromScaled (96776584278507577/100000000000000000:ℚ) (9527835209373,9528539773122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1925250890024,1940342463551), powerIntervalFromScaled (85843723/377904000:ℚ) (438379349112,444925008022)⟩,⟨powerIntervalFromScaled (21918967455487231/500000000000000000:ℚ) (98880814224,99581151336), powerIntervalFromScaled (70715758810147577/100000000000000000:ℚ) (5995939696475,6000630321829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1925250890024,1940342463551), powerIntervalFromScaled (31885837/160609200:ℚ) (329925451645,335303082401)⟩,⟨powerIntervalFromScaled (16496272582137231/500000000000000000:ℚ) (64997932666,65500289980), powerIntervalFromScaled (70715758810147577/100000000000000000:ℚ) (5995939696475,6000630321829)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1664843892805,1679050236410), powerIntervalFromScaled (44982853/267682000:ℚ) (232088016870,236264482517)⟩,⟨powerIntervalFromScaled (534561599786833111/1000000000000000000:ℚ) (3967097559779,3972708895729), powerIntervalFromScaled (258592250190732311/250000000000000000:ℚ) (10510677438493,10511479031675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85843723/377904000:ℚ) (438379349112,444925008022), powerIntervalFromScaled (3978399/1070728000:ℚ) (74603904,78897144)⟩,⟨powerIntervalFromScaled (511344908385433111/1000000000000000000:ℚ) (3715406070437,3721034259335), powerIntervalFromScaled (227739119481032311/250000000000000000:ℚ) (8713864149717,8715698367423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (329925451645,335303082401), powerIntervalFromScaled (12240313/200761500:ℚ) (27326657470,28101881119)⟩,⟨powerIntervalFromScaled (508542609987933111/1000000000000000000:ℚ) (3685388085383,3691016577969), powerIntervalFromScaled (224998571340507311/250000000000000000:ℚ) (8559515002549,8561550652529)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB0T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (232088016870,236264482517), powerIntervalFromScaled (12240313/133841000:ℚ) (64289355164,65845641970)⟩,⟨powerIntervalFromScaled (214515610561560241/250000000000000000:ℚ) (7977397324811,7980153764053), powerIntervalFromScaled (272701054922087333/250000000000000000:ℚ) (11366749585191,11368979421965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (74603904,78897144), powerIntervalFromScaled (1507084079/6424368000:ℚ) (469189107709,476041539087)⟩,⟨powerIntervalFromScaled (204260713133635241/250000000000000000:ℚ) (7420901402867,7424286275368), powerIntervalFromScaled (266792577761562333/250000000000000000:ℚ) (11005623494880,11007238332201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (27326657470,28101881119), powerIntervalFromScaled (257351689/803046000:ℚ) (906170094168,916540920014)⟩,⟨powerIntervalFromScaled (193248228610460241/250000000000000000:ℚ) (6837947425145,6841922110926), powerIntervalFromScaled (266111276422412333/250000000000000000:ℚ) (10964223996422,10965769480317)⟩⟩]

private theorem firstLRLChecked : firstLRL.check smallRowParametersB0T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (64289355164,65845641970), powerIntervalFromScaled (167385983/1070728000:ℚ) (199261890597,202994301895)⟩,⟨powerIntervalFromScaled (523016811007535161/500000000000000000:ℚ) (10685847756624,10686933169484), powerIntervalFromScaled (1088283208786069033/1000000000000000000:ℚ) (11328050194184,11330213273836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (469189107709,476041539087), powerIntervalFromScaled (7511550001/25697472000:ℚ) (746312352142,755548309211)⟩,⟨powerIntervalFromScaled (495389110641735161/500000000000000000:ℚ) (9864168361470,9864374608732), powerIntervalFromScaled (1047793233531569033/1000000000000000000:ℚ) (10712352957542,10713481700836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (906170094168,916540920014), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1337031245688,1349842400436)⟩,⟨powerIntervalFromScaled (465674406080485161/500000000000000000:ℚ) (9003346558015,9004791789512), powerIntervalFromScaled (1004095134885669033/1000000000000000000:ℚ) (10060418102664,10060510891724)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (5/32:ℚ) (199049116787,202778569330)⟩ ![
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (199261890597,202994301895), powerIntervalFromScaled (80847089/428291200:ℚ) (296621241370,301608096503)⟩,⟨powerIntervalFromScaled (1063994646706133071/1000000000000000000:ℚ) (10957385757678,10958919809039), powerIntervalFromScaled (1085317241089346797/1000000000000000000:ℚ) (11282574756743,11284659649671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (746312352142,755548309211), powerIntervalFromScaled (16506313687/51394944000:ℚ) (910331688505,920730148019)⟩,⟨powerIntervalFromScaled (1002082441554533071/1000000000000000000:ℚ) (10030708947730,10030756040252), powerIntervalFromScaled (1030612194934846797/1000000000000000000:ℚ) (10454459137597,10455170588570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1337031245688,1349842400436), powerIntervalFromScaled (2683984823/6424368000:ℚ) (1585636929767,1599536871451)⟩,⟨powerIntervalFromScaled (934201769211333071/1000000000000000000:ℚ) (9044088872949,9045478206347), powerIntervalFromScaled (971540305580246797/1000000000000000000:ℚ) (9582741780928,9583366215477)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (199049116787,202778569330), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (80847089/428291200:ℚ) (296621241370,301608096503), powerIntervalFromScaled (118424731/535364000:ℚ) (414489699376,420790387039)⟩,⟨powerIntervalFromScaled (106274382481132523/100000000000000000:ℚ) (10938404722631,10939907074793), powerIntervalFromScaled (216802079743371027/200000000000000000:ℚ) (11262556387495,11264606951536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16506313687/51394944000:ℚ) (910331688505,920730148019), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1091565100337,1103084160150)⟩,⟨powerIntervalFromScaled (99451444750022523/100000000000000000:ℚ) (9919128660966,9919251798020), powerIntervalFromScaled (204527870800671027/200000000000000000:ℚ) (10335472177467,10335994373125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2683984823/6424368000:ℚ) (1585636929767,1599536871451), powerIntervalFromScaled (144618763/321218400:ℚ) (1856628962453,1871504512738)⟩,⟨powerIntervalFromScaled (91767241224142523/100000000000000000:ℚ) (8808863947724,8810572106546), powerIntervalFromScaled (191021765975431027/200000000000000000:ℚ) (9344460273564,9345428933427)⟩⟩]))) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (414489699376,420790387039), powerIntervalFromScaled (18788821/53536400:ℚ) (1097686365252,1109240622965)⟩,⟨powerIntervalFromScaled (250613480891278823/250000000000000000:ℚ) (10036190228448,10036245741752), powerIntervalFromScaled (543120515031312769/500000000000000000:ℚ) (11296732362035,11298841566299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1091565100337,1103084160150), powerIntervalFromScaled (747574441/1606092000:ℚ) (1991752150007,2007041970487)⟩,⟨powerIntervalFromScaled (228168447203228823/250000000000000000:ℚ) (8738124624998,8739926800212), powerIntervalFromScaled (509266744983262769/500000000000000000:ℚ) (10274367193284,10274793013017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1856628962453,1871504512738), powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581)⟩,⟨powerIntervalFromScaled (198711929650878823/250000000000000000:ℚ) (7125249726791,7128942832169), powerIntervalFromScaled (471013551877462769/500000000000000000:ℚ) (9156144451879,9157378604627)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB0T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB0T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB0T17Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1097686365252,1109240622965), powerIntervalFromScaled (10212974/16730125:ℚ) (3529619705391,3547083278525)⟩,⟨powerIntervalFromScaled (309192668859/400000000000:ℚ) (6837800618373,6841775443388), powerIntervalFromScaled (539639155635114839/500000000000000000:ℚ) (11190165417696,11192092296903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1991752150007,2007041970487), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4659574733740,4676469435600)⟩,⟨powerIntervalFromScaled (16501076411/25000000000:ℚ) (5415696254537,5420776388251), powerIntervalFromScaled (494935866397364839/500000000000000000:ℚ) (9850848672452,9851074991291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3167996965854,3185302672581), powerIntervalFromScaled (674132563/803046000:ℚ) (6912741261498,6924848126868)⟩,⟨powerIntervalFromScaled (1088012968283/2500000000000:ℚ) (2928489134897,2933992653262), powerIntervalFromScaled (436123625605014839/500000000000000000:ℚ) (8172835484768,8175356935172)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3529619705391,3547083278525), powerIntervalFromScaled (232871063/267682000:ℚ) (7453106268706,7463496783846)⟩,⟨powerIntervalFromScaled (110463137544687667/250000000000000000:ℚ) (2994758635157,3000284051410), powerIntervalFromScaled (259442755754414759/250000000000000000:ℚ) (10561670190328,10562553945822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4659574733740,4676469435600), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8525969746488,8532415888722)⟩,⟨powerIntervalFromScaled (83740159922787667/250000000000000000:ℚ) (1989758359145,1994675919394), powerIntervalFromScaled (231193880045689759/250000000000000000:ℚ) (8909701340015,8911273982805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6912741261498,6924848126868), powerIntervalFromScaled (882523/803046:ℚ) (12191854745236,12203365977318)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (174864716851739759/250000000000000000:ℚ) (5899828793089,5904590098792)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB0T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7453106268706,7463496783846), powerIntervalFromScaled (151167271/133841000:ℚ) (12912908098531,12928637128121)⟩,⟨powerIntervalFromScaled (24013077516492689/250000000000000000:ℚ) (314765935127,316434647190), powerIntervalFromScaled (998716575029566889/1000000000000000000:ℚ) (9981059993521,9981088921954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8525969746488,8532415888722), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13609801889061,13629790893215)⟩,⟨powerIntervalFromScaled (6484233389142689/250000000000000000:ℚ) (45566092387,45943205972), powerIntervalFromScaled (891430227251366889/1000000000000000000:ℚ) (8439552727002,8441742001743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12191854745236,12203365977318), powerIntervalFromScaled (1090913437/803046000:ℚ) (19028507358912,19086892223602)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (524841727376566889/1000000000000000000:ℚ) (3861077561146,3866699064498)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (12912908098531,12928637128121), powerIntervalFromScaled (674132563/535364000:ℚ) (16225642281469,16263082252077)⟩,⟨powerIntervalFromScaled (11594843304592423/100000000000000000:ℚ) (415601143013,417626958675), powerIntervalFromScaled (688334543054091609/1000000000000000000:ℚ) (5761840898114,5766699488190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13609801889061,13629790893215), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16615384335493,16655606086801)⟩,⟨powerIntervalFromScaled (7669604957352423/100000000000000000:ℚ) (225794062002,227106409291), powerIntervalFromScaled (618645164001091609/1000000000000000000:ℚ) (4921847000600,4927184097026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19028507358912,19086892223602), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23046269383676,23138079218893)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (57155126363567577/100000000000000000:ℚ) (4378921745975,4384453500772)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16225642281469,16263082252077), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (316407885926662769/500000000000000000:ℚ) (5089175584790,5094433736659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16615384335493,16655606086801), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296920783225462769/500000000000000000:ℚ) (4633345491082,4638798108512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23046269383676,23138079218893), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (24623469183687231/500000000000000000:ℚ) (117409349464,118209874286), powerIntervalFromScaled (781627614589416861/1000000000000000000:ℚ) (6951002796093,6954868836193)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB0T17Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB0T17Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB0T17Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4529391799277,4546425010387), powerIntervalFromScaled (829583349/1070728000:ℚ) (5836757213915,5851669913883)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (292583495694262769/500000000000000000:ℚ) (4533782552061,4539268747828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1925250890024,1940342463551), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3104102846978,3121360914767)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (32059825274397577/100000000000000000:ℚ) (1865110454408,1869904886767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1925250890024,1940342463551), powerIntervalFromScaled (322836769/535364000:ℚ) (3439571780105,3457013208187)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (172850660409462769/500000000000000000:ℚ) (2084658240976,2089661487730)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5836757213915,5851669913883), powerIntervalFromScaled (461763727/535364000:ℚ) (7319409960601,7330242903925)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (70697063932607311/250000000000000000:ℚ) (1549717357310,1554141129763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3104102846978,3121360914767), powerIntervalFromScaled (739617643/1070728000:ℚ) (4581232113654,4598212263357)⟩,⟨powerIntervalFromScaled (51531571764133111/1000000000000000000:ℚ) (125537941459,126380954289), powerIntervalFromScaled (139013423106032311/250000000000000000:ℚ) (4204784501691,4210357471100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3439571780105,3457013208187), powerIntervalFromScaled (120138137/160609200:ℚ) (5419398669894,5435155773879)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130626699777857311/250000000000000000:ℚ) (3835747543907,3841370822313)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB0T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7319409960601,7330242903925), powerIntervalFromScaled (3788053921/4282912000:ℚ) (7717710301895,7727191983533)⟩,⟨powerIntervalFromScaled (22981952022485241/250000000000000000:ℚ) (295019140282,296612544164), powerIntervalFromScaled (198664068108769547/1000000000000000000:ℚ) (920217379625,923579861160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4581232113654,4598212263357), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4997861743911,5014317170382)⟩,⟨powerIntervalFromScaled (90803822351260241/250000000000000000:ℚ) (2242427781908,2247558988119), powerIntervalFromScaled (472481852803469547/1000000000000000000:ℚ) (3306209991101,3311809063447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5419398669894,5435155773879), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5988453520096,6003023779903)⟩,⟨powerIntervalFromScaled (66086157113235241/250000000000000000:ℚ) (1402857570854,1407076278506), powerIntervalFromScaled (388665197179469547/1000000000000000000:ℚ) (2478195070677,2483486168044)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (3788053921/4282912000:ℚ) (7717710301895,7727191983533), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8127127921783,8135119447731)⟩,⟨powerIntervalFromScaled (2309142149940403/20000000000000000:ℚ) (413004065669,415021199419), powerIntervalFromScaled (106778218808599861/500000000000000000:ℚ) (1023842104762,1027415609056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4997861743911,5014317170382), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5433608585487,5449339375899)⟩,⟨powerIntervalFromScaled (7680702293604403/20000000000000000:ℚ) (2434738564222,2440002871949), powerIntervalFromScaled (242770646707799861/500000000000000000:ℚ) (3441993626266,3447610502223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5988453520096,6003023779903), powerIntervalFromScaled (878544601/1070728000:ℚ) (6587469549758,6600514267867)⟩,⟨powerIntervalFromScaled (5378352509668403/20000000000000000:ℚ) (1438829704992,1443100728530), powerIntervalFromScaled (193241057898549861/500000000000000000:ℚ) (2457674454550,2462953048098)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB0T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8127127921783,8135119447731), powerIntervalFromScaled (7857940157/8565824000:ℚ) (8336015111885,8343208512585)⟩,⟨powerIntervalFromScaled (149603412920332831/1000000000000000000:ℚ) (605419634915,608020911447), powerIntervalFromScaled (196492625835581887/1000000000000000000:ℚ) (905408304822,908739213442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5433608585487,5449339375899), powerIntervalFromScaled (39239519069/51394944000:ℚ) (5658677171711,5673968041295)⟩,⟨powerIntervalFromScaled (416527460049332831/1000000000000000000:ℚ) (2744868611481,2750299307007), powerIntervalFromScaled (465844559465181887/1000000000000000000:ℚ) (3237878625414,3243465534389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6587469549758,6600514267867), powerIntervalFromScaled (431016251/513949440:ℚ) (6898259902272,6910410085732)⟩,⟨powerIntervalFromScaled (292883255605632831/1000000000000000000:ℚ) (1632072939530,1636602243399), powerIntervalFromScaled (350458463038081887/1000000000000000000:ℚ) (2127143626674,2132183073421)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (7857940157/8565824000:ℚ) (8336015111885,8343208512585), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8547692821432,8554052226287)⟩,⟨powerIntervalFromScaled (152528189467182227/1000000000000000000:ℚ) (622972990103,625622349685), powerIntervalFromScaled (98594300413730749/500000000000000000:ℚ) (910146360116,913487410343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39239519069/51394944000:ℚ) (5658677171711,5673968041295), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5888556151433,5903353992245)⟩,⟨powerIntervalFromScaled (417598012871382227/1000000000000000000:ℚ) (2755289241779,2760724561433), powerIntervalFromScaled (232461197422430749/500000000000000000:ℚ) (3228421359936,3234006412796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6898259902272,6910410085732), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7216596085815,7227761425026)⟩,⟨powerIntervalFromScaled (285157269593282227/1000000000000000000:ℚ) (1568920187970,1573369153374), powerIntervalFromScaled (170482060894380749/500000000000000000:ℚ) (2042626713846,2047592843601)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308)⟩ ![
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8547692821432,8554052226287), powerIntervalFromScaled (8045828367/8565824000:ℚ) (8762164700893,8767653864587)⟩,⟨powerIntervalFromScaled (152891053347767579/1000000000000000000:ℚ) (625162016844,627817319104), powerIntervalFromScaled (19533621708929719/100000000000000000:ℚ) (897553373824,900867385506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5888556151433,5903353992245), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6123255521737,6137506215830)⟩,⟨powerIntervalFromScaled (415905818223467579/1000000000000000000:ℚ) (2738823474332,2744251459626), powerIntervalFromScaled (46124988408919719/100000000000000000:ℚ) (3190846573872,3196423832432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7216596085815,7227761425026), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7542495869707,7552584244649)⟩,⟨powerIntervalFromScaled (274398015341567579/1000000000000000000:ℚ) (1482324649752,1486657093977), powerIntervalFromScaled (32844589065099719/100000000000000000:ℚ) (1932896122013,1937759042411)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (8045828367/8565824000:ℚ) (8762164700893,8767653864587), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8979434362547,8984016668592)⟩,⟨powerIntervalFromScaled (37678348893390787/250000000000000000:ℚ) (612062250608,614681813490), powerIntervalFromScaled (47740325336837333/250000000000000000:ℚ) (868037318812,871286888606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6123255521737,6137506215830), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6362785114712,6376433549147)⟩,⟨powerIntervalFromScaled (102867926879515787/250000000000000000:ℚ) (2695829054734,2701237172822), powerIntervalFromScaled (113713054815737333/250000000000000000:ℚ) (3125729717893,3131291861984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7542495869707,7552584244649), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7875976691768,7884894202463)⟩,⟨powerIntervalFromScaled (65156410546615787/250000000000000000:ℚ) (1373820736652,1377996186253), powerIntervalFromScaled (78232046116487333/250000000000000000:ℚ) (1799617644457,1804342324924)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB0T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB0T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (7/32:ℚ) (404846519697,411046476297)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8979434362547,8984016668592), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9199505381331,9203143845522)⟩,⟨powerIntervalFromScaled (73009333826185161/500000000000000000:ℚ) (584127443338,586669345666), powerIntervalFromScaled (184092426565589007/1000000000000000000:ℚ) (822343053415,825489806651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6362785114712,6376433549147), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6607154603129,6620144684507)⟩,⟨powerIntervalFromScaled (202159291876935161/500000000000000000:ℚ) (2626934694336,2632308783166), powerIntervalFromScaled (445757351349089007/1000000000000000000:ℚ) (3033909127943,3039446423906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7875976691768,7884894202463), powerIntervalFromScaled (11706890527/12848736000:ℚ) (8217055671186,8224706667035)⟩,⟨powerIntervalFromScaled (121931192750535161/500000000000000000:ℚ) (1245400445639,1249373024764), powerIntervalFromScaled (294438193643489007/1000000000000000000:ℚ) (1644879975515,1649425110591)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (404846519697,411046476297), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9199505381331,9203143845522), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9422381295643,9425038569456)⟩,⟨powerIntervalFromScaled (138832842968863607/1000000000000000000:ℚ) (542194587126,544616035253), powerIntervalFromScaled (174761606169369033/1000000000000000000:ℚ) (761563358762,764567280918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6607154603129,6620144684507), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6856373505825,6868648174346)⟩,⟨powerIntervalFromScaled (394471882479863607/1000000000000000000:ℚ) (2533044061900,2538367310302), powerIntervalFromScaled (433996683989569033/1000000000000000000:ℚ) (2916492693662,2921992004294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11706890527/12848736000:ℚ) (8217055671186,8224706667035), powerIntervalFromScaled (397992053/428291200:ℚ) (8565749620630,8572036728696)⟩,⟨powerIntervalFromScaled (224133027044863607/1000000000000000000:ℚ) (1099570123584,1103287574248), powerIntervalFromScaled (273006577183869033/1000000000000000000:ℚ) (1471242001635,1475558983491)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9422381295643,9425038569456), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9876561786450,9877143193184)⟩,⟨powerIntervalFromScaled (106441137038033071/1000000000000000000:ℚ) (366292745247,368149286065), powerIntervalFromScaled (34286878657911027/200000000000000000:ℚ) (740257293733,743209416434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6856373505825,6868648174346), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7369396890148,7380065755626)⟩,⟨powerIntervalFromScaled (356148880793833071/1000000000000000000:ℚ) (2178325694962,2183407029741), powerIntervalFromScaled (85607034454271027/200000000000000000:ℚ) (2857547671211,2863025204623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8565749620630,8572036728696), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9286048215604,9289308675389)⟩,⟨powerIntervalFromScaled (165224588817533071/1000000000000000000:ℚ) (701018193188,703872437464), powerIntervalFromScaled (51419512158171027/200000000000000000:ℚ) (1346456171340,1350589994408)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9876561786450,9877143193184), powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815)⟩,⟨powerIntervalFromScaled (7876163295028823/250000000000000000:ℚ) (60717661661,61193310139), powerIntervalFromScaled (70016910677612769/500000000000000000:ℚ) (549132562957,551574274127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7369396890148,7380065755626), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (66825221485428823/250000000000000000:ℚ) (1426078541258,1430331179546), powerIntervalFromScaled (195375155492712769/500000000000000000:ℚ) (2497846125429,2503148953089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9286048215604,9289308675389), powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815)⟩,⟨powerIntervalFromScaled (7876163295028823/250000000000000000:ℚ) (60717661661,61193310139), powerIntervalFromScaled (99542589219912769/500000000000000000:ℚ) (923098281399,926466862402)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB0T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB0T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB0T17Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12823861463064,12839058952287)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1562158952287/10000000000000:ℚ) (645334452600,648043970310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10855386824439,10859630370220)⟩,⟨powerIntervalFromScaled (20863481489/500000000000:ℚ) (91933201509,92594643709), powerIntervalFromScaled (171821498019264839/500000000000000000:ℚ) (2066361515135,2071348765439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14231873361548,14255809721893)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2978909721893/10000000000000:ℚ) (1673433492965,1678013376233)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB0T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12823861463064,12839058952287), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13354212378659,13372618684608)⟩,⟨powerIntervalFromScaled (56662586112867579/1000000000000000000:ℚ) (144420221705,145358891234), powerIntervalFromScaled (37264909974362333/250000000000000000:ℚ) (602174006411,604766307547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10855386824439,10859630370220), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11502965244134,11510637527318)⟩,⟨powerIntervalFromScaled (9284618957887667/250000000000000000:ℚ) (77408369919,77985808975), powerIntervalFromScaled (140184877749632421/1000000000000000000:ℚ) (550007218953,552451475067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14231873361548,14255809721893), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15163088075986,15193175385060)⟩,⟨powerIntervalFromScaled (197463775961267579/1000000000000000000:ℚ) (912021895475,915366949755), powerIntervalFromScaled (82778827485662333/250000000000000000:ℚ) (1956131100841,1961016653197)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13354212378659,13372618684608), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13623612056914,13643687237207)⟩,⟨powerIntervalFromScaled (87974649961782227/1000000000000000000:ℚ) (276484421085,278005294953), powerIntervalFromScaled (69889417868330749/500000000000000000:ℚ) (547657148766,550094562153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11502965244134,11510637527318), powerIntervalFromScaled (18562052257/17131648000:ℚ) (11834131256893,11843625063782)⟩,⟨powerIntervalFromScaled (20113690802919251/500000000000000000:ℚ) (87098027609,87731927907), powerIntervalFromScaled (97150063490717773/1000000000000000000:ℚ) (320090755135,321779443832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15163088075986,15193175385060), powerIntervalFromScaled (15898569661/12848736000:ℚ) (15640299360177,15673646148395)⟩,⟨powerIntervalFromScaled (268862219694482227/1000000000000000000:ℚ) (1438392116024,1442662511501), powerIntervalFromScaled (171387363427730749/500000000000000000:ℚ) (2058658972076,2063639414184)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13623612056914,13643687237207), powerIntervalFromScaled (2504663643/2141456000:ℚ) (13895831463908,13917618914392)⟩,⟨powerIntervalFromScaled (90905469870232831/1000000000000000000:ℚ) (290188701854,291763380171), powerIntervalFromScaled (145587309453081887/1000000000000000000:ℚ) (581581938344,584116663629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18562052257/17131648000:ℚ) (11834131256893,11843625063782), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12170224038343,12181611838604)⟩,⟨powerIntervalFromScaled (28013398125718113/1000000000000000000:ℚ) (51052400944,51465974207), powerIntervalFromScaled (88042610131867169/1000000000000000000:ℚ) (276799768907,278321892388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15898569661/12848736000:ℚ) (15640299360177,15673646148395), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16125261886176,16161992620617)⟩,⟨powerIntervalFromScaled (292574200196532831/1000000000000000000:ℚ) (1629531296106,1634057439908), powerIntervalFromScaled (370024680075581887/1000000000000000000:ℚ) (2304762925923,2309939939112)⟩⟩]))

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB0T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682)⟩ ![
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (13895831463908,13917618914392), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14170873257441,14194416684876)⟩,⟨powerIntervalFromScaled (45906070455348771/500000000000000000:ℚ) (294471335679,296062622093), powerIntervalFromScaled (74694568147149861/500000000000000000:ℚ) (604140006037,606737747103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12170224038343,12181611838604), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12511250163117,12524605190750)⟩,⟨powerIntervalFromScaled (8796006559150139/500000000000000000:ℚ) (25689255118,25924568161), powerIntervalFromScaled (40374300822901229/500000000000000000:ℚ) (243625705813,245013219738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16125261886176,16161992620617), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16617986933670,16658227409529)⟩,⟨powerIntervalFromScaled (157377591568748771/500000000000000000:ℚ) (1815149340066,1819890887375), powerIntervalFromScaled (197885104379799861/500000000000000000:ℚ) (2545360721597,2550690938496)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682), powerIntervalFromScaled (27/64:ℚ) (1618593519614,1632623183923)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14170873257441,14194416684876), powerIntervalFromScaled (20319141459/17131648000:ℚ) (14309453373603,14333891276069)⟩,⟨powerIntervalFromScaled (105288041916287213/1000000000000000000:ℚ) (360450193356,362286027023), powerIntervalFromScaled (17142913660908201/125000000000000000:ℚ) (532482572692,534875426876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12511250163117,12524605190750), powerIntervalFromScaled (115110185747/102789888000:ℚ) (12683615262464,12697981603165)⟩,⟨powerIntervalFromScaled (3305957250391799/125000000000000000:ℚ) (46896781632,47282827415), powerIntervalFromScaled (60674267516112787/1000000000000000000:ℚ) (159765460458,160779044561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16617986933670,16658227409529), powerIntervalFromScaled (10987164879/8565824000:ℚ) (16867263887952,16909306818550)⟩,⟨powerIntervalFromScaled (349999409539187213/1000000000000000000:ℚ) (2123031841019,2128067841455), powerIntervalFromScaled (49335607941920701/125000000000000000:ℚ) (2535063199360,2540387596412)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1618593519614,1632623183923), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (20319141459/17131648000:ℚ) (14309453373603,14333891276069), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14448740072975,14474083492697)⟩,⟨powerIntervalFromScaled (2090687792608403/20000000000000000:ℚ) (356647967502,358470247432), powerIntervalFromScaled (68595588328174417/500000000000000000:ℚ) (532756950397,535150616104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115110185747/102789888000:ℚ) (12683615262464,12697981603165), powerIntervalFromScaled (567930197/503872000:ℚ) (12857216127925,12872612373160)⟩,⟨powerIntervalFromScaled (11477967648675583/500000000000000000:ℚ) (38051238573,38376730648), powerIntervalFromScaled (1160988429669597/20000000000000000:ℚ) (149668438391,150632998595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10987164879/8565824000:ℚ) (16867263887952,16909306818550), powerIntervalFromScaled (331943657/256974720:ℚ) (17118485636724,17162362961970)⟩,⟨powerIntervalFromScaled (7206308821306403/20000000000000000:ℚ) (2216049619952,2221160648063), powerIntervalFromScaled (203009561791824417/500000000000000000:ℚ) (2643261046234,2648643446400)⟩⟩]))

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB0T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (29/64:ℚ) (1882001782655,1896958588863)⟩ ![
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14448740072975,14474083492697), powerIntervalFromScaled (20507029669/17131648000:ℚ) (14588733681562,14614993698981)⟩,⟨powerIntervalFromScaled (103265884190008353/1000000000000000000:ℚ) (350277724164,352077156459), powerIntervalFromScaled (136724434066969547/1000000000000000000:ℚ) (530083509241,532469258500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12857216127925,12872612373160), powerIntervalFromScaled (116605334629/102789888000:ℚ) (13032053559728,13048498394256)⟩,⟨powerIntervalFromScaled (19925096405530453/1000000000000000000:ℚ) (30873872971,31147921524), powerIntervalFromScaled (55886510314991647/1000000000000000000:ℚ) (141509798361,142433984452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17118485636724,17162362961970), powerIntervalFromScaled (33427236763/25697472000:ℚ) (17371653549631,17417397371199)⟩,⟨powerIntervalFromScaled (370240440564908353/1000000000000000000:ℚ) (2306747056130,2311925484625), powerIntervalFromScaled (416964801288769547/1000000000000000000:ℚ) (2749124098700,2754556689884)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1882001782655,1896958588863), powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822)⟩ ![
    ⟨⟨powerIntervalFromScaled (20507029669/17131648000:ℚ) (14588733681562,14614993698981), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14729434524026,14756622257651)⟩,⟨powerIntervalFromScaled (50740249784068441/500000000000000000:ℚ) (341374794705,343141997033), powerIntervalFromScaled (27148153347375661/200000000000000000:ℚ) (524463418978,526832458793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116605334629/102789888000:ℚ) (13032053559728,13048498394256), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13208128353470,13225640554860)⟩,⟨powerIntervalFromScaled (3471480708444339/200000000000000000:ℚ) (25185128451,25416593812), powerIntervalFromScaled (27093756307631559/500000000000000000:ℚ) (135205413483,136097908432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33427236763/25697472000:ℚ) (17371653549631,17417397371199), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17626768987700,17674411568114)⟩,⟨powerIntervalFromScaled (189886243187518441/500000000000000000:ℚ) (2394950778712,2400189518406), powerIntervalFromScaled (85503939556635661/200000000000000000:ℚ) (2852469129409,2857944700086)⟩⟩])

private theorem secondRLRRRLChecked : secondRLRRRL.check smallRowParametersB0T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822), powerIntervalFromScaled (61/128:ℚ) (2093306952720,2108879267489)⟩ ![
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14729434524026,14756622257651), powerIntervalFromScaled (41295891653/34263296000:ℚ) (14800050259052,14827706032082)⟩,⟨powerIntervalFromScaled (107437246287132959/1000000000000000000:ℚ) (371364207727,373238606801), powerIntervalFromScaled (127111583554569039/1000000000000000000:ℚ) (475999634538,478220642256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13208128353470,13225640554860), powerIntervalFromScaled (235453392581/205579776000:ℚ) (13296630008437,13314682963720)⟩,⟨powerIntervalFromScaled (24190723281630961/1000000000000000000:ℚ) (41110980179,41457743120), powerIntervalFromScaled (44693370768467041/1000000000000000000:ℚ) (101742342911,102458478409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17626768987700,17674411568114), powerIntervalFromScaled (13510617343/10278988800:ℚ) (17755057451663,17803661559964)⟩,⟨powerIntervalFromScaled (397170692654532959/1000000000000000000:ℚ) (2558668093150,2564005736621), powerIntervalFromScaled (424707136342769039/1000000000000000000:ℚ) (2824810691161,2830275329126)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/128:ℚ) (2093306952720,2108879267489), powerIntervalFromScaled (31/64:ℚ) (2166373970497,2182134982580)⟩ ![
    ⟨⟨powerIntervalFromScaled (41295891653/34263296000:ℚ) (14800050259052,14827706032082), powerIntervalFromScaled (20694917879/17131648000:ℚ) (14870842923690,14898969529965)⟩,⟨powerIntervalFromScaled (5311892302731799/50000000000000000:ℚ) (365260502767,367113395580), powerIntervalFromScaled (1576835265565229/12500000000000000:ℚ) (470676129831,472880428972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (235453392581/205579776000:ℚ) (13296630008437,13314682963720), powerIntervalFromScaled (39366827837/34263296000:ℚ) (13385441300165,13404039738323)⟩,⟨powerIntervalFromScaled (291826973987271/12500000000000000:ℚ) (39009927405,39342123512), powerIntervalFromScaled (2205208950343201/50000000000000000:ℚ) (99768606213,100473858241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13510617343/10278988800:ℚ) (17755057451663,17803661559964), powerIntervalFromScaled (33892978889/25697472000:ℚ) (17883833303453,17933407065185)⟩,⟨powerIntervalFromScaled (20086928265786799/50000000000000000:ℚ) (2602227142863,2607588358210), powerIntervalFromScaled (5369882184590229/12500000000000000:ℚ) (2872889409393,2878372788285)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2166373970497,2182134982580), powerIntervalFromScaled (63/128:ℚ) (2240760929405,2256702019725)⟩ ![
    ⟨⟨powerIntervalFromScaled (20694917879/17131648000:ℚ) (14870842923690,14898969529965), powerIntervalFromScaled (41483779863/34263296000:ℚ) (14941812558147,14970412796229)⟩,⟨powerIntervalFromScaled (4196330492265259/40000000000000000:ℚ) (358532554243,360361559864), powerIntervalFromScaled (125051453343923807/1000000000000000000:ℚ) (464655414510,466840705447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39366827837/34263296000:ℚ) (13385441300165,13404039738323), powerIntervalFromScaled (236948541463/205579776000:ℚ) (13474562326826,13493710988307)⟩,⟨powerIntervalFromScaled (22618727448276193/1000000000000000000:ℚ) (37229017968,37548730732), powerIntervalFromScaled (1745276001834741/40000000000000000:ℚ) (98195549458,98892084492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (17883833303453,17933407065185), powerIntervalFromScaled (22672942947/17131648000:ℚ) (18013096710824,18063648271384)⟩,⟨powerIntervalFromScaled (16248292011317259/40000000000000000:ℚ) (2645069676231,2650452987618), powerIntervalFromScaled (434375000859423807/1000000000000000000:ℚ) (2920246420821,2925747056165)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/128:ℚ) (2240760929405,2256702019725), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (41483779863/34263296000:ℚ) (14941812558147,14970412796229), powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713)⟩,⟨powerIntervalFromScaled (25862065564485241/250000000000000000:ℚ) (351191318056,352994037908), powerIntervalFromScaled (24765043664645511/200000000000000000:ℚ) (457945121523,460109086107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (236948541463/205579776000:ℚ) (13474562326826,13493710988307), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13563993186310,13583696823002)⟩,⟨powerIntervalFromScaled (4401737389574489/200000000000000000:ℚ) (35756355293,36065646548), powerIntervalFromScaled (10819190218539759/250000000000000000:ℚ) (97017984182,97707968493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22672942947/17131648000:ℚ) (18013096710824,18063648271384), powerIntervalFromScaled (1066432811/803046000:ℚ) (18142847841012,18194385365599)⟩,⟨powerIntervalFromScaled (102644169381410241/250000000000000000:ℚ) (2687177238377,2692581232338), powerIntervalFromScaled (87812033462365511/200000000000000000:ℚ) (2966862301606,2972378776108)⟩⟩]))

private theorem secondRLRRRRChecked : secondRLRRRR.check smallRowParametersB0T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split secondRLRRRL secondRLRRRR

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB0T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRRLChecked secondRLRRRRChecked

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB0T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB0T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB0T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (65/128:ℚ) (2393503939112,2409778430067)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713), powerIntervalFromScaled (41671668073/34263296000:ℚ) (15084282896949,15113838813164)⟩,⟨powerIntervalFromScaled (101857616474974477/1000000000000000000:ℚ) (343249146481,345023163547), powerIntervalFromScaled (30616964609582311/250000000000000000:ℚ) (450554098093,452694398238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13563993186310,13583696823002), powerIntervalFromScaled (15896246023/13705318400:ℚ) (13653733976232,13673997351434)⟩,⟨powerIntervalFromScaled (5379071933667689/250000000000000000:ℚ) (34581755087,34882667337), powerIntervalFromScaled (43038985149225523/1000000000000000000:ℚ) (96232136523,96917737004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18142847841012,18194385365599), powerIntervalFromScaled (68484570967/51394944000:ℚ) (18273086860739,18325618534296)⟩,⟨powerIntervalFromScaled (414846480320974477/1000000000000000000:ℚ) (2728531886522,2733955210789), powerIntervalFromScaled (110911457637882311/250000000000000000:ℚ) (3012718134389,3018249096778)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (65/128:ℚ) (2393503939112,2409778430067), powerIntervalFromScaled (33/64:ℚ) (2471864543558,2488291914613)⟩ ![
    ⟨⟨powerIntervalFromScaled (41671668073/34263296000:ℚ) (15084282896949,15113838813164), powerIntervalFromScaled (20882806089/17131648000:ℚ) (15155783681301,15185821653239)⟩,⟨powerIntervalFromScaled (100136098775906603/1000000000000000000:ℚ) (334719844985,336462723181), powerIntervalFromScaled (15122389951772359/125000000000000000:ℚ) (442492442609,444606718952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15896246023/13705318400:ℚ) (13653733976232,13673997351434), powerIntervalFromScaled (119595632393/102789888000:ℚ) (13743784793930,13764612682321)⟩,⟨powerIntervalFromScaled (2642722184702641/125000000000000000:ℚ) (33696890725,33991450337), powerIntervalFromScaled (42918793295793397/1000000000000000000:ℚ) (95835688248,96519073414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68484570967/51394944000:ℚ) (18273086860739,18325618534296), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18403813936216,18457347963377)⟩,⟨powerIntervalFromScaled (419016495154906603/1000000000000000000:ℚ) (2769116178505,2774557540811), powerIntervalFromScaled (56016468828497359/125000000000000000:ℚ) (3057795497158,3063339660999)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2471864543558,2488291914613), powerIntervalFromScaled (67/128:ℚ) (2551554198304,2568124945630)⟩ ![
    ⟨⟨powerIntervalFromScaled (20882806089/17131648000:ℚ) (15155783681301,15185821653239), powerIntervalFromScaled (41859556283/34263296000:ℚ) (15227461595490,15257984440506)⟩,⟨powerIntervalFromScaled (9828348613635053/100000000000000000:ℚ) (325618736798,327328020529), powerIntervalFromScaled (59679375669053949/500000000000000000:ℚ) (433771546226,435857416875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119595632393/102789888000:ℚ) (13743784793930,13764612682321), powerIntervalFromScaled (239938839227/205579776000:ℚ) (13834145736468,13855542924079)⟩,⟨powerIntervalFromScaled (10442700152296051/500000000000000000:ℚ) (33095423914,33385645091), powerIntervalFromScaled (4291640260074947/100000000000000000:ℚ) (95827807987,96511149093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18403813936216,18457347963377), powerIntervalFromScaled (68950313093/51394944000:ℚ) (18535029233145,18589573838184)⟩,⟨powerIntervalFromScaled (42308651162785053/100000000000000000:ℚ) (2808913162003,2814371328866), powerIntervalFromScaled (226258845552953949/500000000000000000:ℚ) (3102076452774,3107632595263)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (67/128:ℚ) (2551554198304,2568124945630), powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996)⟩ ![
    ⟨⟨powerIntervalFromScaled (41859556283/34263296000:ℚ) (15227461595490,15257984440506), powerIntervalFromScaled (616963241/503872000:ℚ) (15299316679320,15330327219444)⟩,⟨powerIntervalFromScaled (24074889649757519/250000000000000000:ℚ) (315962736295,317635950247), powerIntervalFromScaled (3675203329870507/31250000000000000:ℚ) (424404139677,426459199077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (239938839227/205579776000:ℚ) (13834145736468,13855542924079), powerIntervalFromScaled (20057201139/17131648000:ℚ) (13924816900637,13946788184824)⟩,⟨powerIntervalFromScaled (648356153316993/31250000000000000:ℚ) (32773114685,33061004109), powerIntervalFromScaled (10758006825792481/250000000000000000:ℚ) (96209171938,96894644164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68950313093/51394944000:ℚ) (18535029233145,18589573838184), powerIntervalFromScaled (1017399767/755808000:ℚ) (18666732916724,18722296343496)⟩,⟨powerIntervalFromScaled (106764080591132519/250000000000000000:ℚ) (2847906364398,2853380159882), powerIntervalFromScaled (14275106842533007/31250000000000000:ℚ) (3145543539095,3151110499834)⟩⟩]))

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB0T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996), powerIntervalFromScaled (35/64:ℚ) (2798619323582,2815561044515)⟩ ![
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15299316679320,15330327219444), powerIntervalFromScaled (21070694299/17131648000:ℚ) (15443558514704,15475552929807)⟩,⟨powerIntervalFromScaled (16946732900617593/200000000000000000:ℚ) (261581159048,263042335482), powerIntervalFromScaled (122992431110088703/1000000000000000000:ℚ) (453405872969,455555325740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (13924816900637,13946788184824), powerIntervalFromScaled (4843631251/4111595520:ℚ) (14107090279682,14130224194240)⟩,⟨powerIntervalFromScaled (11540442446611297/1000000000000000000:ℚ) (13787046795,13926579998), powerIntervalFromScaled (10543262673042407/200000000000000000:ℚ) (129821740275,130686815497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (18666732916724,18722296343496), powerIntervalFromScaled (34824463141/25697472000:ℚ) (18931606102121,18989231982000)⟩,⟨powerIntervalFromScaled (84295057648697593/200000000000000000:ℚ) (2793136574868,2798588183814), powerIntervalFromScaled (474360336329388703/1000000000000000000:ℚ) (3325632517536,3331234651104)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2798619323582,2815561044515), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (21070694299/17131648000:ℚ) (15443558514704,15475552929807), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15588509504268,15621499138391)⟩,⟨powerIntervalFromScaled (9975964981345631/125000000000000000:ℚ) (239446857900,240816941910), powerIntervalFromScaled (59431205669040721/500000000000000000:ℚ) (431111446298,433188599193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4843631251/4111595520:ℚ) (14107090279682,14130224194240), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14290605700001,14314921569535)⟩,⟨powerIntervalFromScaled (5897672773759279/500000000000000000:ℚ) (14238939770,14382337251), powerIntervalFromScaled (6729887956429369/125000000000000000:ℚ) (133924085022,134810084375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (18931606102121,18989231982000), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19198434804021,19258156346117)⟩,⟨powerIntervalFromScaled (53576559824058131/125000000000000000:ℚ) (2863238848932,2868718565448), powerIntervalFromScaled (241264066055340721/500000000000000000:ℚ) (3410508473834,3416121962981)⟩⟩])

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB0T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB0T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (37/64:ℚ) (3146776459856,3164067028742)⟩ ![
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15588509504268,15621499138391), powerIntervalFromScaled (21258582509/17131648000:ℚ) (15734169963558,15768166197857)⟩,⟨powerIntervalFromScaled (37176137831296701/500000000000000000:ℚ) (215682716113,216951490154), powerIntervalFromScaled (57100542005875019/500000000000000000:ℚ) (406388830207,408383735978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14290605700001,14314921569535), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14475363926273,14500881164967)⟩,⟨powerIntervalFromScaled (6263709638624981/500000000000000000:ℚ) (15562573968,15717165483), powerIntervalFromScaled (27719052382053299/500000000000000000:ℚ) (139836931878,140752751607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19198434804021,19258156346117), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19467220326166,19529070894367)⟩,⟨powerIntervalFromScaled (217672402818946701/500000000000000000:ℚ) (2929876106423,2935380106413), powerIntervalFromScaled (245145776831375019/500000000000000000:ℚ) (3491819215112,3497440552480)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3146776459856,3164067028742), powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780)⟩ ![
    ⟨⟨powerIntervalFromScaled (21258582509/17131648000:ℚ) (15734169963558,15768166197857), powerIntervalFromScaled (10676263307/8565824000:ℚ) (15880540206863,15915554459475)⟩,⟨powerIntervalFromScaled (3418285798804309/50000000000000000:ℚ) (190545849469,191703067139), powerIntervalFromScaled (6812913209124921/62500000000000000:ℚ) (379399756797,381302234646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14475363926273,14500881164967), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14661365718964,14688103830142)⟩,⟨powerIntervalFromScaled (858653224206329/62500000000000000:ℚ) (17833701619,18007102979), powerIntervalFromScaled (2875744387620691/50000000000000000:ℚ) (147638442792,148593022640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19467220326166,19529070894367), powerIntervalFromScaled (3552307633/2569747200:ℚ) (19737963964531,19801977076675)⟩,⟨powerIntervalFromScaled (22083537611844309/50000000000000000:ℚ) (2992939884048,2998464729477), powerIntervalFromScaled (31103054566624921/62500000000000000:ℚ) (3569444682490,3575070810117)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780), powerIntervalFromScaled (39/64:ℚ) (3516467239286,3533928263758)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676263307/8565824000:ℚ) (15880540206863,15915554459475), powerIntervalFromScaled (21446470719/17131648000:ℚ) (16027620547223,16063664273138)⟩,⟨powerIntervalFromScaled (30923232155287049/500000000000000000:ℚ) (164342743261,165378224558), powerIntervalFromScaled (51638600586293767/500000000000000000:ℚ) (350334392444,352134028765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14661365718964,14688103830142), powerIntervalFromScaled (124081079039/102789888000:ℚ) (14848611834379,14876590410069)⟩,⟨powerIntervalFromScaled (7715092567156233/500000000000000000:ℚ) (21168531233,21368756911), powerIntervalFromScaled (30035492239662951/500000000000000000:ℚ) (157426026913,158428341998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (19737963964531,19801977076675), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20010667007412,20076876334472)⟩,⟨powerIntervalFromScaled (223794420038687049/500000000000000000:ℚ) (3052328509612,3057871126830), powerIntervalFromScaled (252299203652993767/500000000000000000:ℚ) (3643271448531,3648899736362)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3516467239286,3533928263758), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (21446470719/17131648000:ℚ) (16027620547223,16063664273138), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16175411296440,16212495987368)⟩,⟨powerIntervalFromScaled (27396490854660337/500000000000000000:ℚ) (137441460126,138345245956), powerIntervalFromScaled (48505552314878533/500000000000000000:ℚ) (319415122341,321101283906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (14848611834379,14876590410069), powerIntervalFromScaled (1040238779/856582400:ℚ) (15037103024705,15066341745207)⟩,⟨powerIntervalFromScaled (8802159793171467/500000000000000000:ℚ) (25715787981,25951303108), powerIntervalFromScaled (31553944787539663/500000000000000000:ℚ) (169314800079,170373845376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20010667007412,20076876334472), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20285330735530,20353770100808)⟩,⟨powerIntervalFromScaled (226548813864110337/500000000000000000:ℚ) (3107946915544,3113504573210), powerIntervalFromScaled (255569257986878533/500000000000000000:ℚ) (3713192533701,3718820757692)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB0T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB0T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182)⟩ ![
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16175411296440,16212495987368), powerIntervalFromScaled (10864151517/8565824000:ℚ) (16473125262541,16512326504863)⟩,⟨powerIntervalFromScaled (12113598940178021/500000000000000000:ℚ) (41202517403,41549911163), powerIntervalFromScaled (52617134789865257/500000000000000000:ℚ) (360178477675,362013344811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15037103024705,15066341745207), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15417823618559,15449642020543)⟩,⟨powerIntervalFromScaled (517089426134743/500000000000000000:ℚ) (391718906,397843326), powerIntervalFromScaled (44801814646571979/500000000000000000:ℚ) (284075009248,285625810157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20285330735530,20353770100808), powerIntervalFromScaled (6075760097/4282912000:ℚ) (20840545333020,20913546849969)⟩,⟨powerIntervalFromScaled (217609570894678021/500000000000000000:ℚ) (2928627749443,2934131315987), powerIntervalFromScaled (272678152045165257/500000000000000000:ℚ) (4085921536092,4091516334182)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (10864151517/8565824000:ℚ) (16473125262541,16512326504863), powerIntervalFromScaled (5479047811/4282912000:ℚ) (16773684575237,16815048773231)⟩,⟨powerIntervalFromScaled (3107397368288767/500000000000000000:ℚ) (5529395327,5593163247), powerIntervalFromScaled (18029618296447513/200000000000000000:ℚ) (286626798180,288187589566)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15417823618559,15449642020543), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15803533437512,15838011290851)⟩,⟨powerIntervalFromScaled (1511131351152487/200000000000000000:ℚ) (7377779280,7459574074), powerIntervalFromScaled (49657684830811233/500000000000000000:ℚ) (330677964412,332405970511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (20840545333020,20913546849969), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21403617854697,21481318624692)⟩,⟨powerIntervalFromScaled (221478400892238767/500000000000000000:ℚ) (3005813492149,3011342341717), powerIntervalFromScaled (111355015325667513/200000000000000000:ℚ) (4212839586895,4218410889546)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (16773684575237,16815048773231), powerIntervalFromScaled (11052039727/8565824000:ℚ) (17077091685452,17120665532575)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (72888927377716347/1000000000000000000:ℚ) (209445881824,210687418357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15803533437512,15838011290851), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16194238355636,16231456121306)⟩,⟨powerIntervalFromScaled (16032013749183653/1000000000000000000:ℚ) (22398580401,22608488341), powerIntervalFromScaled (110978504617620937/1000000000000000000:ℚ) (389574669408,391512327700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21403617854697,21481318624692), powerIntervalFromScaled (18693022417/12848736000:ℚ) (21974558282801,22057096597729)⟩,⟨powerIntervalFromScaled (449029937100879063/1000000000000000000:ℚ) (3066846959721,3072393651392), powerIntervalFromScaled (566532033893116347/1000000000000000000:ℚ) (4322274206166,4327820550638)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (11052039727/8565824000:ℚ) (17077091685452,17120665532575), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17383349025271,17429179502169)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6680551506247729/125000000000000000:ℚ) (132477308445,133355950821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16194238355636,16231456121306), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16589944185485,16629983009085)⟩,⟨powerIntervalFromScaled (3309404657302271/125000000000000000:ℚ) (46968990170,47355518972), powerIntervalFromScaled (124603366336566889/1000000000000000000:ℚ) (462199710037,464377213720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (21974558282801,22057096597729), powerIntervalFromScaled (157715779/107072800:ℚ) (22553376486874,22640891817088)⟩,⟨powerIntervalFromScaled (453428626379933111/1000000000000000000:ℚ) (3111299084890,3116857600149), powerIntervalFromScaled (71826955442735229/125000000000000000:ℚ) (4413623428167,4419145691326)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB0T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB0T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17383349025271,17429179502169), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18004424029677,18054909847053)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1185083300926279/10000000000000000:ℚ) (429217001126,431287930153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16589944185485,16629983009085), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17396381530989,17442308614145)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1978488140712279/10000000000000000:ℚ) (914648323211,917998974686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22553376486874,22640891817088), powerIntervalFromScaled (9695817803/6424368000:ℚ) (23734685153412,23832577580482)⟩,⟨powerIntervalFromScaled (3984944160676721/10000000000000000:ℚ) (2571266647200,2576611224097), powerIntervalFromScaled (64100109979457577/100000000000000000:ℚ) (5186647852780,5191856124639)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18004424029677,18054909847053), powerIntervalFromScaled (2880440063/2141456000:ℚ) (18636928679695,18692261157977)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (179182949939491609/1000000000000000000:ℚ) (790175707130,793247759086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17396381530989,17442308614145), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18222890794038,18275038778450)⟩,⟨powerIntervalFromScaled (13913458193036829/500000000000000000:ℚ) (50551514364,50961798142), powerIntervalFromScaled (239987199808291609/1000000000000000000:ℚ) (1216296744336,1220220599788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (23734685153412,23832577580482), powerIntervalFromScaled (4964344433/3212184000:ℚ) (24947620655123,25056461912433)⟩,⟨powerIntervalFromScaled (393843162434008391/1000000000000000000:ℚ) (2527086596704,2532406441657), powerIntervalFromScaled (325157698506113171/500000000000000000:ℚ) (5298287035578,5303434741832)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (18636928679695,18692261157977), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (195843566015362769/500000000000000000:ℚ) (2506691436707,2511999467099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18222890794038,18275038778450), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (216545460298212769/500000000000000000:ℚ) (2907511879560,2913007990808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (24947620655123,25056461912433), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (119691032756037231/500000000000000000:ℚ) (1211772097314,1215688282724), powerIntervalFromScaled (781627614589416861/1000000000000000000:ℚ) (6951002796093,6954868836193)⟩⟩])

private theorem secondRRRChecked : secondRRR.check smallRowParametersB0T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB0T17Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB0T17Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB0T17Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB0T17Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB0T17Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB0T17Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB0T17Pack4Fast.wy smallRowParametersB0T17Pack4Fast.wz smallRowParametersB0T17Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB0T18Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(31/10:ℚ), (311/100:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(18788821/53536400:ℚ),(747574441/1606092000:ℚ)],![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(9203441273129/8000000000000:ℚ),(4769953273129/8000000000000:ℚ),(-69361/200000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4529391799277,4546425010387), powerIntervalFromScaled (28611583/66920500:ℚ) (1664843892805,1679050236410)⟩,⟨powerIntervalFromScaled (83242194640137231/500000000000000000:ℚ) (708922894070,711797120778), powerIntervalFromScaled (96776584278507577/100000000000000000:ℚ) (9527835209373,9528539773122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1925250890024,1940342463551), powerIntervalFromScaled (273875517/1070728000:ℚ) (563137238379,570867746188)⟩,⟨powerIntervalFromScaled (28156861918837231/500000000000000000:ℚ) (143109561144,144041719562), powerIntervalFromScaled (70715758810147577/100000000000000000:ℚ) (5995939696475,6000630321829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1925250890024,1940342463551), powerIntervalFromScaled (85843723/377904000:ℚ) (438379349112,444925008022)⟩,⟨powerIntervalFromScaled (21918967455487231/500000000000000000:ℚ) (98880814224,99581151336), powerIntervalFromScaled (70715758810147577/100000000000000000:ℚ) (5995939696475,6000630321829)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1664843892805,1679050236410), powerIntervalFromScaled (44982853/267682000:ℚ) (232088016870,236264482517)⟩,⟨powerIntervalFromScaled (534561599786833111/1000000000000000000:ℚ) (3967097559779,3972708895729), powerIntervalFromScaled (258592250190732311/250000000000000000:ℚ) (10510677438493,10511479031675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273875517/1070728000:ℚ) (563137238379,570867746188), powerIntervalFromScaled (85987307/1606092000:ℚ) (20772123201,21389185676)⟩,⟨powerIntervalFromScaled (513430010419933111/1000000000000000000:ℚ) (3737792416030,3743420136922), powerIntervalFromScaled (230887687935182311/250000000000000000:ℚ) (8892287834501,8893884004436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85843723/377904000:ℚ) (438379349112,444925008022), powerIntervalFromScaled (3978399/1070728000:ℚ) (74603904,78897144)⟩,⟨powerIntervalFromScaled (511344908385433111/1000000000000000000:ℚ) (3715406070437,3721034259335), powerIntervalFromScaled (227739119481032311/250000000000000000:ℚ) (8713864149717,8715698367423)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB0T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (232088016870,236264482517), powerIntervalFromScaled (12240313/133841000:ℚ) (64289355164,65845641970)⟩,⟨powerIntervalFromScaled (214515610561560241/250000000000000000:ℚ) (7977397324811,7980153764053), powerIntervalFromScaled (272701054922087333/250000000000000000:ℚ) (11366749585191,11368979421965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (20772123201,21389185676), powerIntervalFromScaled (477677323/3212184000:ℚ) (179318535215,182768707465)⟩,⟨powerIntervalFromScaled (211592533924185241/250000000000000000:ℚ) (7817452484906,7820395804301), powerIntervalFromScaled (267329172501062333/250000000000000000:ℚ) (11038265145961,11039934833801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (74603904,78897144), powerIntervalFromScaled (1507084079/6424368000:ℚ) (469189107709,476041539087)⟩,⟨powerIntervalFromScaled (204260713133635241/250000000000000000:ℚ) (7420901402867,7424286275368), powerIntervalFromScaled (266792577761562333/250000000000000000:ℚ) (11005623494880,11007238332201)⟩⟩]) (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (64289355164,65845641970), powerIntervalFromScaled (167385983/1070728000:ℚ) (199261890597,202994301895)⟩,⟨powerIntervalFromScaled (523016811007535161/500000000000000000:ℚ) (10685847756624,10686933169484), powerIntervalFromScaled (1088283208786069033/1000000000000000000:ℚ) (11328050194184,11330213273836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (179318535215,182768707465), powerIntervalFromScaled (853453743/4282912000:ℚ) (332521832013,337929228022)⟩,⟨powerIntervalFromScaled (516270064701185161/500000000000000000:ℚ) (10483297387770,10484055021151), powerIntervalFromScaled (1076780290780969033/1000000000000000000:ℚ) (11152011544801,11153873524307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (469189107709,476041539087), powerIntervalFromScaled (7511550001/25697472000:ℚ) (746312352142,755548309211)⟩,⟨powerIntervalFromScaled (495389110641735161/500000000000000000:ℚ) (9864168361470,9864374608732), powerIntervalFromScaled (1047793233531569033/1000000000000000000:ℚ) (10712352957542,10713481700836)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (199261890597,202994301895), powerIntervalFromScaled (118424731/535364000:ℚ) (414489699376,420790387039)⟩,⟨powerIntervalFromScaled (1052076417652533071/1000000000000000000:ℚ) (10776959150180,10778193931898), powerIntervalFromScaled (218749266758831027/200000000000000000:ℚ) (11411966849860,11414274943162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (332521832013,337929228022), powerIntervalFromScaled (1605006583/6424368000:ℚ) (535838507471,543322207358)⟩,⟨powerIntervalFromScaled (1039823235620633071/1000000000000000000:ℚ) (10592469057357,10593402620683), powerIntervalFromScaled (216084067930511027/200000000000000000:ℚ) (11207622302693,11209578942614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (746312352142,755548309211), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1091565100337,1103084160150)⟩,⟨powerIntervalFromScaled (983847040341433071/1000000000000000000:ℚ) (9762471209479,9762830007070), powerIntervalFromScaled (207808257527931027/200000000000000000:ℚ) (10580730463562,10581645027052)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (414489699376,420790387039), powerIntervalFromScaled (18788821/53536400:ℚ) (1097686365252,1109240622965)⟩,⟨powerIntervalFromScaled (250613480891278823/250000000000000000:ℚ) (10036190228448,10036245741752), powerIntervalFromScaled (543120515031312769/500000000000000000:ℚ) (11296732362035,11298841566299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (535838507471,543322207358), powerIntervalFromScaled (18788821/53536400:ℚ) (1097686365252,1109240622965)⟩,⟨powerIntervalFromScaled (250613480891278823/250000000000000000:ℚ) (10036190228448,10036245741752), powerIntervalFromScaled (537053074626562769/500000000000000000:ℚ) (11111214127878,11113006932534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1091565100337,1103084160150), powerIntervalFromScaled (747574441/1606092000:ℚ) (1991752150007,2007041970487)⟩,⟨powerIntervalFromScaled (228168447203228823/250000000000000000:ℚ) (8738124624998,8739926800212), powerIntervalFromScaled (509266744983262769/500000000000000000:ℚ) (10274367193284,10274793013017)⟩⟩]))

private theorem firstLRChecked : firstLR.check smallRowParametersB0T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  by decide +kernel

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB0T18Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1097686365252,1109240622965), powerIntervalFromScaled (257351689/535364000:ℚ) (2131877676070,2147551084443)⟩,⟨powerIntervalFromScaled (9129348915557/10000000000000:ℚ) (8741815132300,8743612424187), powerIntervalFromScaled (258058344403296177/250000000000000000:ℚ) (10478707253093,10479457527550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1097686365252,1109240622965), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1872831243134,1887758869722)⟩,⟨powerIntervalFromScaled (4694570565139/5000000000000:ℚ) (9111514396281,9112810607472), powerIntervalFromScaled (258058344403296177/250000000000000000:ℚ) (10478707253093,10479457527550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1991752150007,2007041970487), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3178712583267,3196025677635)⟩,⟨powerIntervalFromScaled (1616174864473/2000000000000:ℚ) (7301143784239,7304655719462), powerIntervalFromScaled (235706699784421177/250000000000000000:ℚ) (9167620807125,9168838948164)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/535364000:ℚ) (2131877676070,2147551084443), powerIntervalFromScaled (10212974/16730125:ℚ) (3529619705391,3547083278525)⟩,⟨powerIntervalFromScaled (157399829858728973/200000000000000000:ℚ) (7021634151051,7025430886417), powerIntervalFromScaled (487929590094214839/500000000000000000:ℚ) (9645692548084,9646224523148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1872831243134,1887758869722), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2867357881683,2884383997688)⟩,⟨powerIntervalFromScaled (170653815475468973/200000000000000000:ℚ) (7911700159861,7914533958185), powerIntervalFromScaled (500881911741014839/500000000000000000:ℚ) (10026008450606,10026048325506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3178712583267,3196025677635), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4659574733740,4676469435600)⟩,⟨powerIntervalFromScaled (134812106717228973/200000000000000000:ℚ) (5586334634143,5591309648648), powerIntervalFromScaled (435587844734364839/500000000000000000:ℚ) (8158018300970,8160557819283)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3529619705391,3547083278525), powerIntervalFromScaled (396278647/535364000:ℚ) (5300681144133,5316651153796)⟩,⟨powerIntervalFromScaled (164134278295937667/250000000000000000:ℚ) (5373285186638,5378390182360), powerIntervalFromScaled (918493765282067169/1000000000000000000:ℚ) (8820505128160,8822197731927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2867357881683,2884383997688), powerIntervalFromScaled (1401204777/2141456000:ℚ) (4086223126953,4103591796283)⟩,⟨powerIntervalFromScaled (194460762233762667/250000000000000000:ℚ) (6901377326578,6905291405072), powerIntervalFromScaled (984719947652867169/1000000000000000000:ℚ) (9775260146024,9775599848183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4659574733740,4676469435600), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6440286979051,6453731340733)⟩,⟨powerIntervalFromScaled (135707273622512667/250000000000000000:ℚ) (4058001658102,4063600822594), powerIntervalFromScaled (805498262447167169/1000000000000000000:ℚ) (7266637050346,7270185042596)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (396278647/535364000:ℚ) (5300681144133,5316651153796), powerIntervalFromScaled (232871063/267682000:ℚ) (7453106268706,7463496783846)⟩,⟨powerIntervalFromScaled (261851426904350139/500000000000000000:ℚ) (3848715993206,3854338394660), powerIntervalFromScaled (215166219785864759/250000000000000000:ℚ) (8013139277251,8015853282538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (4086223126953,4103591796283), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5533626283629,5549166916542)⟩,⟨powerIntervalFromScaled (357567920269550139/500000000000000000:ℚ) (6096067338609,6100681827012), powerIntervalFromScaled (245527670215364759/250000000000000000:ℚ) (9737047926224,9737444607869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6440286979051,6453731340733), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8525969746488,8532415888722)⟩,⟨powerIntervalFromScaled (208405471660550139/500000000000000000:ℚ) (2747626762994,2753058688321), powerIntervalFromScaled (186676073912914759/250000000000000000:ℚ) (6497454469172,6501738922605)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB0T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7453106268706,7463496783846), powerIntervalFromScaled (107041121/107072800:ℚ) (9993758292091,9993787864458)⟩,⟨powerIntervalFromScaled (97384309108067689/250000000000000000:ℚ) (2486407471154,2491703499630), powerIntervalFromScaled (401329223071189663/500000000000000000:ℚ) (7228850558138,7232437747420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5533626283629,5549166916542), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7213220127995,7224396264830)⟩,⟨powerIntervalFromScaled (166619099098767689/250000000000000000:ℚ) (5493798931112,5498831954996), powerIntervalFromScaled (497303222325039663/500000000000000000:ℚ) (9920483191389,9920604274261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8525969746488,8532415888722), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10916568419305,10921128160476)⟩,⟨powerIntervalFromScaled (74200801707617689/250000000000000000:ℚ) (1664420879416,1668989875941), powerIntervalFromScaled (347686049182089663/500000000000000000:ℚ) (5849013489772,5853811201060)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (107041121/107072800:ℚ) (9993758292091,9993787864458), powerIntervalFromScaled (1139874689/1070728000:ℚ) (11404432941101,11411572016743)⟩,⟨powerIntervalFromScaled (202420589616134743/500000000000000000:ℚ) (2631948496826,2637325154525), powerIntervalFromScaled (320860951154211233/500000000000000000:ℚ) (5195259830903,5200463560356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7213220127995,7224396264830), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8141114161890,8149053033250)⟩,⟨powerIntervalFromScaled (365546538790784743/500000000000000000:ℚ) (6297928902470,6302382298982), powerIntervalFromScaled (459887859359011233/500000000000000000:ℚ) (8838684386291,8840352651855)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10916568419305,10921128160476), powerIntervalFromScaled (28276541591/25697472000:ℚ) (12224338532925,12236035473170)⟩,⟨powerIntervalFromScaled (161197416794784743/500000000000000000:ℚ) (1880559835087,1885370203787), powerIntervalFromScaled (274720444793511233/500000000000000000:ℚ) (4131177189889,4136764291848)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/1070728000:ℚ) (11404432941101,11411572016743), powerIntervalFromScaled (151167271/133841000:ℚ) (12912908098531,12928637128121)⟩,⟨powerIntervalFromScaled (346313913067683653/1000000000000000000:ℚ) (2090113694533,2095121663224), powerIntervalFromScaled (603583907790066889/1000000000000000000:ℚ) (4745992098326,4751402785823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8141114161890,8149053033250), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9128243250162,9132190092707)⟩,⟨powerIntervalFromScaled (725958616609083653/1000000000000000000:ℚ) (6232745859021,6237252369673), powerIntervalFromScaled (929915785711166889/1000000000000000000:ℚ) (8982904292093,8984377464233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28276541591/25697472000:ℚ) (12224338532925,12236035473170), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13609801889061,13629790893215)⟩,⟨powerIntervalFromScaled (276198536558283653/1000000000000000000:ℚ) (1496705355739,1501057674785), powerIntervalFromScaled (521593348607666889/1000000000000000000:ℚ) (3825852798489,3831476700928)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB0T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (12912908098531,12928637128121), powerIntervalFromScaled (1278801647/1070728000:ℚ) (14519794070978,14545601902899)⟩,⟨powerIntervalFromScaled (28769646796372423/100000000000000000:ℚ) (1589587014618,1594062691780), powerIntervalFromScaled (5655524227666279/10000000000000000:ℚ) (4311245995276,4316795048585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9128243250162,9132190092707), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10174125642576,10174962024128)⟩,⟨powerIntervalFromScaled (72476045584082423/100000000000000000:ℚ) (6217566469575,6222085200002), powerIntervalFromScaled (9440189076035279/10000000000000000:ℚ) (9184737252916,9185931472500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13609801889061,13629790893215), powerIntervalFromScaled (10414322987/8565824000:ℚ) (15073356863950,15102839260163)⟩,⟨powerIntervalFromScaled (23197273223732423/100000000000000000:ℚ) (1156815371980,1160636301480), powerIntervalFromScaled (4958630437136279/10000000000000000:ℚ) (3550552221741,3556177423324)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (1278801647/1070728000:ℚ) (14519794070978,14545601902899), powerIntervalFromScaled (674132563/535364000:ℚ) (16225642281469,16263082252077)⟩,⟨powerIntervalFromScaled (114511284511686829/500000000000000000:ℚ) (1135163494458,1138945807233), powerIntervalFromScaled (527645945809391609/1000000000000000000:ℚ) (3891569569218,3897188598968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10174125642576,10174962024128), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11275163093856,11281608812492)⟩,⟨powerIntervalFromScaled (363584956490936829/500000000000000000:ℚ) (6248103793816,6252597883487), powerIntervalFromScaled (962212788649591609/1000000000000000000:ℚ) (9447240984787,9448062289951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10414322987/8565824000:ℚ) (15073356863950,15102839260163), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16615384335493,16655606086801)⟩,⟨powerIntervalFromScaled (94885092775486829/500000000000000000:ℚ) (860056577131,863288460749), powerIntervalFromScaled (472289666512191609/1000000000000000000:ℚ) (3304224956684,3309823706356)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16225642281469,16263082252077), powerIntervalFromScaled (283545721/214145600:ℚ) (18030977801339,18081664972577)⟩,⟨powerIntervalFromScaled (170322013697483139/1000000000000000000:ℚ) (733177706781,736112410828), powerIntervalFromScaled (489883527137055417/1000000000000000000:ℚ) (3487530353228,3493151349549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11275163093856,11281608812492), powerIntervalFromScaled (950273073/856582400:ℚ) (12435592449715,12448507155650)⟩,⟨powerIntervalFromScaled (733637795390183139/1000000000000000000:ℚ) (6330315599561,6334742222008), powerIntervalFromScaled (984931445898355417/1000000000000000000:ℚ) (9778359612648,9778694683082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16615384335493,16655606086801), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18236249231210,18288499260252)⟩,⟨powerIntervalFromScaled (149638584929983139/1000000000000000000:ℚ) (605629760479,608231617167), powerIntervalFromScaled (450909321734655417/1000000000000000000:ℚ) (3085814330584,3091366186977)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (283545721/214145600:ℚ) (18030977801339,18081664972577), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (11162135981304531/100000000000000000:ℚ) (392910510537,394859613458), powerIntervalFromScaled (226141109933162769/500000000000000000:ℚ) (3099693895284,3105249417987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12435592449715,12448507155650), powerIntervalFromScaled (232871063/200761500:ℚ) (13655691498464,13675967114847)⟩,⟨powerIntervalFromScaled (74421570074944531/100000000000000000:ℚ) (6465513635774,6469825771073), powerIntervalFromScaled (505910377514362769/500000000000000000:ℚ) (10174717119436,10174986966243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18236249231210,18288499260252), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (11162135981304531/100000000000000000:ℚ) (392910510537,394859613458), powerIntervalFromScaled (215877538439612769/500000000000000000:ℚ) (2894283055552,2899774376767)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB0T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB0T18Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB0T18Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB0T18Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4529391799277,4546425010387), powerIntervalFromScaled (829583349/1070728000:ℚ) (5836757213915,5851669913883)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (292583495694262769/500000000000000000:ℚ) (4533782552061,4539268747828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1925250890024,1940342463551), powerIntervalFromScaled (1753110803/3212184000:ℚ) (2786691465333,2803617731338)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (32059825274397577/100000000000000000:ℚ) (1865110454408,1869904886767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1925250890024,1940342463551), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3104102846978,3121360914767)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (32059825274397577/100000000000000000:ℚ) (1865110454408,1869904886767)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5836757213915,5851669913883), powerIntervalFromScaled (461763727/535364000:ℚ) (7319409960601,7330242903925)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (70697063932607311/250000000000000000:ℚ) (1549717357310,1554141129763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1753110803/3212184000:ℚ) (2786691465333,2803617731338), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3816773810817,3834236569501)⟩,⟨powerIntervalFromScaled (127929141149733111/1000000000000000000:ℚ) (480525962992,482761105375), powerIntervalFromScaled (146948707647157311/250000000000000000:ℚ) (4563870031091,4569346428633)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3104102846978,3121360914767), powerIntervalFromScaled (739617643/1070728000:ℚ) (4581232113654,4598212263357)⟩,⟨powerIntervalFromScaled (51531571764133111/1000000000000000000:ℚ) (125537941459,126380954289), powerIntervalFromScaled (139013423106032311/250000000000000000:ℚ) (4204784501691,4210357471100)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB0T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7319409960601,7330242903925), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8127127921783,8135119447731)⟩,⟨powerIntervalFromScaled (12783765417535241/250000000000000000:ℚ) (124114627141,124950260280), powerIntervalFromScaled (126693235873299861/500000000000000000:ℚ) (1317864529840,1321953949745)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3816773810817,3834236569501), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4395943696425,4413100496191)⟩,⟨powerIntervalFromScaled (105834239206035241/250000000000000000:ℚ) (2811368014699,2816827189776), powerIntervalFromScaled (301825043362499861/500000000000000000:ℚ) (4746760278099,4752170665522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4581232113654,4598212263357), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5433608585487,5449339375899)⟩,⟨powerIntervalFromScaled (79928267213335241/250000000000000000:ℚ) (1857513604021,1862300128349), powerIntervalFromScaled (263602128220649861/500000000000000000:ℚ) (3886761674401,3892381118509)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8127127921783,8135119447731), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8547692821432,8554052226287)⟩,⟨powerIntervalFromScaled (128519041550132831/1000000000000000000:ℚ) (483800460226,486045787300), powerIntervalFromScaled (109038659918830749/500000000000000000:ℚ) (1055998060648,1059633700785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4395943696425,4413100496191), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4701702788548,4718548956662)⟩,⟨powerIntervalFromScaled (512069368512632831/1000000000000000000:ℚ) (3723179195868,3728807245568), powerIntervalFromScaled (295597871186730749/500000000000000000:ℚ) (4602903984395,4608367218758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5433608585487,5449339375899), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5888556151433,5903353992245)⟩,⟨powerIntervalFromScaled (393588864954332831/1000000000000000000:ℚ) (2524678275049,2529996738053), powerIntervalFromScaled (243714626733630749/500000000000000000:ℚ) (3461768817967,3467387595709)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8547692821432,8554052226287), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8979434362547,8984016668592)⟩,⟨powerIntervalFromScaled (131254772947267579/1000000000000000000:ℚ) (499079713348,501372117947), powerIntervalFromScaled (53102122323362333/250000000000000000:ℚ) (1015728229209,1019285812294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4701702788548,4718548956662), powerIntervalFromScaled (2316775433/3212184000:ℚ) (5018295572775,5034720918434)⟩,⟨powerIntervalFromScaled (526184347963067579/1000000000000000000:ℚ) (3875667053915,3881287419475), powerIntervalFromScaled (149251873145462333/250000000000000000:ℚ) (4669855982510,4675295463387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5888556151433,5903353992245), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6362785114712,6376433549147)⟩,⟨powerIntervalFromScaled (392013084891767579/1000000000000000000:ℚ) (2509771394739,2515081225519), powerIntervalFromScaled (119580539073337333/250000000000000000:ℚ) (3366715742897,3372323781452)⟩⟩]))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB0T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8979434362547,8984016668592), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9422381295643,9425038569456)⟩,⟨powerIntervalFromScaled (61914597629485161/500000000000000000:ℚ) (457966833463,460130867293), powerIntervalFromScaled (196768708047769033/1000000000000000000:ℚ) (907286861358,910621795483)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (5018295572775,5034720918434), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5345758921783,5361649556107)⟩,⟨powerIntervalFromScaled (265084048296935161/500000000000000000:ℚ) (3919060485539,3924676971983), powerIntervalFromScaled (592882587024969033/1000000000000000000:ℚ) (4622304483246,4627760986825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6362785114712,6376433549147), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6856373505825,6868648174346)⟩,⟨powerIntervalFromScaled (189734117384985161/500000000000000000:ℚ) (2392118959583,2397355841172), powerIntervalFromScaled (458433632831269033/1000000000000000000:ℚ) (3162128787185,3167699632930)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (5/32:ℚ) (199049116787,202778569330)⟩ ![
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9422381295643,9425038569456), powerIntervalFromScaled (8421604787/8565824000:ℚ) (9648065608131,9649703982040)⟩,⟨powerIntervalFromScaled (129185058152433071/1000000000000000000:ℚ) (487506083807,489762895525), powerIntervalFromScaled (163005300584746797/1000000000000000000:ℚ) (687162881542,689981770193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5345758921783,5361649556107), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5513578309902,5529157749039)⟩,⟨powerIntervalFromScaled (541239681452533071/1000000000000000000:ℚ) (4040473945414,4046075701168), powerIntervalFromScaled (570667537970746797/1000000000000000000:ℚ) (4368930678132,4374465087914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6856373505825,6868648174346), powerIntervalFromScaled (8744993143/10278988800:ℚ) (7110451192815,7121952435898)⟩,⟨powerIntervalFromScaled (381960212766633071/1000000000000000000:ℚ) (2415344813815,2420596784195), powerIntervalFromScaled (419606079566546797/1000000000000000000:ℚ) (2774869834392,2780313680019)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (199049116787,202778569330), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (8421604787/8565824000:ℚ) (9648065608131,9649703982040), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9876561786450,9877143193184)⟩,⟨powerIntervalFromScaled (11710854419682523/100000000000000000:ℚ) (421754121783,423800407503), powerIntervalFromScaled (29773192408151027/200000000000000000:ℚ) (601019357634,603608459267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5513578309902,5529157749039), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5684128723112,5699367148121)⟩,⟨powerIntervalFromScaled (53488614870312523/100000000000000000:ℚ) (3970653549144,3976264468344), powerIntervalFromScaled (112462938372731027/200000000000000000:ℚ) (4274861185032,4280418869065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8744993143/10278988800:ℚ) (7110451192815,7121952435898), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7369396890148,7380065755626)⟩,⟨powerIntervalFromScaled (36681628795262523/100000000000000000:ℚ) (2275323690204,2280479395736), powerIntervalFromScaled (80525480714471027/200000000000000000:ℚ) (2610730598410,2616096284675)⟩⟩]))

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB0T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (1/16:ℚ) (28794320649,29603839191)⟩ ![
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9876561786450,9877143193184), powerIntervalFromScaled (4351718551/4282912000:ℚ) (10340355296102,10342003440612)⟩,⟨powerIntervalFromScaled (19794410450103823/250000000000000000:ℚ) (236661488983,238019893191), powerIntervalFromScaled (136786714609732919/1000000000000000000:ℚ) (530439993242,532826799294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5684128723112,5699367148121), powerIntervalFromScaled (10112598677/12848736000:ℚ) (6033439933436,6047905126378)⟩,⟨powerIntervalFromScaled (127146868305953823/250000000000000000:ℚ) (3685868037593,3691496528256), powerIntervalFromScaled (556030020943532919/1000000000000000000:ℚ) (4204520266636,4210093290321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7369396890148,7380065755626), powerIntervalFromScaled (22983844519/25697472000:ℚ) (7901928527695,7910752086721)⟩,⟨powerIntervalFromScaled (80575694297378823/250000000000000000:ℚ) (1879767213418,1884576769254), powerIntervalFromScaled (387503204239932919/1000000000000000000:ℚ) (2467265671044,2472550141295)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (28794320649,29603839191), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/4282912000:ℚ) (10340355296102,10342003440612), powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815)⟩,⟨powerIntervalFromScaled (42478271976770121/1000000000000000000:ℚ) (94387168100,95062437558), powerIntervalFromScaled (46827235195012769/500000000000000000:ℚ) (303235598946,304860576770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (6033439933436,6047905126378), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (483622192477970121/1000000000000000000:ℚ) (3421929745857,3427544514726), powerIntervalFromScaled (262173003328312769/500000000000000000:ℚ) (3855695334930,3861317236764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/25697472000:ℚ) (7901928527695,7910752086721), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (278274504738370121/1000000000000000000:ℚ) (1513341532422,1517716579684), powerIntervalFromScaled (168748573615362769/500000000000000000:ℚ) (2012040987144,2016979276984)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB0T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB0T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB0T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB0T18Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815), powerIntervalFromScaled (2316775433/2141456000:ℚ) (11796876857497,11806163514299)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (15133024843221177/250000000000000000:ℚ) (159213153406,160224081828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7147358641316,7158743931151)⟩,⟨powerIntervalFromScaled (4118156068849/10000000000000:ℚ) (2699155746379,2704565438914), powerIntervalFromScaled (125657337824596177/250000000000000000:ℚ) (3622304165540,3627932074445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9617273920649,9619052790602)⟩,⟨powerIntervalFromScaled (828923604699/5000000000000:ℚ) (704529248651,707392385358), powerIntervalFromScaled (74149515595371177/250000000000000000:ℚ) (1662722928036,1667289865179)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/2141456000:ℚ) (11796876857497,11806163514299), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12823861463064,12839058952287)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (28439683616511027/200000000000000000:ℚ) (561708918978,564187019163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7147358641316,7158743931151), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7945281403280,7953947117739)⟩,⟨powerIntervalFromScaled (69262553074448973/200000000000000000:ℚ) (2090103469406,2095111429267), powerIntervalFromScaled (237155541831914839/500000000000000000:ℚ) (3325122802680,3330724858132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9617273920649,9619052790602), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10855386824439,10859630370220)⟩,⟨powerIntervalFromScaled (11148888024828973/200000000000000000:ℚ) (140979082799,141900617976), powerIntervalFromScaled (113659777865264839/500000000000000000:ℚ) (1122724938104,1126484781075)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB0T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12823861463064,12839058952287), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13354212378659,13372618684608)⟩,⟨powerIntervalFromScaled (56662586112867579/1000000000000000000:ℚ) (144420221705,145358891234), powerIntervalFromScaled (37264909974362333/250000000000000000:ℚ) (602174006411,604766307547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7945281403280,7953947117739), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8360928841354,8368025388848)⟩,⟨powerIntervalFromScaled (87849922419637667/250000000000000000:ℚ) (2135582303690,2140628785282), powerIntervalFromScaled (431195419865532421/1000000000000000000:ℚ) (2888746574570,2894235863651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10855386824439,10859630370220), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11502965244134,11510637527318)⟩,⟨powerIntervalFromScaled (9284618957887667/250000000000000000:ℚ) (77408369919,77985808975), powerIntervalFromScaled (140184877749632421/1000000000000000000:ℚ) (550007218953,552451475067)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13354212378659,13372618684608), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13623612056914,13643687237207)⟩,⟨powerIntervalFromScaled (87974649961782227/1000000000000000000:ℚ) (276484421085,278005294953), powerIntervalFromScaled (69889417868330749/500000000000000000:ℚ) (547657148766,550094562153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8360928841354,8368025388848), powerIntervalFromScaled (23889017449/25697472000:ℚ) (8572937148407,8579195428645)⟩,⟨powerIntervalFromScaled (183335172559769251/500000000000000000:ℚ) (2273987468248,2279142192875), powerIntervalFromScaled (411353703768717773/1000000000000000000:ℚ) (2694687856951,2700095433490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11502965244134,11510637527318), powerIntervalFromScaled (18562052257/17131648000:ℚ) (11834131256893,11843625063782)⟩,⟨powerIntervalFromScaled (20113690802919251/500000000000000000:ℚ) (87098027609,87731927907), powerIntervalFromScaled (97150063490717773/1000000000000000000:ℚ) (320090755135,321779443832)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13623612056914,13643687237207), powerIntervalFromScaled (2504663643/2141456000:ℚ) (13895831463908,13917618914392)⟩,⟨powerIntervalFromScaled (90905469870232831/1000000000000000000:ℚ) (290188701854,291763380171), powerIntervalFromScaled (145587309453081887/1000000000000000000:ℚ) (581581938344,584116663629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23889017449/25697472000:ℚ) (8572937148407,8579195428645), powerIntervalFromScaled (355453673/377904000:ℚ) (8787740054988,8793123778532)⟩,⟨powerIntervalFromScaled (366862204132918113/1000000000000000000:ℚ) (2275744141476,2280900155409), powerIntervalFromScaled (414162020980467169/1000000000000000000:ℚ) (2721888936452,2727309220633)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18562052257/17131648000:ℚ) (11834131256893,11843625063782), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12170224038343,12181611838604)⟩,⟨powerIntervalFromScaled (28013398125718113/1000000000000000000:ℚ) (51052400944,51465974207), powerIntervalFromScaled (88042610131867169/1000000000000000000:ℚ) (276799768907,278321892388)⟩⟩]))

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB0T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682)⟩ ![
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (13895831463908,13917618914392), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14170873257441,14194416684876)⟩,⟨powerIntervalFromScaled (45906070455348771/500000000000000000:ℚ) (294471335679,296062622093), powerIntervalFromScaled (74694568147149861/500000000000000000:ℚ) (604140006037,606737747103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8787740054988,8793123778532), powerIntervalFromScaled (24452682079/25697472000:ℚ) (9005341168914,9009813675563)⟩,⟨powerIntervalFromScaled (184535582318500139/500000000000000000:ℚ) (2296001010959,2301171742878), powerIntervalFromScaled (209498499990651229/500000000000000000:ℚ) (2768925994166,2774367274075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12170224038343,12181611838604), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12511250163117,12524605190750)⟩,⟨powerIntervalFromScaled (8796006559150139/500000000000000000:ℚ) (25689255118,25924568161), powerIntervalFromScaled (40374300822901229/500000000000000000:ℚ) (243625705813,245013219738)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14170873257441,14194416684876), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14448740072975,14474083492697)⟩,⟨powerIntervalFromScaled (1813527560284403/20000000000000000:ℚ) (289109800465,290680279549), powerIntervalFromScaled (18895316368758201/125000000000000000:ℚ) (614756707767,617383656601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24452682079/25697472000:ℚ) (9005341168914,9009813675563), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9225744060753,9229268322998)⟩,⟨powerIntervalFromScaled (46664873252479299/125000000000000000:ℚ) (2335117216919,2340315597733), powerIntervalFromScaled (8517536616769597/20000000000000000:ℚ) (2836302785715,2841772016290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12511250163117,12524605190750), powerIntervalFromScaled (567930197/503872000:ℚ) (12857216127925,12872612373160)⟩,⟨powerIntervalFromScaled (1123072625454299/125000000000000000:ℚ) (9527368977,9629230577), powerIntervalFromScaled (1505718628363597/20000000000000000:ℚ) (219692712223,220978851943)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822)⟩ ![
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14448740072975,14474083492697), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14729434524026,14756622257651)⟩,⟨powerIntervalFromScaled (43740569354718441/500000000000000000:ℚ) (274197919240,275709715937), powerIntervalFromScaled (150887289933969547/1000000000000000000:ℚ) (613105026313,615727449768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9225744060753,9229268322998), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9448952264631,9451490891037)⟩,⟨powerIntervalFromScaled (379625846727430453/1000000000000000000:ℚ) (2393585796567,2398823641264), powerIntervalFromScaled (217409231256381559/500000000000000000:ℚ) (2924648508449,2930150687914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12857216127925,12872612373160), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13208128353470,13225640554860)⟩,⟨powerIntervalFromScaled (2210880345130453/1000000000000000000:ℚ) (1202465140,1219173046), powerIntervalFromScaled (35835627897781559/500000000000000000:ℚ) (204301338163,205520193153)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14729434524026,14756622257651), powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713)⟩,⟨powerIntervalFromScaled (20552614711460241/250000000000000000:ℚ) (250164498553,251579065584), powerIntervalFromScaled (148544567917669039/1000000000000000000:ℚ) (599104881321,601688670492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9448952264631,9451490891037), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9674969279015,9676484517537)⟩,⟨powerIntervalFromScaled (388010567899930961/1000000000000000000:ℚ) (2472035883372,2477323255163), powerIntervalFromScaled (111459441773414759/250000000000000000:ℚ) (3034717118331,3040254651296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13208128353470,13225640554860), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13563993186310,13583696823002)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (17480039552439759/250000000000000000:ℚ) (196975889384,198162102956)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB0T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB0T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB0T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713), powerIntervalFromScaled (616963241/503872000:ℚ) (15299316679320,15330327219444)⟩,⟨powerIntervalFromScaled (18712329826307519/250000000000000000:ℚ) (217814523184,219092543341), powerIntervalFromScaled (36029174766582311/250000000000000000:ℚ) (572930669562,575440874490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9674969279015,9676484517537), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9903798567464,9904252308693)⟩,⟨powerIntervalFromScaled (99622698002192689/250000000000000000:ℚ) (2571232127931,2576576685961), powerIntervalFromScaled (114737418262117481/250000000000000000:ℚ) (3167384666555,3172956715672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13563993186310,13583696823002), powerIntervalFromScaled (20057201139/17131648000:ℚ) (13924816900637,13946788184824)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (17511820579742481/250000000000000000:ℚ) (197504783689,198693367787)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15299316679320,15330327219444), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15588509504268,15621499138391)⟩,⟨powerIntervalFromScaled (8172942039045631/125000000000000000:ℚ) (178404474337,179506022925), powerIntervalFromScaled (137587051968488703/1000000000000000000:ℚ) (535027870668,537428244738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9903798567464,9904252308693), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10134797339712,10135443559369)⟩,⟨powerIntervalFromScaled (411018505933711297/1000000000000000000:ℚ) (2691447055853,2696853090457), powerIntervalFromScaled (59271034359154369/125000000000000000:ℚ) (3323645019837,3329246848135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (13924816900637,13946788184824), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14290605700001,14314921569535)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9008305194491869/125000000000000000:ℚ) (205966433542,207192651229)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15588509504268,15621499138391), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16175411296440,16212495987368)⟩,⟨powerIntervalFromScaled (5440938706910337/500000000000000000:ℚ) (12641566415,12771200126), powerIntervalFromScaled (79317031481425019/500000000000000000:ℚ) (660135139534,662883819019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10134797339712,10135443559369), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10604231271081,10607194204435)⟩,⟨powerIntervalFromScaled (200948057665224981/500000000000000000:ℚ) (2603733760588,2609095771174), powerIntervalFromScaled (267244669520889663/500000000000000000:ℚ) (3966305959427,3971917387487)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14290605700001,14314921569535), powerIntervalFromScaled (1040238779/856582400:ℚ) (15037103024705,15066341745207)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (59454251506439663/500000000000000000:ℚ) (431358249050,433436211831)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB0T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16175411296440,16212495987368), powerIntervalFromScaled (5479047811/4282912000:ℚ) (16773684575237,16815048773231)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67753248208265257/500000000000000000:ℚ) (523127789414,525492844641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10604231271081,10607194204435), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11084810317521,11090247992200)⟩,⟨powerIntervalFromScaled (218486790843284743/500000000000000000:ℚ) (2946072044453,2951581594277), powerIntervalFromScaled (290337302204711233/500000000000000000:ℚ) (4482495847869,4487998041022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15037103024705,15066341745207), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15803533437512,15838011290851)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68693714523511233/500000000000000000:ℚ) (533882353621,536279345652)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (16773684575237,16815048773231), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17383349025271,17429179502169)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (103740324337116347/1000000000000000000:ℚ) (352655954502,354463937225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11084810317521,11090247992200), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11576558028348,11584631196961)⟩,⟨powerIntervalFromScaled (480714506183683653/1000000000000000000:ℚ) (3391602566350,3397213808524), powerIntervalFromScaled (635546170148066889/1000000000000000000:ℚ) (5121623300789,5126865162096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15803533437512,15838011290851), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16589944185485,16629983009085)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (163673858148966889/1000000000000000000:ℚ) (691327380570,694156940701)⟩⟩])

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB0T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB0T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17383349025271,17429179502169), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18004424029677,18054909847053)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1185083300926279/10000000000000000:ℚ) (429217001126,431287930153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11576558028348,11584631196961), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12079497514261,12090369609039)⟩,⟨powerIntervalFromScaled (53321969734972423/100000000000000000:ℚ) (3952405634875,3958018640969), powerIntervalFromScaled (6991874297849279/10000000000000000:ℚ) (5896449315757,5901213063438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16589944185485,16629983009085), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17396381530989,17442308614145)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1978488140712279/10000000000000000:ℚ) (914648323211,917998974686)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18004424029677,18054909847053), powerIntervalFromScaled (2880440063/2141456000:ℚ) (18636928679695,18692261157977)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (179182949939491609/1000000000000000000:ℚ) (790175707130,793247759086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12079497514261,12090369609039), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12593651464249,12607488553323)⟩,⟨powerIntervalFromScaled (297290969449386829/500000000000000000:ℚ) (4641875423903,4647325011480), powerIntervalFromScaled (771675601481091609/1000000000000000000:ℚ) (6820752301516,6824743262757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17396381530989,17442308614145), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18222890794038,18275038778450)⟩,⟨powerIntervalFromScaled (13913458193036829/500000000000000000:ℚ) (50551514364,50961798142), powerIntervalFromScaled (239987199808291609/1000000000000000000:ℚ) (1216296744336,1220220599788)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (18636928679695,18692261157977), powerIntervalFromScaled (5854824231/4282912000:ℚ) (19280881783796,19341254472298)⟩,⟨powerIntervalFromScaled (44363063725383139/1000000000000000000:ℚ) (100634309161,101344342121), powerIntervalFromScaled (248754887314455417/1000000000000000000:ℚ) (1282459984710,1286493102242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12593651464249,12607488553323), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13119042161506,13136012906759)⟩,⟨powerIntervalFromScaled (664887220279283139/1000000000000000000:ℚ) (5474472321108,5479517161281), powerIntervalFromScaled (853082608859055417/1000000000000000000:ℚ) (7909147992600,7911984779363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18222890794038,18275038778450), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19069516391930,19128223176196)⟩,⟨powerIntervalFromScaled (65666193335583139/1000000000000000000:ℚ) (179544162321,180650989135), powerIntervalFromScaled (290158675880155417/1000000000000000000:ℚ) (1609710335202,1614211626355)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (5854824231/4282912000:ℚ) (19280881783796,19341254472298), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (11162135981304531/100000000000000000:ℚ) (392910510537,394859613458), powerIntervalFromScaled (163645910810312769/500000000000000000:ℚ) (1922878718658,1927731750071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13119042161506,13136012906759), powerIntervalFromScaled (232871063/200761500:ℚ) (13655691498464,13675967114847)⟩,⟨powerIntervalFromScaled (74421570074944531/100000000000000000:ℚ) (6465513635774,6469825771073), powerIntervalFromScaled (471737891924812769/500000000000000000:ℚ) (9176937735371,9178142861382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19069516391930,19128223176196), powerIntervalFromScaled (371798021/267682000:ℚ) (19936301876388,20001910524211)⟩,⟨powerIntervalFromScaled (11162135981304531/100000000000000000:ℚ) (392910510537,394859613458), powerIntervalFromScaled (174214180403612769/500000000000000000:ℚ) (2108979247320,2114003377389)⟩⟩]))

private theorem secondRRRChecked : secondRRR.check smallRowParametersB0T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB0T18Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB0T18Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB0T18Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB0T18Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB0T18Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB0T18Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB0T18Pack4Fast.wy smallRowParametersB0T18Pack4Fast.wz smallRowParametersB0T18Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((31/10:ℚ)):ℝ)≤p → p≤(((311/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(747574441/1606092000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9263193273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5721769273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-489631/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((31/10:ℚ)):ℝ)≤p → p≤(((311/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(232871063/401523000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9009220273129/8000000000000:ℚ)):ℝ)*|u|^p+(((7434500273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-10157/15625:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((31/10:ℚ)):ℝ)≤p → p≤(((311/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(747574441/1606092000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9102608273129/8000000000000:ℚ)):ℝ)*|u|^p+(((2640392273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-60039/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((31/10:ℚ)):ℝ)≤p → p≤(((311/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(18788821/53536400:ℚ),(747574441/1606092000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9203441273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4769953273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-69361/200000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB0T15Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB0T16Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB0T17Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB0T18Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
