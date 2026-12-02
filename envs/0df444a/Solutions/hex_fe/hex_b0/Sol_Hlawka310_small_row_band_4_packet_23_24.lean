-- Prove2me | solution 1 for Hlawka310.small_row_band_4_packet_23_24
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T13:52:07.587574+00:00
-- url     : https://prove2.me/submissions/82b174e9-acd2-45c7-8ecc-b203342bddfb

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

def smallRowParametersB4T23Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(157/50:ℚ), (63/20:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(18788821/53536400:ℚ),(747574441/1606092000:ℚ)],![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(9188693273129/8000000000000:ℚ),(4778581273129/8000000000000:ℚ),(-341751/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4461894718863,4478674100745), powerIntervalFromScaled (28611583/66920500:ℚ) (1609210381616,1622941996762)⟩,⟨powerIntervalFromScaled (80460519080687231/500000000000000000:ℚ) (685284889059,688011243162), powerIntervalFromScaled (19360444202732657/20000000000000000:ℚ) (9534318984410,9534992487287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1866049292568,1880676799170), powerIntervalFromScaled (273875517/1070728000:ℚ) (533247967454,540568168101)⟩,⟨powerIntervalFromScaled (26662398372587231/500000000000000000:ℚ) (135530273782,136396510389), powerIntervalFromScaled (14164449599582657/20000000000000000:ℚ) (6027754452338,6032275941234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1866049292568,1880676799170), powerIntervalFromScaled (85843723/377904000:ℚ) (413145636000,419314517858)⟩,⟨powerIntervalFromScaled (20657281799887231/500000000000000000:ℚ) (93201393961,93849124475), powerIntervalFromScaled (14164449599582657/20000000000000000:ℚ) (6027754452338,6032275941234)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1609210381616,1622941996762), powerIntervalFromScaled (44982853/267682000:ℚ) (216107495736,219996389028)⟩,⟨powerIntervalFromScaled (108003052671713547/200000000000000000:ℚ) (4049133786237,4054559947900), powerIntervalFromScaled (517950708065459753/500000000000000000:ℚ) (10530361402156,10531168706976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273875517/1070728000:ℚ) (533247967454,540568168101), powerIntervalFromScaled (85987307/1606092000:ℚ) (18476829315,19025707151)⟩,⟨powerIntervalFromScaled (104050439343293547/200000000000000000:ℚ) (3833571839302,3839020209132), powerIntervalFromScaled (463832016632409753/500000000000000000:ℚ) (8956797114587,8958258931078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85843723/377904000:ℚ) (413145636000,419314517858), powerIntervalFromScaled (3978399/1070728000:ℚ) (59643445,63075754)⟩,⟨powerIntervalFromScaled (103679641241913547/200000000000000000:ℚ) (3813543216869,3818992753683), powerIntervalFromScaled (457769334120259753/500000000000000000:ℚ) (8785542898207,8787228040973)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB4T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (216107495736,219996389028), powerIntervalFromScaled (12240313/133841000:ℚ) (58423450611,59837738329)⟩,⟨powerIntervalFromScaled (432928078551036957/500000000000000000:ℚ) (8094961571656,8097496134434), powerIntervalFromScaled (1092441582350050551/1000000000000000000:ℚ) (11383029492213,11385217123713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (18476829315,19025707151), powerIntervalFromScaled (477677323/3212184000:ℚ) (166156965067,169353902569)⟩,⟨powerIntervalFromScaled (427452270339036957/500000000000000000:ℚ) (7945174302445,7947881846794), powerIntervalFromScaled (1072344514162350551/1000000000000000000:ℚ) (11077540005696,11079221805194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (59643445,63075754), powerIntervalFromScaled (1507084079/6424368000:ℚ) (442751666184,449217982984)⟩,⟨powerIntervalFromScaled (413459066318286957/500000000000000000:ℚ) (7566474923890,7569600988726), powerIntervalFromScaled (1070435979102750551/1000000000000000000:ℚ) (11048666376202,11050301008687)⟩⟩]) (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (58423450611,59837738329), powerIntervalFromScaled (167385983/1070728000:ℚ) (185006012898,188471394717)⟩,⟨powerIntervalFromScaled (525397825443348207/500000000000000000:ℚ) (10752928616258,10754086649132), powerIntervalFromScaled (1091005659812797189/1000000000000000000:ℚ) (11361115074350,11363266010226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (166156965067,169353902569), powerIntervalFromScaled (853453743/4282912000:ℚ) (311743780676,316813288640)⟩,⟨powerIntervalFromScaled (518980730747198207/500000000000000000:ℚ) (10561056884414,10561912147887), powerIntervalFromScaled (1080232308367197189/1000000000000000000:ℚ) (11197125351778,11199003689426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (442751666184,449217982984), powerIntervalFromScaled (7511550001/25697472000:ℚ) (710483826525,719276389185)⟩,⟨powerIntervalFromScaled (498857575719948207/500000000000000000:ℚ) (9966492556511,9966542106694), powerIntervalFromScaled (1052572838255497189/1000000000000000000:ℚ) (10779583975481,10780784474445)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (185006012898,188471394717), powerIntervalFromScaled (118424731/535364000:ℚ) (390216358648,396148065517)⟩,⟨powerIntervalFromScaled (528356282555388609/500000000000000000:ℚ) (10841755338163,10843055265862), powerIntervalFromScaled (548145344673710807/500000000000000000:ℚ) (11441838954159,11444125371443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (311743780676,316813288640), powerIntervalFromScaled (1605006583/6424368000:ℚ) (506920409260,514000229311)⟩,⟨powerIntervalFromScaled (522463674365688609/500000000000000000:ℚ) (10665061153308,10666079896345), powerIntervalFromScaled (541808456284810807/500000000000000000:ℚ) (11248563523083,11250526984109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (710483826525,719276389185), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1046679253894,1057724642691)⟩,⟨powerIntervalFromScaled (495277453696688609/500000000000000000:ℚ) (9861719475113,9861922884134), powerIntervalFromScaled (521871453992360807/500000000000000000:ℚ) (10647354023728,10648344826888)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (390216358648,396148065517), powerIntervalFromScaled (18788821/53536400:ℚ) (1052660397033,1063740710952)⟩,⟨powerIntervalFromScaled (1008146190239071281/1000000000000000000:ℚ) (10119576938273,10119755383756), powerIntervalFromScaled (544334182067712769/500000000000000000:ℚ) (11325472981641,11327564369155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (506920409260,514000229311), powerIntervalFromScaled (18788821/53536400:ℚ) (1052660397033,1063740710952)⟩,⟨powerIntervalFromScaled (1008146190239071281/1000000000000000000:ℚ) (10119576938273,10119755383756), powerIntervalFromScaled (538498979537112769/500000000000000000:ℚ) (11148040699173,11149838135575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1046679253894,1057724642691), powerIntervalFromScaled (747574441/1606092000:ℚ) (1931748820199,1946578021048)⟩,⟨powerIntervalFromScaled (919862459229471281/1000000000000000000:ℚ) (8846489714887,8848095940244), powerIntervalFromScaled (511511037305412769/500000000000000000:ℚ) (10339098710190,10339610196216)⟩⟩]))

private theorem firstLRChecked : firstLR.check smallRowParametersB4T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  by decide +kernel

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB4T23Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1052660397033,1063740710952), powerIntervalFromScaled (257351689/535364000:ℚ) (2070319612320,2085540450322)⟩,⟨powerIntervalFromScaled (4595679774839/5000000000000:ℚ) (8836239759788,8837859300935), powerIntervalFromScaled (1035593698962428719/1000000000000000000:ℚ) (10525778731292,10526578887538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1052660397033,1063740710952), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1814291855172,1828752886531)⟩,⟨powerIntervalFromScaled (9448147113469/10000000000000:ℚ) (9200816905869,9201952158802), powerIntervalFromScaled (1035593698962428719/1000000000000000000:ℚ) (10525778731292,10526578887538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1931748820199,1946578021048), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3110393001504,3127333988191)⟩,⟨powerIntervalFromScaled (8149566011809/10000000000000:ℚ) (7406423456487,7409718050064), powerIntervalFromScaled (947684856645828719/1000000000000000000:ℚ) (9241856917039,9242936300035)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/535364000:ℚ) (2070319612320,2085540450322), powerIntervalFromScaled (10212974/16730125:ℚ) (3460620985028,3477743171752)⟩,⟨powerIntervalFromScaled (396407196093789193/500000000000000000:ℚ) (7113042700081,7116632842237), powerIntervalFromScaled (489352624204801793/500000000000000000:ℚ) (9689104820974,9689558114815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1814291855172,1828752886531), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2800252530477,2816880180877)⟩,⟨powerIntervalFromScaled (429450345637539193/500000000000000000:ℚ) (7999727120250,8002372144003), powerIntervalFromScaled (502154012062201793/500000000000000000:ℚ) (10063180749605,10063274771589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3110393001504,3127333988191), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4592604080899,4609255960339)⟩,⟨powerIntervalFromScaled (339831556664439193/500000000000000000:ℚ) (5674482629148,5679247173403), powerIntervalFromScaled (437348954745601793/500000000000000000:ℚ) (8216539947914,8218931087436)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3460620985028,3477743171752), powerIntervalFromScaled (396278647/535364000:ℚ) (5237279369469,5253058360860)⟩,⟨powerIntervalFromScaled (659632220466749449/1000000000000000000:ℚ) (5430795861956,5435709203979), powerIntervalFromScaled (57491403996656909/62500000000000000:ℚ) (8846489781450,8848096006720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2800252530477,2816880180877), powerIntervalFromScaled (1401204777/2141456000:ℚ) (4017480482831,4034556958558)⟩,⟨powerIntervalFromScaled (781482360696949449/1000000000000000000:ℚ) (6964363220088,6968096348512), powerIntervalFromScaled (61618706837600659/62500000000000000:ℚ) (9793785369017,9794087660220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4592604080899,4609255960339), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6386789021370,6400121703884)⟩,⟨powerIntervalFromScaled (544925886164349449/1000000000000000000:ℚ) (4103275101797,4108692978478), powerIntervalFromScaled (50416509647463159/62500000000000000:ℚ) (7296107833151,7299515612386)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (396278647/535364000:ℚ) (5237279369469,5253058360860), powerIntervalFromScaled (232871063/267682000:ℚ) (7411688661363,7422021435441)⟩,⟨powerIntervalFromScaled (130593300363713773/250000000000000000:ℚ) (3856525945410,3861972787246), powerIntervalFromScaled (429906066059063043/500000000000000000:ℚ) (8012186150081,8014816817740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (4017480482831,4034556958558), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5471897755616,5487265030166)⟩,⟨powerIntervalFromScaled (178962210495588773/250000000000000000:ℚ) (6123233560991,6127684020789), powerIntervalFromScaled (490896010390963043/500000000000000000:ℚ) (9733976461872,9734365231764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6386789021370,6400121703884), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8500233840649,8506660525002)⟩,⟨powerIntervalFromScaled (103477323124688773/250000000000000000:ℚ) (2740872945556,2746132815752), powerIntervalFromScaled (372430583464013043/500000000000000000:ℚ) (6490788399911,6494945152995)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB4T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7411688661363,7422021435441), powerIntervalFromScaled (107041121/107072800:ℚ) (9993640003510,9993669575527)⟩,⟨powerIntervalFromScaled (191202912996290247/500000000000000000:ℚ) (2440295903717,2445399669054), powerIntervalFromScaled (798972708889511923/1000000000000000000:ℚ) (7194259931039,7197770017426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5471897755616,5487265030166), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7168688208175,7179795347417)⟩,⟨powerIntervalFromScaled (331896624401790247/500000000000000000:ℚ) (5481136308949,5486020215719), powerIntervalFromScaled (992951799464211923/1000000000000000000:ℚ) (9896752997317,9896905142115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8500233840649,8506660525002), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10934818814511,10939386178690)⟩,⟨powerIntervalFromScaled (143917082838140247/500000000000000000:ℚ) (1608440945252,1612800473056), powerIntervalFromScaled (690118190960911923/1000000000000000000:ℚ) (5803020050082,5807699823593)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (107041121/107072800:ℚ) (9993640003510,9993669575527), powerIntervalFromScaled (1139874689/1070728000:ℚ) (11433016068842,11440173037272)⟩,⟨powerIntervalFromScaled (394190282396043823/1000000000000000000:ℚ) (2551428742412,2556596280861), powerIntervalFromScaled (79262035947503673/125000000000000000:ℚ) (5125123963945,5130200967490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7168688208175,7179795347417), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8109435942264,8117343922358)⟩,⟨powerIntervalFromScaled (726473193887443823/1000000000000000000:ℚ) (6257040079466,6261387296980), powerIntervalFromScaled (114573933389191173/125000000000000000:ℚ) (8800370463395,8802036463994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10934818814511,10939386178690), powerIntervalFromScaled (28276541591/25697472000:ℚ) (12271193490515,12282935264240)⟩,⟨powerIntervalFromScaled (309914059699243823/1000000000000000000:ℚ) (1792683243282,1797253408253), powerIntervalFromScaled (67497300809991173/125000000000000000:ℚ) (4048728293021,4054154512707)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/1070728000:ℚ) (11433016068842,11440173037272), powerIntervalFromScaled (151167271/133841000:ℚ) (12975939266104,12991745073063)⟩,⟨powerIntervalFromScaled (66478847688327973/200000000000000000:ℚ) (1986676156515,1991437758384), powerIntervalFromScaled (118734775866166453/200000000000000000:ℚ) (4652958960104,4658235084963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8109435942264,8117343922358), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9112472930492,9116412954312)⟩,⟨powerIntervalFromScaled (143985490063347973/200000000000000000:ℚ) (6174491901978,6178903318230), powerIntervalFromScaled (185206378397726453/200000000000000000:ℚ) (8933684077304,8935176319473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28276541591/25697472000:ℚ) (12271193490515,12282935264240), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13689934227845,13710040924061)⟩,⟨powerIntervalFromScaled (52112930668367973/200000000000000000:ℚ) (1389884846728,1393953520292), powerIntervalFromScaled (101971227432706453/200000000000000000:ℚ) (3721696433674,3727149313825)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB4T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (12975939266104,12991745073063), powerIntervalFromScaled (1278801647/1070728000:ℚ) (14623300953703,14649292761253)⟩,⟨powerIntervalFromScaled (5405918476251343/20000000000000000:ℚ) (1466708922481,1470885264016), powerIntervalFromScaled (276609174698374693/500000000000000000:ℚ) (4195220477718,4200621867700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9112472930492,9116412954312), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10177471581332,10178308237943)⟩,⟨powerIntervalFromScaled (14347887522871343/20000000000000000:ℚ) (6142641209603,6147076960993), powerIntervalFromScaled (469782491478974693/500000000000000000:ℚ) (9125902089580,9127138628850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13689934227845,13710040924061), powerIntervalFromScaled (10414322987/8565824000:ℚ) (15191632892779,15221346628352)⟩,⟨powerIntervalFromScaled (4261810742053343/20000000000000000:ℚ) (1034687257197,1038169884018), powerIntervalFromScaled (240909426611324693/500000000000000000:ℚ) (3425300236864,3430740566381)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (1278801647/1070728000:ℚ) (14623300953703,14649292761253), powerIntervalFromScaled (674132563/535364000:ℚ) (16375921308443,16413708041433)⟩,⟨powerIntervalFromScaled (207941543123163693/1000000000000000000:ℚ) (998210712606,1001623811537), powerIntervalFromScaled (64094622975314407/125000000000000000:ℚ) (3752807170409,3758259290018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10177471581332,10178308237943), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11300968085917,11307428556598)⟩,⟨powerIntervalFromScaled (718569491606663693/1000000000000000000:ℚ) (6157410503382,6161835000789), powerIntervalFromScaled (119667490129951907/125000000000000000:ℚ) (9380340104319,9381228980167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10414322987/8565824000:ℚ) (15191632892779,15221346628352), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16776856485781,16817469121376)⟩,⟨powerIntervalFromScaled (167565435128863693/1000000000000000000:ℚ) (727199886581,730028796459), powerIntervalFromScaled (56990473736864407/125000000000000000:ℚ) (3158610764644,3164007385281)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16375921308443,16413708041433), powerIntervalFromScaled (283545721/214145600:ℚ) (18234583014726,18285842543849)⟩,⟨powerIntervalFromScaled (72686019405888029/500000000000000000:ℚ) (590359841183,592839463063), powerIntervalFromScaled (236158355318151539/500000000000000000:ℚ) (3326640623275,3332068501319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11300968085917,11307428556598), powerIntervalFromScaled (950273073/856582400:ℚ) (12487331802843,12500300241524)⟩,⟨powerIntervalFromScaled (361963134522138029/500000000000000000:ℚ) (6224879398491,6229251820609), powerIntervalFromScaled (489906016444451539/500000000000000000:ℚ) (9705186277597,9705616482096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16776856485781,16817469121376), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18446149296905,18499000726179)⟩,⟨powerIntervalFromScaled (62028110289388029/500000000000000000:ℚ) (467816796429,469943640410), powerIntervalFromScaled (216111596451251539/500000000000000000:ℚ) (2920641097780,2925970606109)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (283545721/214145600:ℚ) (18234583014726,18285842543849), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (1032800010213363/12500000000000000:ℚ) (257680224365,259080481323), powerIntervalFromScaled (215960849263812769/500000000000000000:ℚ) (2917652314544,2922980802004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12487331802843,12500300241524), powerIntervalFromScaled (232871063/200761500:ℚ) (13736974771098,13757371074775)⟩,⟨powerIntervalFromScaled (9169225362525863/12500000000000000:ℚ) (6346525281055,6350801084670), powerIntervalFromScaled (503323409857962769/500000000000000000:ℚ) (10097533992658,10097679384744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18446149296905,18499000726179), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (1032800010213363/12500000000000000:ℚ) (257680224365,259080481323), powerIntervalFromScaled (205382535154862769/500000000000000000:ℚ) (2710377127446,2715623481301)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB4T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB4T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB4T23Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB4T23Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4461894718863,4478674100745), powerIntervalFromScaled (829583349/1070728000:ℚ) (5777485489768,5792246752661)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (289612337633162769/500000000000000000:ℚ) (4487742413861,4493071805597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1866049292568,1880676799170), powerIntervalFromScaled (1753110803/3212184000:ℚ) (2720002139015,2736523336396)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6670997416106657/20000000000000000:ℚ) (1996819043455,2001589856864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1866049292568,1880676799170), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3036019516667,3052899057459)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6670997416106657/20000000000000000:ℚ) (1996819043455,2001589856864)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5777485489768,5792246752661), powerIntervalFromScaled (461763727/535364000:ℚ) (7276238044723,7287007092334)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (147929333738959753/500000000000000000:ℚ) (1674663004468,1679101668288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1753110803/3212184000:ℚ) (2720002139015,2736523336396), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3747714491033,3764861284900)⟩,⟨powerIntervalFromScaled (28383677058993547/200000000000000000:ℚ) (569895260231,572318834738), powerIntervalFromScaled (300803501276609753/500000000000000000:ℚ) (4744473896216,4749716757246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3036019516667,3052899057459), powerIntervalFromScaled (739617643/1070728000:ℚ) (4513936241838,4530666962141)⟩,⟨powerIntervalFromScaled (13067563514173547/200000000000000000:ℚ) (182601034360,183686992096), powerIntervalFromScaled (285002632394009753/500000000000000000:ℚ) (4383323978167,4388682410147)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB4T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7276238044723,7287007092334), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8095240245593,8103200415914)⟩,⟨powerIntervalFromScaled (30759944671786957/500000000000000000:ℚ) (167160999586,168177139826), powerIntervalFromScaled (65795212632186227/250000000000000000:ℚ) (1410409011121,1414507051658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3747714491033,3764861284900), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4327980913771,4344872463586)⟩,⟨powerIntervalFromScaled (218676342288186957/500000000000000000:ℚ) (2971639945746,2976986178956), powerIntervalFromScaled (154008301474436227/250000000000000000:ℚ) (4912338570941,4917513657701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4513936241838,4530666962141), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5371138220851,5386688153884)⟩,⟨powerIntervalFromScaled (166585557773286957/500000000000000000:ℚ) (1993492928783,1998260729927), powerIntervalFromScaled (134852757704311227/250000000000000000:ℚ) (4042487753105,4047914858181)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8095240245593,8103200415914), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8522302445105,8528642959752)⟩,⟨powerIntervalFromScaled (8536946348468091/62500000000000000:ℚ) (538783606903,541119869379), powerIntervalFromScaled (225671184340000251/1000000000000000000:ℚ) (1125543125971,1129190774243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4327980913771,4344872463586), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4634917414725,4651524291313)⟩,⟨powerIntervalFromScaled (32768938026211841/62500000000000000:ℚ) (3877448734130,3882894006869), powerIntervalFromScaled (602397117522200251/1000000000000000000:ℚ) (4753619545799,4758858938074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5371138220851,5386688153884), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5829734794596,5844384818346)⟩,⟨powerIntervalFromScaled (25313559732255591/62500000000000000:ℚ) (2654907956284,2660128417452), powerIntervalFromScaled (498081386814200251/1000000000000000000:ℚ) (3596266441927,3601718447362)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8522302445105,8528642959752), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8961128498556,8965701462913)⟩,⟨powerIntervalFromScaled (34385731866100363/250000000000000000:ℚ) (544301237110,546653174700), powerIntervalFromScaled (218211698936750551/1000000000000000000:ℚ) (1071377523152,1074928159778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4634917414725,4651524291313), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4953128307624,4969340354795)⟩,⟨powerIntervalFromScaled (134294759569050363/250000000000000000:ℚ) (4017967941893,4023398387393), powerIntervalFromScaled (606950201974750551/1000000000000000000:ℚ) (4806431028206,4811649882130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5829734794596,5844384818346), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6308482890203,6322014844144)⟩,⟨powerIntervalFromScaled (100477897335325363/250000000000000000:ℚ) (2625093614771,2630299451365), powerIntervalFromScaled (487468463987650551/1000000000000000000:ℚ) (3484393092107,3489838855673)⟩⟩]))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB4T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8961128498556,8965701462913), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9184965903563,9188598617297)⟩,⟨powerIntervalFromScaled (75391464314348207/500000000000000000:ℚ) (622880295153,625446828821), powerIntervalFromScaled (7544631444268969/40000000000000000:ℚ) (865093606710,868235602858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4953128307624,4969340354795), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5116478066118,5132450144236)⟩,⟨powerIntervalFromScaled (278198887967398207/500000000000000000:ℚ) (4230645086725,4236039324693), powerIntervalFromScaled (23576632207996969/40000000000000000:ℚ) (4604073349674,4609366154632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6308482890203,6322014844144), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6555448670002,6568337094265)⟩,⟨powerIntervalFromScaled (206404540465948207/500000000000000000:ℚ) (2730189634382,2735444827035), powerIntervalFromScaled (18155213877680969/40000000000000000:ℚ) (3137860346217,3143252201998)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9184965903563,9188598617297), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9411759690149,9414413968486)⟩,⟨powerIntervalFromScaled (71314657123566341/500000000000000000:ℚ) (574089043868,576524191763), powerIntervalFromScaled (178351414517597189/1000000000000000000:ℚ) (796903603889,799895211191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5116478066118,5132450144236), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5282665950776,5298369036925)⟩,⟨powerIntervalFromScaled (277116903701616341/500000000000000000:ℚ) (4206524219024,4211923374796), powerIntervalFromScaled (585200198262097189/1000000000000000000:ℚ) (4555837584436,4561146094427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6555448670002,6568337094265), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6807493795472,6819680956765)⟩,⟨powerIntervalFromScaled (201051307709616341/500000000000000000:ℚ) (2626924541739,2632131290847), powerIntervalFromScaled (441303137873697189/1000000000000000000:ℚ) (3011107600346,3016465885468)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (5/32:ℚ) (184804718646,188267283258)⟩ ![
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9411759690149,9414413968486), powerIntervalFromScaled (8421604787/8565824000:ℚ) (9641514893749,9643152155256)⟩,⟨powerIntervalFromScaled (66006078068438609/500000000000000000:ℚ) (512490538181,514750936051), powerIntervalFromScaled (82836893834054613/500000000000000000:ℚ) (715186205152,717986096589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5282665950776,5298369036925), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5451698298122,5467102886042)⟩,⟨powerIntervalFromScaled (274808541529138609/500000000000000000:ℚ) (4155210572724,4160619507540), powerIntervalFromScaled (289291580802704613/500000000000000000:ℚ) (4480451361265,4485782898565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6807493795472,6819680956765), powerIntervalFromScaled (8744993143/10278988800:ℚ) (7064631654404,7076058783815)⟩,⟨powerIntervalFromScaled (194360746640488609/500000000000000000:ℚ) (2499659591041,2504798334070), powerIntervalFromScaled (213050188567904613/500000000000000000:ℚ) (2860135753021,2865443705462)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (184804718646,188267283258), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (8421604787/8565824000:ℚ) (9641514893749,9643152155256), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9874236501741,9874817771592)⟩,⟨powerIntervalFromScaled (59488754787539299/500000000000000000:ℚ) (439986259854,442026733946), powerIntervalFromScaled (75319900631160807/500000000000000000:ℚ) (622012944665,624577193647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5451698298122,5467102886042), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5623581365687,5638657470944)⟩,⟨powerIntervalFromScaled (271296769819939299/500000000000000000:ℚ) (4077531619603,4082953568480), powerIntervalFromScaled (284810730412510807/500000000000000000:ℚ) (4378994039980,4384353597236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8744993143/10278988800:ℚ) (7064631654404,7076058783815), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7326875438069,7337482744147)⟩,⟨powerIntervalFromScaled (186355506159789299/500000000000000000:ℚ) (2350059575020,2355106054590), powerIntervalFromScaled (204164062598410807/500000000000000000:ℚ) (2686816069293,2692051632531)⟩⟩]))

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB4T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (1/16:ℚ) (25771638881,26496178272)⟩ ![
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9874236501741,9874817771592), powerIntervalFromScaled (4351718551/4282912000:ℚ) (10346949450479,10348598646028)⟩,⟨powerIntervalFromScaled (79660396731471281/1000000000000000000:ℚ) (244233011487,245579691072), powerIntervalFromScaled (137360107880928511/1000000000000000000:ℚ) (543240018831,545588948071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5623581365687,5638657470944), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5975924309198,5990251608234)⟩,⟨powerIntervalFromScaled (515495100510871281/1000000000000000000:ℚ) (3782248234187,3787699282200), powerIntervalFromScaled (562425621486328511/1000000000000000000:ℚ) (4298066059107,4303445474588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7326875438069,7337482744147), powerIntervalFromScaled (22983844519/25697472000:ℚ) (7866732598826,7875516856893)⟩,⟨powerIntervalFromScaled (326968575644971281/1000000000000000000:ℚ) (1939276199625,1943993729721), powerIntervalFromScaled (392096214248128511/1000000000000000000:ℚ) (2531565766084,2536722442013)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (25771638881,26496178272), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/4282912000:ℚ) (10346949450479,10348598646028), powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653)⟩,⟨powerIntervalFromScaled (321980802399569/7812500000000000:ℚ) (92867200442,93513105955), powerIntervalFromScaled (46497527476162769/500000000000000000:ℚ) (306500897409,308087261310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5975924309198,5990251608234), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (15293200762863901/31250000000000000:ℚ) (3504485287574,3509932559292), powerIntervalFromScaled (265048784540212769/500000000000000000:ℚ) (3940488982963,3945928520707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/25697472000:ℚ) (7866732598826,7875516856893), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (4395536461302263/15625000000000000:ℚ) (1555266723765,1559559788099), powerIntervalFromScaled (170508370058812769/500000000000000000:ℚ) (2062749952057,2067578797508)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB4T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB4T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB4T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB4T23Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653), powerIntervalFromScaled (2316775433/2141456000:ℚ) (11834067371189,11843383304853)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (57775249097128719/1000000000000000000:ℚ) (152446167946,153393795123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7101998266258,7113311299888)⟩,⟨powerIntervalFromScaled (260224293757/625000000000:ℚ) (2764706579441,2769976662830), powerIntervalFromScaled (506885404686828719/1000000000000000000:ℚ) (3689921806235,3695375065497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9610161729941,9611939284379)⟩,⟨powerIntervalFromScaled (1664960715621/10000000000000:ℚ) (720400623586,723213146699), powerIntervalFromScaled (298143028178828719/1000000000000000000:ℚ) (1693669645685,1698130298475)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/2141456000:ℚ) (11834067371189,11843383304853), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12884759568122,12900029227362)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (74707106686710807/500000000000000000:ℚ) (614601677209,617146330683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7101998266258,7113311299888), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7910712854402,7919340865832)⟩,⟨powerIntervalFromScaled (174327311389789193/500000000000000000:ℚ) (2130892376358,2135777917889), powerIntervalFromScaled (237768691507901793/500000000000000000:ℚ) (3359977547710,3365410111662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9610161729941,9611939284379), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10872370963368,10876621148523)⟩,⟨powerIntervalFromScaled (26463297255239193/500000000000000000:ℚ) (134047867413,134906827031), powerIntervalFromScaled (112360518323751793/500000000000000000:ℚ) (1118596638286,1122232065496)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB4T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12884759568122,12900029227362), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13427989960442,13446497955110)⟩,⟨powerIntervalFromScaled (16802257641975363/250000000000000000:ℚ) (190325341460,191445487406), powerIntervalFromScaled (159711738958250551/1000000000000000000:ℚ) (677741895433,680449396036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7910712854402,7919340865832), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8332602783014,8339675288057)⟩,⟨powerIntervalFromScaled (350970527747049449/1000000000000000000:ℚ) (2151692953813,2156595153502), powerIntervalFromScaled (107548910201024637/250000000000000000:ℚ) (2900560281355,2905882843447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10872370963368,10876621148523), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11533685094210,11541377867013)⟩,⟨powerIntervalFromScaled (30800269851449449/1000000000000000000:ℚ) (60571954526,61031862655), powerIntervalFromScaled (33507457476874637/250000000000000000:ℚ) (524024611181,526318529668)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13427989960442,13446497955110), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13704090444136,13724284213987)⟩,⟨powerIntervalFromScaled (100359939922211193/1000000000000000000:ℚ) (342767651179,344484652233), powerIntervalFromScaled (152243630298000251/1000000000000000000:ℚ) (631754102959,634343908488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8332602783014,8339675288057), powerIntervalFromScaled (23889017449/25697472000:ℚ) (8547949646559,8554189685816)⟩,⟨powerIntervalFromScaled (364765822519099749/1000000000000000000:ℚ) (2276920406884,2281916694726), powerIntervalFromScaled (409178777820588807/1000000000000000000:ℚ) (2695032969697,2700272330789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11533685094210,11541377867013), powerIntervalFromScaled (18562052257/17131648000:ℚ) (11872152206718,11881676515512)⟩,⟨powerIntervalFromScaled (32017139549499749/1000000000000000000:ℚ) (64115517194,64596890392), powerIntervalFromScaled (89070546700988807/1000000000000000000:ℚ) (287710471271,289226684311)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13704090444136,13724284213987), powerIntervalFromScaled (2504663643/2141456000:ℚ) (13983186445081,14005110860548)⟩,⟨powerIntervalFromScaled (6530280122768091/62500000000000000:ℚ) (363634249796,365423787147), powerIntervalFromScaled (1991135598483367/12500000000000000:ℚ) (675122835266,677823760514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23889017449/25697472000:ℚ) (8547949646559,8554189685816), powerIntervalFromScaled (355453673/377904000:ℚ) (8766238103312,8771608653894)⟩,⟨powerIntervalFromScaled (4550742159834133/12500000000000000:ℚ) (2270452939948,2275444623517), powerIntervalFromScaled (25695599862088159/62500000000000000:ℚ) (2713907108669,2719155052996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18562052257/17131648000:ℚ) (11872152206718,11881676515512), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12215839213339,12227269696176)⟩,⟨powerIntervalFromScaled (231165856981633/12500000000000000:ℚ) (28655433528,28905036764), powerIntervalFromScaled (4919333861094409/62500000000000000:ℚ) (239966551654,241296005195)⟩⟩]))

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB4T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (13983186445081,14005110860548), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14265281916909,14288982194481)⟩,⟨powerIntervalFromScaled (13320851903712189/125000000000000000:ℚ) (374317160677,376143138320), powerIntervalFromScaled (41080718612286227/250000000000000000:ℚ) (706645784479,709424865022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8766238103312,8771608653894), powerIntervalFromScaled (24452682079/25697472000:ℚ) (8987473333007,8991936965588)⟩,⟨powerIntervalFromScaled (91345412110038773/250000000000000000:ℚ) (2282563000529,2287563283162), powerIntervalFromScaled (51891002368400311/125000000000000000:ℚ) (2752722563631,2757987549851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12215839213339,12227269696176), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12564755868787,12578168010630)⟩,⟨powerIntervalFromScaled (1689635983988773/250000000000000000:ℚ) (6542832830,6614278992), powerIntervalFromScaled (8770988493062811/125000000000000000:ℚ) (202745360377,203919507670)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (27/64:ℚ) (1563670161467,1577223760434)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14265281916909,14288982194481), powerIntervalFromScaled (20319141459/17131648000:ℚ) (14407455681215,14432060953515)⟩,⟨powerIntervalFromScaled (60488122725259127/500000000000000000:ℚ) (450874101277,452948667586), powerIntervalFromScaled (152925476775614249/1000000000000000000:ℚ) (635910004690,638510645403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24452682079/25697472000:ℚ) (8987473333007,8991936965588), powerIntervalFromScaled (49187196473/51394944000:ℚ) (9099197592376,9103193603893)⟩,⟨powerIntervalFromScaled (379961258186585751/1000000000000000000:ℚ) (2417440648894,2422530379824), powerIntervalFromScaled (203402306469840873/500000000000000000:ℚ) (2672119652635,2677348330243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12564755868787,12578168010630), powerIntervalFromScaled (115110185747/102789888000:ℚ) (12741178332877,12755609873497)⟩,⟨powerIntervalFromScaled (14719631226185751/1000000000000000000:ℚ) (20500950621,20689784480), powerIntervalFromScaled (24538179680840873/500000000000000000:ℚ) (119985962522,120774639800)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1563670161467,1577223760434), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (20319141459/17131648000:ℚ) (14407455681215,14432060953515), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14550380781494,14575902481338)⟩,⟨powerIntervalFromScaled (60399148872025717/500000000000000000:ℚ) (449901322389,451972858749), powerIntervalFromScaled (153566727695327877/1000000000000000000:ℚ) (639826383169,642437197665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49187196473/51394944000:ℚ) (9099197592376,9103193603893), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9211660464293,9215179346562)⟩,⟨powerIntervalFromScaled (382505585782272123/1000000000000000000:ℚ) (2441230052085,2446334384272), powerIntervalFromScaled (205013755569924283/500000000000000000:ℚ) (2703239289811,2708482406811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115110185747/102789888000:ℚ) (12741178332877,12755609873497), powerIntervalFromScaled (567930197/503872000:ℚ) (12918911817264,12934381941786)⟩,⟨powerIntervalFromScaled (10585326259872123/1000000000000000000:ℚ) (12637723532,12763272402), powerIntervalFromScaled (22914718544874283/500000000000000000:ℚ) (108520334180,109249899284)⟩⟩]))

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB4T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (29/64:ℚ) (1823344584201,1837835224883)⟩ ![
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14550380781494,14575902481338), powerIntervalFromScaled (20507029669/17131648000:ℚ) (14694057703108,14720507305908)⟩,⟨powerIntervalFromScaled (120097237674568973/1000000000000000000:ℚ) (446075386733,448134975930), powerIntervalFromScaled (153686258532036511/1000000000000000000:ℚ) (640557252623,643169961789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9211660464293,9215179346562), powerIntervalFromScaled (49750861103/51394944000:ℚ) (9324862582035,9327894777028)⟩,⟨powerIntervalFromScaled (385574994355963489/1000000000000000000:ℚ) (2470027488972,2475149036798), powerIntervalFromScaled (413774794045531027/1000000000000000000:ℚ) (2739566221410,2744825522792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12918911817264,12934381941786), powerIntervalFromScaled (116605334629/102789888000:ℚ) (13097957510644,13114485507780)⟩,⟨powerIntervalFromScaled (6915921280763489/1000000000000000000:ℚ) (6767592068,6841150276), powerIntervalFromScaled (43049658748431027/1000000000000000000:ℚ) (99000594705,99679715341)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1823344584201,1837835224883), powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797)⟩ ![
    ⟨⟨powerIntervalFromScaled (20507029669/17131648000:ℚ) (14694057703108,14720507305908), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14838486929502,14865875953119)⟩,⟨powerIntervalFromScaled (118870166971386107/1000000000000000000:ℚ) (439403927838,441442567328), powerIntervalFromScaled (153280849896137431/1000000000000000000:ℚ) (638079465977,640685746826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49750861103/51394944000:ℚ) (9324862582035,9327894777028), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9438804575819,9441340475871)⟩,⟨powerIntervalFromScaled (389172697828662569/1000000000000000000:ℚ) (2503918019925,2509059191146), powerIntervalFromScaled (418049345135913893/1000000000000000000:ℚ) (2781192658480,2786469628183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116605334629/102789888000:ℚ) (13097957510644,13114485507780), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13278316595137,13295921856694)⟩,⟨powerIntervalFromScaled (3714559746362569/1000000000000000000:ℚ) (2718629555,2751893968), powerIntervalFromScaled (40739852275013893/1000000000000000000:ℚ) (91305266483,91942618559)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14838486929502,14865875953119), powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843)⟩,⟨powerIntervalFromScaled (50154311942586957/500000000000000000:ℚ) (342510518942,344226614607), powerIntervalFromScaled (83518583149188939/500000000000000000:ℚ) (723838487861,726659308354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9438804575819,9441340475871), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9668910697276,9670424986937)⟩,⟨powerIntervalFromScaled (190905507946111061/500000000000000000:ℚ) (2434728479733,2439828855704), powerIntervalFromScaled (219829805741563043/500000000000000000:ℚ) (2994667536550,3000020895232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13278316595137,13295921856694), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13642979633513,13662798009297)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (27854204775663043/500000000000000000:ℚ) (144511504729,145421322478)⟩⟩])

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB4T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB4T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB4T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB4T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843), powerIntervalFromScaled (616963241/503872000:ℚ) (15423736485583,15454999215101)⟩,⟨powerIntervalFromScaled (93977811721259007/1000000000000000000:ℚ) (311265238195,312869112475), powerIntervalFromScaled (81863568982409753/500000000000000000:ℚ) (702889957677,705659837785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9668910697276,9670424986937), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9901983810420,9902437468506)⟩,⟨powerIntervalFromScaled (195764518347340247/500000000000000000:ℚ) (2526194401491,2531348100365), powerIntervalFromScaled (452091540643340993/1000000000000000000:ℚ) (3119731463141,3125118989683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13642979633513,13662798009297), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14012910260714,14035020543084)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (54684647019640993/1000000000000000000:ℚ) (140631592901,141522688564)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15423736485583,15454999215101), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15720887523661,15754157306597)⟩,⟨powerIntervalFromScaled (85489629180376459/1000000000000000000:ℚ) (270899099253,272351005917), powerIntervalFromScaled (79134898470479293/500000000000000000:ℚ) (668782625870,671467570941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9901983810420,9902437468506), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10137382465564,10138028850055)⟩,⟨powerIntervalFromScaled (201671524356620707/500000000000000000:ℚ) (2638823603778,2644036237220), powerIntervalFromScaled (466685638335923541/1000000000000000000:ℚ) (3268608891899,3274027429253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14012910260714,14035020543084), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14388117704677,14412599493643)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (55592993306523541/1000000000000000000:ℚ) (144072414145,144980120970)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896)⟩ ![
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15720887523661,15754157306597), powerIntervalFromScaled (10676263307/8565824000:ℚ) (16021061106171,16056385186673)⟩,⟨powerIntervalFromScaled (584567904214617/7812500000000000:ℚ) (222791034611,224049978569), powerIntervalFromScaled (150643125196096429/1000000000000000000:ℚ) (622033083306,624597385356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10137382465564,10138028850055), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10375264480241,10377050704974)⟩,⟨powerIntervalFromScaled (417290322973803571/1000000000000000000:ℚ) (2773786559248,2779060453355), powerIntervalFromScaled (15110181689694657/31250000000000000:ℚ) (3443120470753,3448562596844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14388117704677,14412599493643), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14768611095255,14795544791131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (456658516866633/7812500000000000:ℚ) (155074562598,156034577179)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676263307/8565824000:ℚ) (16021061106171,16056385186673), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16324260975444,16361686927823)⟩,⟨powerIntervalFromScaled (61964535591288077/1000000000000000000:ℚ) (168936749337,169961023700), powerIntervalFromScaled (28165239496512601/200000000000000000:ℚ) (563471535793,565877294047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10375264480241,10377050704974), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10616087972659,10619054218900)⟩,⟨powerIntervalFromScaled (86687414681947399/200000000000000000:ℚ) (2932684430308,2938018006364), powerIntervalFromScaled (502615127001711923/1000000000000000000:ℚ) (3644399694905,3649852790147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14768611095255,14795544791131), powerIntervalFromScaled (1040238779/856582400:ℚ) (15154399466449,15183866262656)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (63280465500311923/1000000000000000000:ℚ) (174226937651,175275281114)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB4T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16324260975444,16361686927823), powerIntervalFromScaled (5479047811/4282912000:ℚ) (16939754402996,16981528132075)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (159945227084256177/1000000000000000000:ℚ) (679196203619,681907348882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10616087972659,10619054218900), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11106577026228,11112025378606)⟩,⟨powerIntervalFromScaled (427005048262643823/1000000000000000000:ℚ) (2869050245744,2874361492281), powerIntervalFromScaled (71481436333141173/125000000000000000:ℚ) (4404171467465,4409524392993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15154399466449,15183866262656), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15941896820249,15976676534715)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14752542660766173/125000000000000000:ℚ) (434802317660,436826419604)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (16939754402996,16981528132075), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17567397188826,17613712901055)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (25960508871512027/200000000000000000:ℚ) (499953442568,502176967087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11106577026228,11112025378606), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11608884498512,11616980210704)⟩,⟨powerIntervalFromScaled (93974144935507973/200000000000000000:ℚ) (3301393254668,3306817254801), powerIntervalFromScaled (125263556718446453/200000000000000000:ℚ) (5033140057408,5038261098446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15941896820249,15976676534715), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16750680200918,16791106951137)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (28557160838026453/200000000000000000:ℚ) (575013495231,577451188159)⟩⟩])

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB4T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB4T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17567397188826,17613712901055), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18207218285287,18258272753664)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (47036278562274693/500000000000000000:ℚ) (311725793285,313331354469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11608884498512,11616980210704), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12123044640862,12133955930025)⟩,⟨powerIntervalFromScaled (10436592138707343/20000000000000000:ℚ) (3850638855242,3856086108309), powerIntervalFromScaled (344961913077974693/500000000000000000:ℚ) (5800622125516,5805303519336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16750680200918,16791106951137), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17580818639925,17627232643790)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (87872127957674693/500000000000000000:ℚ) (779869361351,782822076102)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18207218285287,18258272753664), powerIntervalFromScaled (2880440063/2141456000:ℚ) (18859246227972,18915238760339)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (19295656330514407/125000000000000000:ℚ) (644713977095,647337438437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12123044640862,12133955930025), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12649091107156,12662989109721)⟩,⟨powerIntervalFromScaled (583013436294363693/1000000000000000000:ℚ) (4530880056594,4536196396112), powerIntervalFromScaled (95347826885826907/125000000000000000:ℚ) (6721216466189,6725173261279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17580818639925,17627232643790), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18432379824481,18485127298338)⟩,⟨powerIntervalFromScaled (799617432663693/1000000000000000000:ℚ) (285516340,289976213), powerIntervalFromScaled (27125651897539407/125000000000000000:ℚ) (1062697119690,1066231836957)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (18859246227972,18915238760339), powerIntervalFromScaled (5854824231/4282912000:ℚ) (19523509148477,19584641556709)⟩,⟨powerIntervalFromScaled (7746068762888029/500000000000000000:ℚ) (22098814724,22299887201), powerIntervalFromScaled (111992109341701539/500000000000000000:ℚ) (1113219232183,1116845154904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12649091107156,12662989109721), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13187056975903,13204115704872)⟩,⟨powerIntervalFromScaled (326772361354738029/500000000000000000:ℚ) (5357415927889,5362370937727), powerIntervalFromScaled (422499865382501539/500000000000000000:ℚ) (7810474124423,7813333661036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18432379824481,18485127298338), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19305430152906,19364863213496)⟩,⟨powerIntervalFromScaled (18734985923538029/500000000000000000:ℚ) (80757016728,81335526369), powerIntervalFromScaled (133335429516251539/500000000000000000:ℚ) (1437936938552,1442073672906)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (5854824231/4282912000:ℚ) (19523509148477,19584641556709), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (1032800010213363/12500000000000000:ℚ) (257680224365,259080481323), powerIntervalFromScaled (151514542576262769/500000000000000000:ℚ) (1734551766059,1739058648429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13187056975903,13204115704872), powerIntervalFromScaled (232871063/200761500:ℚ) (13736974771098,13757371074775)⟩,⟨powerIntervalFromScaled (9169225362525863/12500000000000000:ℚ) (6346525281055,6350801084670), powerIntervalFromScaled (468337151204962769/500000000000000000:ℚ) (9084734779768,9086026591233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19305430152906,19364863213496), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (1032800010213363/12500000000000000:ℚ) (257680224365,259080481323), powerIntervalFromScaled (162418492354812769/500000000000000000:ℚ) (1920754083389,1925453927421)⟩⟩]))

private theorem secondRRRChecked : secondRRR.check smallRowParametersB4T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB4T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB4T23Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB4T23Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB4T23Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB4T23Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB4T23Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB4T23Pack4Fast.wy smallRowParametersB4T23Pack4Fast.wz smallRowParametersB4T23Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB4T24Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(157/50:ℚ), (63/20:ℚ)⟩ : RatInterval),⟨![(12240313/100380750:ℚ),(18788821/53536400:ℚ),(18788821/53536400:ℚ)],![(519/500:ℚ),(649651937/803046000:ℚ),(519/500:ℚ)]⟩,(9528637273129/8000000000000:ℚ),(4593333273129/8000000000000:ℚ),(-86231/250000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/200761500:ℚ) (8282045313635,8289309545259), powerIntervalFromScaled (1262888051/1606092000:ℚ) (5963868182445,5978222729851)⟩,⟨powerIntervalFromScaled (298193409122137231/500000000000000000:ℚ) (4684190992267,4689456061886), powerIntervalFromScaled (555177330664611971/500000000000000000:ℚ) (11657534413724,11660186975036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1866049292568,1880676799170), powerIntervalFromScaled (134876767/377904000:ℚ) (1091426931104,1102729795503)⟩,⟨powerIntervalFromScaled (54571346555087231/500000000000000000:ℚ) (387667561953,389538443319), powerIntervalFromScaled (234745693360161971/500000000000000000:ℚ) (3297483233495,3302906607537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4461894718863,4478674100745), powerIntervalFromScaled (298356143/535364000:ℚ) (2845014689161,2861697043681)⟩,⟨powerIntervalFromScaled (142250734457937231/500000000000000000:ℚ) (1581189123172,1585514919636), powerIntervalFromScaled (364645558438911971/500000000000000000:ℚ) (6292684165622,6297003162759)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (1262888051/1606092000:ℚ) (5963868182445,5978222729851), powerIntervalFromScaled (527248807/803046000:ℚ) (4047078631343,4064142158671)⟩,⟨powerIntervalFromScaled (85625097995185593/125000000000000000:ℚ) (5739990769520,5744712643489), powerIntervalFromScaled (22359541460944657/20000000000000000:ℚ) (11774970461139,11777824871219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (134876767/377904000:ℚ) (1091426931104,1102729795503), powerIntervalFromScaled (273875517/1070728000:ℚ) (533247967454,540568168101)⟩,⟨powerIntervalFromScaled (41702214696573093/125000000000000000:ℚ) (1997415039812,2002186392113), powerIntervalFromScaled (12608555592248657/20000000000000000:ℚ) (5081676297743,5086774409257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (298356143/535364000:ℚ) (2845014689161,2861697043681), powerIntervalFromScaled (28611583/66920500:ℚ) (1609210381616,1622941996762)⟩,⟨powerIntervalFromScaled (55151744873598093/125000000000000000:ℚ) (3010214815797,3015572836809), powerIntervalFromScaled (16126490088604657/20000000000000000:ℚ) (7291600671252,7295013022680)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (527248807/803046000:ℚ) (4047078631343,4064142158671), powerIntervalFromScaled (846107177/1606092000:ℚ) (2520914777588,2537123538196)⟩,⟨powerIntervalFromScaled (154099198308753547/200000000000000000:ℚ) (6821177455351,6825043847447), powerIntervalFromScaled (1123586629743856177/1000000000000000000:ℚ) (11861633435030,11864637918302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273875517/1070728000:ℚ) (533247967454,540568168101), powerIntervalFromScaled (198720233/1284873600:ℚ) (180788422792,184194559812)⟩,⟨powerIntervalFromScaled (107296671212833547/200000000000000000:ℚ) (4010335162289,4015766602463), powerIntervalFromScaled (771229230686856177/1000000000000000000:ℚ) (6830704254679,6834561917246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1609210381616,1622941996762), powerIntervalFromScaled (31885837/107072800:ℚ) (739477770163,748489886097)⟩,⟨powerIntervalFromScaled (118470458160253547/200000000000000000:ℚ) (4637768624033,4643050013757), powerIntervalFromScaled (879466613552956177/1000000000000000000:ℚ) (8282351092473,8284663483233)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (846107177/1606092000:ℚ) (2520914777588,2537123538196), powerIntervalFromScaled (31885837/80304600:ℚ) (1372598142001,1385335083059)⟩,⟨powerIntervalFromScaled (852498239174288077/1000000000000000000:ℚ) (7912382455668,7915127314871), powerIntervalFromScaled (563659785137159753/500000000000000000:ℚ) (11919415934727,11922521002486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (198720233/1284873600:ℚ) (180788422792,184194559812), powerIntervalFromScaled (85987307/1606092000:ℚ) (18476829315,19025707151)⟩,⟨powerIntervalFromScaled (717086107905688077/1000000000000000000:ℚ) (6138768648956,6143207342488), powerIntervalFromScaled (446013336217959753/500000000000000000:ℚ) (8456485632240,8458585940108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31885837/107072800:ℚ) (739477770163,748489886097), powerIntervalFromScaled (44982853/267682000:ℚ) (216107495736,219996389028)⟩,⟨powerIntervalFromScaled (736849174547788077/1000000000000000000:ℚ) (6388604236565,6392845811803), powerIntervalFromScaled (474228102532209753/500000000000000000:ℚ) (9252896288267,9253960596722)⟩⟩]))

private theorem firstLLChecked : firstLL.check smallRowParametersB4T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/80304600:ℚ) (1372598142001,1385335083059), powerIntervalFromScaled (429326303/1606092000:ℚ) (586255212704,594041172352)⟩,⟨powerIntervalFromScaled (465232726102686957/500000000000000000:ℚ) (8996512804297,8997922133678), powerIntervalFromScaled (282334540826736227/250000000000000000:ℚ) (11950699017706,11953858715090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (18476829315,19025707151), powerIntervalFromScaled (101900903/2141456000:ℚ) (14340295006,14783708714)⟩,⟨powerIntervalFromScaled (435180780031786957/500000000000000000:ℚ) (8156840921658,8159302821829), powerIntervalFromScaled (248176806429036227/250000000000000000:ℚ) (9893176439229,9893333825989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (216107495736,219996389028), powerIntervalFromScaled (20502227/535364000:ℚ) (8990348523,9288487682)⟩,⟨powerIntervalFromScaled (436369482893636957/500000000000000000:ℚ) (8189553774152,8191976979872), powerIntervalFromScaled (253201073475961227/250000000000000000:ℚ) (10188155143316,10188436877317)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (429326303/1606092000:ℚ) (586255212704,594041172352), powerIntervalFromScaled (650262169/3212184000:ℚ) (322492306691,327684936775)⟩,⟨powerIntervalFromScaled (63856541763736841/62500000000000000:ℚ) (10319597596009,10320079214093), powerIntervalFromScaled (1094599326134500251/1000000000000000000:ℚ) (11415985225463,11418228159223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101900903/2141456000:ℚ) (14340295006,14783708714), powerIntervalFromScaled (252211471/2569747200:ℚ) (68003306887,69600328263)⟩,⟨powerIntervalFromScaled (61405962795274341/62500000000000000:ℚ) (9744210612366,9744584622986), powerIntervalFromScaled (1033761179398700251/1000000000000000000:ℚ) (10498501094865,10499258761717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20502227/535364000:ℚ) (8990348523,9288487682), powerIntervalFromScaled (1138361/42829120:ℚ) (4099801624,4251257733)⟩,⟨powerIntervalFromScaled (61814394486086841/62500000000000000:ℚ) (9839456234282,9839692125275), powerIntervalFromScaled (1036124057667500251/1000000000000000000:ℚ) (10533677480940,10534489960406)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (650262169/3212184000:ℚ) (322492306691,327684936775), powerIntervalFromScaled (110467933/803046000:ℚ) (140529007821,143344495995)⟩,⟨powerIntervalFromScaled (262041493634450363/250000000000000000:ℚ) (10713525556371,10714620994009), powerIntervalFromScaled (1103210437124750551/1000000000000000000:ℚ) (11547805500955,11550271048884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252211471/2569747200:ℚ) (68003306887,69600328263), powerIntervalFromScaled (477677323/3212184000:ℚ) (166156965067,169353902569)⟩,⟨powerIntervalFromScaled (254294420874700363/250000000000000000:ℚ) (10252675364240,10253054901091), powerIntervalFromScaled (1063641612758550551/1000000000000000000:ℚ) (10946070962847,10947538907836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1138361/42829120:ℚ) (4099801624,4251257733), powerIntervalFromScaled (12240313/133841000:ℚ) (58423450611,59837738329)⟩,⟨powerIntervalFromScaled (257032324980700363/250000000000000000:ℚ) (10414809584870,10415437546815), powerIntervalFromScaled (1070031963284850551/1000000000000000000:ℚ) (11042557216191,11044181883315)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB4T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (110467933/803046000:ℚ) (140529007821,143344495995), powerIntervalFromScaled (46696259/642436800:ℚ) (35655054914,36602149699)⟩,⟨powerIntervalFromScaled (536604147924898207/500000000000000000:ℚ) (11090615749872,11092318946282), powerIntervalFromScaled (1111182454473397189/1000000000000000000:ℚ) (11670269860506,11672944226798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (166156965067,169353902569), powerIntervalFromScaled (853453743/4282912000:ℚ) (311743780676,316813288640)⟩,⟨powerIntervalFromScaled (518980730747198207/500000000000000000:ℚ) (10561056884414,10561912147887), powerIntervalFromScaled (1080232308367197189/1000000000000000000:ℚ) (11197125351778,11199003689426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (58423450611,59837738329), powerIntervalFromScaled (167385983/1070728000:ℚ) (185006012898,188471394717)⟩,⟨powerIntervalFromScaled (525397825443348207/500000000000000000:ℚ) (10752928616258,10754086649132), powerIntervalFromScaled (1091005659812797189/1000000000000000000:ℚ) (11361115074350,11363266010226)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (46696259/642436800:ℚ) (35655054914,36602149699), powerIntervalFromScaled (12545429/1606092000:ℚ) (294671042,309321646)⟩,⟨powerIntervalFromScaled (548178419383338609/500000000000000000:ℚ) (11442850473821,11445138594151), powerIntervalFromScaled (559225752803560807/500000000000000000:ℚ) (11782292235901,11785159288448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (311743780676,316813288640), powerIntervalFromScaled (1605006583/6424368000:ℚ) (506920409260,514000229311)⟩,⟨powerIntervalFromScaled (522463674365688609/500000000000000000:ℚ) (10665061153308,10666079896345), powerIntervalFromScaled (541808456284810807/500000000000000000:ℚ) (11248563523083,11250526984109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (185006012898,188471394717), powerIntervalFromScaled (118424731/535364000:ℚ) (390216358648,396148065517)⟩,⟨powerIntervalFromScaled (528356282555388609/500000000000000000:ℚ) (10841755338163,10843055265862), powerIntervalFromScaled (548145344673710807/500000000000000000:ℚ) (11441838954159,11444125371443)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (1/16:ℚ) (25771638881,26496178272)⟩ ![
    ⟨⟨powerIntervalFromScaled (12545429/1606092000:ℚ) (294671042,309321646), powerIntervalFromScaled (183299579/3212184000:ℚ) (21192210729,21807840059)⟩,⟨powerIntervalFromScaled (1112339477328371281/1000000000000000000:ℚ) (11688077841688,11690782732520), powerIntervalFromScaled (1124814690219628511/1000000000000000000:ℚ) (11880632846065,11883670356372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (506920409260,514000229311), powerIntervalFromScaled (3859665103/12848736000:ℚ) (753410758331,762526471870)⟩,⟨powerIntervalFromScaled (1038267614147271281/1000000000000000000:ℚ) (10565621099073,10566483505009), powerIntervalFromScaled (1074091717129028511/1000000000000000000:ℚ) (11103993858114,11105718969925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (390216358648,396148065517), powerIntervalFromScaled (306312941/1070728000:ℚ) (678336675153,686879312651)⟩,⟨powerIntervalFromScaled (1045832330069171281/1000000000000000000:ℚ) (10678596719314,10679636849427), powerIntervalFromScaled (1085762122190228511/1000000000000000000:ℚ) (11281204484984,11283222143859)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (25771638881,26496178272), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (183299579/3212184000:ℚ) (21192210729,21807840059), powerIntervalFromScaled (12240313/100380750:ℚ) (108443989793,110750084586)⟩,⟨powerIntervalFromScaled (34800845125432651/31250000000000000:ℚ) (11707905181000,11710644105172), powerIntervalFromScaled (562785389463662769/500000000000000000:ℚ) (11892335148497,11895393023613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3859665103/12848736000:ℚ) (753410758331,762526471870), powerIntervalFromScaled (18788821/53536400:ℚ) (1052660397033,1063740710952)⟩,⟨powerIntervalFromScaled (31822749418038901/31250000000000000:ℚ) (10269667069816,10270072464018), powerIntervalFromScaled (526174462083562769/500000000000000000:ℚ) (10776224419610,10777419560885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306312941/1070728000:ℚ) (678336675153,686879312651), powerIntervalFromScaled (18788821/53536400:ℚ) (1052660397033,1063740710952)⟩,⟨powerIntervalFromScaled (31822749418038901/31250000000000000:ℚ) (10269667069816,10270072464018), powerIntervalFromScaled (529928166242462769/500000000000000000:ℚ) (10889044916338,10890420827663)⟩⟩]))

private theorem firstLRRChecked : firstLRR.check smallRowParametersB4T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB4T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB4T24Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/16:ℚ) (25771638881,26496178272)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/100380750:ℚ) (108443989793,110750084586), powerIntervalFromScaled (600080453/3212184000:ℚ) (271349790996,275940470683)⟩,⟨powerIntervalFromScaled (11000959529317/10000000000000:ℚ) (11500073025754,11502457704907), powerIntervalFromScaled (17497399196066487/15625000000000000:ℚ) (11803629121027,11806533054398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1052660397033,1063740710952), powerIntervalFromScaled (5158968977/12848736000:ℚ) (1405919314892,1418807162782)⟩,⟨powerIntervalFromScaled (4929046418609/5000000000000:ℚ) (9792473196196,9792777390499), powerIntervalFromScaled (16022061059753987/15625000000000000:ℚ) (10374504406448,10375070259509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1052660397033,1063740710952), powerIntervalFromScaled (445239899/1070728000:ℚ) (1515887838849,1529247994784)⟩,⟨powerIntervalFromScaled (304614125163/312500000000:ℚ) (9631925350525,9632460420977), powerIntervalFromScaled (16022061059753987/15625000000000000:ℚ) (10374504406448,10375070259509)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (25771638881,26496178272), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (600080453/3212184000:ℚ) (271349790996,275940470683), powerIntervalFromScaled (80847089/321218400:ℚ) (515059665259,522214470059)⟩,⟨powerIntervalFromScaled (1078374794939071489/1000000000000000000:ℚ) (11168927263013,11170759085447), powerIntervalFromScaled (1113724759566128719/1000000000000000000:ℚ) (11709410345872,11712151855677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5158968977/12848736000:ℚ) (1405919314892,1418807162782), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1814291855172,1828752886531)⟩,⟨powerIntervalFromScaled (947720953291871489/1000000000000000000:ℚ) (9242373430792,9243452108910), powerIntervalFromScaled (1000267807176528719/1000000000000000000:ℚ) (10003923930897,10003929753036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (445239899/1070728000:ℚ) (1515887838849,1529247994784), powerIntervalFromScaled (257351689/535364000:ℚ) (2070319612320,2085540450322)⟩,⟨powerIntervalFromScaled (922042196912771489/1000000000000000000:ℚ) (8877265452436,8878831591324), powerIntervalFromScaled (989270954780828719/1000000000000000000:ℚ) (9842969211211,9843199981732)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (80847089/321218400:ℚ) (515059665259,522214470059), powerIntervalFromScaled (1016861327/3212184000:ℚ) (843318892433,853075003399)⟩,⟨powerIntervalFromScaled (527640604511439193/500000000000000000:ℚ) (10820246069052,10821511537557), powerIntervalFromScaled (553773330905811391/500000000000000000:ℚ) (11614366754406,11616945560198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1814291855172,1828752886531), powerIntervalFromScaled (126632801/251936000:ℚ) (2278769323090,2294498639372)⟩,⟨powerIntervalFromScaled (455569422712789193/500000000000000000:ℚ) (8723662280100,8725426909472), powerIntervalFromScaled (488811721410161391/500000000000000000:ℚ) (9673394515261,9673870327432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/535364000:ℚ) (2070319612320,2085540450322), powerIntervalFromScaled (584166857/1070728000:ℚ) (2717966942330,2734485297978)⟩,⟨powerIntervalFromScaled (433570089782489193/500000000000000000:ℚ) (8112581654598,8115095597806), powerIntervalFromScaled (476010333552761391/500000000000000000:ℚ) (9303964565125,9304958885394)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (1016861327/3212184000:ℚ) (843318892433,853075003399), powerIntervalFromScaled (306312941/803046000:ℚ) (1259109736000,1271303764175)⟩,⟨powerIntervalFromScaled (1031401618708602811/1000000000000000000:ℚ) (10463411396091,10464114559876), powerIntervalFromScaled (550702660199151793/500000000000000000:ℚ) (11520132698358,11522551326990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126632801/251936000:ℚ) (2278769323090,2294498639372), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2800252530477,2816880180877)⟩,⟨powerIntervalFromScaled (876843977038402811/1000000000000000000:ℚ) (8246136350260,8248492171237), powerIntervalFromScaled (478930138666301793/500000000000000000:ℚ) (9387822217033,9388700713450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (584166857/1070728000:ℚ) (2717966942330,2734485297978), powerIntervalFromScaled (10212974/16730125:ℚ) (3460620985028,3477743171752)⟩,⟨powerIntervalFromScaled (810757677950902811/1000000000000000000:ℚ) (7350498679468,7353850958949), powerIntervalFromScaled (456970257704301793/500000000000000000:ℚ) (8763049820770,8764763931071)⟩⟩]))

private theorem firstRLLChecked : firstRLL.check smallRowParametersB4T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/803046000:ℚ) (1259109736000,1271303764175), powerIntervalFromScaled (1433642201/3212184000:ℚ) (1764927126723,1779222961226)⟩,⟨powerIntervalFromScaled (1007015760430149449/1000000000000000000:ℚ) (10102956546696,10103110063278), powerIntervalFromScaled (273838988161074637/250000000000000000:ℚ) (11427548522150,11429810893537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2800252530477,2816880180877), powerIntervalFromScaled (310303069/513949440:ℚ) (3379568072039,3396663636014)⟩,⟨powerIntervalFromScaled (845271692951349449/1000000000000000000:ℚ) (7814162863029,7817018282870), powerIntervalFromScaled (235310418299149637/250000000000000000:ℚ) (9149807636081,9151011953046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3460620985028,3477743171752), powerIntervalFromScaled (144618763/214145600:ℚ) (4299899420171,4316812068581)⟩,⟨powerIntervalFromScaled (753256849694649449/1000000000000000000:ℚ) (6598418553631,6602483389914), powerIntervalFromScaled (218801206935374637/250000000000000000:ℚ) (8223527796406,8225910611258)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (1433642201/3212184000:ℚ) (1764927126723,1779222961226), powerIntervalFromScaled (821016319/1606092000:ℚ) (2362925052481,2378833978227)⟩,⟨powerIntervalFromScaled (982301393277999749/1000000000000000000:ℚ) (9741387427455,9741765511145), powerIntervalFromScaled (68089490611063159/62500000000000000:ℚ) (11337111683126,11339222497482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310303069/513949440:ℚ) (3379568072039,3396663636014), powerIntervalFromScaled (1401204777/2141456000:ℚ) (4017480482831,4034556958558)⟩,⟨powerIntervalFromScaled (816729095244899749/1000000000000000000:ℚ) (7430071503173,7433341515752), powerIntervalFromScaled (57997984702838159/62500000000000000:ℚ) (8961100273007,8962556415133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/214145600:ℚ) (4299899420171,4316812068581), powerIntervalFromScaled (396278647/535364000:ℚ) (5237279369469,5253058360860)⟩,⟨powerIntervalFromScaled (694878955014699749/1000000000000000000:ℚ) (5861853146268,5866492707510), powerIntervalFromScaled (52245913777013159/62500000000000000:ℚ) (7687838182636,7690833110719)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/1606092000:ℚ) (2362925052481,2378833978227), powerIntervalFromScaled (74016923/128487360:ℚ) (3055004364883,3071900388574)⟩,⟨powerIntervalFromScaled (239346326535388773/250000000000000000:ℚ) (9380992613183,9381880584201), powerIntervalFromScaled (541827382564674283/500000000000000000:ℚ) (11249139217696,11251103633402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (4017480482831,4034556958558), powerIntervalFromScaled (9056880599/12848736000:ℚ) (4714701572369,4731218724108)⟩,⟨powerIntervalFromScaled (197863368147038773/250000000000000000:ℚ) (7095134251496,7098741861886), powerIntervalFromScaled (459099611047174283/500000000000000000:ℚ) (8823029361002,8824666037928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/535364000:ℚ) (5237279369469,5253058360860), powerIntervalFromScaled (862020773/1070728000:ℚ) (6274121567252,6287739542721)⟩,⟨powerIntervalFromScaled (158950347681713773/250000000000000000:ℚ) (5145358271006,5150425257814), powerIntervalFromScaled (398109666715274283/500000000000000000:ℚ) (7157911518041,7161457601686)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/128487360:ℚ) (3055004364883,3071900388574), powerIntervalFromScaled (257351689/401523000:ℚ) (3842869884504,3860001860595)⟩,⟨powerIntervalFromScaled (932364285999263489/1000000000000000000:ℚ) (9023464353092,9024837916290), powerIntervalFromScaled (539019816288363043/500000000000000000:ℚ) (11163841715955,11165665160587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/12848736000:ℚ) (4714701572369,4731218724108), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5471897755616,5487265030166)⟩,⟨powerIntervalFromScaled (769637969042163489/1000000000000000000:ℚ) (6810034754225,6813911331535), powerIntervalFromScaled (456034955914063043/500000000000000000:ℚ) (8736745494866,8738493372625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/1070728000:ℚ) (6274121567252,6287739542721), powerIntervalFromScaled (232871063/267682000:ℚ) (7411688661363,7422021435441)⟩,⟨powerIntervalFromScaled (576162328514663489/1000000000000000000:ℚ) (4452971684861,4458311150564), powerIntervalFromScaled (378063956169913043/500000000000000000:ℚ) (6635353854385,6639386546723)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB4T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB4T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/401523000:ℚ) (3842869884504,3860001860595), powerIntervalFromScaled (2267203949/3212184000:ℚ) (4728069761954,4744571263442)⟩,⟨powerIntervalFromScaled (453657828600540247/500000000000000000:ℚ) (8670004891467,8671837919085), powerIntervalFromScaled (1072597030927523541/1000000000000000000:ℚ) (11081362044443,11083050095885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5471897755616,5487265030166), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6289695921568,6303275015464)⟩,⟨powerIntervalFromScaled (375722640999440247/500000000000000000:ℚ) (6575147127148,6579232059001), powerIntervalFromScaled (909694243816323541/1000000000000000000:ℚ) (8703375305063,8705165852251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7411688661363,7422021435441), powerIntervalFromScaled (1000947731/1070728000:ℚ) (8651159421584,8656991533401)⟩,⟨powerIntervalFromScaled (258036815102590247/500000000000000000:ℚ) (3788478131058,3793928908711), powerIntervalFromScaled (715715153241623541/1000000000000000000:ℚ) (6121555718246,6126007445353)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/3212184000:ℚ) (4728069761954,4744571263442), powerIntervalFromScaled (1237797193/1606092000:ℚ) (5712023827835,5726921361511)⟩,⟨powerIntervalFromScaled (882303257320103571/1000000000000000000:ℚ) (8321577806366,8323842890547), powerIntervalFromScaled (1067334598830411923/1000000000000000000:ℚ) (11001797622897,11003355930964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6289695921568,6303275015464), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7168688208175,7179795347417)⟩,⟨powerIntervalFromScaled (737015858729503571/1000000000000000000:ℚ) (6390724845555,6394964684941), powerIntervalFromScaled (911171982869011923/1000000000000000000:ℚ) (8724127815644,8725891849447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1000947731/1070728000:ℚ) (8651159421584,8656991533401), powerIntervalFromScaled (107041121/107072800:ℚ) (9993640003510,9993669575527)⟩,⟨powerIntervalFromScaled (455628435918503571/1000000000000000000:ℚ) (3155608860590,3161004804436), powerIntervalFromScaled (675025632867411923/1000000000000000000:ℚ) (5617762555262,5622563141654)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/1606092000:ℚ) (5712023827835,5726921361511), powerIntervalFromScaled (2683984823/3212184000:ℚ) (6796044728767,6808264695422)⟩,⟨powerIntervalFromScaled (857381116581043823/1000000000000000000:ℚ) (7978968880121,7981637759061), powerIntervalFromScaled (132782238143441173/125000000000000000:ℚ) (10925214151065,10926648384169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7168688208175,7179795347417), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8109435942264,8117343922358)⟩,⟨powerIntervalFromScaled (726473193887443823/1000000000000000000:ℚ) (6257040079466,6261387296980), powerIntervalFromScaled (114573933389191173/125000000000000000:ℚ) (8800370463395,8802036463994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/107072800:ℚ) (9993640003510,9993669575527), powerIntervalFromScaled (1139874689/1070728000:ℚ) (11433016068842,11440173037272)⟩,⟨powerIntervalFromScaled (394190282396043823/1000000000000000000:ℚ) (2551428742412,2556596280861), powerIntervalFromScaled (79262035947503673/125000000000000000:ℚ) (5125123963945,5130200967490)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (2683984823/3212184000:ℚ) (6796044728767,6808264695422), powerIntervalFromScaled (144618763/160609200:ℚ) (7981354129980,7989728808180)⟩,⟨powerIntervalFromScaled (166519172985987973/200000000000000000:ℚ) (7642826353899,7645870251790), powerIntervalFromScaled (211474202667666453/200000000000000000:ℚ) (10851654521771,10852970329894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8109435942264,8117343922358), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9112472930492,9116412954312)⟩,⟨powerIntervalFromScaled (143985490063347973/200000000000000000:ℚ) (6174491901978,6178903318230), powerIntervalFromScaled (185206378397726453/200000000000000000:ℚ) (8933684077304,8935176319473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/1070728000:ℚ) (11433016068842,11440173037272), powerIntervalFromScaled (151167271/133841000:ℚ) (12975939266104,12991745073063)⟩,⟨powerIntervalFromScaled (66478847688327973/200000000000000000:ℚ) (1986676156515,1991437758384), powerIntervalFromScaled (118734775866166453/200000000000000000:ℚ) (4652958960104,4658235084963)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB4T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/160609200:ℚ) (7981354129980,7989728808180), powerIntervalFromScaled (3100765697/3212184000:ℚ) (9269095424472,9272368178145)⟩,⟨powerIntervalFromScaled (16159767642467343/20000000000000000:ℚ) (7313688831940,7317078737150), powerIntervalFromScaled (526338431504574693/500000000000000000:ℚ) (10781144852234,10782347840953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9112472930492,9116412954312), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10177471581332,10178308237943)⟩,⟨powerIntervalFromScaled (14347887522871343/20000000000000000:ℚ) (6142641209603,6147076960993), powerIntervalFromScaled (469782491478974693/500000000000000000:ℚ) (9125902089580,9127138628850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (12975939266104,12991745073063), powerIntervalFromScaled (1278801647/1070728000:ℚ) (14623300953703,14649292761253)⟩,⟨powerIntervalFromScaled (5405918476251343/20000000000000000:ℚ) (1466708922481,1470885264016), powerIntervalFromScaled (276609174698374693/500000000000000000:ℚ) (4195220477718,4200621867700)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (3100765697/3212184000:ℚ) (9269095424472,9272368178145), powerIntervalFromScaled (1654578067/1606092000:ℚ) (10657173753718,10660343895908)⟩,⟨powerIntervalFromScaled (783277957675663693/1000000000000000000:ℚ) (6987855218559,6991566064442), powerIntervalFromScaled (131022192090701907/125000000000000000:ℚ) (10713698703613,10714794415841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10177471581332,10178308237943), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11300968085917,11307428556598)⟩,⟨powerIntervalFromScaled (718569491606663693/1000000000000000000:ℚ) (6157410503382,6161835000789), powerIntervalFromScaled (119667490129951907/125000000000000000:ℚ) (9380340104319,9381228980167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1278801647/1070728000:ℚ) (14623300953703,14649292761253), powerIntervalFromScaled (674132563/535364000:ℚ) (16375921308443,16413708041433)⟩,⟨powerIntervalFromScaled (207941543123163693/1000000000000000000:ℚ) (998210712606,1001623811537), powerIntervalFromScaled (64094622975314407/125000000000000000:ℚ) (3752807170409,3758259290018)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654578067/1606092000:ℚ) (10657173753718,10660343895908), powerIntervalFromScaled (3517546571/3212184000:ℚ) (12145080698254,12156114979829)⟩,⟨powerIntervalFromScaled (379172397606888029/500000000000000000:ℚ) (6663918226706,6667925851384), powerIntervalFromScaled (522095733054401539/500000000000000000:ℚ) (10654058770461,10655060147821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11300968085917,11307428556598), powerIntervalFromScaled (950273073/856582400:ℚ) (12487331802843,12500300241524)⟩,⟨powerIntervalFromScaled (361963134522138029/500000000000000000:ℚ) (6224879398491,6229251820609), powerIntervalFromScaled (489906016444451539/500000000000000000:ℚ) (9705186277597,9705616482096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16375921308443,16413708041433), powerIntervalFromScaled (283545721/214145600:ℚ) (18234583014726,18285842543849)⟩,⟨powerIntervalFromScaled (72686019405888029/500000000000000000:ℚ) (590359841183,592839463063), powerIntervalFromScaled (236158355318151539/500000000000000000:ℚ) (3326640623275,3332068501319)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3517546571/3212184000:ℚ) (12145080698254,12156114979829), powerIntervalFromScaled (232871063/200761500:ℚ) (13736974771098,13757371074775)⟩,⟨powerIntervalFromScaled (9169225362525863/12500000000000000:ℚ) (6346525281055,6350801084670), powerIntervalFromScaled (520435965087412769/500000000000000000:ℚ) (10604472318357,10605395640389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12487331802843,12500300241524), powerIntervalFromScaled (232871063/200761500:ℚ) (13736974771098,13757371074775)⟩,⟨powerIntervalFromScaled (9169225362525863/12500000000000000:ℚ) (6346525281055,6350801084670), powerIntervalFromScaled (503323409857962769/500000000000000000:ℚ) (10097533992658,10097679384744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (283545721/214145600:ℚ) (18234583014726,18285842543849), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (1032800010213363/12500000000000000:ℚ) (257680224365,259080481323), powerIntervalFromScaled (215960849263812769/500000000000000000:ℚ) (2917652314544,2922980802004)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB4T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB4T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB4T24Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB4T24Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/200761500:ℚ) (8282045313635,8289309545259), powerIntervalFromScaled (747879557/803046000:ℚ) (8581163239871,8587272632030)⟩,⟨powerIntervalFromScaled (273390412280088029/500000000000000000:ℚ) (4123785950165,4129200411079), powerIntervalFromScaled (429363631601612769/500000000000000000:ℚ) (7997357127590,8000004878951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1866049292568,1880676799170), powerIntervalFromScaled (3224389291/6424368000:ℚ) (2271572899340,2287286191708)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (114364309585512769/500000000000000000:ℚ) (1147988580666,1151675284680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4461894718863,4478674100745), powerIntervalFromScaled (1565222593/2141456000:ℚ) (5096991953903,5112993945811)⟩,⟨powerIntervalFromScaled (82382882541488029/500000000000000000:ℚ) (709442120723,712228032032), powerIntervalFromScaled (255649697290662769/500000000000000000:ℚ) (3737164640254,3742617190214)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (747879557/803046000:ℚ) (8581163239871,8587272632030), powerIntervalFromScaled (25337329/26768200:ℚ) (8885964497108,8890847418615)⟩,⟨powerIntervalFromScaled (6759230478499343/20000000000000000:ℚ) (2035690611276,2040496023015), powerIntervalFromScaled (76098977629289407/125000000000000000:ℚ) (4827844788630,4833055069396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3224389291/6424368000:ℚ) (2271572899340,2287286191708), powerIntervalFromScaled (1753110803/3212184000:ℚ) (2720002139015,2736523336396)⟩,⟨powerIntervalFromScaled (830073398448093/125000000000000000:ℚ) (6375965540,6445836214), powerIntervalFromScaled (5859950202562657/20000000000000000:ℚ) (1650953818138,1655364603715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565222593/2141456000:ℚ) (5096991953903,5112993945811), powerIntervalFromScaled (829583349/1070728000:ℚ) (5777485489768,5792246752661)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (37366469304864407/125000000000000000:ℚ) (1700247957407,1704716146845)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (25337329/26768200:ℚ) (8885964497108,8890847418615), powerIntervalFromScaled (49037531/50190375:ℚ) (9512672244307,9514882992348)⟩,⟨powerIntervalFromScaled (7494616628040247/500000000000000000:ℚ) (21054255727,21247347883), powerIntervalFromScaled (86616757089966453/200000000000000000:ℚ) (2929177708916,2934510108126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1753110803/3212184000:ℚ) (2720002139015,2736523336396), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3747714491033,3764861284900)⟩,⟨powerIntervalFromScaled (28383677058993547/200000000000000000:ℚ) (569895260231,572318834738), powerIntervalFromScaled (300803501276609753/500000000000000000:ℚ) (4744473896216,4749716757246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5777485489768,5792246752661), powerIntervalFromScaled (461763727/535364000:ℚ) (7276238044723,7287007092334)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (147929333738959753/500000000000000000:ℚ) (1674663004468,1679101668288)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (49037531/50190375:ℚ) (9512672244307,9514882992348), powerIntervalFromScaled (265613603/267682000:ℚ) (9834605888608,9835368796094)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (55848474337213043/500000000000000000:ℚ) (401052104460,402967318347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3747714491033,3764861284900), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4327980913771,4344872463586)⟩,⟨powerIntervalFromScaled (218676342288186957/500000000000000000:ℚ) (2971639945746,2976986178956), powerIntervalFromScaled (154008301474436227/250000000000000000:ℚ) (4912338570941,4917513657701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7276238044723,7287007092334), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8095240245593,8103200415914)⟩,⟨powerIntervalFromScaled (30759944671786957/500000000000000000:ℚ) (167160999586,168177139826), powerIntervalFromScaled (65795212632186227/250000000000000000:ℚ) (1410409011121,1414507051658)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (265613603/267682000:ℚ) (9834605888608,9835368796094), powerIntervalFromScaled (1605921931/1606092000:ℚ) (9997723504711,9997734091864)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (51734620038500251/1000000000000000000:ℚ) (129641626516,130478811190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4327980913771,4344872463586), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4634917414725,4651524291313)⟩,⟨powerIntervalFromScaled (32768938026211841/62500000000000000:ℚ) (3877448734130,3882894006869), powerIntervalFromScaled (602397117522200251/1000000000000000000:ℚ) (4753619545799,4758858938074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8095240245593,8103200415914), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8522302445105,8528642959752)⟩,⟨powerIntervalFromScaled (8536946348468091/62500000000000000:ℚ) (538783606903,541119869379), powerIntervalFromScaled (225671184340000251/1000000000000000000:ℚ) (1125543125971,1129190774243)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (1605921931/1606092000:ℚ) (9997723504711,9997734091864), powerIntervalFromScaled (42987789/42829120:ℚ) (10079448003551,10079820733671)⟩,⟨powerIntervalFromScaled (6532750097150363/250000000000000000:ℚ) (47589300843,47967771429), powerIntervalFromScaled (27085807604412091/500000000000000000:ℚ) (138699966865,139581682543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4634917414725,4651524291313), powerIntervalFromScaled (18252371149/25697472000:ℚ) (4792610257567,4809033739530)⟩,⟨powerIntervalFromScaled (138302424950675363/250000000000000000:ℚ) (4195124234923,4200525643734), powerIntervalFromScaled (295226112103712091/500000000000000000:ℚ) (4615957004607,4621245825183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8522302445105,8528642959752), powerIntervalFromScaled (8045828367/8565824000:ℚ) (8740242390616,8745717820815)⟩,⟨powerIntervalFromScaled (39885322918550363/250000000000000000:ℚ) (676680871624,679385710258), powerIntervalFromScaled (100856860584712091/500000000000000000:ℚ) (954652821554,957980296431)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (42987789/42829120:ℚ) (10079448003551,10079820733671), powerIntervalFromScaled (404540561/401523000:ℚ) (10161516342905,10162277183320)⟩,⟨powerIntervalFromScaled (36774812067511359/1000000000000000000:ℚ) (78568224606,79134275460), powerIntervalFromScaled (62497143092150551/1000000000000000000:ℚ) (171071632271,172105649083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18252371149/25697472000:ℚ) (4792610257567,4809033739530), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4953128307624,4969340354795)⟩,⟨powerIntervalFromScaled (556068494920011359/1000000000000000000:ℚ) (4226971894024,4232366894064), powerIntervalFromScaled (591180917690550551/1000000000000000000:ℚ) (4624318095306,4629604085398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8045828367/8565824000:ℚ) (8740242390616,8745717820815), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8961128498556,8965701462913)⟩,⟨powerIntervalFromScaled (156432384108211359/1000000000000000000:ℚ) (657421339683,660077425357), powerIntervalFromScaled (196417704385650551/1000000000000000000:ℚ) (918102576509,921355931435)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (15/64:ℚ) (441885003486,448342748693)⟩ ![
    ⟨⟨powerIntervalFromScaled (404540561/401523000:ℚ) (10161516342905,10162277183320), powerIntervalFromScaled (2161629763/2141456000:ℚ) (10202683481755,10203640179755)⟩,⟨powerIntervalFromScaled (24639386191448207/500000000000000000:ℚ) (120712788477,121505156272), powerIntervalFromScaled (30853717875693633/500000000000000000:ℚ) (167909260568,168928831749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4953128307624,4969340354795), powerIntervalFromScaled (37350239243/51394944000:ℚ) (5034448820279,5050544480373)⟩,⟨powerIntervalFromScaled (282294171160548207/500000000000000000:ℚ) (4322338534911,4327712229370), powerIntervalFromScaled (291273119639743633/500000000000000000:ℚ) (4525553597413,4530871581595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8961128498556,8965701462913), powerIntervalFromScaled (16373489049/17131648000:ℚ) (9072677969982,9076785557203)⟩,⟨powerIntervalFromScaled (80982117319048207/500000000000000000:ℚ) (691813140363,694555712070), powerIntervalFromScaled (90873110093143633/500000000000000000:ℚ) (819258915170,822300745575)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (441885003486,448342748693), powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622)⟩ ![
    ⟨⟨powerIntervalFromScaled (2161629763/2141456000:ℚ) (10202683481755,10203640179755), powerIntervalFromScaled (3248564801/3212184000:ℚ) (10243939298002,10245093057901)⟩,⟨powerIntervalFromScaled (52621530782539083/1000000000000000000:ℚ) (132915710705,133769096253), powerIntervalFromScaled (2578411511472969/40000000000000000:ℚ) (179013896135,180083812904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37350239243/51394944000:ℚ) (5034448820279,5050544480373), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5116478066118,5132450144236)⟩,⟨powerIntervalFromScaled (563885822149039083/1000000000000000000:ℚ) (4314449293617,4319824869768), powerIntervalFromScaled (23251350157376969/40000000000000000:ℚ) (4511170133638,4516492512624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16373489049/17131648000:ℚ) (9072677969982,9076785557203), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9184965903563,9188598617297)⟩,⟨powerIntervalFromScaled (158270974842939083/1000000000000000000:ℚ) (668789929062,671474892591), powerIntervalFromScaled (7098433558564969/40000000000000000:ℚ) (791071725632,794050079045)⟩⟩])

private theorem secondLRRLLLChecked : secondLRRLLL.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false) false)=true :=
  by decide +kernel

private def secondLRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (380967854975,386802125622), powerIntervalFromScaled (27/128:ℚ) (352314614097,357840193705)⟩ ![
    ⟨⟨powerIntervalFromScaled (3248564801/3212184000:ℚ) (10243939298002,10245093057901), powerIntervalFromScaled (4335499839/4282912000:ℚ) (10264600467468,10265853210564)⟩,⟨powerIntervalFromScaled (28742695019666341/500000000000000000:ℚ) (151325266052,152267590064), powerIntervalFromScaled (63565903482695407/1000000000000000000:ℚ) (175381268683,176434832055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5116478066118,5132450144236), powerIntervalFromScaled (75545975431/102789888000:ℚ) (5157758714064,5173666284058)⟩,⟨powerIntervalFromScaled (283352041344966341/500000000000000000:ℚ) (4346125824090,4351493716037), powerIntervalFromScaled (576312026671095407/1000000000000000000:ℚ) (4454669395863,4460008379007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9184965903563,9188598617297), powerIntervalFromScaled (33028810413/34263296000:ℚ) (9241386991909,9244778692167)⟩,⟨powerIntervalFromScaled (79796420939516341/500000000000000000:ℚ) (677001712616,679707356458), powerIntervalFromScaled (169463242926595407/1000000000000000000:ℚ) (739316545586,742174424148)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/128:ℚ) (352314614097,357840193705), powerIntervalFromScaled (13/64:ℚ) (324856277450,330075758247)⟩ ![
    ⟨⟨powerIntervalFromScaled (4335499839/4282912000:ℚ) (10264600467468,10265853210564), powerIntervalFromScaled (1301873983/1284873600:ℚ) (10285283815060,10286635843187)⟩,⟨powerIntervalFromScaled (11734626975476171/200000000000000000:ℚ) (155935011088,156899066431), powerIntervalFromScaled (1291924714028819/20000000000000000:ℚ) (179568134775,180640536921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75545975431/102789888000:ℚ) (5157758714064,5173666284058), powerIntervalFromScaled (37913903873/51394944000:ℚ) (5199216844767,5215058085096)⟩,⟨powerIntervalFromScaled (113166182137296171/200000000000000000:ℚ) (4336303704555,4341674015875), powerIntervalFromScaled (11505608220836819/20000000000000000:ℚ) (4442974136642,4448316424606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33028810413/34263296000:ℚ) (9241386991909,9244778692167), powerIntervalFromScaled (16561377259/17131648000:ℚ) (9297992933306,9301141227307)⟩,⟨powerIntervalFromScaled (31444519293076171/200000000000000000:ℚ) (662299865854,664968379155), powerIntervalFromScaled (3338351665146819/20000000000000000:ℚ) (723078264227,725897251991)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (324856277450,330075758247), powerIntervalFromScaled (25/128:ℚ) (298586098375,303502507501)⟩ ![
    ⟨⟨powerIntervalFromScaled (1301873983/1284873600:ℚ) (10285283815060,10286635843187), powerIntervalFromScaled (13030980143/12848736000:ℚ) (10305989343700,10307440958941)⟩,⟨powerIntervalFromScaled (59723590924144057/1000000000000000000:ℚ) (160048452198,161031727756), powerIntervalFromScaled (523922902130797/8000000000000000:ℚ) (183226912467,184315658204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37913903873/51394944000:ℚ) (5199216844767,5215058085096), powerIntervalFromScaled (76109640061/102789888000:ℚ) (5240852557388,5256625638950)⟩,⟨powerIntervalFromScaled (564805122923244057/1000000000000000000:ℚ) (4324773889040,4330146998326), powerIntervalFromScaled (4592776478365197/8000000000000000:ℚ) (4429570739228,4434916758627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16561377259/17131648000:ℚ) (9297992933306,9301141227307), powerIntervalFromScaled (33216698623/34263296000:ℚ) (9354783806525,9357686295283)⟩,⟨powerIntervalFromScaled (154699057289944057/1000000000000000000:ℚ) (646760646428,649389387240), powerIntervalFromScaled (1313755607533997/8000000000000000:ℚ) (705993292753,708770777056)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/128:ℚ) (298586098375,303502507501), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (13030980143/12848736000:ℚ) (10305989343700,10307440958941), powerIntervalFromScaled (543467519/535364000:ℚ) (10326717056306,10328268560998)⟩,⟨powerIntervalFromScaled (60637469631819731/1000000000000000000:ℚ) (163654701413,164654697737), powerIntervalFromScaled (66249070503897189/1000000000000000000:ℚ) (186349925572,187452535583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76109640061/102789888000:ℚ) (5240852557388,5256625638950), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5282665950776,5298369036925)⟩,⟨powerIntervalFromScaled (563627422039119731/1000000000000000000:ℚ) (4311548637413,4316924900041), powerIntervalFromScaled (572762749135097189/1000000000000000000:ℚ) (4414472957203,4419823107806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33216698623/34263296000:ℚ) (9354783806525,9357686295283), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9411759690149,9414413968486)⟩,⟨powerIntervalFromScaled (152022928883019731/1000000000000000000:ℚ) (630410772781,632997067336), powerIntervalFromScaled (161369624221397189/1000000000000000000:ℚ) (688089693636,690823026751)⟩⟩]))

private theorem secondLRRLLRChecked : secondLRRLLR.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false) true)=true :=
  by decide +kernel

private def secondLRRLL : SmallRowFastTree := .split secondLRRLLL secondLRRLLR

private theorem secondLRRLLChecked : secondLRRLL.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRRLLLChecked secondLRRLLRChecked

private def secondLRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (23/128:ℚ) (249582087424,253903234852)⟩ ![
    ⟨⟨powerIntervalFromScaled (543467519/535364000:ℚ) (10326717056306,10328268560998), powerIntervalFromScaled (13055460769/12848736000:ℚ) (10347466955794,10349118652523)⟩,⟨powerIntervalFromScaled (30707753205088609/500000000000000000:ℚ) (166745000351,167759230989), powerIntervalFromScaled (1044893311760671/15625000000000000:ℚ) (188931435308,190045446800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5282665950776,5298369036925), powerIntervalFromScaled (76673304691/102789888000:ℚ) (5324657123467,5340288370037)⟩,⟨powerIntervalFromScaled (281149267329388609/500000000000000000:ℚ) (4296641103047,4302020848093), powerIntervalFromScaled (17434029617483/30517578125000:ℚ) (4397695458242,4403050109959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9411759690149,9414413968486), powerIntervalFromScaled (33404586833/34263296000:ℚ) (9468920662571,9471324319132)⟩,⟨powerIntervalFromScaled (74597469874638609/500000000000000000:ℚ) (613278691601,615819833166), powerIntervalFromScaled (4949028392761967/31250000000000000:ℚ) (669397223598,672083721624)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/128:ℚ) (249582087424,253903234852), powerIntervalFromScaled (11/64:ℚ) (226833570565,230863460893)⟩ ![
    ⟨⟨powerIntervalFromScaled (13055460769/12848736000:ℚ) (10347466955794,10349118652523), powerIntervalFromScaled (6533850541/6424368000:ℚ) (10368239045078,10369991236681)⟩,⟨powerIntervalFromScaled (15514615610218703/250000000000000000:ℚ) (169312621624,170338614162), powerIntervalFromScaled (13472701900311103/200000000000000000:ℚ) (190967566442,192090533644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76673304691/102789888000:ℚ) (5324657123467,5340288370037), powerIntervalFromScaled (38477568503/51394944000:ℚ) (5366826173691,5382383729014)⟩,⟨powerIntervalFromScaled (140204803301893703/250000000000000000:ℚ) (4280065345116,4285448872334), powerIntervalFromScaled (113928898546851103/200000000000000000:ℚ) (4379253839251,4384613329169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33404586833/34263296000:ℚ) (9468920662571,9471324319132), powerIntervalFromScaled (16749265469/17131648000:ℚ) (9526266801997,9528417419261)⟩,⟨powerIntervalFromScaled (36553961045718703/250000000000000000:ℚ) (595394639334,597887887332), powerIntervalFromScaled (31043627764771103/200000000000000000:ℚ) (649947392909,652584334932)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/64:ℚ) (226833570565,230863460893), powerIntervalFromScaled (21/128:ℚ) (205243800992,208987329123)⟩ ![
    ⟨⟨powerIntervalFromScaled (6533850541/6424368000:ℚ) (10368239045078,10369991236681), powerIntervalFromScaled (871996093/856582400:ℚ) (10389033327069,10390886316635)⟩,⟨powerIntervalFromScaled (62567126715057283/1000000000000000000:ℚ) (171352785916,172388082796), powerIntervalFromScaled (2116279915566661/31250000000000000:ℚ) (192456245221,193585739761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38477568503/51394944000:ℚ) (5366826173691,5382383729014), powerIntervalFromScaled (77236969321/102789888000:ℚ) (5409173199370,5424655204296)⟩,⟨powerIntervalFromScaled (559190237948957283/1000000000000000000:ℚ) (4261836343182,4267223920022), powerIntervalFromScaled (4436423784662759/7812500000000000:ℚ) (4359164644212,4364529273682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16749265469/17131648000:ℚ) (9526266801997,9528417419261), powerIntervalFromScaled (33592475043/34263296000:ℚ) (9583798186445,9585693340738)⟩,⟨powerIntervalFromScaled (143086424304757283/1000000000000000000:ℚ) (576790712070,579233291512), powerIntervalFromScaled (2373721587597393/15625000000000000:ℚ) (629773532506,632358160061)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/128:ℚ) (205243800992,208987329123), powerIntervalFromScaled (5/32:ℚ) (184804718646,188267283258)⟩ ![
    ⟨⟨powerIntervalFromScaled (871996093/856582400:ℚ) (10389033327069,10390886316635), powerIntervalFromScaled (3273045427/3212184000:ℚ) (10409849804677,10411803895543)⟩,⟨powerIntervalFromScaled (62942318327828413/1000000000000000000:ℚ) (172862592673,173904751859), powerIntervalFromScaled (33973211988054613/500000000000000000:ℚ) (193397147805,194530759031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77236969321/102789888000:ℚ) (5409173199370,5424655204296), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5451698298122,5467102886042)⟩,⟨powerIntervalFromScaled (557412419277928413/1000000000000000000:ℚ) (4241970014350,4247361873041), powerIntervalFromScaled (282966218373004613/500000000000000000:ℚ) (4337445385188,4342815416981)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33592475043/34263296000:ℚ) (9583798186445,9585693340738), powerIntervalFromScaled (8421604787/8565824000:ℚ) (9641514893749,9643152155256)⟩,⟨powerIntervalFromScaled (139807492356528413/1000000000000000000:ℚ) (557500944938,559890046196), powerIntervalFromScaled (74234969019254613/500000000000000000:ℚ) (608910869998,611440386883)⟩⟩]))

private theorem secondLRRLRLChecked : secondLRRLRL.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true) false)=true :=
  by decide +kernel

private def secondLRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (184804718646,188267283258), powerIntervalFromScaled (19/128:ℚ) (165507930111,168695450739)⟩ ![
    ⟨⟨powerIntervalFromScaled (3273045427/3212184000:ℚ) (10409849804677,10411803895543), powerIntervalFromScaled (13104422021/12848736000:ℚ) (10430688480807,10432743976563)⟩,⟨powerIntervalFromScaled (31592444538989299/500000000000000000:ℚ) (173840962846,174887558387), powerIntervalFromScaled (68040855761612641/1000000000000000000:ℚ) (193791658247,194926993527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5451698298122,5467102886042), powerIntervalFromScaled (77800633951/102789888000:ℚ) (5494401567263,5509726864125)⟩,⟨powerIntervalFromScaled (277743300160889299/500000000000000000:ℚ) (4220483233483,4225879568162), powerIntervalFromScaled (563856006417112641/1000000000000000000:ℚ) (4314114567054,4319490222569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8421604787/8565824000:ℚ) (9641514893749,9643152155256), powerIntervalFromScaled (33780363253/34263296000:ℚ) (9699417001557,9700793934337)⟩,⟨powerIntervalFromScaled (68189946650289299/500000000000000000:ℚ) (537561402395,539894181368), powerIntervalFromScaled (144874346854412641/1000000000000000000:ℚ) (587396615834,589868188297)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/128:ℚ) (165507930111,168695450739), powerIntervalFromScaled (9/64:ℚ) (147344677053,150263612618)⟩ ![
    ⟨⟨powerIntervalFromScaled (13104422021/12848736000:ℚ) (10430688480807,10432743976563), powerIntervalFromScaled (2186110389/2141456000:ℚ) (10451549358366,10453706562849)⟩,⟨powerIntervalFromScaled (63295726430713709/1000000000000000000:ℚ) (174288592466,175337215020), powerIntervalFromScaled (68005240032710243/1000000000000000000:ℚ) (193642835300,194777520347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77800633951/102789888000:ℚ) (5494401567263,5509726864125), powerIntervalFromScaled (39041233133/51394944000:ℚ) (5537283103809,5552527228139)⟩,⟨powerIntervalFromScaled (553413659901713709/1000000000000000000:ℚ) (4197393856941,4202794820847), powerIntervalFromScaled (561633931387110243/1000000000000000000:ℚ) (4289191716633,4294573173180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33780363253/34263296000:ℚ) (9699417001557,9700793934337), powerIntervalFromScaled (16937153679/17131648000:ℚ) (9757504587335,9758618749328)⟩,⟨powerIntervalFromScaled (132804507782813709/1000000000000000000:ℚ) (517010281082,519283859819), powerIntervalFromScaled (141132387957710243/1000000000000000000:ℚ) (565270061136,567680818526)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/64:ℚ) (147344677053,150263612618), powerIntervalFromScaled (17/128:ℚ) (130305799799,132963168790)⟩ ![
    ⟨⟨powerIntervalFromScaled (2186110389/2141456000:ℚ) (10451549358366,10453706562849), powerIntervalFromScaled (772288391/755808000:ℚ) (10472432440254,10474691657553)⟩,⟨powerIntervalFromScaled (31637878456690379/500000000000000000:ℚ) (174207916160,175256173512), powerIntervalFromScaled (67840609425866569/1000000000000000000:ℚ) (192955387560,194087066824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39041233133/51394944000:ℚ) (5537283103809,5552527228139), powerIntervalFromScaled (78364298581/102789888000:ℚ) (5580343004477,5595504067399)⟩,⟨powerIntervalFromScaled (275597257964390379/500000000000000000:ℚ) (4172720750546,4178126453281), powerIntervalFromScaled (559267234881566569/1000000000000000000:ℚ) (4262697417145,4268084805291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16937153679/17131648000:ℚ) (9757504587335,9758618749328), powerIntervalFromScaled (1998132439/2015488000:ℚ) (9815777728363,9816626671411)⟩,⟨powerIntervalFromScaled (64541127763790379/500000000000000000:ℚ) (495888027260,498099495098), powerIntervalFromScaled (137245086528966569/1000000000000000000:ℚ) (542572689083,544919724993)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/128:ℚ) (130305799799,132963168790), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (772288391/755808000:ℚ) (10472432440254,10474691657553), powerIntervalFromScaled (164264287/160609200:ℚ) (10493337729371,10495699263824)⟩,⟨powerIntervalFromScaled (6312595003632049/100000000000000000:ℚ) (173603079982,174648597615), powerIntervalFromScaled (33774023305910807/500000000000000000:ℚ) (191735656681,192861993839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78364298581/102789888000:ℚ) (5580343004477,5595504067399), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5623581365687,5638657470944)⟩,⟨powerIntervalFromScaled (54883012932432049/100000000000000000:ℚ) (4146483822611,4151894327460), powerIntervalFromScaled (278378495094760807/500000000000000000:ℚ) (4234653349109,4240046750100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1998132439/2015488000:ℚ) (9815777728363,9816626671411), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9874236501741,9874817771592)⟩,⟨powerIntervalFromScaled (12521409925952049/100000000000000000:ℚ) (474237471341,476383886645), powerIntervalFromScaled (66606758900460807/500000000000000000:ℚ) (519348302087,521628676096)⟩⟩]))

private theorem secondLRRLRRChecked : secondLRRLRR.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true) true)=true :=
  by decide +kernel

private def secondLRRLR : SmallRowFastTree := .split secondLRRLRL secondLRRLRR

private theorem secondLRRLRChecked : secondLRRLR.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRRLRLChecked secondLRRLRRChecked

private def secondLRRL : SmallRowFastTree := .split secondLRRLL secondLRRLR

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split secondLRRLLChecked secondLRRLRChecked

private def secondLRRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (7/64:ℚ) (85836863883,87757584581)⟩ ![
    ⟨⟨powerIntervalFromScaled (164264287/160609200:ℚ) (10493337729371,10495699263824), powerIntervalFromScaled (6582811793/6424368000:ℚ) (10535214940882,10537782023654)⟩,⟨powerIntervalFromScaled (60742058968871281/1000000000000000000:ℚ) (164069049780,165070959652), powerIntervalFromScaled (68676489759677973/1000000000000000000:ℚ) (196453815109,197600753195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5623581365687,5638657470944), powerIntervalFromScaled (39604897763/51394944000:ℚ) (5710593853950,5725494325667)⟩,⟨powerIntervalFromScaled (541970828767571281/1000000000000000000:ℚ) (4070667125295,4076090119434), powerIntervalFromScaled (555652126128077973/1000000000000000000:ℚ) (4222328675536,4227724632132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9874236501741,9874817771592), powerIntervalFromScaled (17125041889/17131648000:ℚ) (9991711253043,9991749789450)⟩,⟨powerIntervalFromScaled (115345282389271281/1000000000000000000:ℚ) (420418678982,422396869500), powerIntervalFromScaled (130586612522677973/1000000000000000000:ℚ) (504390835596,506627463912)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/64:ℚ) (85836863883,87757584581), powerIntervalFromScaled (3/32:ℚ) (61622348284,63098426824)⟩ ![
    ⟨⟨powerIntervalFromScaled (6582811793/6424368000:ℚ) (10535214940882,10537782023654), powerIntervalFromScaled (1099175351/1070728000:ℚ) (10577181016049,10579954867484)⟩,⟨powerIntervalFromScaled (59798178195985211/1000000000000000000:ℚ) (160341820266,161326460539), powerIntervalFromScaled (16804853829540401/250000000000000000:ℚ) (190368493029,191488828639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39604897763/51394944000:ℚ) (5710593853950,5725494325667), powerIntervalFromScaled (19943365039/25697472000:ℚ) (5798321334116,5813038499147)⟩,⟨powerIntervalFromScaled (536489815029685211/1000000000000000000:ℚ) (4010406006518,4015837437559), powerIntervalFromScaled (137420381002840401/250000000000000000:ℚ) (4155925435266,4161334240266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17125041889/17131648000:ℚ) (9991711253043,9991749789450), powerIntervalFromScaled (8609492997/8565824000:ℚ) (10109415367614,10109929454437)⟩,⟨powerIntervalFromScaled (106800719500685211/1000000000000000000:ℚ) (375523291324,377353354464), powerIntervalFromScaled (30392446025515401/250000000000000000:ℚ) (454123606132,456208271222)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (61622348284,63098426824), powerIntervalFromScaled (1/16:ℚ) (25771638881,26496178272)⟩ ![
    ⟨⟨powerIntervalFromScaled (1099175351/1070728000:ℚ) (10577181016049,10579954867484), powerIntervalFromScaled (1654883183/1606092000:ℚ) (10661379849775,10664570907532)⟩,⟨powerIntervalFromScaled (6764670344035543/125000000000000000:ℚ) (138496197823,139376921673), powerIntervalFromScaled (67065656450128511/1000000000000000000:ℚ) (189729900068,190847427396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19943365039/25697472000:ℚ) (5798321334116,5813038499147), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5975924309198,5990251608234)⟩,⟨powerIntervalFromScaled (65193661585260543/125000000000000000:ℚ) (3847604191243,3853051651084), powerIntervalFromScaled (544951624643428511/1000000000000000000:ℚ) (4103559480287,4108977310645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8609492997/8565824000:ℚ) (10109415367614,10109929454437), powerIntervalFromScaled (4351718551/4282912000:ℚ) (10346949450479,10348598646028)⟩,⟨powerIntervalFromScaled (10714323612835543/125000000000000000:ℚ) (271945701290,273401655703), powerIntervalFromScaled (113842221293628511/1000000000000000000:ℚ) (412404716361,414357011287)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (25771638881,26496178272), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654883183/1606092000:ℚ) (10661379849775,10664570907532), powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653)⟩,⟨powerIntervalFromScaled (321980802399569/7812500000000000:ℚ) (92867200442,93513105955), powerIntervalFromScaled (30776007511362769/500000000000000000:ℚ) (167289097065,168305825014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5975924309198,5990251608234), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (15293200762863901/31250000000000000:ℚ) (3504485287574,3509932559292), powerIntervalFromScaled (265048784540212769/500000000000000000:ℚ) (3940488982963,3945928520707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/4282912000:ℚ) (10346949450479,10348598646028), powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653)⟩,⟨powerIntervalFromScaled (321980802399569/7812500000000000:ℚ) (92867200442,93513105955), powerIntervalFromScaled (46497527476162769/500000000000000000:ℚ) (306500897409,308087261310)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/16:ℚ) (25771638881,26496178272)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653), powerIntervalFromScaled (1679363809/1606092000:ℚ) (11001734335902,11006643429658)⟩,⟨powerIntervalFromScaled (135128285171/5000000000000:ℚ) (49999012833,50392960241), powerIntervalFromScaled (1487295561217349/31250000000000000:ℚ) (114704033554,115465691955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (10676263307/12848736000:ℚ) (6715085878681,6727535257688)⟩,⟨powerIntervalFromScaled (568670592789/1250000000000:ℚ) (3148579495542,3153973838029), powerIntervalFromScaled (7760993961697737/15625000000000000:ℚ) (3581679499697,3587130987021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653), powerIntervalFromScaled (4539606761/4282912000:ℚ) (11326539337399,11333134122440)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1487295561217349/31250000000000000:ℚ) (114704033554,115465691955)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (25771638881,26496178272), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (1679363809/1606092000:ℚ) (11001734335902,11006643429658), powerIntervalFromScaled (845802061/803046000:ℚ) (11174049629973,11179847489089)⟩,⟨powerIntervalFromScaled (12611493036071489/1000000000000000000:ℚ) (16340833944,16496890354), powerIntervalFromScaled (40686305075528719/1000000000000000000:ℚ) (91129232873,91765618474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676263307/12848736000:ℚ) (6715085878681,6727535257688), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7101998266258,7113311299888)⟩,⟨powerIntervalFromScaled (419265111956171489/1000000000000000000:ℚ) (2793068503790,2798350344307), powerIntervalFromScaled (469351150797628719/1000000000000000000:ℚ) (3296038127156,3301461268062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4539606761/4282912000:ℚ) (11326539337399,11333134122440), powerIntervalFromScaled (2316775433/2141456000:ℚ) (11834067371189,11843383304853)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (53742088540328511/1000000000000000000:ℚ) (137089305893,137963169603)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (845802061/803046000:ℚ) (11174049629973,11179847489089), powerIntervalFromScaled (113589629/107072800:ℚ) (11347792228329,11354498851696)⟩,⟨powerIntervalFromScaled (2569412096589193/500000000000000000:ℚ) (4376973611,4427404784), powerIntervalFromScaled (20823832670111391/500000000000000000:ℚ) (94306052858,94959803151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7101998266258,7113311299888), powerIntervalFromScaled (11239927937/12848736000:ℚ) (7500525814297,7510566207438)⟩,⟨powerIntervalFromScaled (194766044309489193/500000000000000000:ℚ) (2507311569822,2512454668387), powerIntervalFromScaled (224426400855861391/500000000000000000:ℚ) (3086993309317,3092372621815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/2141456000:ℚ) (11834067371189,11843383304853), powerIntervalFromScaled (4727494971/4282912000:ℚ) (12353462982229,12365669573870)⟩,⟨powerIntervalFromScaled (12177054390688609/500000000000000000:ℚ) (42917462530,43265400276), powerIntervalFromScaled (47989124012110807/500000000000000000:ℚ) (321035189864,322674634306)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (113589629/107072800:ℚ) (11347792228329,11354498851696), powerIntervalFromScaled (429021187/401523000:ℚ) (11522963572403,11530599083566)⟩,⟨powerIntervalFromScaled (5472086769502811/1000000000000000000:ℚ) (4799711273,4854350196), powerIntervalFromScaled (25478993404351793/500000000000000000:ℚ) (126796084448,127619088891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11239927937/12848736000:ℚ) (7500525814297,7510566207438), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7910712854402,7919340865832)⟩,⟨powerIntervalFromScaled (366597908542902811/1000000000000000000:ℚ) (2293720215906,2298728336706), powerIntervalFromScaled (217842314105951793/500000000000000000:ℚ) (2955024823367,2960365751231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4727494971/4282912000:ℚ) (12353462982229,12365669573870), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12884759568122,12900029227362)⟩,⟨powerIntervalFromScaled (24804544290648207/500000000000000000:ℚ) (121901887354,122700278865), powerIntervalFromScaled (131470927610097189/1000000000000000000:ℚ) (509410529328,511661911114)⟩⟩]))

private theorem secondRLLChecked : secondRLL.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11522963572403,11530599083566), powerIntervalFromScaled (1148136603/1070728000:ℚ) (11611085472102,11619193012267)⟩,⟨powerIntervalFromScaled (23018755326049449/1000000000000000000:ℚ) (39509316572,39834505949), powerIntervalFromScaled (50081112360188641/1000000000000000000:ℚ) (123607544429,124414546317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7910712854402,7919340865832), powerIntervalFromScaled (23325352819/25697472000:ℚ) (8120192280731,8128060638643)⟩,⟨powerIntervalFromScaled (372131992688449449/1000000000000000000:ℚ) (2344704591979,2349747512462), powerIntervalFromScaled (411306184160288641/1000000000000000000:ℚ) (2715617647191,2720866359771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12884759568122,12900029227362), powerIntervalFromScaled (9736822257/8565824000:ℚ) (13154881008052,13171747749493)⟩,⟨powerIntervalFromScaled (86098487211711359/1000000000000000000:ℚ) (273734713869,275197573458), powerIntervalFromScaled (132236718396550551/1000000000000000000:ℚ) (513770205545,516034341280)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1148136603/1070728000:ℚ) (11611085472102,11619193012267), powerIntervalFromScaled (1728325061/1606092000:ℚ) (11699565094750,11708149741254)⟩,⟨powerIntervalFromScaled (15310530097337909/500000000000000000:ℚ) (60055534669,60512289218), powerIntervalFromScaled (15039594758524637/250000000000000000:ℚ) (161760974473,162752205238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23325352819/25697472000:ℚ) (8120192280731,8128060638643), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8332602783014,8339675288057)⟩,⟨powerIntervalFromScaled (183734252757187909/500000000000000000:ℚ) (2301717164245,2306730853545), powerIntervalFromScaled (102311924542799637/250000000000000000:ℚ) (2695699057414,2700938724744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9736822257/8565824000:ℚ) (13154881008052,13171747749493), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13427989960442,13446497955110)⟩,⟨powerIntervalFromScaled (23555293640225363/250000000000000000:ℚ) (312448655726,314056862545), powerIntervalFromScaled (71606880595462091/500000000000000000:ℚ) (577544033299,579988681565)⟩⟩])

private theorem secondRLRLLChecked : secondRLRLL.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) false)=true :=
  by decide +kernel

private def secondRLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (21/64:ℚ) (910929023655,921136828453)⟩ ![
    ⟨⟨powerIntervalFromScaled (1728325061/1606092000:ℚ) (11699565094750,11708149741254), powerIntervalFromScaled (2308513519/2141456000:ℚ) (11743939107734,11752764216220)⟩,⟨powerIntervalFromScaled (44908369478699749/1000000000000000000:ℚ) (105335238502,106048070099), powerIntervalFromScaled (61609169532816357/1000000000000000000:ℚ) (167517071391,168534844919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8332602783014,8339675288057), powerIntervalFromScaled (47496202583/51394944000:ℚ) (8439908841395,8446569715867)⟩,⟨powerIntervalFromScaled (375527819513999749/1000000000000000000:ℚ) (2376165844640,2381229416982), powerIntervalFromScaled (398305400706416357/1000000000000000000:ℚ) (2590605797254,2595794090459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13427989960442,13446497955110), powerIntervalFromScaled (19755476829/17131648000:ℚ) (13565666010990,13585011306168)⟩,⟨powerIntervalFromScaled (111233317036383643/1000000000000000000:ℚ) (398611897118,400519078652), powerIntervalFromScaled (138316339516100251/1000000000000000000:ℚ) (548797974248,551162625193)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (910929023655,921136828453), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (2308513519/2141456000:ℚ) (11743939107734,11752764216220), powerIntervalFromScaled (693778087/642436800:ℚ) (11788402618050,11797469463626)⟩,⟨powerIntervalFromScaled (10133521741190139/200000000000000000:ℚ) (125737332731,126555036928), powerIntervalFromScaled (68045145348588807/1000000000000000000:ℚ) (193809585059,194944998653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47496202583/51394944000:ℚ) (8439908841395,8446569715867), powerIntervalFromScaled (23889017449/25697472000:ℚ) (8547949646559,8554189685816)⟩,⟨powerIntervalFromScaled (74999117297390139/200000000000000000:ℚ) (2371226054999,2376286425826), powerIntervalFromScaled (398448171982488807/1000000000000000000:ℚ) (2591968428118,2597157427323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19755476829/17131648000:ℚ) (13565666010990,13585011306168), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13704090444136,13724284213987)⟩,⟨powerIntervalFromScaled (114127544977011193/1000000000000000000:ℚ) (413922214224,415879430281), powerIntervalFromScaled (28402773266029861/200000000000000000:ℚ) (570457935248,572883065197)⟩⟩])

private theorem secondRLRLRLChecked : secondRLRLRL.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) true) false)=true :=
  by decide +kernel

private def secondRLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (45/128:ℚ) (1056587503479,1067690662058)⟩ ![
    ⟨⟨powerIntervalFromScaled (693778087/642436800:ℚ) (11788402618050,11797469463626), powerIntervalFromScaled (4629267351/4282912000:ℚ) (11810667941625,11819856134509)⟩,⟨powerIntervalFromScaled (740432809065383/12500000000000000:ℚ) (158129485163,159103814101), powerIntervalFromScaled (34626073232309301/500000000000000000:ℚ) (198874734179,200032177040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23889017449/25697472000:ℚ) (8547949646559,8554189685816), powerIntervalFromScaled (95837902111/102789888000:ℚ) (8602245783168,8608271937088)⟩,⟨powerIntervalFromScaled (4754913055841633/12500000000000000:ℚ) (2421472611443,2426564841405), powerIntervalFromScaled (196648721806859301/500000000000000000:ℚ) (2542953805633,2548116737506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13704090444136,13724284213987), powerIntervalFromScaled (39792785973/34263296000:ℚ) (13773583459643,13794205670737)⟩,⟨powerIntervalFromScaled (61158318071990699/500000000000000000:ℚ) (458223014003,460320369938), powerIntervalFromScaled (1727504111219617/12500000000000000:ℚ) (548122719725,550485465067)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/128:ℚ) (1056587503479,1067690662058), powerIntervalFromScaled (23/64:ℚ) (1107714659926,1119109093678)⟩ ![
    ⟨⟨powerIntervalFromScaled (4629267351/4282912000:ℚ) (11810667941625,11819856134509), powerIntervalFromScaled (6950021183/6424368000:ℚ) (11832955647828,11842265507516)⟩,⟨powerIntervalFromScaled (62613765428223351/1000000000000000000:ℚ) (171540234867,172576384804), powerIntervalFromScaled (36412009611237191/500000000000000000:ℚ) (214105232892,215327778729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (95837902111/102789888000:ℚ) (8602245783168,8608271937088), powerIntervalFromScaled (48059867213/51394944000:ℚ) (8656725850841,8662535799106)⟩,⟨powerIntervalFromScaled (380586736269223351/1000000000000000000:ℚ) (2423281974706,2428375322884), powerIntervalFromScaled (196833117534087191/500000000000000000:ℚ) (2546453331381,2551618170497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39792785973/34263296000:ℚ) (13773583459643,13794205670737), powerIntervalFromScaled (19943365039/17131648000:ℚ) (13843263757099,13864317219270)⟩,⟨powerIntervalFromScaled (61733766289662809/500000000000000000:ℚ) (464563106704,466679983004), powerIntervalFromScaled (139591405747176649/1000000000000000000:ℚ) (556237076156,558622639274)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1107714659926,1119109093678), powerIntervalFromScaled (47/128:ℚ) (1160136150373,1171817773691)⟩ ![
    ⟨⟨powerIntervalFromScaled (6950021183/6424368000:ℚ) (11832955647828,11842265507516), powerIntervalFromScaled (13912282679/12848736000:ℚ) (11855265739421,11864697585648)⟩,⟨powerIntervalFromScaled (33068057960197547/500000000000000000:ℚ) (185883914674,186984460855), powerIntervalFromScaled (76539153738560379/1000000000000000000:ℚ) (230321225503,231611316540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48059867213/51394944000:ℚ) (8656725850841,8662535799106), powerIntervalFromScaled (96401566741/102789888000:ℚ) (8711389930612,8716981346546)⟩,⟨powerIntervalFromScaled (190453869915297547/500000000000000000:ℚ) (2426281562600,2431376760163), powerIntervalFromScaled (394162133437260379/1000000000000000000:ℚ) (2551161411922,2556328805702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19943365039/17131648000:ℚ) (13843263757099,13864317219270), powerIntervalFromScaled (39980674183/34263296000:ℚ) (13913131398341,13934618926836)⟩,⟨powerIntervalFromScaled (124491657188539621/1000000000000000000:ℚ) (470228111015,472362320355), powerIntervalFromScaled (70428009099202453/500000000000000000:ℚ) (563646618783,566052864068)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/128:ℚ) (1160136150373,1171817773691), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (13912282679/12848736000:ℚ) (11855265739421,11864697585648), powerIntervalFromScaled (290094229/267682000:ℚ) (11877598219163,11887152371903)⟩,⟨powerIntervalFromScaled (69802156351112837/1000000000000000000:ℚ) (201196598083,202364074707), powerIntervalFromScaled (5024874281700659/62500000000000000:ℚ) (247558311444,248918340128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96401566741/102789888000:ℚ) (8711389930612,8716981346546), powerIntervalFromScaled (355453673/377904000:ℚ) (8766238103312,8771608653894)⟩,⟨powerIntervalFromScaled (381356528152012837/1000000000000000000:ℚ) (2430477203732,2435574978884), powerIntervalFromScaled (24674098086756909/62500000000000000:ℚ) (2557084267916,2562254857224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39980674183/34263296000:ℚ) (13913131398341,13934618926836), powerIntervalFromScaled (2504663643/2141456000:ℚ) (13983186445081,14005110860548)⟩,⟨powerIntervalFromScaled (7836786086549341/62500000000000000:ℚ) (475207402316,477356762864), powerIntervalFromScaled (141993692513387163/1000000000000000000:ℚ) (570339035097,572763836430)⟩⟩]))

private theorem secondRLRLRRChecked : secondRLRLRR.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) true) true)=true :=
  by decide +kernel

private def secondRLRLR : SmallRowFastTree := .split secondRLRLRL secondRLRLRR

private theorem secondRLRLRChecked : secondRLRLR.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLRLChecked secondRLRLRRChecked

private def secondRLRL : SmallRowFastTree := .split secondRLRLL secondRLRLR

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRLRLLChecked secondRLRLRChecked

private def secondRLRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (49/128:ℚ) (1268878788081,1281121371852)⟩ ![
    ⟨⟨powerIntervalFromScaled (290094229/267682000:ℚ) (11877598219163,11887152371903), powerIntervalFromScaled (2787352661/2569747200:ℚ) (11899953089809,11909629869276)⟩,⟨powerIntervalFromScaled (18403089517838773/250000000000000000:ℚ) (217514620695,218751515016), powerIntervalFromScaled (21100238516519547/250000000000000000:ℚ) (265852355668,267284659157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8766238103312,8771608653894), powerIntervalFromScaled (96965231371/102789888000:ℚ) (8821270449570,8826417795452)⟩,⟨powerIntervalFromScaled (95483391363438773/250000000000000000:ℚ) (2435875212663,2440976288289), powerIntervalFromScaled (98884241412794547/250000000000000000:ℚ) (2564228601058,2569403017862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (13983186445081,14005110860548), powerIntervalFromScaled (40168562393/34263296000:ℚ) (14053428958906,14075793087389)⟩,⟨powerIntervalFromScaled (31539467131430453/250000000000000000:ℚ) (479491439730,481653773868), powerIntervalFromScaled (35750990934986227/250000000000000000:ℚ) (576303044900,578744284296)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/128:ℚ) (1268878788081,1281121371852), powerIntervalFromScaled (25/64:ℚ) (1325208078169,1337723862780)⟩ ![
    ⟨⟨powerIntervalFromScaled (2787352661/2569747200:ℚ) (11899953089809,11909629869276), powerIntervalFromScaled (6974501809/6424368000:ℚ) (11922330354115,11932130080761)⟩,⟨powerIntervalFromScaled (77567183977006289/1000000000000000000:ℚ) (234874560558,236183307080), powerIntervalFromScaled (4427423665046891/50000000000000000:ℚ) (285239468641,286746323348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96965231371/102789888000:ℚ) (8821270449570,8826417795452), powerIntervalFromScaled (48623531843/51394944000:ℚ) (8876487049817,8881408845331)⟩,⟨powerIntervalFromScaled (382639307520006289/1000000000000000000:ℚ) (2442482397939,2447587489231), powerIntervalFromScaled (19820836866241891/50000000000000000:ℚ) (2572601600456,2577780465460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40168562393/34263296000:ℚ) (14053428958906,14075793087389), powerIntervalFromScaled (20131253249/17131648000:ℚ) (14123859001280,14146665674203)⟩,⟨powerIntervalFromScaled (6339955680438109/50000000000000000:ℚ) (483071756322,485244889288), powerIntervalFromScaled (143886375367193711/1000000000000000000:ℚ) (581528389423,583983955585)⟩⟩])

private theorem secondRLRRLLLChecked : secondRLRRLLL.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRLRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1325208078169,1337723862780), powerIntervalFromScaled (101/256:ℚ) (1353863962439,1366514404985)⟩ ![
    ⟨⟨powerIntervalFromScaled (6974501809/6424368000:ℚ) (11922330354115,11932130080761), powerIntervalFromScaled (27910247549/25697472000:ℚ) (11933527384750,11943388705230)⟩,⟨powerIntervalFromScaled (82793519244039961/1000000000000000000:ℚ) (258456320852,259859637601), powerIntervalFromScaled (17911485504850693/200000000000000000:ℚ) (290021013269,291545948383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48623531843/51394944000:ℚ) (8876487049817,8881408845331), powerIntervalFromScaled (194775959687/205579776000:ℚ) (8904164470266,8908972609001)⟩,⟨powerIntervalFromScaled (386235128866939961/1000000000000000000:ℚ) (2476234962502,2481360155876), powerIntervalFromScaled (78828351590810693/200000000000000000:ℚ) (2550967911649,2556135200686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20131253249/17131648000:ℚ) (14123859001280,14146665674203), powerIntervalFromScaled (80618957101/68526592000:ℚ) (14159144364846,14182173373455)⟩,⟨powerIntervalFromScaled (26119087438449307/200000000000000000:ℚ) (504440849380,506677625058), powerIntervalFromScaled (141084947578460039/1000000000000000000:ℚ) (564991282679,567401265741)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/256:ℚ) (1353863962439,1366514404985), powerIntervalFromScaled (51/128:ℚ) (1382847993476,1395631752922)⟩ ![
    ⟨⟨powerIntervalFromScaled (27910247549/25697472000:ℚ) (11933527384750,11943388705230), powerIntervalFromScaled (273749881/251936000:ℚ) (11944730014832,11954653009349)⟩,⟨powerIntervalFromScaled (84898584245383591/1000000000000000000:ℚ) (268155456649,269596723634), powerIntervalFromScaled (45860629335130509/500000000000000000:ℚ) (300360560259,301924193935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194775959687/205579776000:ℚ) (8904164470266,8908972609001), powerIntervalFromScaled (97528896001/102789888000:ℚ) (8931887984284,8936581877461)⟩,⟨powerIntervalFromScaled (386705697434183591/1000000000000000000:ℚ) (2480662909879,2485790689619), powerIntervalFromScaled (197328775059330509/500000000000000000:ℚ) (2555867683966,2561037618558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80618957101/68526592000:ℚ) (14159144364846,14182173373455), powerIntervalFromScaled (2373908859/2015488000:ℚ) (14194476633541,14217728687707)⟩,⟨powerIntervalFromScaled (65420219669669491/500000000000000000:ℚ) (505830028566,508070894396), powerIntervalFromScaled (141408983590416409/1000000000000000000:ℚ) (566896318358,569311588734)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/128:ℚ) (1382847993476,1395631752922), powerIntervalFromScaled (103/256:ℚ) (1412160656593,1425076357678)⟩ ![
    ⟨⟨powerIntervalFromScaled (273749881/251936000:ℚ) (11944730014832,11954653009349), powerIntervalFromScaled (1117389127/1027898880:ℚ) (11955938244705,11965922993490)⟩,⟨powerIntervalFromScaled (21760021506823761/250000000000000000:ℚ) (278138460170,279618243368), powerIntervalFromScaled (46960717147895191/500000000000000000:ℚ) (310991291841,312594162240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97528896001/102789888000:ℚ) (8931887984284,8936581877461), powerIntervalFromScaled (195339624317/205579776000:ℚ) (8959657601869,8964236659923)⟩,⟨powerIntervalFromScaled (96802179845998761/250000000000000000:ℚ) (2485399021561,2490529554699), powerIntervalFromScaled (197602818675295191/500000000000000000:ℚ) (2561077523806,2566250256097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2373908859/2015488000:ℚ) (14194476633541,14217728687707), powerIntervalFromScaled (80806845311/68526592000:ℚ) (14229855815016,14253331625279)⟩,⟨powerIntervalFromScaled (65526613787554809/500000000000000000:ℚ) (507037539431,509281955924), powerIntervalFromScaled (35425194287901239/250000000000000000:ℚ) (568613544415,571033572700)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/256:ℚ) (1412160656593,1425076357678), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (1117389127/1027898880:ℚ) (11955938244705,11965922993490), powerIntervalFromScaled (3493371061/3212184000:ℚ) (11967152074712,11977198658029)⟩,⟨powerIntervalFromScaled (89218079280436017/1000000000000000000:ℚ) (288409980342,289928836864), powerIntervalFromScaled (12019750600987811/125000000000000000:ℚ) (321917804092,323560439957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (195339624317/205579776000:ℚ) (8959657601869,8964236659923), powerIntervalFromScaled (24452682079/25697472000:ℚ) (8987473333007,8991936965588)⟩,⟨powerIntervalFromScaled (387744248524536017/1000000000000000000:ℚ) (2490444359479,2495577811074), powerIntervalFromScaled (49473258636437811/125000000000000000:ℚ) (2566598496335,2571774176265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80806845311/68526592000:ℚ) (14229855815016,14253331625279), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14265281916909,14288982194481)⟩,⟨powerIntervalFromScaled (16404219027899689/125000000000000000:ℚ) (508062682531,510310110084), powerIntervalFromScaled (141960274364763983/1000000000000000000:ℚ) (570142093061,572566350007)⟩⟩]))

private theorem secondRLRRLLRChecked : secondRLRRLLR.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRLRRLL : SmallRowFastTree := .split secondRLRRLLL secondRLRRLLR

private theorem secondRLRRLLChecked : secondRLRRLL.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRLRRLLLChecked secondRLRRLLRChecked

private def secondRLRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (105/256:ℚ) (1471773800266,1484949123125)⟩ ![
    ⟨⟨powerIntervalFromScaled (3493371061/3212184000:ℚ) (11967152074712,11977198658029), powerIntervalFromScaled (9319736267/8565824000:ℚ) (11978371505196,11988480003337)⟩,⟨powerIntervalFromScaled (91432618242185751/1000000000000000000:ℚ) (298974678057,300533155812), powerIntervalFromScaled (157489632311173/1600000000000000:ℚ) (333144704723,334827625060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24452682079/25697472000:ℚ) (8987473333007,8991936965588), powerIntervalFromScaled (195903288947/205579776000:ℚ) (9015335187671,9019682803645)⟩,⟨powerIntervalFromScaled (388312338211385751/1000000000000000000:ℚ) (2495800017781,2500936550762), powerIntervalFromScaled (634238230983973/1600000000000000:ℚ) (2572431698351,2577610473496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14265281916909,14288982194481), powerIntervalFromScaled (80994733521/68526592000:ℚ) (14300754946854,14324680403616)⟩,⟨powerIntervalFromScaled (210211142440347/1600000000000000:ℚ) (508904823844,511154722643), powerIntervalFromScaled (142187421785714249/1000000000000000000:ℚ) (571481159869,573909116280)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/256:ℚ) (1471773800266,1484949123125), powerIntervalFromScaled (53/128:ℚ) (1502075231598,1515378167325)⟩ ![
    ⟨⟨powerIntervalFromScaled (9319736267/8565824000:ℚ) (11978371505196,11988480003337), powerIntervalFromScaled (13985724557/12848736000:ℚ) (11989596536502,11999767029788)⟩,⟨powerIntervalFromScaled (46841878351698277/500000000000000000:ℚ) (309837225823,311435863184), powerIntervalFromScaled (4029621201258917/40000000000000000:ℚ) (344676612732,346400326485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (195903288947/205579776000:ℚ) (9015335187671,9019682803645), powerIntervalFromScaled (98092560631/102789888000:ℚ) (9043243175823,9047474183272)⟩,⟨powerIntervalFromScaled (194456520677498277/500000000000000000:ℚ) (2501467122952,2506606897964), powerIntervalFromScaled (15881766471358917/40000000000000000:ℚ) (2578578258376,2583760273799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80994733521/68526592000:ℚ) (14300754946854,14324680403616), powerIntervalFromScaled (40544338813/34263296000:ℚ) (14336274912476,14360426260978)⟩,⟨powerIntervalFromScaled (5259912565373083/40000000000000000:ℚ) (509563394827,511815224746), powerIntervalFromScaled (71191083207801723/500000000000000000:ℚ) (572630003776,575061130405)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/128:ℚ) (1502075231598,1515378167325), powerIntervalFromScaled (107/256:ℚ) (1532707196706,1546136235490)⟩ ![
    ⟨⟨powerIntervalFromScaled (13985724557/12848736000:ℚ) (11989596536502,11999767029788), powerIntervalFromScaled (27983689427/25697472000:ℚ) (12000827168972,12011059737754)⟩,⟨powerIntervalFromScaled (47985774008337431/500000000000000000:ℚ) (321002307434,322641632907), powerIntervalFromScaled (10308658348977181/100000000000000000:ℚ) (356518158054,358283163790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98092560631/102789888000:ℚ) (9043243175823,9047474183272), powerIntervalFromScaled (196466953577/205579776000:ℚ) (9071197307413,9075311113636)⟩,⟨powerIntervalFromScaled (194773205214237431/500000000000000000:ℚ) (2507446833927,2512590009173), powerIntervalFromScaled (39772191955767181/100000000000000000:ℚ) (2585039336742,2590224734841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40544338813/34263296000:ℚ) (14336274912476,14360426260978), powerIntervalFromScaled (81182621731/68526592000:ℚ) (14371841821393,14396219774851)⟩,⟨powerIntervalFromScaled (13158125410762819/100000000000000000:ℚ) (510037892508,512291113008), powerIntervalFromScaled (71272227846512569/500000000000000000:ℚ) (573587947118,576021714560)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/256:ℚ) (1532707196706,1546136235490), powerIntervalFromScaled (27/64:ℚ) (1563670161467,1577223760434)⟩ ![
    ⟨⟨powerIntervalFromScaled (27983689427/25697472000:ℚ) (12000827168972,12011059737754), powerIntervalFromScaled (466598829/428291200:ℚ) (12012063402949,12022358127610)⟩,⟨powerIntervalFromScaled (49148022552169457/500000000000000000:ℚ) (332474617666,334155149564), powerIntervalFromScaled (52734614671590873/500000000000000000:ℚ) (368673981259,370480766850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (196466953577/205579776000:ℚ) (9071197307413,9075311113636), powerIntervalFromScaled (49187196473/51394944000:ℚ) (9099197592376,9103193603893)⟩,⟨powerIntervalFromScaled (195106248738019457/500000000000000000:ℚ) (2513740342205,2518887073292), powerIntervalFromScaled (199216107749540873/500000000000000000:ℚ) (2591816125677,2597005046025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81182621731/68526592000:ℚ) (14371841821393,14396219774851), powerIntervalFromScaled (20319141459/17131648000:ℚ) (14407455681215,14432060953515)⟩,⟨powerIntervalFromScaled (65816117949459127/500000000000000000:ℚ) (510327879621,512581949644), powerIntervalFromScaled (71337118743080543/500000000000000000:ℚ) (574354375701,576790254286)⟩⟩]))

private theorem secondRLRRLRLChecked : secondRLRRLRL.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1563670161467,1577223760434), powerIntervalFromScaled (109/256:ℚ) (1594964588072,1608641171504)⟩ ![
    ⟨⟨powerIntervalFromScaled (466598829/428291200:ℚ) (12012063402949,12022358127610), powerIntervalFromScaled (28008170053/25697472000:ℚ) (12023305238777,12033662199727)⟩,⟨powerIntervalFromScaled (100657300465772123/1000000000000000000:ℚ) (344258861985,345981108100), powerIntervalFromScaled (6743032248402161/62500000000000000:ℚ) (381148733237,382997775550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49187196473/51394944000:ℚ) (9099197592376,9103193603893), powerIntervalFromScaled (197030618207/205579776000:ℚ) (9127244040639,9131121663187)⟩,⟨powerIntervalFromScaled (390911354119772123/1000000000000000000:ℚ) (2520348871932,2525499311714), powerIntervalFromScaled (24948443564483411/62500000000000000:ℚ) (2598909849362,2604102428556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20319141459/17131648000:ℚ) (14407455681215,14432060953515), powerIntervalFromScaled (81370509941/68526592000:ℚ) (14443116499545,14467949805238)⟩,⟨powerIntervalFromScaled (8228169490760339/62500000000000000:ℚ) (510432984773,512687362644), powerIntervalFromScaled (142771460085327877/1000000000000000000:ℚ) (574928738902,577366198586)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/256:ℚ) (1594964588072,1608641171504), powerIntervalFromScaled (55/128:ℚ) (1626590935090,1640388894642)⟩ ![
    ⟨⟨powerIntervalFromScaled (28008170053/25697472000:ℚ) (12023305238777,12033662199727), powerIntervalFromScaled (14010205183/12848736000:ℚ) (12034552676797,12044971954478)⟩,⟨powerIntervalFromScaled (12881920773061421/125000000000000000:ℚ) (356359756272,358124213556), powerIntervalFromScaled (55172245691091849/500000000000000000:ℚ) (393947074927,395838839511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (197030618207/205579776000:ℚ) (9127244040639,9131121663187), powerIntervalFromScaled (98656225261/102789888000:ℚ) (9155336662115,9159095300650)⟩,⟨powerIntervalFromScaled (48955378945911421/125000000000000000:ℚ) (2527273679991,2532427978408), powerIntervalFromScaled (199975305597991849/500000000000000000:ℚ) (2606321763989,2611518135494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81370509941/68526592000:ℚ) (14443116499545,14467949805238), powerIntervalFromScaled (40732227023/34263296000:ℚ) (14478824283977,14503886338282)⟩,⟨powerIntervalFromScaled (65818317347308151/500000000000000000:ℚ) (510352902662,512607045979), powerIntervalFromScaled (17854509024488579/125000000000000000:ℚ) (575310549813,577749060069)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/128:ℚ) (1626590935090,1640388894642), powerIntervalFromScaled (111/256:ℚ) (1658549657525,1672467352444)⟩ ![
    ⟨⟨powerIntervalFromScaled (14010205183/12848736000:ℚ) (12034552676797,12044971954478), powerIntervalFromScaled (9344216893/8565824000:ℚ) (12045805717354,12056287392236)⟩,⟨powerIntervalFromScaled (10549029393556421/100000000000000000:ℚ) (368782026568,370589180812), powerIntervalFromScaled (28209300797014359/250000000000000000:ℚ) (407073677043,409008617825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98656225261/102789888000:ℚ) (9155336662115,9159095300650), powerIntervalFromScaled (197594282837/205579776000:ℚ) (9183475466703,9187114525405)⟩,⟨powerIntervalFromScaled (39240758061866421/100000000000000000:ℚ) (2534516056061,2539674359985), powerIntervalFromScaled (100189701164064359/250000000000000000:ℚ) (2614053157806,2619253451799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40732227023/34263296000:ℚ) (14478824283977,14503886338282), powerIntervalFromScaled (81558398151/68526592000:ℚ) (14514579042101,14539870560900)⟩,⟨powerIntervalFromScaled (32897489382485641/250000000000000000:ℚ) (510087394317,512340759850), powerIntervalFromScaled (14286802293083579/100000000000000000:ℚ) (575499385408,577938415116)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/256:ℚ) (1658549657525,1672467352444), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (9344216893/8565824000:ℚ) (12045805717354,12056287392236), powerIntervalFromScaled (1752805687/1606092000:ℚ) (12057064360788,12067608513373)⟩,⟨powerIntervalFromScaled (4318485399685469/40000000000000000:ℚ) (381530408823,383380734345), powerIntervalFromScaled (57683349321024283/500000000000000000:ℚ) (420533219822,422511778802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (197594282837/205579776000:ℚ) (9183475466703,9187114525405), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9211660464293,9215179346562)⟩,⟨powerIntervalFromScaled (15728202066929469/40000000000000000:ℚ) (2542077322684,2547239775756), powerIntervalFromScaled (200799861853574283/500000000000000000:ℚ) (2622105351158,2627309694369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81558398151/68526592000:ℚ) (14514579042101,14539870560900), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14550380781494,14575902481338)⟩,⟨powerIntervalFromScaled (65755316916325717/500000000000000000:ℚ) (509636287397,511888330980), powerIntervalFromScaled (5714690472174531/40000000000000000:ℚ) (575494886761,577933904094)⟩⟩]))

private theorem secondRLRRLRRChecked : secondRLRRLRR.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRLRRLR : SmallRowFastTree := .split secondRLRRLRL secondRLRRLRR

private theorem secondRLRRLRChecked : secondRLRRLR.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRRLRLChecked secondRLRRLRRChecked

private def secondRLRRL : SmallRowFastTree := .split secondRLRRLL secondRLRRLR

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRLRRLLChecked secondRLRRLRChecked

private def secondRLRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (113/256:ℚ) (1723466031216,1737618146018)⟩ ![
    ⟨⟨powerIntervalFromScaled (1752805687/1606092000:ℚ) (12057064360788,12067608513373), powerIntervalFromScaled (5611426261/5139494400:ℚ) (12068328607444,12078935318261)⟩,⟨powerIntervalFromScaled (110470940232663489/1000000000000000000:ℚ) (394609648674,396503608003), powerIntervalFromScaled (58966512314751921/500000000000000000:ℚ) (434330392786,436352999732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9211660464293,9215179346562), powerIntervalFromScaled (11656349851/12092928000:ℚ) (9239891664763,9243289773220)⟩,⟨powerIntervalFromScaled (394035494736763489/1000000000000000000:ℚ) (2549958835311,2555125577782), powerIntervalFromScaled (201236707139501921/500000000000000000:ℚ) (2630479696496,2635688212053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14550380781494,14575902481338), powerIntervalFromScaled (81746286361/68526592000:ℚ) (14586229509730,14611982107833)⟩,⟨powerIntervalFromScaled (65699308720548079/500000000000000000:ℚ) (508999476517,511249652943), powerIntervalFromScaled (142833738724536511/1000000000000000000:ℚ) (575296759277,577735231595)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/256:ℚ) (1723466031216,1737618146018), powerIntervalFromScaled (57/128:ℚ) (1756424575202,1770691310741)⟩ ![
    ⟨⟨powerIntervalFromScaled (5611426261/5139494400:ℚ) (12068328607444,12078935318261), powerIntervalFromScaled (4678228603/4282912000:ℚ) (12079598457663,12090267807271)⟩,⟨powerIntervalFromScaled (7063547509193569/62500000000000000:ℚ) (408024501223,409962544788), powerIntervalFromScaled (120536227676551829/1000000000000000000:ℚ) (448469894512,450536966667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11656349851/12092928000:ℚ) (9239891664763,9243289773220), powerIntervalFromScaled (99219889891/102789888000:ℚ) (9268169077976,9271445814467)⟩,⟨powerIntervalFromScaled (24681184964218569/62500000000000000:ℚ) (2558161982335,2563333150909), powerIntervalFromScaled (403379921944651829/1000000000000000000:ℚ) (2639177578405,2644390385676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81746286361/68526592000:ℚ) (14586229509730,14611982107833), powerIntervalFromScaled (40920115233/34263296000:ℚ) (14622125234374,14648109448613)⟩,⟨powerIntervalFromScaled (131253862552048171/1000000000000000000:ℚ) (508176923624,510424686536), powerIntervalFromScaled (8922962749193931/62500000000000000:ℚ) (574904772984,577342166712)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/128:ℚ) (1756424575202,1770691310741), powerIntervalFromScaled (115/256:ℚ) (1789717280177,1804096868138)⟩ ![
    ⟨⟨powerIntervalFromScaled (4678228603/4282912000:ℚ) (12079598457663,12090267807271), powerIntervalFromScaled (28081611931/25697472000:ℚ) (12090873911787,12101605980777)⟩,⟨powerIntervalFromScaled (57799822421627169/500000000000000000:ℚ) (421779730826,423762296653), powerIntervalFromScaled (61588176978377061/500000000000000000:ℚ) (462956432424,465068374204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99219889891/102789888000:ℚ) (9268169077976,9271445814467), powerIntervalFromScaled (198721612097/205579776000:ℚ) (9296492713787,9299647479381)⟩,⟨powerIntervalFromScaled (197897747491427169/500000000000000000:ℚ) (2566688185123,2571863912791), powerIntervalFromScaled (202159645962727061/500000000000000000:ℚ) (2648200413607,2653417628039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40920115233/34263296000:ℚ) (14622125234374,14648109448613), powerIntervalFromScaled (81934174571/68526592000:ℚ) (14658067962983,14684284511900)⟩,⟨powerIntervalFromScaled (65538161857172939/500000000000000000:ℚ) (507168658404,509413460192), powerIntervalFromScaled (71334104134522831/500000000000000000:ℚ) (574318762838,576754543361)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/256:ℚ) (1789717280177,1804096868138), powerIntervalFromScaled (29/64:ℚ) (1823344584201,1837835224883)⟩ ![
    ⟨⟨powerIntervalFromScaled (28081611931/25697472000:ℚ) (12090873911787,12101605980777), powerIntervalFromScaled (7023463061/6424368000:ℚ) (12102154970158,12112949839150)⟩,⟨powerIntervalFromScaled (118219644053280113/1000000000000000000:ℚ) (435880110905,437907624308), powerIntervalFromScaled (125853449296131027/1000000000000000000:ℚ) (477794722581,479951925285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (198721612097/205579776000:ℚ) (9296492713787,9299647479381), powerIntervalFromScaled (49750861103/51394944000:ℚ) (9324862582035,9327894777028)⟩,⟨powerIntervalFromScaled (396725150265480113/1000000000000000000:ℚ) (2575538898025,2580719313908), powerIntervalFromScaled (405291569096131027/1000000000000000000:ℚ) (2657549650947,2662771383910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81934174571/68526592000:ℚ) (14658067962983,14684284511900), powerIntervalFromScaled (20507029669/17131648000:ℚ) (14694057703108,14720507305908)⟩,⟨powerIntervalFromScaled (130865955823468973/1000000000000000000:ℚ) (505974778745,508216070436), powerIntervalFromScaled (142536102622519887/1000000000000000000:ℚ) (573538629084,575972260626)⟩⟩]))

private theorem secondRLRRRLLChecked : secondRLRRRLL.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRLRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1823344584201,1837835224883), powerIntervalFromScaled (59/128:ℚ) (1891604725555,1906311948015)⟩ ![
    ⟨⟨powerIntervalFromScaled (7023463061/6424368000:ℚ) (12102154970158,12112949839150), powerIntervalFromScaled (2811833287/2569747200:ℚ) (12124733901010,12135654611981)⟩,⟨powerIntervalFromScaled (119741284217662569/1000000000000000000:ℚ) (444136808542,446190325599), powerIntervalFromScaled (26489479009980707/200000000000000000:ℚ) (514971669436,517239310294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49750861103/51394944000:ℚ) (9324862582035,9327894777028), powerIntervalFromScaled (99783554521/102789888000:ℚ) (9381741055152,9384526306726)⟩,⟨powerIntervalFromScaled (394854114743162569/1000000000000000000:ℚ) (2557735739223,2562906678774), powerIntervalFromScaled (82035326772440707/200000000000000000:ℚ) (2704681963436,2709925736907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20507029669/17131648000:ℚ) (14694057703108,14720507305908), powerIntervalFromScaled (41108003443/34263296000:ℚ) (14766178248067,14793096118895)⟩,⟨powerIntervalFromScaled (25348575649019293/200000000000000000:ℚ) (482757433581,484929620080), powerIntervalFromScaled (146002866473737431/1000000000000000000:ℚ) (594122564547,596612375808)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/128:ℚ) (1891604725555,1906311948015), powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797)⟩ ![
    ⟨⟨powerIntervalFromScaled (2811833287/2569747200:ℚ) (12124733901010,12135654611981), powerIntervalFromScaled (1172617229/1070728000:ℚ) (12147335252954,12158382128737)⟩,⟨powerIntervalFromScaled (25033232084482359/200000000000000000:ℚ) (473971087946,476116693848), powerIntervalFromScaled (138062213238413893/1000000000000000000:ℚ) (547319145341,549679621344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99783554521/102789888000:ℚ) (9381741055152,9384526306726), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9438804575819,9441340475871)⟩,⟨powerIntervalFromScaled (79374065141802359/200000000000000000:ℚ) (2576921905553,2582103049937), powerIntervalFromScaled (412361497824213893/1000000000000000000:ℚ) (2725847301835,2731100575563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41108003443/34263296000:ℚ) (14766178248067,14793096118895), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14838486929502,14865875953119)⟩,⟨powerIntervalFromScaled (126082221467286107/1000000000000000000:ℚ) (479069632927,481230692216), powerIntervalFromScaled (29116644403157641/200000000000000000:ℚ) (591618646357,594101681011)⟩⟩])

private theorem secondRLRRRLRChecked : secondRLRRRLR.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRLRRRL : SmallRowFastTree := .split secondRLRRRLL secondRLRRRLR

private theorem secondRLRRRLChecked : secondRLRRRL.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRLRRRLLChecked secondRLRRRLRChecked

private def secondRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797), powerIntervalFromScaled (61/128:ℚ) (2032159119597,2047276549667)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172617229/1070728000:ℚ) (12147335252954,12158382128737), powerIntervalFromScaled (14083647061/12848736000:ℚ) (12169959028720,12181132392387)⟩,⟨powerIntervalFromScaled (65370137673611061/500000000000000000:ℚ) (505261944751,507501138661), powerIntervalFromScaled (143825803933997923/1000000000000000000:ℚ) (581169225876,583623809528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9438804575819,9441340475871), powerIntervalFromScaled (100347219151/102789888000:ℚ) (9496053222340,9498337356593)⟩,⟨powerIntervalFromScaled (199509889463311061/500000000000000000:ℚ) (2597426217174,2602618033506), powerIntervalFromScaled (414678871647497923/1000000000000000000:ℚ) (2748353632061,2753616740827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14838486929502,14865875953119), powerIntervalFromScaled (41295891653/34263296000:ℚ) (14910983807548,14938846873998)⟩,⟨powerIntervalFromScaled (125289363720802077/1000000000000000000:ℚ) (474655792129,476803478046), powerIntervalFromScaled (72515586406938939/500000000000000000:ℚ) (588329834858,590803944743)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/128:ℚ) (2032159119597,2047276549667), powerIntervalFromScaled (31/64:ℚ) (2104460107865,2119770678265)⟩ ![
    ⟨⟨powerIntervalFromScaled (14083647061/12848736000:ℚ) (12169959028720,12181132392387), powerIntervalFromScaled (7047943687/6424368000:ℚ) (12192605231038,12203905405898)⟩,⟨powerIntervalFromScaled (136464011168034093/1000000000000000000:ℚ) (538047971394,540382137671), powerIntervalFromScaled (29947703349053157/200000000000000000:ℚ) (616560022502,619109866710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100347219151/102789888000:ℚ) (9496053222340,9498337356593), powerIntervalFromScaled (50314525733/51394944000:ℚ) (9553487072834,9555517020851)⟩,⟨powerIntervalFromScaled (401302849672734093/1000000000000000000:ℚ) (2619261742720,2624464660153), powerIntervalFromScaled (83425819476653157/200000000000000000:ℚ) (2772214223212,2777487460593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41295891653/34263296000:ℚ) (14910983807548,14938846873998), powerIntervalFromScaled (20694917879/17131648000:ℚ) (14983668942221,15012008946823)⟩,⟨powerIntervalFromScaled (24872792227506843/200000000000000000:ℚ) (469520560310,471652610346), powerIntervalFromScaled (144346342924465907/1000000000000000000:ℚ) (584258111267,586721133965)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2104460107865,2119770678265), powerIntervalFromScaled (63/128:ℚ) (2178114702593,2193610118790)⟩ ![
    ⟨⟨powerIntervalFromScaled (7047943687/6424368000:ℚ) (12192605231038,12203905405898), powerIntervalFromScaled (4702709229/4282912000:ℚ) (12215273862637,12226701172233)⟩,⟨powerIntervalFromScaled (28467548936105637/200000000000000000:ℚ) (572367884938,574798288555), powerIntervalFromScaled (15580069638202951/100000000000000000:ℚ) (653529766423,656175900119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50314525733/51394944000:ℚ) (9553487072834,9555517020851), powerIntervalFromScaled (100910883781/102789888000:ℚ) (9611106205231,9612879540429)⟩,⟨powerIntervalFromScaled (80743981572185637/200000000000000000:ℚ) (2642442078156,2647656485225), powerIntervalFromScaled (41971251220242951/100000000000000000:ℚ) (2797442850495,2802726466254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20694917879/17131648000:ℚ) (14983668942221,15012008946823), powerIntervalFromScaled (41483779863/34263296000:ℚ) (15056542393418,15085362236758)⟩,⟨powerIntervalFromScaled (12330567473627049/100000000000000000:ℚ) (463669783739,465783917430), powerIntervalFromScaled (28705672354394363/200000000000000000:ℚ) (579406542833,581856299796)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/128:ℚ) (2178114702593,2193610118790), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (4702709229/4282912000:ℚ) (12215273862637,12226701172233), powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357)⟩,⟨powerIntervalFromScaled (148361847461010017/1000000000000000000:ℚ) (608260523177,610788305232), powerIntervalFromScaled (81006341400663043/500000000000000000:ℚ) (692116804305,694860128146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100910883781/102789888000:ℚ) (9611106205231,9612879540429), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9668910697276,9670424986937)⟩,⟨powerIntervalFromScaled (406271318203010017/1000000000000000000:ℚ) (2666981344654,2672207586612), powerIntervalFromScaled (211214724270963043/500000000000000000:ℚ) (2824053792507,2829347989971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41483779863/34263296000:ℚ) (15056542393418,15085362236758), powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843)⟩,⟨powerIntervalFromScaled (61057085138386957/500000000000000000:ℚ) (457110537059,459204454423), powerIntervalFromScaled (142576863987589983/1000000000000000000:ℚ) (573779304318,576213599000)⟩⟩]))

private theorem secondRLRRRRChecked : secondRLRRRR.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split secondRLRRRL secondRLRRRR

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRRLChecked secondRLRRRRChecked

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (33/64:ℚ) (2407232436250,2423230279072)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12237964926242,12249519694357), powerIntervalFromScaled (2357474771/2141456000:ℚ) (12283414360363,12295225017808)⟩,⟨powerIntervalFromScaled (76125140882240247/500000000000000000:ℚ) (631794602179,634384513492), powerIntervalFromScaled (5536211334889699/31250000000000000:ℚ) (789096698923,792070549322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9668910697276,9670424986937), powerIntervalFromScaled (50878190363/51394944000:ℚ) (9785076070373,9786064946332)⟩,⟨powerIntervalFromScaled (201583144456040247/500000000000000000:ℚ) (2637126959923,2642338759208), powerIntervalFromScaled (13564505800408449/31250000000000000:ℚ) (2938912409514,2944248060351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843), powerIntervalFromScaled (20882806089/17131648000:ℚ) (15276293243397,15306570058995)⟩,⟨powerIntervalFromScaled (3500161460985301/31250000000000000:ℚ) (402676954345,404597504454), powerIntervalFromScaled (74442111177109753/500000000000000000:ℚ) (611405536373,613941698332)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2407232436250,2423230279072), powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697)⟩ ![
    ⟨⟨powerIntervalFromScaled (2357474771/2141456000:ℚ) (12283414360363,12295225017808), powerIntervalFromScaled (208372489/188952000:ℚ) (12328953555166,12341021399907)⟩,⟨powerIntervalFromScaled (132039243690221/800000000000000:ℚ) (711232606039,714022882468), powerIntervalFromScaled (190641174334640993/1000000000000000000:ℚ) (878758158825,881929310593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50878190363/51394944000:ℚ) (9785076070373,9786064946332), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9901983810420,9902437468506)⟩,⟨powerIntervalFromScaled (327125958202301/800000000000000:ℚ) (2692411182246,2697649335586), powerIntervalFromScaled (440475003333640993/1000000000000000000:ℚ) (3002820253581,3008176071980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20882806089/17131648000:ℚ) (15276293243397,15306570058995), powerIntervalFromScaled (616963241/503872000:ℚ) (15423736485583,15454999215101)⟩,⟨powerIntervalFromScaled (108646713968759007/1000000000000000000:ℚ) (385085406698,386947657096), powerIntervalFromScaled (117078981525299/800000000000000:ℚ) (596188761052,598684152464)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697), powerIntervalFromScaled (35/64:ℚ) (2731865737148,2748403358595)⟩ ![
    ⟨⟨powerIntervalFromScaled (208372489/188952000:ℚ) (12328953555166,12341021399907), powerIntervalFromScaled (7096904939/6424368000:ℚ) (12374582532383,12386908864276)⟩,⟨powerIntervalFromScaled (89227523645570707/500000000000000000:ℚ) (797583122224,800576269710), powerIntervalFromScaled (40945868565759911/200000000000000000:ℚ) (975667033187,979036176977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9901983810420,9902437468506), powerIntervalFromScaled (51441854993/51394944000:ℚ) (10019543120220,10019634532811)⟩,⟨powerIntervalFromScaled (207591240218820707/500000000000000000:ℚ) (2753252469958,2758517683194), powerIntervalFromScaled (89485263460679911/200000000000000000:ℚ) (3072608905424,3077984446510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15423736485583,15454999215101), powerIntervalFromScaled (21070694299/17131648000:ℚ) (15571934421579,15604194793007)⟩,⟨powerIntervalFromScaled (20949790042580089/200000000000000000:ℚ) (364985572427,366779744743), powerIntervalFromScaled (71636772790979293/500000000000000000:ℚ) (577897823980,580343443348)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2731865737148,2748403358595), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (7096904939/6424368000:ℚ) (12374582532383,12386908864276), powerIntervalFromScaled (592428771/535364000:ℚ) (12420301313716,12432887434502)⟩,⟨powerIntervalFromScaled (48117755965560703/250000000000000000:ℚ) (891161969640,894359313783), powerIntervalFromScaled (219425766139623541/1000000000000000000:ℚ) (1080135155986,1083701747843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51441854993/51394944000:ℚ) (10019543120220,10019634532811), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10137382465564,10138028850055)⟩,⟨powerIntervalFromScaled (105489220576735703/250000000000000000:ℚ) (2819419496288,2824711877767), powerIntervalFromScaled (454929707355923541/1000000000000000000:ℚ) (3148510778185,3153905104904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21070694299/17131648000:ℚ) (15571934421579,15604194793007), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15720887523661,15754157306597)⟩,⟨powerIntervalFromScaled (100309422779976459/1000000000000000000:ℚ) (342514521539,344230631300), powerIntervalFromScaled (34913990836814297/250000000000000000:ℚ) (556614571349,559001191693)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896)⟩ ![
    ⟨⟨powerIntervalFromScaled (592428771/535364000:ℚ) (12420301313716,12432887434502), powerIntervalFromScaled (3566812939/3212184000:ℚ) (12512008375370,12525117986703)⟩,⟨powerIntervalFromScaled (202483594800903571/1000000000000000000:ℚ) (960003787464,963341937289), powerIntervalFromScaled (7976060289219657/31250000000000000:ℚ) (1348362981010,1352370861178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10137382465564,10138028850055), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10375264480241,10377050704974)⟩,⟨powerIntervalFromScaled (417290322973803571/1000000000000000000:ℚ) (2773786559248,2779060453355), powerIntervalFromScaled (15110181689694657/31250000000000000:ℚ) (3443120470753,3448562596844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15720887523661,15754157306597), powerIntervalFromScaled (10676263307/8565824000:ℚ) (16021061106171,16056385186673)⟩,⟨powerIntervalFromScaled (584567904214617/7812500000000000:ℚ) (222791034611,224049978569), powerIntervalFromScaled (150643125196096429/1000000000000000000:ℚ) (622033083306,624597385356)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (3566812939/3212184000:ℚ) (12512008375370,12525117986703), powerIntervalFromScaled (894763313/803046000:ℚ) (12604074913089,12617713244521)⟩,⟨powerIntervalFromScaled (46714234169527399/200000000000000000:ℚ) (1183826453760,1187574171908), powerIntervalFromScaled (288940737488811923/1000000000000000000:ℚ) (1617522243020,1621892858636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10375264480241,10377050704974), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10616087972659,10619054218900)⟩,⟨powerIntervalFromScaled (86687414681947399/200000000000000000:ℚ) (2932684430308,2938018006364), powerIntervalFromScaled (502615127001711923/1000000000000000000:ℚ) (3644399694905,3649852790147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676263307/8565824000:ℚ) (16021061106171,16056385186673), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16324260975444,16361686927823)⟩,⟨powerIntervalFromScaled (61964535591288077/1000000000000000000:ℚ) (168936749337,169961023700), powerIntervalFromScaled (28165239496512601/200000000000000000:ℚ) (563471535793,565877294047)⟩⟩])

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (894763313/803046000:ℚ) (12604074913089,12617713244521), powerIntervalFromScaled (1801766939/1606092000:ℚ) (12789287106029,12803998626312)⟩,⟨powerIntervalFromScaled (257807723492043823/1000000000000000000:ℚ) (1368360601627,1372397994143), powerIntervalFromScaled (46631599577766173/125000000000000000:ℚ) (2353222345380,2358270918527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10616087972659,10619054218900), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11106577026228,11112025378606)⟩,⟨powerIntervalFromScaled (427005048262643823/1000000000000000000:ℚ) (2869050245744,2874361492281), powerIntervalFromScaled (71481436333141173/125000000000000000:ℚ) (4404171467465,4409524392993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16324260975444,16361686927823), powerIntervalFromScaled (5479047811/4282912000:ℚ) (16939754402996,16981528132075)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (159945227084256177/1000000000000000000:ℚ) (679196203619,681907348882)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (1801766939/1606092000:ℚ) (12789287106029,12803998626312), powerIntervalFromScaled (151167271/133841000:ℚ) (12975939266104,12991745073063)⟩,⟨powerIntervalFromScaled (66478847688327973/200000000000000000:ℚ) (1986676156515,1991437758384), powerIntervalFromScaled (91609355122426453/200000000000000000:ℚ) (3180214987609,3185616354569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11106577026228,11112025378606), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11608884498512,11616980210704)⟩,⟨powerIntervalFromScaled (93974144935507973/200000000000000000:ℚ) (3301393254668,3306817254801), powerIntervalFromScaled (125263556718446453/200000000000000000:ℚ) (5033140057408,5038261098446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (16939754402996,16981528132075), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17567397188826,17613712901055)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (25960508871512027/200000000000000000:ℚ) (499953442568,502176967087)⟩⟩])

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (12975939266104,12991745073063), powerIntervalFromScaled (365249513/321218400:ℚ) (13164032758877,13180954069366)⟩,⟨powerIntervalFromScaled (8342595860025343/20000000000000000:ℚ) (2772221006545,2777494246762), powerIntervalFromScaled (276609174698374693/500000000000000000:ℚ) (4195220477718,4200621867700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11608884498512,11616980210704), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12123044640862,12133955930025)⟩,⟨powerIntervalFromScaled (10436592138707343/20000000000000000:ℚ) (3850638855242,3856086108309), powerIntervalFromScaled (344961913077974693/500000000000000000:ℚ) (5800622125516,5805303519336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17567397188826,17613712901055), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18207218285287,18258272753664)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (47036278562274693/500000000000000000:ℚ) (311725793285,313331354469)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (365249513/321218400:ℚ) (13164032758877,13180954069366), powerIntervalFromScaled (919243939/803046000:ℚ) (13353568942012,13371627091323)⟩,⟨powerIntervalFromScaled (512149638134163693/1000000000000000000:ℚ) (3746286740248,3751739051006), powerIntervalFromScaled (82335475410639407/125000000000000000:ℚ) (5419342553711,5424262496520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12123044640862,12133955930025), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12649091107156,12662989109721)⟩,⟨powerIntervalFromScaled (583013436294363693/1000000000000000000:ℚ) (4530880056594,4536196396112), powerIntervalFromScaled (95347826885826907/125000000000000000:ℚ) (6721216466189,6725173261279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18207218285287,18258272753664), powerIntervalFromScaled (2880440063/2141456000:ℚ) (18859246227972,18915238760339)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (19295656330514407/125000000000000000:ℚ) (644713977095,647337438437)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (919243939/803046000:ℚ) (13353568942012,13371627091323), powerIntervalFromScaled (616909397/535364000:ℚ) (13544549165368,13563765606648)⟩,⟨powerIntervalFromScaled (308789866265938029/500000000000000000:ℚ) (4930444132437,4935611396502), powerIntervalFromScaled (387275973639701539/500000000000000000:ℚ) (6873928537106,6877746346114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12649091107156,12662989109721), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13187056975903,13204115704872)⟩,⟨powerIntervalFromScaled (326772361354738029/500000000000000000:ℚ) (5357415927889,5362370937727), powerIntervalFromScaled (422499865382501539/500000000000000000:ℚ) (7810474124423,7813333661036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (18859246227972,18915238760339), powerIntervalFromScaled (5854824231/4282912000:ℚ) (19523509148477,19584641556709)⟩,⟨powerIntervalFromScaled (7746068762888029/500000000000000000:ℚ) (22098814724,22299887201), powerIntervalFromScaled (111992109341701539/500000000000000000:ℚ) (1113219232183,1116845154904)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (616909397/535364000:ℚ) (13544549165368,13563765606648), powerIntervalFromScaled (232871063/200761500:ℚ) (13736974771098,13757371074775)⟩,⟨powerIntervalFromScaled (9169225362525863/12500000000000000:ℚ) (6346525281055,6350801084670), powerIntervalFromScaled (450462541731712769/500000000000000000:ℚ) (8580550744506,8582496707552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13187056975903,13204115704872), powerIntervalFromScaled (232871063/200761500:ℚ) (13736974771098,13757371074775)⟩,⟨powerIntervalFromScaled (9169225362525863/12500000000000000:ℚ) (6346525281055,6350801084670), powerIntervalFromScaled (468337151204962769/500000000000000000:ℚ) (9084734779768,9086026591233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5854824231/4282912000:ℚ) (19523509148477,19584641556709), powerIntervalFromScaled (371798021/267682000:ℚ) (20200034786570,20266511356625)⟩,⟨powerIntervalFromScaled (1032800010213363/12500000000000000:ℚ) (257680224365,259080481323), powerIntervalFromScaled (151514542576262769/500000000000000000:ℚ) (1734551766059,1739058648429)⟩⟩]))

private theorem secondRRRChecked : secondRRR.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB4T24Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB4T24Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB4T24Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB4T24Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB4T24Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB4T24Pack4Fast.wy smallRowParametersB4T24Pack4Fast.wz smallRowParametersB4T24Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((157/50:ℚ)):ℝ)≤p → p≤(((63/20:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(18788821/53536400:ℚ),(747574441/1606092000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9188693273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4778581273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-341751/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((157/50:ℚ)):ℝ)≤p → p≤(((63/20:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(12240313/100380750:ℚ),(18788821/53536400:ℚ),(18788821/53536400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(649651937/803046000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9528637273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4593333273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-86231/250000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB4T23Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB4T24Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
