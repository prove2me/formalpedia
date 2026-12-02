-- Prove2me | solution 1 for Hlawka310.small_row_band_7_packet_20_21_22_23
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:40:46.593351+00:00
-- url     : https://prove2.me/submissions/4b0a75fc-d3fe-4c3c-ac9f-85dfe1b9f500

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

def smallRowParametersB7T20Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)],![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)]⟩,(6749639273129/8000000000000:ℚ),(6474039273129/8000000000000:ℚ),(-244687/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (232871063/803046000:ℚ) (672942137492,681324446805)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35516299658941299/40000000000000000:ℚ) (8405703038502,8407815794677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35153446581137299/40000000000000000:ℚ) (8280547166276,8282808263982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1390159061790,1402798819766)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35153446581137299/40000000000000000:ℚ) (8280547166276,8282808263982)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB7T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (672942137492,681324446805), powerIntervalFromScaled (51477517/151161600:ℚ) (955309113787,965655369889)⟩,⟨powerIntervalFromScaled (390269856114870029/500000000000000000:ℚ) (6963177213903,6966825199236), powerIntervalFromScaled (6831187133287309/7812500000000000:ℚ) (8219447538159,8221780063805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121), powerIntervalFromScaled (3346182189/8565824000:ℚ) (1288490887295,1300659289354)⟩,⟨powerIntervalFromScaled (373519660141620029/500000000000000000:ℚ) (6530950512605,6534978029266), powerIntervalFromScaled (26312973698158611/31250000000000000:ℚ) (7778665959111,7781494017371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1390159061790,1402798819766), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1797119654476,1811324934164)⟩,⟨powerIntervalFromScaled (347986377901120029/500000000000000000:ℚ) (5889170130228,5893683969445), powerIntervalFromScaled (12541722822358993/15625000000000000:ℚ) (7253457754671,7256828917616)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/151161600:ℚ) (955309113787,965655369889), powerIntervalFromScaled (837540147/2141456000:ℚ) (1291832846618,1304017315042)⟩,⟨powerIntervalFromScaled (809740408193736277/1000000000000000000:ℚ) (7346980030157,7350258396718), powerIntervalFromScaled (449621447927814671/500000000000000000:ℚ) (8562925863009,8564848457961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/8565824000:ℚ) (1288490887295,1300659289354), powerIntervalFromScaled (371798021/856582400:ℚ) (1621185388372,1634772417624)⟩,⟨powerIntervalFromScaled (776664897935536277/1000000000000000000:ℚ) (6912738341103,6916432662860), powerIntervalFromScaled (432962359252414671/500000000000000000:ℚ) (8103434766806,8105901105412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1797119654476,1811324934164), powerIntervalFromScaled (649651937/1284873600:ℚ) (2261144532505,2276617762977)⟩,⟨powerIntervalFromScaled (712480363400236277/1000000000000000000:ℚ) (6094334800765,6098703671058), powerIntervalFromScaled (407530920893364671/500000000000000000:ℚ) (7417619523403,7420826656688)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB7T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/2141456000:ℚ) (1291832846618,1304017315042), powerIntervalFromScaled (10700133701/25697472000:ℚ) (1480837453636,1493868611365)⟩,⟨powerIntervalFromScaled (26377401587522509/31250000000000000:ℚ) (7806504948434,7809302756960), powerIntervalFromScaled (222138951204492929/250000000000000000:ℚ) (8414670383151,8416772406860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1621185388372,1634772417624), powerIntervalFromScaled (7807758441/17131648000:ℚ) (1803122998639,1817347929538)⟩,⟨powerIntervalFromScaled (6341632179557971/7812500000000000:ℚ) (7373351606487,7376603494144), powerIntervalFromScaled (213905137660642929/250000000000000000:ℚ) (7962957358177,7965582511281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2261144532505,2276617762977), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2514901589325,2530876183921)⟩,⟨powerIntervalFromScaled (23136752923285009/31250000000000000:ℚ) (6446028136309,6450125444037), powerIntervalFromScaled (197906159057317929/250000000000000000:ℚ) (7108107750986,7111619667445)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (10700133701/25697472000:ℚ) (1480837453636,1493868611365), powerIntervalFromScaled (5674892819/12848736000:ℚ) (1683883423224,1697700392369)⟩,⟨powerIntervalFromScaled (423394329306320643/500000000000000000:ℚ) (7843170166665,7845927916032), powerIntervalFromScaled (890283362475679289/1000000000000000000:ℚ) (8438580347199,8440653687065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7807758441/17131648000:ℚ) (1803122998639,1817347929538), powerIntervalFromScaled (4089778231/8565824000:ℚ) (1995578124059,2010385894027)⟩,⟨powerIntervalFromScaled (407760054223420643/500000000000000000:ℚ) (7423712759918,7426913703055), powerIntervalFromScaled (858054807975379289/1000000000000000000:ℚ) (7996073798979,7998661833180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2514901589325,2530876183921), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2783327925830,2799704831963)⟩,⟨powerIntervalFromScaled (368294107326620643/500000000000000000:ℚ) (6397908461219,6402044598107), powerIntervalFromScaled (786876948906779289/1000000000000000000:ℚ) (7045918528434,7049489360021)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB7T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (19/64:ℚ) (708289015821,716943233973)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/12848736000:ℚ) (1683883423224,1697700392369), powerIntervalFromScaled (23349223213/51394944000:ℚ) (1790719020800,1804903247132)⟩,⟨powerIntervalFromScaled (856831757351278597/1000000000000000000:ℚ) (7979429594897,7982036309757), powerIntervalFromScaled (879428613652481651/1000000000000000000:ℚ) (8288703014789,8290954528576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (1995578124059,2010385894027), powerIntervalFromScaled (3346182189/6852659200:ℚ) (2095777530119,2110854386247)⟩,⟨powerIntervalFromScaled (826236643439778597/1000000000000000000:ℚ) (7566651614764,7569705284231), powerIntervalFromScaled (848259143568981651/1000000000000000000:ℚ) (7863074626781,7865810525386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2783327925830,2799704831963), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2923080813315,2939619324979)⟩,⟨powerIntervalFromScaled (743360149566578597/1000000000000000000:ℚ) (6484016374385,6488082661246), powerIntervalFromScaled (769484163391881651/1000000000000000000:ℚ) (6819572411636,6823350919699)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (708289015821,716943233973), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (23349223213/51394944000:ℚ) (1790719020800,1804903247132), powerIntervalFromScaled (159992501/342632960:ℚ) (1901120594353,1915653518297)⟩,⟨powerIntervalFromScaled (855275676618398763/1000000000000000000:ℚ) (7958269085565,7960899477500), powerIntervalFromScaled (877625765148264339/1000000000000000000:ℚ) (8263892288144,8266172920882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/6852659200:ℚ) (2095777530119,2110854386247), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2198639230188,2213969405420)⟩,⟨powerIntervalFromScaled (825444087906098763/1000000000000000000:ℚ) (7556050964616,7559115691132), powerIntervalFromScaled (847119914216364339/1000000000000000000:ℚ) (7847652648190,7850405483131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2923080813315,2939619324979), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3066546929149,3083219425976)⟩,⟨powerIntervalFromScaled (738519085850498763/1000000000000000000:ℚ) (6422423252567,6426539672901), powerIntervalFromScaled (764389585896764339/1000000000000000000:ℚ) (6753715503642,6757552412455)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (17/64:ℚ) (555784339435,563201257541)⟩ ![
    ⟨⟨powerIntervalFromScaled (159992501/342632960:ℚ) (1901120594353,1915653518297), powerIntervalFromScaled (24648527087/51394944000:ℚ) (2015105804438,2029967796205)⟩,⟨powerIntervalFromScaled (852794605835124383/1000000000000000000:ℚ) (7924566699786,7927234634242), powerIntervalFromScaled (174980539278190897/200000000000000000:ℚ) (8226462045090,8228786403758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2198639230188,2213969405420), powerIntervalFromScaled (17474506987/34263296000:ℚ) (2304173778404,2319740859226)⟩,⟨powerIntervalFromScaled (823817299533024383/1000000000000000000:ℚ) (7534306912691,7537394252115), powerIntervalFromScaled (169030166561490897/200000000000000000:ℚ) (7821019327441,7823801307754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3066546929149,3083219425976), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3213740993689,3230518932596)⟩,⟨powerIntervalFromScaled (732739492196024383/1000000000000000000:ℚ) (6349132514262,6353307475806), powerIntervalFromScaled (151672012582270897/200000000000000000:ℚ) (6676033699402,6679938300868)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (555784339435,563201257541), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (24648527087/51394944000:ℚ) (2015105804438,2029967796205), powerIntervalFromScaled (1581136189/3212184000:ℚ) (2132691923753,2147862302458)⟩,⟨powerIntervalFromScaled (849392127142558971/1000000000000000000:ℚ) (7878421524306,7881140525625), powerIntervalFromScaled (435631706502035033/500000000000000000:ℚ) (8176521648322,8178903963746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17474506987/34263296000:ℚ) (2304173778404,2319740859226), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2412391542382,2428178478137)⟩,⟨powerIntervalFromScaled (821360509574658971/1000000000000000000:ℚ) (7501506351733,7504627630662), powerIntervalFromScaled (421178307803735033/500000000000000000:ℚ) (7783274481211,7786097541803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3213740993689,3230518932596), powerIntervalFromScaled (649651937/1070728000:ℚ) (3364677467146,3381531395693)⟩,⟨powerIntervalFromScaled (726025217819058971/1000000000000000000:ℚ) (6264323118196,6268564293785), powerIntervalFromScaled (375699947039485033/500000000000000000:ℚ) (6586715191741,6590696010036)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB7T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB7T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRRL : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (15/64:ℚ) (423064516483,429247217483)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/3212184000:ℚ) (2132691923753,2147862302458), powerIntervalFromScaled (8649276987/17131648000:ℚ) (2253895855563,2269352907515)⟩,⟨powerIntervalFromScaled (211268025953098149/250000000000000000:ℚ) (7819955051977,7822738194228), powerIntervalFromScaled (866712245165428573/1000000000000000000:ℚ) (8114203008144,8116657026853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2412391542382,2428178478137), powerIntervalFromScaled (18218103029/34263296000:ℚ) (2523302710386,2539291822253)⟩,⟨powerIntervalFromScaled (204519553084648149/250000000000000000:ℚ) (7457754973561,7460921200195), powerIntervalFromScaled (838742283302528573/1000000000000000000:ℚ) (7734536890808,7737412604248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3364677467146,3381531395693), powerIntervalFromScaled (31832944913/51394944000:ℚ) (3519370559572,3536270128859)⟩,⟨powerIntervalFromScaled (179595095419498149/250000000000000000:ℚ) (6168198820078,6172513035188), powerIntervalFromScaled (743513690826128573/1000000000000000000:ℚ) (6485972920653,6490037601086)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (423064516483,429247217483), powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334)⟩ ![
    ⟨⟨powerIntervalFromScaled (8649276987/17131648000:ℚ) (2253895855563,2269352907515), powerIntervalFromScaled (13298741449/25697472000:ℚ) (2378734150791,2394455147030)⟩,⟨powerIntervalFromScaled (839838705828659573/1000000000000000000:ℚ) (7749311432440,7752171231211), powerIntervalFromScaled (861253879224211463/1000000000000000000:ℚ) (8039660889192,8042199766308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18218103029/34263296000:ℚ) (2523302710386,2539291822253), powerIntervalFromScaled (371798021/685265920:ℚ) (2636917298063,2653090287750)⟩,⟨powerIntervalFromScaled (813975191756659573/1000000000000000000:ℚ) (7403177443214,7406399219366), powerIntervalFromScaled (834313193741911463/1000000000000000000:ℚ) (7674944539451,7677884028971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/51394944000:ℚ) (3519370559572,3536270128859), powerIntervalFromScaled (649651937/1027898880:ℚ) (3677834240273,3694748217403)⟩,⟨powerIntervalFromScaled (709809398791359573/1000000000000000000:ℚ) (6060988664592,6065381785944), powerIntervalFromScaled (734706408823311463/1000000000000000000:ℚ) (6374045092480,6378200291554)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (13298741449/25697472000:ℚ) (2378734150791,2394455147030), powerIntervalFromScaled (2324732231/4282912000:ℚ) (2639378367793,2655555088118)⟩,⟨powerIntervalFromScaled (410229677719266077/500000000000000000:ℚ) (7489486379987,7492620044400), powerIntervalFromScaled (860485204518592897/1000000000000000000:ℚ) (8029180936468,8031731664030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2636917298063,2653090287750), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2872295969787,2888779384036)⟩,⟨powerIntervalFromScaled (398568462923366077/500000000000000000:ℚ) (7180528269335,7183970587140), powerIntervalFromScaled (834666889791392897/1000000000000000000:ℚ) (7679698091887,7682632518608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3677834240273,3694748217403), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4006128092694,4022973710665)⟩,⟨powerIntervalFromScaled (341858746591916077/500000000000000000:ℚ) (5738296717967,5742910588274), powerIntervalFromScaled (730575195570392897/1000000000000000000:ℚ) (6321755550936,6325952066856)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/4282912000:ℚ) (2639378367793,2655555088118), powerIntervalFromScaled (762384863/1284873600:ℚ) (3204971800638,3221744339022)⟩,⟨powerIntervalFromScaled (775689052656458733/1000000000000000000:ℚ) (6900053905221,6903759796150), powerIntervalFromScaled (851633532338815971/1000000000000000000:ℚ) (7908810407663,7911495822706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2872295969787,2888779384036), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3375917295714,3392775622263)⟩,⟨powerIntervalFromScaled (758585924332358733/1000000000000000000:ℚ) (6678938487466,6682840581099), powerIntervalFromScaled (828341772139415971/1000000000000000000:ℚ) (7594831046687,7597855219185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4006128092694,4022973710665), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4708552760311,4724849259856)⟩,⟨powerIntervalFromScaled (625378560573058733/1000000000000000000:ℚ) (5037321445564,5042322254525), powerIntervalFromScaled (714958559848715971/1000000000000000000:ℚ) (6125325856749,6129671952146)⟩⟩])

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB7T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/1284873600:ℚ) (3204971800638,3221744339022), powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576)⟩,⟨powerIntervalFromScaled (662004263164670289/1000000000000000000:ℚ) (5474042351476,5478817508234), powerIntervalFromScaled (403596409968212769/500000000000000000:ℚ) (7313237574176,7316549620896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3375917295714,3392775622263), powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576)⟩,⟨powerIntervalFromScaled (662004263164670289/1000000000000000000:ℚ) (5474042351476,5478817508234), powerIntervalFromScaled (395049135214412769/500000000000000000:ℚ) (7088095322119,7091626283574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4708552760311,4724849259856), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (484024445127270289/1000000000000000000:ℚ) (3464534188922,3469852465397), powerIntervalFromScaled (328417361984562769/500000000000000000:ℚ) (5411709714513,5416520258870)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB7T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T20Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7884885179755,7893485021604)⟩,⟨powerIntervalFromScaled (845853744599/2500000000000:ℚ) (2053375113448,2058084436682), powerIntervalFromScaled (182927472033351851/250000000000000000:ℚ) (6336104029775,6340289270211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576), powerIntervalFromScaled (371798021/428291200:ℚ) (7346459206258,7356858315925)⟩,⟨powerIntervalFromScaled (156801667363/400000000000:ℚ) (2546050642310,2551095867554), powerIntervalFromScaled (182927472033351851/250000000000000000:ℚ) (6336104029775,6340289270211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (649651937/642436800:ℚ) (10245312522514,10246456812809)⟩,⟨powerIntervalFromScaled (1030443187191/10000000000000:ℚ) (361573361247,363314550821), powerIntervalFromScaled (138354271448851851/250000000000000000:ℚ) (4213505896361,4218778910864)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7884885179755,7893485021604), powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (294893116402929971/500000000000000000:ℚ) (4624065248789,4629229174973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7346459206258,7356858315925), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10927371196659,10931838013564)⟩,⟨powerIntervalFromScaled (44711102597864967/500000000000000000:ℚ) (293927675124,295431647090), powerIntervalFromScaled (321814415077779971/500000000000000000:ℚ) (5253504139590,5258399810514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10245312522514,10246456812809), powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (176871749264979971/500000000000000000:ℚ) (2191345223816,2196164300039)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB7T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174), powerIntervalFromScaled (453519761/377904000:ℚ) (14855796993003,14882918492964)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (307100574266181357/1000000000000000000:ℚ) (1782396909700,1786850657685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10927371196659,10931838013564), powerIntervalFromScaled (4833374273/4282912000:ℚ) (13000183025607,13015911271896)⟩,⟨powerIntervalFromScaled (2998108331278701/40000000000000000:ℚ) (227120400607,228367726840), powerIntervalFromScaled (441629651601581357/1000000000000000000:ℚ) (3030334613208,3035574505671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18104322827445,18153911834586)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (17553893919481299/40000000000000000:ℚ) (3002485921366,3007717841764)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (453519761/377904000:ℚ) (14855796993003,14882918492964), powerIntervalFromScaled (16069323811/12848736000:ℚ) (16247543791458,16283924800984)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14222715829460067/100000000000000000:ℚ) (578964456962,581356336439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (13000183025607,13015911271896), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14109663933621,14132066965353)⟩,⟨powerIntervalFromScaled (119253163932944619/1000000000000000000:ℚ) (447589620836,449606161612), powerIntervalFromScaled (32778855503420067/100000000000000000:ℚ) (1960492186049,1965120111729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18104322827445,18153911834586), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19649408807390,19710667380119)⟩,⟨powerIntervalFromScaled (18262542514959933/100000000000000000:ℚ) (834193651738,837197386302), powerIntervalFromScaled (438606877543655381/1000000000000000000:ℚ) (3000082810030,3005314025031)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (16069323811/12848736000:ℚ) (16247543791458,16283924800984), powerIntervalFromScaled (32788299559/25697472000:ℚ) (16968670991536,17010070518450)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (18767648259078077/250000000000000000:ℚ) (227642415988,228891848683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14109663933621,14132066965353), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14682812307049,14708824066803)⟩,⟨powerIntervalFromScaled (38763513032096923/250000000000000000:ℚ) (656801093493,659394168840), powerIntervalFromScaled (133742620787705341/500000000000000000:ℚ) (1456742173833,1460808619053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19649408807390,19710667380119), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20447587045351,20515097999763)⟩,⟨powerIntervalFromScaled (143244622900744659/500000000000000000:ℚ) (1610377998001,1614639026191), powerIntervalFromScaled (106393335291903077/250000000000000000:ℚ) (2870746755996,2875935836598)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (32788299559/25697472000:ℚ) (16968670991536,17010070518450), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17706710975788,17753393983023)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (789628863126859/8000000000000000:ℚ) (339540846098,341206976725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14682812307049,14708824066803), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15268284001883,15298089209631)⟩,⟨powerIntervalFromScaled (1174614955586741/8000000000000000:ℚ) (606519765075,608984508604), powerIntervalFromScaled (16466154144233797/62500000000000000:ℚ) (1424817489200,1428840632786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20447587045351,20515097999763), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21262926994699,21336974180895)⟩,⟨powerIntervalFromScaled (19563687970153703/62500000000000000:ℚ) (1832798902609,1837304452868), powerIntervalFromScaled (3656493021424459/8000000000000000:ℚ) (3186259209741,3191536988214)⟩⟩])))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17706710975788,17753393983023), powerIntervalFromScaled (34087603433/25697472000:ℚ) (18461720251720,18513955969452)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (121391145428058421/1000000000000000000:ℚ) (459360209416,461412448533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15268284001883,15298089209631), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15866116825830,15899903029222)⟩,⟨powerIntervalFromScaled (140014148594941579/1000000000000000000:ℚ) (565851881588,568208424879), powerIntervalFromScaled (260861842335807327/1000000000000000000:ℚ) (1404349907662,1408344745810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21262926994699,21336974180895), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22095481307223,22176352599621)⟩,⟨powerIntervalFromScaled (338602456945792673/1000000000000000000:ℚ) (2055689107162,2060400379398), powerIntervalFromScaled (487630808444958421/1000000000000000000:ℚ) (3502307974626,3507629194740)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (34087603433/25697472000:ℚ) (18461720251720,18513955969452), powerIntervalFromScaled (3473725537/2569747200:ℚ) (19233754422743,19291816291740)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (143118654399672461/1000000000000000000:ℚ) (584273477786,586679541074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15866116825830,15899903029222), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16476348030268,16514305570173)⟩,⟨powerIntervalFromScaled (134632417757027539/1000000000000000000:ℚ) (534362677611,536632541843), powerIntervalFromScaled (51942026876764007/200000000000000000:ℚ) (1395301663952,1399283851506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22095481307223,22176352599621), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22945301859963,23033289108052)⟩,⟨powerIntervalFromScaled (72645262751095993/200000000000000000:ℚ) (2277686946510,2282568253079), powerIntervalFromScaled (517265936030872461/1000000000000000000:ℚ) (3817550506589,3822873882946)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB7T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (3473725537/2569747200:ℚ) (19233754422743,19291816291740), powerIntervalFromScaled (70124162677/51394944000:ℚ) (19626172980499,19687251766176)⟩,⟨powerIntervalFromScaled (46726823685980573/1000000000000000000:ℚ) (113884115853,114623998474), powerIntervalFromScaled (24778794820861847/200000000000000000:ℚ) (473261264596,475355100442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16476348030268,16514305570173), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16786124518490,16826239968183)⟩,⟨powerIntervalFromScaled (32441441138998153/200000000000000000:ℚ) (701531485214,704234014076), powerIntervalFromScaled (229013815561519427/1000000000000000000:ℚ) (1161093158744,1164716565757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22945301859963,23033289108052), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23376702982244,23468358880836)⟩,⟨powerIntervalFromScaled (417881567407980573/1000000000000000000:ℚ) (2795267403976,2800428021078), powerIntervalFromScaled (100400937114061847/200000000000000000:ℚ) (3654139176449,3659466344066)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (70124162677/51394944000:ℚ) (19626172980499,19687251766176), powerIntervalFromScaled (11795635769/8565824000:ℚ) (20022868219458,20087033836210)⟩,⟨powerIntervalFromScaled (54964938332588219/1000000000000000000:ℚ) (144371044193,145259125839), powerIntervalFromScaled (133465903793434173/1000000000000000000:ℚ) (527612632317,529863570758)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16786124518490,16826239968183), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17099014327986,17141336305035)⟩,⟨powerIntervalFromScaled (161103849324065827/1000000000000000000:ℚ) (694571467988,697257244647), powerIntervalFromScaled (229039907868311781/1000000000000000000:ℚ) (1161286412876,1164910142430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23376702982244,23468358880836), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23812439779901,23907838760432)⟩,⟨powerIntervalFromScaled (430017938507088219/1000000000000000000:ℚ) (2914649766430,2919854076581), powerIntervalFromScaled (515546396215634173/1000000000000000000:ℚ) (3799025870040,3804350193109)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (11795635769/8565824000:ℚ) (20022868219458,20087033836210), powerIntervalFromScaled (71423466551/51394944000:ℚ) (20423846849433,20491169722825)⟩,⟨powerIntervalFromScaled (2518065079241123/40000000000000000:ℚ) (176016728406,177048690877), powerIntervalFromScaled (142788636032080667/1000000000000000000:ℚ) (582306376764,584707192855)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17099014327986,17141336305035), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17415021966469,17459599428339)⟩,⟨powerIntervalFromScaled (160368393416519333/1000000000000000000:ℚ) (689944358730,692618942385), powerIntervalFromScaled (9177350486646877/40000000000000000:ℚ) (1164204748860,1167833343446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23812439779901,23907838760432), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24252518530467,24351735508033)⟩,⟨powerIntervalFromScaled (17676351321013123/40000000000000000:ℚ) (3033132974963,3038373647956), powerIntervalFromScaled (528845214552880667/1000000000000000000:ℚ) (3943031332042,3948344902586)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (71423466551/51394944000:ℚ) (20423846849433,20491169722825), powerIntervalFromScaled (9009139811/6424368000:ℚ) (20829115529309,20899666592854)⟩,⟨powerIntervalFromScaled (70685438871533433/1000000000000000000:ℚ) (208481377063,209652316146), powerIntervalFromScaled (75930290094964189/500000000000000000:ℚ) (637134018983,639677588140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17415021966469,17459599428339), powerIntervalFromScaled (1115394063/856582400:ℚ) (17734151910055,17781034152134)⟩,⟨powerIntervalFromScaled (80001331941035811/500000000000000000:ℚ) (687647012316,690316021974), powerIntervalFromScaled (230197049424866567/1000000000000000000:ℚ) (1169867039581,1173505043306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24252518530467,24351735508033), powerIntervalFromScaled (649651937/428291200:ℚ) (24696945467472,24800055838009)⟩,⟨powerIntervalFromScaled (453552606974933433/1000000000000000000:ℚ) (3150587674601,3155857780074), powerIntervalFromScaled (270949752352714189/500000000000000000:ℚ) (4086021696584,4091317058648)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB7T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB7T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (9009139811/6424368000:ℚ) (20829115529309,20899666592854), powerIntervalFromScaled (57037467/40309760:ℚ) (21238680867885,21312531559873)⟩,⟨powerIntervalFromScaled (39082474967909271/500000000000000000:ℚ) (241478995200,242783639943), powerIntervalFromScaled (5021255471560359/31250000000000000:ℚ) (691904736811,694584068110)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17734151910055,17781034152134), powerIntervalFromScaled (44987560541/34263296000:ℚ) (18056408603746,18105645257400)⟩,⟨powerIntervalFromScaled (2500132111833883/15625000000000000:ℚ) (687683371632,690352469594), powerIntervalFromScaled (115665705994790729/500000000000000000:ℚ) (1178298068225,1181950008402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24696945467472,24800055838009), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25145726781120,25252806418619)⟩,⟨powerIntervalFromScaled (232473971876059271/500000000000000000:ℚ) (3266889446905,3272182449081), powerIntervalFromScaled (17334614405141609/31250000000000000:ℚ) (4227867636862,4233137780873)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374)⟩ ![
    ⟨⟨powerIntervalFromScaled (57037467/40309760:ℚ) (21238680867885,21312531559873), powerIntervalFromScaled (146095192787/102789888000:ℚ) (21445076835945,21520604288397)⟩,⟨powerIntervalFromScaled (51170460487700697/500000000000000000:ℚ) (357973478012,359702540218), powerIntervalFromScaled (74164574142333289/500000000000000000:ℚ) (615606550612,618094919794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (18056408603746,18105645257400), powerIntervalFromScaled (90346919103/68526592000:ℚ) (18218710862554,18269143438224)⟩,⟨powerIntervalFromScaled (88408468366316711/500000000000000000:ℚ) (795720716996,798640485574), powerIntervalFromScaled (107943152719249303/500000000000000000:ℚ) (1065163759207,1068621139443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25145726781120,25252806418619), powerIntervalFromScaled (52621806897/34263296000:ℚ) (25371752251938,25480845124308)⟩,⟨powerIntervalFromScaled (246522756149450697/500000000000000000:ℚ) (3559264695248,3564589241173), powerIntervalFromScaled (272176615937883289/500000000000000000:ℚ) (4113077486564,4118368580926)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (146095192787/102789888000:ℚ) (21445076835945,21520604288397), powerIntervalFromScaled (36686211181/25697472000:ℚ) (21652549424702,21729771685068)⟩,⟨powerIntervalFromScaled (13253544832014859/125000000000000000:ℚ) (376970851433,378763331375), powerIntervalFromScaled (152406773200375457/1000000000000000000:ℚ) (640484374828,643036439038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90346919103/68526592000:ℚ) (18218710862554,18269143438224), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18381796461906,18433437492557)⟩,⟨powerIntervalFromScaled (177226646050724543/1000000000000000000:ℚ) (798415624635,801341361148), powerIntervalFromScaled (27076029835372641/125000000000000000:ℚ) (1070371173837,1073837878367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (25371752251938,25480845124308), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25598868618943,25709993872713)⟩,⟨powerIntervalFromScaled (62336987531927359/125000000000000000:ℚ) (3619008655969,3624335273399), powerIntervalFromScaled (550428991964875457/1000000000000000000:ℚ) (4180313115548,4185592492917)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB7T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257)⟩ ![
    ⟨⟨powerIntervalFromScaled (36686211181/25697472000:ℚ) (21652549424702,21729771685068), powerIntervalFromScaled (49131498887/34263296000:ℚ) (21861099446534,21940034624487)⟩,⟨powerIntervalFromScaled (109651609343232367/1000000000000000000:ℚ) (395936567659,397790972568), powerIntervalFromScaled (4888133688506089/31250000000000000:ℚ) (665272435870,667886570609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18381796461906,18433437492557), powerIntervalFromScaled (18218103029/13705318400:ℚ) (18545665948886,18598528008943)⟩,⟨powerIntervalFromScaled (5554074485068911/31250000000000000:ℚ) (801732949340,804666014037), powerIntervalFromScaled (217423686936367633/1000000000000000000:ℚ) (1076262752342,1079739961944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25598868618943,25709993872713), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25827076644015,25940253484705)⟩,⟨powerIntervalFromScaled (504283528767332367/1000000000000000000:ℚ) (3678396614722,3683723876709), powerIntervalFromScaled (17388817626687339/31250000000000000:ℚ) (4247193746379,4252459916315)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (49131498887/34263296000:ℚ) (21861099446534,21940034624487), powerIntervalFromScaled (74022074299/51394944000:ℚ) (22070727710839,22151393978089)⟩,⟨powerIntervalFromScaled (113210503320439121/1000000000000000000:ℚ) (414848781254,416763622594), powerIntervalFromScaled (16036947904696107/100000000000000000:ℚ) (689951181763,692625781957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18218103029/13705318400:ℚ) (18545665948886,18598528008943), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18710319868720,18764415573952)⟩,⟨powerIntervalFromScaled (17832836136673893/100000000000000000:ℚ) (805676514518,808618264913), powerIntervalFromScaled (218332846444360879/1000000000000000000:ℚ) (1082843405288,1086332293366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25827076644015,25940253484705), powerIntervalFromScaled (26635729417/17131648000:ℚ) (26056377086448,26171624778404)⟩,⟨powerIntervalFromScaled (509808223068539121/1000000000000000000:ℚ) (3737414592241,3742741120138), powerIntervalFromScaled (56239255907846107/100000000000000000:ℚ) (4313704841542,4318956365843)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563)⟩ ![
    ⟨⟨powerIntervalFromScaled (74022074299/51394944000:ℚ) (22070727710839,22151393978089), powerIntervalFromScaled (29738760107/20557977600:ℚ) (22281435024058,22363850614161)⟩,⟨powerIntervalFromScaled (116704872347631053/1000000000000000000:ℚ) (433686675443,435660471025), powerIntervalFromScaled (2566471782883381/15625000000000000:ℚ) (714501786881,717235267725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18710319868720,18764415573952), powerIntervalFromScaled (91834111187/68526592000:ℚ) (18875758764789,18931100772197)⟩,⟨powerIntervalFromScaled (2797199845185369/15625000000000000:ℚ) (810250586529,813202376257), powerIntervalFromScaled (219335911864268947/1000000000000000000:ℚ) (1090118430061,1093620161437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (26056377086448,26171624778404), powerIntervalFromScaled (160464028439/102789888000:ℚ) (26286770702966,26404108569192)⟩,⟨powerIntervalFromScaled (515269809908531053/1000000000000000000:ℚ) (3796048855158,3801373318196), powerIntervalFromScaled (17758749675238637/31250000000000000:ℚ) (4379832101653,4385067593941)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (29738760107/20557977600:ℚ) (22281435024058,22363850614161), powerIntervalFromScaled (6222643853/4282912000:ℚ) (22493222189701,22577405397875)⟩,⟨powerIntervalFromScaled (24026909927090717/200000000000000000:ℚ) (452430381478,454461657247), powerIntervalFromScaled (262616004112699/1562500000000000:ℚ) (738906107799,741696905461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91834111187/68526592000:ℚ) (18875758764789,18931100772197), powerIntervalFromScaled (11525738651/8565824000:ℚ) (19041983178646,19098584186340)⟩,⟨powerIntervalFromScaled (1123799240758579/6250000000000000:ℚ) (815459874106,818423051762), powerIntervalFromScaled (44086615258289283/200000000000000000:ℚ) (1098093509317,1101609239018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (26286770702966,26404108569192), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26518258247745,26637705669741)⟩,⟨powerIntervalFromScaled (104133623505250717/200000000000000000:ℚ) (3854285910190,3859607025053), powerIntervalFromScaled (1794075843183523/3125000000000000:ℚ) (4445561460093,4450779585380)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB7T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB7T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017)⟩ ![
    ⟨⟨powerIntervalFromScaled (6222643853/4282912000:ℚ) (22493222189701,22577405397875), powerIntervalFromScaled (149993104409/102789888000:ℚ) (22706090008370,22792059191305)⟩,⟨powerIntervalFromScaled (123499369821404927/1000000000000000000:ℚ) (471060907939,473148199495), powerIntervalFromScaled (171829445596664937/1000000000000000000:ℚ) (763146643564,765993215762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (19041983178646,19098584186340), powerIntervalFromScaled (92577707229/68526592000:ℚ) (19208993650026,19266866397117)⟩,⟨powerIntervalFromScaled (180689833822135063/1000000000000000000:ℚ) (821309527110,824285435079), powerIntervalFromScaled (221624531284095073/1000000000000000000:ℚ) (1106774708998,1110305581026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26518258247745,26637705669741), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26750840472430,26872416890028)⟩,⟨powerIntervalFromScaled (526002975625804927/1000000000000000000:ℚ) (3912112498641,3917429029027), powerIntervalFromScaled (579865215468964937/1000000000000000000:ℚ) (4510879077871,4516078552128)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (149993104409/102789888000:ℚ) (22706090008370,22792059191305), powerIntervalFromScaled (75321378173/51394944000:ℚ) (22920039277779,23007812853460)⟩,⟨powerIntervalFromScaled (63399584473043219/500000000000000000:ℚ) (489560078435,491701932325), powerIntervalFromScaled (175519625480137711/1000000000000000000:ℚ) (787206499862,790107326323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92577707229/68526592000:ℚ) (19208993650026,19266866397117), powerIntervalFromScaled (371798021/274106368:ℚ) (19376790716859,19435947983344)⟩,⟨powerIntervalFromScaled (181666861531462289/1000000000000000000:ℚ) (827805134666,830795107927), powerIntervalFromScaled (111455233444156781/500000000000000000:ℚ) (1116168475912,1119715622007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26750840472430,26872416890028), powerIntervalFromScaled (649651937/411159552:ℚ) (26984518126157,27108243037356)⟩,⟨powerIntervalFromScaled (265637107676043219/500000000000000000:ℚ) (3969515591165,3974826347343), powerIntervalFromScaled (585562643869737711/1000000000000000000:ℚ) (4575771338761,4580950928474)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278)⟩ ![
    ⟨⟨powerIntervalFromScaled (75321378173/51394944000:ℚ) (22920039277779,23007812853460), powerIntervalFromScaled (50430802761/34263296000:ℚ) (23135070792783,23224667240300)⟩,⟨powerIntervalFromScaled (65016892214520109/500000000000000000:ℚ) (507910476468,510105451266), powerIntervalFromScaled (179144606253450761/1000000000000000000:ℚ) (811069356573,814022939409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19376790716859,19435947983344), powerIntervalFromScaled (93321303271/68526592000:ℚ) (19545374915287,19605829521935)⟩,⟨powerIntervalFromScaled (182739165583049239/1000000000000000000:ℚ) (834952722668,837958087596), powerIntervalFromScaled (112145535831479891/500000000000000000:ℚ) (1126281634917,1129846173303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26984518126157,27108243037356), powerIntervalFromScaled (163062636187/102789888000:ℚ) (27219291955567,27345184916376)⟩,⟨powerIntervalFromScaled (268240834633420109/500000000000000000:ℚ) (4026482382790,4031786221150), powerIntervalFromScaled (591196373861050761/1000000000000000000:ℚ) (4640224844661,4645383366385)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (50430802761/34263296000:ℚ) (23135070792783,23224667240300), powerIntervalFromScaled (7597103011/5139494400:ℚ) (23351185345395,23442623204764)⟩,⟨powerIntervalFromScaled (133203055047629311/1000000000000000000:ℚ) (526095396446,528342063666), powerIntervalFromScaled (91352106676362467/500000000000000000:ℚ) (834719438359,837724302335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (93321303271/68526592000:ℚ) (19545374915287,19605829521935), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19714746779675,19776511587915)⟩,⟨powerIntervalFromScaled (91953474166087533/500000000000000000:ℚ) (842758750703,845780823845), powerIntervalFromScaled (225766532701970689/1000000000000000000:ℚ) (1137121385688,1140704419809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (27219291955567,27345184916376), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27455162704827,27583243329100)⟩,⟨powerIntervalFromScaled (541625171326029311/1000000000000000000:ℚ) (4083000288201,4088296110796), powerIntervalFromScaled (298383112893162467/500000000000000000:ℚ) (4704226411176,4709362731078)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB7T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279)⟩ ![
    ⟨⟨powerIntervalFromScaled (7597103011/5139494400:ℚ) (23351185345395,23442623204764), powerIntervalFromScaled (152591712157/102789888000:ℚ) (23568383724810,23661681596794)⟩,⟨powerIntervalFromScaled (136306820913477449/1000000000000000000:ℚ) (544098799968,546395744816), powerIntervalFromScaled (186198273654857823/1000000000000000000:ℚ) (858141487887,861196180631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19714746779675,19776511587915), powerIntervalFromScaled (94064899313/68526592000:ℚ) (19884906842622,19947994754433)⟩,⟨powerIntervalFromScaled (185170410581242177/1000000000000000000:ℚ) (851230108407,854270195245), powerIntervalFromScaled (227337035658522551/1000000000000000000:ℚ) (1148695299140,1152297916381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27455162704827,27583243329100), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27692131115646,27822419074927)⟩,⟨powerIntervalFromScaled (546704556856677449/1000000000000000000:ℚ) (4139056937230,4144343691312), powerIntervalFromScaled (602272021468157823/1000000000000000000:ℚ) (4767763063409,4772876096807)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (152591712157/102789888000:ℚ) (23568383724810,23661681596794), powerIntervalFromScaled (25540227349/17131648000:ℚ) (23786666717428,23881843263357)⟩,⟨powerIntervalFromScaled (8709057715741511/62500000000000000:ℚ) (561905276709,564251098704), powerIntervalFromScaled (94813307727400909/500000000000000000:ℚ) (881320741443,884423833569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (94064899313/68526592000:ℚ) (19884906842622,19947994754433), powerIntervalFromScaled (47218348667/34263296000:ℚ) (20055855634978,20120279592776)⟩,⟨powerIntervalFromScaled (93264875801649091/500000000000000000:ℚ) (860374111280,863433504976), powerIntervalFromScaled (14312672797933489/62500000000000000:ℚ) (1161011313473,1164634583873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27692131115646,27822419074927), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27930197927296,28062712950659)⟩,⟨powerIntervalFromScaled (34482478908466511/62500000000000000:ℚ) (4194640170587,4199916848138), powerIntervalFromScaled (303856792092500909/500000000000000000:ℚ) (4830822031953,4835910742850)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220)⟩ ![
    ⟨⟨powerIntervalFromScaled (25540227349/17131648000:ℚ) (23786666717428,23881843263357), powerIntervalFromScaled (153891016031/102789888000:ℚ) (24006035106874,24103109048467)⟩,⟨powerIntervalFromScaled (7115860269005891/50000000000000000:ℚ) (579500009279,581893322753), powerIntervalFromScaled (38597813688388001/200000000000000000:ℚ) (904242906634,907392991809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (20055855634978,20120279592776), powerIntervalFromScaled (1115394063/806195200:ℚ) (20227593685853,20293366672382)⟩,⟨powerIntervalFromScaled (37597033833311999/200000000000000000:ℚ) (870198495999,873278476123), powerIntervalFromScaled (11538195143244109/50000000000000000:ℚ) (1174077729909,1177722704854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27930197927296,28062712950659), powerIntervalFromScaled (649651937/403097600:ℚ) (28169363876626,28304125750519)⟩,⟨powerIntervalFromScaled (27833516318345891/50000000000000000:ℚ) (4249738035773,4255003673031), powerIntervalFromScaled (122618147729428001/200000000000000000:ℚ) (4893390749056,4898454149671)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (153891016031/102789888000:ℚ) (24006035106874,24103109048467), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24226489674022,24325479793212)⟩,⟨powerIntervalFromScaled (72611755343587231/500000000000000000:ℚ) (596868741577,599308176069), powerIntervalFromScaled (98142731839214031/500000000000000000:ℚ) (926894141985,930089836938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/806195200:ℚ) (20227593685853,20293366672382), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (94768429778635969/500000000000000000:ℚ) (880711415249,883813246490), powerIntervalFromScaled (116310315707462769/500000000000000000:ℚ) (1187903208103,1191570919015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (28169363876626,28304125750519), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (280778193831187231/500000000000000000:ℚ) (4304338783206,4309592460180), powerIntervalFromScaled (309201655487114031/500000000000000000:ℚ) (4955456844972,4960493995260)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB7T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB7T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB7T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T20Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T20Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (296642737/642436800:ℚ) (1855236219448,1869627904182)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (34798372349445299/40000000000000000:ℚ) (8158649320945,8161052270554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35153446581137299/40000000000000000:ℚ) (8280547166276,8282808263982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1390159061790,1402798819766)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35153446581137299/40000000000000000:ℚ) (8280547166276,8282808263982)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB7T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1855236219448,1869627904182), powerIntervalFromScaled (12981103543/25697472000:ℚ) (2256619014966,2272082157363)⟩,⟨powerIntervalFromScaled (324948516741170029/500000000000000000:ℚ) (5328412096452,5333268307620), powerIntervalFromScaled (369219992609949/488281250000000:ℚ) (6647792390067,6651721278152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121), powerIntervalFromScaled (3346182189/8565824000:ℚ) (1288490887295,1300659289354)⟩,⟨powerIntervalFromScaled (373519660141620029/500000000000000000:ℚ) (6530950512605,6534978029266), powerIntervalFromScaled (26312973698158611/31250000000000000:ℚ) (7778665959111,7781494017371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1390159061790,1402798819766), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1797119654476,1811324934164)⟩,⟨powerIntervalFromScaled (347986377901120029/500000000000000000:ℚ) (5889170130228,5893683969445), powerIntervalFromScaled (12541722822358993/15625000000000000:ℚ) (7253457754671,7256828917616)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (12981103543/25697472000:ℚ) (2256619014966,2272082157363), powerIntervalFromScaled (7048248803/12848736000:ℚ) (2700855743130,2717122258966)⟩,⟨powerIntervalFromScaled (668429913801336277/1000000000000000000:ℚ) (5551833920317,5556563474489), powerIntervalFromScaled (384555952868864671/500000000000000000:ℚ) (6814753464009,6818536276717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/8565824000:ℚ) (1288490887295,1300659289354), powerIntervalFromScaled (371798021/856582400:ℚ) (1621185388372,1634772417624)⟩,⟨powerIntervalFromScaled (776664897935536277/1000000000000000000:ℚ) (6912738341103,6916432662860), powerIntervalFromScaled (432962359252414671/500000000000000000:ℚ) (8103434766806,8105901105412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1797119654476,1811324934164), powerIntervalFromScaled (649651937/1284873600:ℚ) (2261144532505,2276617762977)⟩,⟨powerIntervalFromScaled (712480363400236277/1000000000000000000:ℚ) (6094334800765,6098703671058), powerIntervalFromScaled (407530920893364671/500000000000000000:ℚ) (7417619523403,7420826656688)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB7T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/12848736000:ℚ) (2700855743130,2717122258966), powerIntervalFromScaled (1172335571/2055797760:ℚ) (2939246351563,2955801548014)⟩,⟨powerIntervalFromScaled (1363053822530899/1953125000000000:ℚ) (5912804903515,5917302562486), powerIntervalFromScaled (186913378791692929/250000000000000000:ℚ) (6538796017672,6542817005844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1621185388372,1634772417624), powerIntervalFromScaled (7807758441/17131648000:ℚ) (1803122998639,1817347929538)⟩,⟨powerIntervalFromScaled (6341632179557971/7812500000000000:ℚ) (7373351606487,7376603494144), powerIntervalFromScaled (213905137660642929/250000000000000000:ℚ) (7962957358177,7965582511281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2261144532505,2276617762977), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2514901589325,2530876183921)⟩,⟨powerIntervalFromScaled (23136752923285009/31250000000000000:ℚ) (6446028136309,6450125444037), powerIntervalFromScaled (197906159057317929/250000000000000000:ℚ) (7108107750986,7111619667445)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172335571/2055797760:ℚ) (2939246351563,2955801548014), powerIntervalFromScaled (894817157/1511616000:ℚ) (3188587600063,3205349752863)⟩,⟨powerIntervalFromScaled (348011861281620643/500000000000000000:ℚ) (5889800152282,5894313561966), powerIntervalFromScaled (744442472682979289/1000000000000000000:ℚ) (6497812175509,6501867117087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7807758441/17131648000:ℚ) (1803122998639,1817347929538), powerIntervalFromScaled (4089778231/8565824000:ℚ) (1995578124059,2010385894027)⟩,⟨powerIntervalFromScaled (407760054223420643/500000000000000000:ℚ) (7423712759918,7426913703055), powerIntervalFromScaled (858054807975379289/1000000000000000000:ℚ) (7996073798979,7998661833180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2514901589325,2530876183921), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2783327925830,2799704831963)⟩,⟨powerIntervalFromScaled (368294107326620643/500000000000000000:ℚ) (6397908461219,6402044598107), powerIntervalFromScaled (786876948906779289/1000000000000000000:ℚ) (7045918528434,7049489360021)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB7T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (19/64:ℚ) (708289015821,716943233973)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/1511616000:ℚ) (3188587600063,3205349752863), powerIntervalFromScaled (61962960739/102789888000:ℚ) (3317387890640,3334221421068)⟩,⟨powerIntervalFromScaled (703899939957678597/1000000000000000000:ℚ) (5987416453797,5991862140278), powerIntervalFromScaled (728958195968581651/1000000000000000000:ℚ) (6301325916778,6305538405665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (1995578124059,2010385894027), powerIntervalFromScaled (3346182189/6852659200:ℚ) (2095777530119,2110854386247)⟩,⟨powerIntervalFromScaled (826236643439778597/1000000000000000000:ℚ) (7566651614764,7569705284231), powerIntervalFromScaled (848259143568981651/1000000000000000000:ℚ) (7863074626781,7865810525386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2783327925830,2799704831963), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2923080813315,2939619324979)⟩,⟨powerIntervalFromScaled (743360149566578597/1000000000000000000:ℚ) (6484016374385,6488082661246), powerIntervalFromScaled (769484163391881651/1000000000000000000:ℚ) (6819572411636,6823350919699)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (708289015821,716943233973), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (61962960739/102789888000:ℚ) (3317387890640,3334221421068), powerIntervalFromScaled (31539177401/51394944000:ℚ) (3448953373647,3465836120253)⟩,⟨powerIntervalFromScaled (700257416422798763/1000000000000000000:ℚ) (5942208816233,5946686154793), powerIntervalFromScaled (724958878164264339/1000000000000000000:ℚ) (6250887102690,6255138616537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/6852659200:ℚ) (2095777530119,2110854386247), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2198639230188,2213969405420)⟩,⟨powerIntervalFromScaled (825444087906098763/1000000000000000000:ℚ) (7556050964616,7559115691132), powerIntervalFromScaled (847119914216364339/1000000000000000000:ℚ) (7847652648190,7850405483131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2923080813315,2939619324979), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3066546929149,3083219425976)⟩,⟨powerIntervalFromScaled (738519085850498763/1000000000000000000:ℚ) (6422423252567,6426539672901), powerIntervalFromScaled (764389585896764339/1000000000000000000:ℚ) (6753715503642,6757552412455)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (17/64:ℚ) (555784339435,563201257541)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/51394944000:ℚ) (3448953373647,3465836120253), powerIntervalFromScaled (12838749773/20557977600:ℚ) (3583292943772,3600202182891)⟩,⟨powerIntervalFromScaled (695771167166524383/1000000000000000000:ℚ) (5886678414759,5891193951809), powerIntervalFromScaled (144023883692310897/200000000000000000:ℚ) (6190023820750,6194321641117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2198639230188,2213969405420), powerIntervalFromScaled (17474506987/34263296000:ℚ) (2304173778404,2319740859226)⟩,⟨powerIntervalFromScaled (823817299533024383/1000000000000000000:ℚ) (7534306912691,7537394252115), powerIntervalFromScaled (169030166561490897/200000000000000000:ℚ) (7821019327441,7823801307754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3066546929149,3083219425976), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3213740993689,3230518932596)⟩,⟨powerIntervalFromScaled (732739492196024383/1000000000000000000:ℚ) (6349132514262,6353307475806), powerIntervalFromScaled (151672012582270897/200000000000000000:ℚ) (6676033699402,6679938300868)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (555784339435,563201257541), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (12838749773/20557977600:ℚ) (3583292943772,3600202182891), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3720415367638,3737327820034)⟩,⟨powerIntervalFromScaled (690445575384958971/1000000000000000000:ℚ) (5820972629699,5825532385726), powerIntervalFromScaled (357222349535335033/500000000000000000:ℚ) (6118895702532,6123246542039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17474506987/34263296000:ℚ) (2304173778404,2319740859226), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2412391542382,2428178478137)⟩,⟨powerIntervalFromScaled (821360509574658971/1000000000000000000:ℚ) (7501506351733,7504627630662), powerIntervalFromScaled (421178307803735033/500000000000000000:ℚ) (7783274481211,7786097541803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3213740993689,3230518932596), powerIntervalFromScaled (649651937/1070728000:ℚ) (3364677467146,3381531395693)⟩,⟨powerIntervalFromScaled (726025217819058971/1000000000000000000:ℚ) (6264323118196,6268564293785), powerIntervalFromScaled (375699947039485033/500000000000000000:ℚ) (6586715191741,6590696010036)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB7T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB7T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRL : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (15/64:ℚ) (423064516483,429247217483)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3720415367638,3737327820034), powerIntervalFromScaled (66424536991/102789888000:ℚ) (3860329287830,3877221125148)⟩,⟨powerIntervalFromScaled (171071320512273149/250000000000000000:ℚ) (5745259387609,5749868766687), powerIntervalFromScaled (707939900776928573/1000000000000000000:ℚ) (6037682945971,6042092859053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2412391542382,2428178478137), powerIntervalFromScaled (18218103029/34263296000:ℚ) (2523302710386,2539291822253)⟩,⟨powerIntervalFromScaled (204519553084648149/250000000000000000:ℚ) (7457754973561,7460921200195), powerIntervalFromScaled (838742283302528573/1000000000000000000:ℚ) (7734536890808,7737412604248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3364677467146,3381531395693), powerIntervalFromScaled (31832944913/51394944000:ℚ) (3519370559572,3536270128859)⟩,⟨powerIntervalFromScaled (179595095419498149/250000000000000000:ℚ) (6168198820078,6172513035188), powerIntervalFromScaled (743513690826128573/1000000000000000000:ℚ) (6485972920653,6490037601086)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (423064516483,429247217483), powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334)⟩ ![
    ⟨⟨powerIntervalFromScaled (66424536991/102789888000:ℚ) (3860329287830,3877221125148), powerIntervalFromScaled (33769965527/51394944000:ℚ) (4003043226721,4019890077763)⟩,⟨powerIntervalFromScaled (677295212755359573/1000000000000000000:ℚ) (5659727481432,5664391182026), powerIntervalFromScaled (700610535997511463/1000000000000000000:ℚ) (5946586677222,5951060972316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18218103029/34263296000:ℚ) (2523302710386,2539291822253), powerIntervalFromScaled (371798021/685265920:ℚ) (2636917298063,2653090287750)⟩,⟨powerIntervalFromScaled (813975191756659573/1000000000000000000:ℚ) (7403177443214,7406399219366), powerIntervalFromScaled (834313193741911463/1000000000000000000:ℚ) (7674944539451,7677884028971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/51394944000:ℚ) (3519370559572,3536270128859), powerIntervalFromScaled (649651937/1027898880:ℚ) (3677834240273,3694748217403)⟩,⟨powerIntervalFromScaled (709809398791359573/1000000000000000000:ℚ) (6060988664592,6065381785944), powerIntervalFromScaled (734706408823311463/1000000000000000000:ℚ) (6374045092480,6378200291554)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/51394944000:ℚ) (4003043226721,4019890077763), powerIntervalFromScaled (3488535959/5139494400:ℚ) (4296904670771,4313586294645)⟩,⟨powerIntervalFromScaled (327328117392916077/500000000000000000:ℚ) (5385509725433,5390334834840), powerIntervalFromScaled (698054296925592897/1000000000000000000:ℚ) (5914918243326,5919414448854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2636917298063,2653090287750), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2872295969787,2888779384036)⟩,⟨powerIntervalFromScaled (398568462923366077/500000000000000000:ℚ) (7180528269335,7183970587140), powerIntervalFromScaled (834666889791392897/1000000000000000000:ℚ) (7679698091887,7682632518608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3677834240273,3694748217403), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4006128092694,4022973710665)⟩,⟨powerIntervalFromScaled (341858746591916077/500000000000000000:ℚ) (5738296717967,5742910588274), powerIntervalFromScaled (730575195570392897/1000000000000000000:ℚ) (6321755550936,6325952066856)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/5139494400:ℚ) (4296904670771,4313586294645), powerIntervalFromScaled (9279036929/12848736000:ℚ) (4918590244574,4934625732392)⟩,⟨powerIntervalFromScaled (604400913319458733/1000000000000000000:ℚ) (4792402368363,4797506040850), powerIntervalFromScaled (685880902041015971/1000000000000000000:ℚ) (5764840376356,5769437059469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2872295969787,2888779384036), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3375917295714,3392775622263)⟩,⟨powerIntervalFromScaled (758585924332358733/1000000000000000000:ℚ) (6678938487466,6682840581099), powerIntervalFromScaled (828341772139415971/1000000000000000000:ℚ) (7594831046687,7597855219185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4006128092694,4022973710665), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4708552760311,4724849259856)⟩,⟨powerIntervalFromScaled (625378560573058733/1000000000000000000:ℚ) (5037321445564,5042322254525), powerIntervalFromScaled (714958559848715971/1000000000000000000:ℚ) (6125325856749,6129671952146)⟩⟩])

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB7T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/12848736000:ℚ) (4918590244574,4934625732392), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (484024445127270289/1000000000000000000:ℚ) (3464534188922,3469852465397), powerIntervalFromScaled (317915487771412769/500000000000000000:ℚ) (5160784543887,5165726915375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3375917295714,3392775622263), powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576)⟩,⟨powerIntervalFromScaled (662004263164670289/1000000000000000000:ℚ) (5474042351476,5478817508234), powerIntervalFromScaled (395049135214412769/500000000000000000:ℚ) (7088095322119,7091626283574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4708552760311,4724849259856), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (484024445127270289/1000000000000000000:ℚ) (3464534188922,3469852465397), powerIntervalFromScaled (328417361984562769/500000000000000000:ℚ) (5411709714513,5416520258870)⟩⟩]

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB7T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T20Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9624654982102,9626344171595)⟩,⟨powerIntervalFromScaled (330111165681/2000000000000:ℚ) (719599990057,722345543268), powerIntervalFromScaled (138354271448851851/250000000000000000:ℚ) (4213505896361,4218778910864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576), powerIntervalFromScaled (371798021/428291200:ℚ) (7346459206258,7356858315925)⟩,⟨powerIntervalFromScaled (156801667363/400000000000:ℚ) (2546050642310,2551095867554), powerIntervalFromScaled (182927472033351851/250000000000000000:ℚ) (6336104029775,6340289270211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (649651937/642436800:ℚ) (10245312522514,10246456812809)⟩,⟨powerIntervalFromScaled (1030443187191/10000000000000:ℚ) (361573361247,363314550821), powerIntervalFromScaled (138354271448851851/250000000000000000:ℚ) (4213505896361,4218778910864)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9624654982102,9626344171595), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (207904626285579971/500000000000000000:ℚ) (2775040545471,2780193036950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7346459206258,7356858315925), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10927371196659,10931838013564)⟩,⟨powerIntervalFromScaled (44711102597864967/500000000000000000:ℚ) (293927675124,295431647090), powerIntervalFromScaled (321814415077779971/500000000000000000:ℚ) (5253504139590,5258399810514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10245312522514,10246456812809), powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (176871749264979971/500000000000000000:ℚ) (2191345223816,2196164300039)⟩⟩])

private theorem secondRLChecked : secondRL.check smallRowParametersB7T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105), powerIntervalFromScaled (15971401307/12848736000:ℚ) (16033460912576,16068380361038)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9211768025289299/40000000000000000:ℚ) (1170588357482,1174227556977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10927371196659,10931838013564), powerIntervalFromScaled (4833374273/4282912000:ℚ) (13000183025607,13015911271896)⟩,⟨powerIntervalFromScaled (2998108331278701/40000000000000000:ℚ) (227120400607,228367726840), powerIntervalFromScaled (441629651601581357/1000000000000000000:ℚ) (3030334613208,3035574505671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18104322827445,18153911834586)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (17553893919481299/40000000000000000:ℚ) (3002485921366,3007717841764)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (15971401307/12848736000:ℚ) (16033460912576,16068380361038), powerIntervalFromScaled (33058196677/25697472000:ℚ) (17273231915431,17316794038858)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (199219543417555381/1000000000000000000:ℚ) (947203804399,950439711135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (13000183025607,13015911271896), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14109663933621,14132066965353)⟩,⟨powerIntervalFromScaled (119253163932944619/1000000000000000000:ℚ) (447589620836,449606161612), powerIntervalFromScaled (32778855503420067/100000000000000000:ℚ) (1960492186049,1965120111729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18104322827445,18153911834586), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19649408807390,19710667380119)⟩,⟨powerIntervalFromScaled (18262542514959933/100000000000000000:ℚ) (834193651738,837197386302), powerIntervalFromScaled (438606877543655381/1000000000000000000:ℚ) (3000082810030,3005314025031)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (33058196677/25697472000:ℚ) (17273231915431,17316794038858), powerIntervalFromScaled (67231787417/51394944000:ℚ) (17911821181228,17959998146500)⟩,⟨powerIntervalFromScaled (24435778302794659/500000000000000000:ℚ) (121600284824,122378687778), powerIntervalFromScaled (42515838960328077/250000000000000000:ℚ) (751715463533,754535875323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14109663933621,14132066965353), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14682812307049,14708824066803)⟩,⟨powerIntervalFromScaled (38763513032096923/250000000000000000:ℚ) (656801093493,659394168840), powerIntervalFromScaled (133742620787705341/500000000000000000:ℚ) (1456742173833,1460808619053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19649408807390,19710667380119), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20447587045351,20515097999763)⟩,⟨powerIntervalFromScaled (143244622900744659/500000000000000000:ℚ) (1610377998001,1614639026191), powerIntervalFromScaled (106393335291903077/250000000000000000:ℚ) (2870746755996,2875935836598)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (67231787417/51394944000:ℚ) (17911821181228,17959998146500), powerIntervalFromScaled (100510561/75580800:ℚ) (18562927188345,18615918258266)⟩,⟨powerIntervalFromScaled (3715151319384953/62500000000000000:ℚ) (161869116770,162837876571), powerIntervalFromScaled (1479648283321259/8000000000000000:ℚ) (849790867484,852827902540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14682812307049,14708824066803), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15268284001883,15298089209631)⟩,⟨powerIntervalFromScaled (1174614955586741/8000000000000000:ℚ) (606519765075,608984508604), powerIntervalFromScaled (16466154144233797/62500000000000000:ℚ) (1424817489200,1428840632786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20447587045351,20515097999763), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21262926994699,21336974180895)⟩,⟨powerIntervalFromScaled (19563687970153703/62500000000000000:ℚ) (1832798902609,1837304452868), powerIntervalFromScaled (3656493021424459/8000000000000000:ℚ) (3186259209741,3191536988214)⟩⟩])))

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (100510561/75580800:ℚ) (18562927188345,18615918258266), powerIntervalFromScaled (69462575543/51394944000:ℚ) (19226584999038,19284592092997)⟩,⟨powerIntervalFromScaled (68602476310392673/1000000000000000000:ℚ) (199567974248,200701540752), powerIntervalFromScaled (198454757782558421/1000000000000000000:ℚ) (941896595815,945122056126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15268284001883,15298089209631), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15866116825830,15899903029222)⟩,⟨powerIntervalFromScaled (140014148594941579/1000000000000000000:ℚ) (565851881588,568208424879), powerIntervalFromScaled (260861842335807327/1000000000000000000:ℚ) (1404349907662,1408344745810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21262926994699,21336974180895), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22095481307223,22176352599621)⟩,⟨powerIntervalFromScaled (338602456945792673/1000000000000000000:ℚ) (2055689107162,2060400379398), powerIntervalFromScaled (487630808444958421/1000000000000000000:ℚ) (3502307974626,3507629194740)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005)⟩ ![
    ⟨⟨powerIntervalFromScaled (69462575543/51394944000:ℚ) (19226584999038,19284592092997), powerIntervalFromScaled (140040545149/102789888000:ℚ) (19563131658292,19623723306091)⟩,⟨powerIntervalFromScaled (21197746735249831/200000000000000000:ℚ) (376765064918,378556865472), powerIntervalFromScaled (176309355834772461/1000000000000000000:ℚ) (792386037518,795298403042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15866116825830,15899903029222), powerIntervalFromScaled (8551354483/6852659200:ℚ) (16169680323517,16205528229299)⟩,⟨powerIntervalFromScaled (165510151844427539/1000000000000000000:ℚ) (722496904334,725249293970), powerIntervalFromScaled (46011616728910169/200000000000000000:ℚ) (1168835505144,1172471797712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22095481307223,22176352599621), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22518230090831,22602622633330)⟩,⟨powerIntervalFromScaled (78575672898949831/200000000000000000:ℚ) (2554349298090,2559398915911), powerIntervalFromScaled (474199288558672461/1000000000000000000:ℚ) (3362281902295,3367589201131)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (140040545149/102789888000:ℚ) (19563131658292,19623723306091), powerIntervalFromScaled (35288984803/25697472000:ℚ) (19902829203767,19966056868072)⟩,⟨powerIntervalFromScaled (21998269772475993/200000000000000000:ℚ) (397729921398,399590112524), powerIntervalFromScaled (181498525795445943/1000000000000000000:ℚ) (826684831655,829672384354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/6852659200:ℚ) (16169680323517,16205528229299), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16476348030268,16514305570173)⟩,⟨powerIntervalFromScaled (163676603994454057/1000000000000000000:ℚ) (710834424042,713559188091), powerIntervalFromScaled (45870756923024007/200000000000000000:ℚ) (1163611953515,1167239560737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22518230090831,22602622633330), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22945301859963,23033289108052)⟩,⟨powerIntervalFromScaled (81100238423255993/200000000000000000:ℚ) (2675120501731,2680229690977), powerIntervalFromScaled (488221749793445943/1000000000000000000:ℚ) (3508509925600,3513831572503)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB7T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (35288984803/25697472000:ℚ) (19902829203767,19966056868072), powerIntervalFromScaled (5690853331/4111595520:ℚ) (20245681887813,20311597355148)⟩,⟨powerIntervalFromScaled (113634301788380573/1000000000000000000:ℚ) (417119358047,419041370006), powerIntervalFromScaled (37265706600301847/200000000000000000:ℚ) (859018613237,862075153837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16476348030268,16514305570173), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16786124518490,16826239968183)⟩,⟨powerIntervalFromScaled (32441441138998153/200000000000000000:ℚ) (701531485214,704234014076), powerIntervalFromScaled (229013815561519427/1000000000000000000:ℚ) (1161093158744,1164716565757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22945301859963,23033289108052), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23376702982244,23468358880836)⟩,⟨powerIntervalFromScaled (417881567407980573/1000000000000000000:ℚ) (2795267403976,2800428021078), powerIntervalFromScaled (100400937114061847/200000000000000000:ℚ) (3654139176449,3659466344066)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (5690853331/4111595520:ℚ) (20245681887813,20311597355148), powerIntervalFromScaled (71693363669/51394944000:ℚ) (20591693934980,20660349313969)⟩,⟨powerIntervalFromScaled (116915829063988219/1000000000000000000:ℚ) (434832348668,436809690851), powerIntervalFromScaled (190797451569334173/1000000000000000000:ℚ) (889281364780,892400873942)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16786124518490,16826239968183), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17099014327986,17141336305035)⟩,⟨powerIntervalFromScaled (161103849324065827/1000000000000000000:ℚ) (694571467988,697257244647), powerIntervalFromScaled (229039907868311781/1000000000000000000:ℚ) (1161286412876,1164910142430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23376702982244,23468358880836), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23812439779901,23907838760432)⟩,⟨powerIntervalFromScaled (430017938507088219/1000000000000000000:ℚ) (2914649766430,2919854076581), powerIntervalFromScaled (515546396215634173/1000000000000000000:ℚ) (3799025870040,3804350193109)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (71693363669/51394944000:ℚ) (20591693934980,20660349313969), powerIntervalFromScaled (144502121401/102789888000:ℚ) (20940869542420,21012317262049)⟩,⟨powerIntervalFromScaled (4793367941329123/40000000000000000:ℚ) (450778943652,452805201029), powerIntervalFromScaled (194903389954480667/1000000000000000000:ℚ) (917375682226,920552310044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17099014327986,17141336305035), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17415021966469,17459599428339)⟩,⟨powerIntervalFromScaled (160368393416519333/1000000000000000000:ℚ) (689944358730,692618942385), powerIntervalFromScaled (9177350486646877/40000000000000000:ℚ) (1164204748860,1167833343446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23812439779901,23907838760432), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24252518530467,24351735508033)⟩,⟨powerIntervalFromScaled (17676351321013123/40000000000000000:ℚ) (3033132974963,3038373647956), powerIntervalFromScaled (528845214552880667/1000000000000000000:ℚ) (3943031332042,3948344902586)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (144502121401/102789888000:ℚ) (20940869542420,21012317262049), powerIntervalFromScaled (18202189433/12848736000:ℚ) (21293212880269,21367505688179)⟩,⟨powerIntervalFromScaled (122387708170233433/1000000000000000000:ℚ) (464879586491,466948413550), powerIntervalFromScaled (99322244861214189/500000000000000000:ℚ) (943212357786,946440412005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17415021966469,17459599428339), powerIntervalFromScaled (1115394063/856582400:ℚ) (17734151910055,17781034152134)⟩,⟨powerIntervalFromScaled (80001331941035811/500000000000000000:ℚ) (687647012316,690316021974), powerIntervalFromScaled (230197049424866567/1000000000000000000:ℚ) (1169867039581,1173505043306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24252518530467,24351735508033), powerIntervalFromScaled (649651937/428291200:ℚ) (24696945467472,24800055838009)⟩,⟨powerIntervalFromScaled (453552606974933433/1000000000000000000:ℚ) (3150587674601,3155857780074), powerIntervalFromScaled (270949752352714189/500000000000000000:ℚ) (4086021696584,4091317058648)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB7T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436)⟩ ![
    ⟨⟨powerIntervalFromScaled (18202189433/12848736000:ℚ) (21293212880269,21367505688179), powerIntervalFromScaled (17197083823/12092928000:ℚ) (21470573743973,21546308975504)⟩,⟨powerIntervalFromScaled (35295976532466179/250000000000000000:ℚ) (572771150210,575146394069), powerIntervalFromScaled (2875904947703617/15625000000000000:ℚ) (843769567874,846793796906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17734151910055,17781034152134), powerIntervalFromScaled (89603323061/68526592000:ℚ) (17894889136527,17942942359549)⟩,⟨powerIntervalFromScaled (5508710779452141/31250000000000000:ℚ) (792185072902,795096991631), powerIntervalFromScaled (53680547722883821/250000000000000000:ℚ) (1056783719422,1060226016964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24696945467472,24800055838009), powerIntervalFromScaled (156566116817/102789888000:ℚ) (24920791442003,25025876932000)⟩,⟨powerIntervalFromScaled (120389291212541179/250000000000000000:ℚ) (3438765951473,3444081878295), powerIntervalFromScaled (8312729879728617/15625000000000000:ℚ) (3977600609234,3982910455236)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7620672058340,7630176572436), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (17197083823/12092928000:ℚ) (21470573743973,21546308975504), powerIntervalFromScaled (146732909527/102789888000:ℚ) (21648728092033,21725919052825)⟩,⟨powerIntervalFromScaled (71155385701109271/500000000000000000:ℚ) (579461738209,581854949232), powerIntervalFromScaled (9276316896777827/50000000000000000:ℚ) (853621377878,856666527389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89603323061/68526592000:ℚ) (17894889136527,17942942359549), powerIntervalFromScaled (44987560541/34263296000:ℚ) (18056408603746,18105645257400)⟩,⟨powerIntervalFromScaled (8825052080347173/50000000000000000:ℚ) (793644845891,796560008381), powerIntervalFromScaled (107628844671190729/500000000000000000:ℚ) (1060635985785,1064085228690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (24920791442003,25025876932000), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25145726781120,25252806418619)⟩,⟨powerIntervalFromScaled (243666270602609271/500000000000000000:ℚ) (3499178963835,3504499962595), powerIntervalFromScaled (26910753725747827/50000000000000000:ℚ) (4045501640758,4050802909016)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374)⟩ ![
    ⟨⟨powerIntervalFromScaled (146732909527/102789888000:ℚ) (21648728092033,21725919052825), powerIntervalFromScaled (294581213117/205579776000:ℚ) (21827676438288,21906336473340)⟩,⟨powerIntervalFromScaled (71672821695100697/500000000000000000:ℚ) (585627678023,588037348022), powerIntervalFromScaled (93451183389483289/500000000000000000:ℚ) (862885992326,865950664928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (18056408603746,18105645257400), powerIntervalFromScaled (90346919103/68526592000:ℚ) (18218710862554,18269143438224)⟩,⟨powerIntervalFromScaled (88408468366316711/500000000000000000:ℚ) (795720716996,798640485574), powerIntervalFromScaled (107943152719249303/500000000000000000:ℚ) (1065163759207,1068621139443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25145726781120,25252806418619), powerIntervalFromScaled (52621806897/34263296000:ℚ) (25371752251938,25480845124308)⟩,⟨powerIntervalFromScaled (246522756149450697/500000000000000000:ℚ) (3559264695248,3564589241173), powerIntervalFromScaled (272176615937883289/500000000000000000:ℚ) (4113077486564,4118368580926)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7917782327647,7926266667374), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (294581213117/205579776000:ℚ) (21827676438288,21906336473340), powerIntervalFromScaled (14784830359/10278988800:ℚ) (22007419294957,22087561788524)⟩,⟨powerIntervalFromScaled (18036039861302359/125000000000000000:ℚ) (591262181381,593686809381), powerIntervalFromScaled (188185783545975457/1000000000000000000:ℚ) (871555443623,874638254469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90346919103/68526592000:ℚ) (18218710862554,18269143438224), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18381796461906,18433437492557)⟩,⟨powerIntervalFromScaled (177226646050724543/1000000000000000000:ℚ) (798415624635,801341361148), powerIntervalFromScaled (27076029835372641/125000000000000000:ℚ) (1070371173837,1073837878367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (25371752251938,25480845124308), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25598868618943,25709993872713)⟩,⟨powerIntervalFromScaled (62336987531927359/125000000000000000:ℚ) (3619008655969,3624335273399), powerIntervalFromScaled (550428991964875457/1000000000000000000:ℚ) (4180313115548,4185592492917)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB7T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257)⟩ ![
    ⟨⟨powerIntervalFromScaled (14784830359/10278988800:ℚ) (22007419294957,22087561788524), powerIntervalFromScaled (296812001243/205579776000:ℚ) (22187957172653,22269595548144)⟩,⟨powerIntervalFromScaled (145138596368732367/1000000000000000000:ℚ) (596358983824,598797075254), powerIntervalFromScaled (2959005787467107/15625000000000000:ℚ) (879622233331,882721809194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18381796461906,18433437492557), powerIntervalFromScaled (18218103029/13705318400:ℚ) (18545665948886,18598528008943)⟩,⟨powerIntervalFromScaled (5554074485068911/31250000000000000:ℚ) (801732949340,804666014037), powerIntervalFromScaled (217423686936367633/1000000000000000000:ℚ) (1076262752342,1079739961944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25598868618943,25709993872713), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25827076644015,25940253484705)⟩,⟨powerIntervalFromScaled (504283528767332367/1000000000000000000:ℚ) (3678396614722,3683723876709), powerIntervalFromScaled (17388817626687339/31250000000000000:ℚ) (4247193746379,4252459916315)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8221052937970,8228443394257), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (296812001243/205579776000:ℚ) (22187957172653,22269595548144), powerIntervalFromScaled (148963697653/102789888000:ℚ) (22369290580392,22452438300269)⟩,⟨powerIntervalFromScaled (145896275932339121/1000000000000000000:ℚ) (600912339122,603362404974), powerIntervalFromScaled (19047391126496107/100000000000000000:ℚ) (887079326992,890194305313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18218103029/13705318400:ℚ) (18545665948886,18598528008943), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18710319868720,18764415573952)⟩,⟨powerIntervalFromScaled (17832836136673893/100000000000000000:ℚ) (805676514518,808618264913), powerIntervalFromScaled (218332846444360879/1000000000000000000:ℚ) (1082843405288,1086332293366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25827076644015,25940253484705), powerIntervalFromScaled (26635729417/17131648000:ℚ) (26056377086448,26171624778404)⟩,⟨powerIntervalFromScaled (509808223068539121/1000000000000000000:ℚ) (3737414592241,3742741120138), powerIntervalFromScaled (56239255907846107/100000000000000000:ℚ) (4313704841542,4318956365843)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563)⟩ ![
    ⟨⟨powerIntervalFromScaled (148963697653/102789888000:ℚ) (22369290580392,22452438300269), powerIntervalFromScaled (299042789369/205579776000:ℚ) (22551420025604,22636090591280)⟩,⟨powerIntervalFromScaled (146561159302931053/1000000000000000000:ℚ) (604917014665,607377570634), powerIntervalFromScaled (5983693494263637/31250000000000000:ℚ) (893920149652,897049177577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18710319868720,18764415573952), powerIntervalFromScaled (91834111187/68526592000:ℚ) (18875758764789,18931100772197)⟩,⟨powerIntervalFromScaled (2797199845185369/15625000000000000:ℚ) (810250586529,813202376257), powerIntervalFromScaled (219335911864268947/1000000000000000000:ℚ) (1090118430061,1093620161437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (26056377086448,26171624778404), powerIntervalFromScaled (160464028439/102789888000:ℚ) (26286770702966,26404108569192)⟩,⟨powerIntervalFromScaled (515269809908531053/1000000000000000000:ℚ) (3796048855158,3801373318196), powerIntervalFromScaled (17758749675238637/31250000000000000:ℚ) (4379832101653,4385067593941)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8530503038560,8536724620563), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (299042789369/205579776000:ℚ) (22551420025604,22636090591280), powerIntervalFromScaled (37519772929/25697472000:ℚ) (22734346014146,22820552965886)⟩,⟨powerIntervalFromScaled (29426609958010717/200000000000000000:ℚ) (608368287807,610837853404), powerIntervalFromScaled (1202431246457671/6250000000000000:ℚ) (900138582078,903280315471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91834111187/68526592000:ℚ) (18875758764789,18931100772197), powerIntervalFromScaled (11525738651/8565824000:ℚ) (19041983178646,19098584186340)⟩,⟨powerIntervalFromScaled (1123799240758579/6250000000000000:ℚ) (815459874106,818423051762), powerIntervalFromScaled (44086615258289283/200000000000000000:ℚ) (1098093509317,1101609239018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (26286770702966,26404108569192), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26518258247745,26637705669741)⟩,⟨powerIntervalFromScaled (104133623505250717/200000000000000000:ℚ) (3854285910190,3859607025053), powerIntervalFromScaled (1794075843183523/3125000000000000:ℚ) (4445561460093,4450779585380)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB7T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB7T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017)⟩ ![
    ⟨⟨powerIntervalFromScaled (37519772929/25697472000:ℚ) (22734346014146,22820552965886), powerIntervalFromScaled (60254715499/41115955200:ℚ) (22918069050312,23005825967130)⟩,⟨powerIntervalFromScaled (147611752265904927/1000000000000000000:ℚ) (611261943102,613739040755), powerIntervalFromScaled (193206123179164937/1000000000000000000:ℚ) (905728957609,908882060043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (19041983178646,19098584186340), powerIntervalFromScaled (92577707229/68526592000:ℚ) (19208993650026,19266866397117)⟩,⟨powerIntervalFromScaled (180689833822135063/1000000000000000000:ℚ) (821309527110,824285435079), powerIntervalFromScaled (221624531284095073/1000000000000000000:ℚ) (1106774708998,1110305581026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26518258247745,26637705669741), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26750840472430,26872416890028)⟩,⟨powerIntervalFromScaled (526002975625804927/1000000000000000000:ℚ) (3912112498641,3917429029027), powerIntervalFromScaled (579865215468964937/1000000000000000000:ℚ) (4510879077871,4516078552128)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8846151512081,8851127962017), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (60254715499/41115955200:ℚ) (22918069050312,23005825967130), powerIntervalFromScaled (151194485779/102789888000:ℚ) (23102589636840,23191910136404)⟩,⟨powerIntervalFromScaled (73998536570143219/500000000000000000:ℚ) (613594270427,616077424554), powerIntervalFromScaled (193929353774537711/1000000000000000000:ℚ) (910686059636,913849201373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92577707229/68526592000:ℚ) (19208993650026,19266866397117), powerIntervalFromScaled (371798021/274106368:ℚ) (19376790716859,19435947983344)⟩,⟨powerIntervalFromScaled (181666861531462289/1000000000000000000:ℚ) (827805134666,830795107927), powerIntervalFromScaled (111455233444156781/500000000000000000:ℚ) (1116168475912,1119715622007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26750840472430,26872416890028), powerIntervalFromScaled (649651937/411159552:ℚ) (26984518126157,27108243037356)⟩,⟨powerIntervalFromScaled (265637107676043219/500000000000000000:ℚ) (3969515591165,3974826347343), powerIntervalFromScaled (585562643869737711/1000000000000000000:ℚ) (4575771338761,4580950928474)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278)⟩ ![
    ⟨⟨powerIntervalFromScaled (151194485779/102789888000:ℚ) (23102589636840,23191910136404), powerIntervalFromScaled (303504365621/205579776000:ℚ) (23287908274929,23378806013458)⟩,⟨powerIntervalFromScaled (74144410167570109/500000000000000000:ℚ) (615362063940,617849800016), powerIntervalFromScaled (194558483569250761/1000000000000000000:ℚ) (915005119681,918176976633)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19376790716859,19435947983344), powerIntervalFromScaled (93321303271/68526592000:ℚ) (19545374915287,19605829521935)⟩,⟨powerIntervalFromScaled (182739165583049239/1000000000000000000:ℚ) (834952722668,837958087596), powerIntervalFromScaled (112145535831479891/500000000000000000:ℚ) (1126281634917,1129846173303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26984518126157,27108243037356), powerIntervalFromScaled (163062636187/102789888000:ℚ) (27219291955567,27345184916376)⟩,⟨powerIntervalFromScaled (268240834633420109/500000000000000000:ℚ) (4026482382790,4031786221150), powerIntervalFromScaled (591196373861050761/1000000000000000000:ℚ) (4640224844661,4645383366385)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9168016982714,9171670790278), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (303504365621/205579776000:ℚ) (23287908274929,23378806013458), powerIntervalFromScaled (76154939921/51394944000:ℚ) (23474025464244,23566514136414)⟩,⟨powerIntervalFromScaled (148486803262229311/1000000000000000000:ℚ) (616562621889,619053465493), powerIntervalFromScaled (97546653258862467/500000000000000000:ℚ) (918681816066,921861068741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (93321303271/68526592000:ℚ) (19545374915287,19605829521935), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19714746779675,19776511587915)⟩,⟨powerIntervalFromScaled (91953474166087533/500000000000000000:ℚ) (842758750703,845780823845), powerIntervalFromScaled (225766532701970689/1000000000000000000:ℚ) (1137121385688,1140704419809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (27219291955567,27345184916376), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27455162704827,27583243329100)⟩,⟨powerIntervalFromScaled (541625171326029311/1000000000000000000:ℚ) (4083000288201,4088296110796), powerIntervalFromScaled (298383112893162467/500000000000000000:ℚ) (4704226411176,4709362731078)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB7T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279)⟩ ![
    ⟨⟨powerIntervalFromScaled (76154939921/51394944000:ℚ) (23474025464244,23566514136414), powerIntervalFromScaled (305735153747/205579776000:ℚ) (23660941702929,23755035041772)⟩,⟨powerIntervalFromScaled (148590832798377449/1000000000000000000:ℚ) (617193747230,619686223080), powerIntervalFromScaled (195533618152657823/1000000000000000000:ℚ) (921712273139,924897605574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19714746779675,19776511587915), powerIntervalFromScaled (94064899313/68526592000:ℚ) (19884906842622,19947994754433)⟩,⟨powerIntervalFromScaled (185170410581242177/1000000000000000000:ℚ) (851230108407,854270195245), powerIntervalFromScaled (227337035658522551/1000000000000000000:ℚ) (1148695299140,1152297916381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27455162704827,27583243329100), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27692131115646,27822419074927)⟩,⟨powerIntervalFromScaled (546704556856677449/1000000000000000000:ℚ) (4139056937230,4144343691312), powerIntervalFromScaled (602272021468157823/1000000000000000000:ℚ) (4767763063409,4772876096807)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9496117823878,9498370240279), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (305735153747/205579776000:ℚ) (23660941702929,23755035041772), powerIntervalFromScaled (30685054781/20557977600:ℚ) (23848657487615,23944369264425)⟩,⟨powerIntervalFromScaled (9287545078985261/62500000000000000:ℚ) (617253749073,619746380054), powerIntervalFromScaled (97939607780800909/500000000000000000:ℚ) (924093061077,927283159759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (94064899313/68526592000:ℚ) (19884906842622,19947994754433), powerIntervalFromScaled (47218348667/34263296000:ℚ) (20055855634978,20120279592776)⟩,⟨powerIntervalFromScaled (93264875801649091/500000000000000000:ℚ) (860374111280,863433504976), powerIntervalFromScaled (14312672797933489/62500000000000000:ℚ) (1161011313473,1164634583873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27692131115646,27822419074927), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27930197927296,28062712950659)⟩,⟨powerIntervalFromScaled (34482478908466511/62500000000000000:ℚ) (4194640170587,4199916848138), powerIntervalFromScaled (303856792092500909/500000000000000000:ℚ) (4830822031953,4835910742850)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220)⟩ ![
    ⟨⟨powerIntervalFromScaled (30685054781/20557977600:ℚ) (23848657487615,23944369264425), powerIntervalFromScaled (307965941873/205579776000:ℚ) (24037173313433,24134517337669)⟩,⟨powerIntervalFromScaled (7425814119940891/50000000000000000:ℚ) (616741444935,619232751115), powerIntervalFromScaled (39225979472428001/200000000000000000:ℚ) (925821196225,929014748994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (20055855634978,20120279592776), powerIntervalFromScaled (1115394063/806195200:ℚ) (20227593685853,20293366672382)⟩,⟨powerIntervalFromScaled (37597033833311999/200000000000000000:ℚ) (870198495999,873278476123), powerIntervalFromScaled (11538195143244109/50000000000000000:ℚ) (1174077729909,1177722704854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27930197927296,28062712950659), powerIntervalFromScaled (649651937/403097600:ℚ) (28169363876626,28304125750519)⟩,⟨powerIntervalFromScaled (27833516318345891/50000000000000000:ℚ) (4249738035773,4255003673031), powerIntervalFromScaled (122618147729428001/200000000000000000:ℚ) (4893390749056,4898454149671)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9830472165602,9831243217220), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (307965941873/205579776000:ℚ) (24037173313433,24134517337669), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24226489674022,24325479793212)⟩,⟨powerIntervalFromScaled (74168665671537231/500000000000000000:ℚ) (615656163834,618144661474), powerIntervalFromScaled (98142731839214031/500000000000000000:ℚ) (926894141985,930089836938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/806195200:ℚ) (20227593685853,20293366672382), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (94768429778635969/500000000000000000:ℚ) (880711415249,883813246490), powerIntervalFromScaled (116310315707462769/500000000000000000:ℚ) (1187903208103,1191570919015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (28169363876626,28304125750519), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (280778193831187231/500000000000000000:ℚ) (4304338783206,4309592460180), powerIntervalFromScaled (309201655487114031/500000000000000000:ℚ) (4955456844972,4960493995260)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB7T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB7T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T20Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T20Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T20Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T20Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T20Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T20Pack4Fast.wy smallRowParametersB7T20Pack4Fast.wz smallRowParametersB7T20Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB7T21Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)],![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)]⟩,(7910058273129/8000000000000:ℚ),(6829170273129/8000000000000:ℚ),(-447387/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (18788821/107072800:ℚ) (225112911365,229064717717)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36786370316629299/40000000000000000:ℚ) (8848408648842,8849975337982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35153446581137299/40000000000000000:ℚ) (8280547166276,8282808263982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (232871063/803046000:ℚ) (672942137492,681324446805)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35516299658941299/40000000000000000:ℚ) (8405703038502,8407815794677)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB7T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (225112911365,229064717717), powerIntervalFromScaled (1776981197/6424368000:ℚ) (607069313351,614921610760)⟩,⟨powerIntervalFromScaled (407806544071320029/500000000000000000:ℚ) (7424949235498,7428148921612), powerIntervalFromScaled (486131258048914671/500000000000000000:ℚ) (9597405370983,9597976075749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121), powerIntervalFromScaled (371798021/856582400:ℚ) (1621185388372,1634772417624)⟩,⟨powerIntervalFromScaled (356814003728120029/500000000000000000:ℚ) (6108680484758,6113038840865), powerIntervalFromScaled (447551399382714671/500000000000000000:ℚ) (8505395927728,8507388593325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (672942137492,681324446805), powerIntervalFromScaled (837540147/2141456000:ℚ) (1291832846618,1304017315042)⟩,⟨powerIntervalFromScaled (373351758857220029/500000000000000000:ℚ) (6526662347619,6530693426838), powerIntervalFromScaled (463739796742564671/500000000000000000:ℚ) (8958540247641,8959966055724)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (607069313351,614921610760), powerIntervalFromScaled (1401204777/4282912000:ℚ) (875350851770,885185994983)⟩,⟨powerIntervalFromScaled (28279534763716259/31250000000000000:ℚ) (8642362667502,8644187592128), powerIntervalFromScaled (977660176504179289/1000000000000000000:ℚ) (9675339918119,9675802019127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1621185388372,1634772417624), powerIntervalFromScaled (4089778231/8565824000:ℚ) (1995578124059,2010385894027)⟩,⟨powerIntervalFromScaled (24763285079203759/31250000000000000:ℚ) (7118610168851,7122112057992), powerIntervalFromScaled (876248569002079289/1000000000000000000:ℚ) (8244955186587,8247257972302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/2141456000:ℚ) (1291832846618,1304017315042), powerIntervalFromScaled (5674892819/12848736000:ℚ) (1683883423224,1697700392369)⟩,⟨powerIntervalFromScaled (25740427271885009/31250000000000000:ℚ) (7532655294515,7535744347850), powerIntervalFromScaled (909183823177479289/1000000000000000000:ℚ) (8701561292925,8703312743998)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (875350851770,885185994983), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1197398458068,1209113186070)⟩,⟨powerIntervalFromScaled (916410763457478597/1000000000000000000:ℚ) (8802787517968,8804411987073), powerIntervalFromScaled (492619454135435033/500000000000000000:ℚ) (9785100985208,9785408594617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (1995578124059,2010385894027), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2412391542382,2428178478137)⟩,⟨powerIntervalFromScaled (794504234250778597/1000000000000000000:ℚ) (7145911050825,7149386769383), powerIntervalFromScaled (436608090520985033/500000000000000000:ℚ) (8203306758363,8205658043818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/12848736000:ℚ) (1683883423224,1697700392369), powerIntervalFromScaled (1581136189/3212184000:ℚ) (2132691923753,2147862302458)⟩,⟨powerIntervalFromScaled (822535851818678597/1000000000000000000:ℚ) (7517192693419,7520297767136), powerIntervalFromScaled (452192825562735033/500000000000000000:ℚ) (8634558654912,8636393221745)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1197398458068,1209113186070), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1379032306187,1391622194756)⟩,⟨powerIntervalFromScaled (233211293772073149/250000000000000000:ℚ) (9034350359631,9035678052448), powerIntervalFromScaled (966903618973711463/1000000000000000000:ℚ) (9520227500069,9520904852927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2412391542382,2428178478137), powerIntervalFromScaled (371798021/685265920:ℚ) (2636917298063,2653090287750)⟩,⟨powerIntervalFromScaled (201674591447223149/250000000000000000:ℚ) (7306694277142,7310012829057), powerIntervalFromScaled (845404310542311463/1000000000000000000:ℚ) (7824446204237,7827224441791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/3212184000:ℚ) (2132691923753,2147862302458), powerIntervalFromScaled (13298741449/25697472000:ℚ) (2378734150791,2394455147030)⟩,⟨powerIntervalFromScaled (208140469965223149/250000000000000000:ℚ) (7651421173267,7654385653799), powerIntervalFromScaled (873374272405211463/1000000000000000000:ℚ) (8205476424776,8207825191179)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1379032306187,1391622194756), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1574625138818,1588034210798)⟩,⟨powerIntervalFromScaled (463605721585266077/500000000000000000:ℚ) (8954756851718,8956187532138), powerIntervalFromScaled (960455388978992897/1000000000000000000:ℚ) (9427622267882,9428426393169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2636917298063,2653090287750), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2872295969787,2888779384036)⟩,⟨powerIntervalFromScaled (398568462923366077/500000000000000000:ℚ) (7180528269335,7183970587140), powerIntervalFromScaled (834666889791392897/1000000000000000000:ℚ) (7679698091887,7682632518608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/25697472000:ℚ) (2378734150791,2394455147030), powerIntervalFromScaled (2324732231/4282912000:ℚ) (2639378367793,2655555088118)⟩,⟨powerIntervalFromScaled (410229677719266077/500000000000000000:ℚ) (7489486379987,7492620044400), powerIntervalFromScaled (860485204518592897/1000000000000000000:ℚ) (8029180936468,8031731664030)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1574625138818,1588034210798), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2008295640720,2023138822238)⟩,⟨powerIntervalFromScaled (895549604334858733/1000000000000000000:ℚ) (8511598754738,8513583892363), powerIntervalFromScaled (958108855236315971/1000000000000000000:ℚ) (9393993833308,9394843669753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2872295969787,2888779384036), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3375917295714,3392775622263)⟩,⟨powerIntervalFromScaled (758585924332358733/1000000000000000000:ℚ) (6678938487466,6682840581099), powerIntervalFromScaled (828341772139415971/1000000000000000000:ℚ) (7594831046687,7597855219185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/4282912000:ℚ) (2639378367793,2655555088118), powerIntervalFromScaled (762384863/1284873600:ℚ) (3204971800638,3221744339022)⟩,⟨powerIntervalFromScaled (775689052656458733/1000000000000000000:ℚ) (6900053905221,6903759796150), powerIntervalFromScaled (851633532338815971/1000000000000000000:ℚ) (7908810407663,7911495822706)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2008295640720,2023138822238), powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810)⟩,⟨powerIntervalFromScaled (808704791041270289/1000000000000000000:ℚ) (7333257513068,7336549603896), powerIntervalFromScaled (463430217964112769/500000000000000000:ℚ) (8949805169850,8951242223660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3375917295714,3392775622263), powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576)⟩,⟨powerIntervalFromScaled (662004263164670289/1000000000000000000:ℚ) (5474042351476,5478817508234), powerIntervalFromScaled (395049135214412769/500000000000000000:ℚ) (7088095322119,7091626283574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/1284873600:ℚ) (3204971800638,3221744339022), powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576)⟩,⟨powerIntervalFromScaled (662004263164670289/1000000000000000000:ℚ) (5474042351476,5478817508234), powerIntervalFromScaled (403596409968212769/500000000000000000:ℚ) (7313237574176,7316549620896)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T21Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810), powerIntervalFromScaled (51477517/75580800:ℚ) (4329017201949,4345675068711)⟩,⟨powerIntervalFromScaled (6931224931289/10000000000000:ℚ) (5853970673152,5858508355315), powerIntervalFromScaled (835117147756529711/1000000000000000000:ℚ) (7685750746143,7688678720293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5838842250275,5853271076703)⟩,⟨powerIntervalFromScaled (5423628923297/10000000000000:ℚ) (4091126880845,4096421457421), powerIntervalFromScaled (688400551775029711/1000000000000000000:ℚ) (5795803551395,5800379962372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576), powerIntervalFromScaled (5111228189/6424368000:ℚ) (6074559566386,6088465457731)⟩,⟨powerIntervalFromScaled (5188434542269/10000000000000:ℚ) (3834570121250,3839892513146), powerIntervalFromScaled (688400551775029711/1000000000000000000:ℚ) (5795803551395,5800379962372)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4329017201949,4345675068711), powerIntervalFromScaled (837540147/1070728000:ℚ) (5853986457722,5868382977870)⟩,⟨powerIntervalFromScaled (552970333094884029/1000000000000000000:ℚ) (4208537949321,4213811940298), powerIntervalFromScaled (187617721310301851/250000000000000000:ℚ) (6574822138494,6578812973713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5838842250275,5853271076703), powerIntervalFromScaled (371798021/428291200:ℚ) (7346459206258,7356858315925)⟩,⟨powerIntervalFromScaled (404122799289384029/1000000000000000000:ℚ) (2661847069043,2666950103760), powerIntervalFromScaled (149872095102151851/250000000000000000:ℚ) (4735606353846,4740731326947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5111228189/6424368000:ℚ) (6074559566386,6088465457731), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7884885179755,7893485021604)⟩,⟨powerIntervalFromScaled (350460128721484029/1000000000000000000:ℚ) (2161696206563,2166492786677), powerIntervalFromScaled (143979162199376851/250000000000000000:ℚ) (4466077805171,4471290220744)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5853986457722,5868382977870), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7630577579553,7640048923571)⟩,⟨powerIntervalFromScaled (209300557097514967/500000000000000000:ℚ) (2802301380758,2807464773848), powerIntervalFromScaled (2642647040197577/3906250000000000:ℚ) (5650238013193,5654907625884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7346459206258,7356858315925), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9043033194385,9047206830290)⟩,⟨powerIntervalFromScaled (138942661761564967/500000000000000000:ℚ) (1540219016743,1544393950915), powerIntervalFromScaled (1029824936400351/1953125000000000:ℚ) (3925890128059,3931205383029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7884885179755,7893485021604), powerIntervalFromScaled (2136844021/2141456000:ℚ) (9953109751090,9953324341213)⟩,⟨powerIntervalFromScaled (93636786215414967/500000000000000000:ℚ) (865390667171,868460592978), powerIntervalFromScaled (14794617815227491/31250000000000000:ℚ) (3354293568683,3359599822123)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7630577579553,7640048923571), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9664369250885,9665882829291)⟩,⟨powerIntervalFromScaled (147008954918285329/500000000000000000:ℚ) (1672571711102,1676905348983), powerIntervalFromScaled (307608496413029971/500000000000000000:ℚ) (4918201878776,4923254921545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9043033194385,9047206830290), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10927371196659,10931838013564)⟩,⟨powerIntervalFromScaled (83711195704635329/500000000000000000:ℚ) (734723495950,737504554291), powerIntervalFromScaled (236985715671429971/500000000000000000:ℚ) (3359922035718,3365229028591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2136844021/2141456000:ℚ) (9953109751090,9953324341213), powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174)⟩,⟨powerIntervalFromScaled (16090621474135329/500000000000000000:ℚ) (66048380815,66529911982), powerIntervalFromScaled (191481887836179971/500000000000000000:ℚ) (2460732859721,2465730630954)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB7T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9664369250885,9665882829291), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11950619133776,11960436880291)⟩,⟨powerIntervalFromScaled (7220005897698701/40000000000000000:ℚ) (820050300956,823023473650), powerIntervalFromScaled (567929846178981357/1000000000000000000:ℚ) (4375890443657,4381126932266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10927371196659,10931838013564), powerIntervalFromScaled (4833374273/4282912000:ℚ) (13000183025607,13015911271896)⟩,⟨powerIntervalFromScaled (2998108331278701/40000000000000000:ℚ) (227120400607,228367726840), powerIntervalFromScaled (441629651601581357/1000000000000000000:ℚ) (3030334613208,3035574505671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174), powerIntervalFromScaled (453519761/377904000:ℚ) (14855796993003,14882918492964)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (307100574266181357/1000000000000000000:ℚ) (1782396909700,1786850657685)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11950619133776,11960436880291), powerIntervalFromScaled (762384863/642436800:ℚ) (14498603216449,14523443623089)⟩,⟨powerIntervalFromScaled (80115498159344619/1000000000000000000:ℚ) (250332239812,251671602945), powerIntervalFromScaled (33542361477190047/62500000000000000:ℚ) (4028632768839,4033936323120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (13000183025607,13015911271896), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15268284001883,15298089209631)⟩,⟨powerIntervalFromScaled (2650939505144619/1000000000000000000:ℚ) (1721973488,1743705463), powerIntervalFromScaled (26982587153246297/62500000000000000:ℚ) (2931531855226,2936741766000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (453519761/377904000:ℚ) (14855796993003,14882918492964), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17706710975788,17753393983023)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (15384999857021297/62500000000000000:ℚ) (1290246051671,1294074984834)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14498603216449,14523443623089), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15872580872471,15906410698542)⟩,⟨powerIntervalFromScaled (139363381662941579/1000000000000000000:ℚ) (562014012959,564360130883), powerIntervalFromScaled (79292299064384007/200000000000000000:ℚ) (2588452453161,2593519713753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15268284001883,15298089209631), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16476348030268,16514305570173)⟩,⟨powerIntervalFromScaled (78573894499841579/1000000000000000000:ℚ) (243326791123,244638720452), powerIntervalFromScaled (63898683355704007/200000000000000000:ℚ) (1888440686867,1893001095016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17706710975788,17753393983023), powerIntervalFromScaled (3473725537/2569747200:ℚ) (19233754422743,19291816291740)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (199177177656858421/1000000000000000000:ℚ) (946909562341,950144891039)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15872580872471,15906410698542), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16584777029706,16623486839785)⟩,⟨powerIntervalFromScaled (36496503706958153/200000000000000000:ℚ) (833240242890,836241928263), powerIntervalFromScaled (320394272470211781/1000000000000000000:ℚ) (1896224243880,1900792134976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16476348030268,16514305570173), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17099014327986,17141336305035)⟩,⟨powerIntervalFromScaled (26139514401958153/200000000000000000:ℚ) (511702488197,513908319026), powerIntervalFromScaled (260017556690511781/1000000000000000000:ℚ) (1397715081859,1401700651970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3473725537/2569747200:ℚ) (19233754422743,19291816291740), powerIntervalFromScaled (11795635769/8565824000:ℚ) (20022868219458,20087033836210)⟩,⟨powerIntervalFromScaled (15723082556988219/1000000000000000000:ℚ) (23197921518,23402454417), powerIntervalFromScaled (32774436221541847/200000000000000000:ℚ) (712075558790,714803275904)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16584777029706,16623486839785), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17313855676742,17357708150955)⟩,⟨powerIntervalFromScaled (170557521154919333/1000000000000000000:ℚ) (754908508624,757736252953), powerIntervalFromScaled (313221543101166567/1000000000000000000:ℚ) (1834531548029,1839038843055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17099014327986,17141336305035), powerIntervalFromScaled (1115394063/856582400:ℚ) (17734151910055,17781034152134)⟩,⟨powerIntervalFromScaled (128224921037019333/1000000000000000000:ℚ) (497622297626,499787610881), powerIntervalFromScaled (261797813273166567/1000000000000000000:ℚ) (1411716817058,1415721892666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11795635769/8565824000:ℚ) (20022868219458,20087033836210), powerIntervalFromScaled (9009139811/6424368000:ℚ) (20829115529309,20899666592854)⟩,⟨powerIntervalFromScaled (30587575874033433/1000000000000000000:ℚ) (61325282455,61779012002), powerIntervalFromScaled (183638323034980667/1000000000000000000:ℚ) (840961099862,843979334597)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB7T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17313855676742,17357708150955), powerIntervalFromScaled (2249576947/1713164800:ℚ) (18059873813018,18109135929483)⟩,⟨powerIntervalFromScaled (4989355873408391/31250000000000000:ℚ) (685492909610,688156682706), powerIntervalFromScaled (38386719658022641/125000000000000000:ℚ) (1782339111473,1786792798879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17734151910055,17781034152134), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18381796461906,18433437492557)⟩,⟨powerIntervalFromScaled (3975913488802141/31250000000000000:ℚ) (491987582407,494136519954), powerIntervalFromScaled (33133016741610141/125000000000000000:ℚ) (1437520627755,1441561124357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9009139811/6424368000:ℚ) (20829115529309,20899666592854), powerIntervalFromScaled (36686211181/25697472000:ℚ) (21652549424702,21729771685068)⟩,⟨powerIntervalFromScaled (5554028499064859/125000000000000000:ℚ) (105807752040,106506500252), powerIntervalFromScaled (3162565431397367/15625000000000000:ℚ) (969404372809,972683513313)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (18059873813018,18109135929483), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18822887516600,18877830493790)⟩,⟨powerIntervalFromScaled (1170313554980509/7812500000000000:ℚ) (624545253597,627056673534), powerIntervalFromScaled (60404314293709283/200000000000000000:ℚ) (1739498749910,1743906783630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18381796461906,18433437492557), powerIntervalFromScaled (11525738651/8565824000:ℚ) (19041983178646,19098584186340)⟩,⟨powerIntervalFromScaled (1995699465351643/15625000000000000:ℚ) (494789334116,496946425803), powerIntervalFromScaled (53965861315949283/200000000000000000:ℚ) (1475428620221,1479519939334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36686211181/25697472000:ℚ) (21652549424702,21729771685068), powerIntervalFromScaled (6222643853/4282912000:ℚ) (22493222189701,22577405397875)⟩,⟨powerIntervalFromScaled (11449197939970717/200000000000000000:ℚ) (153206558663,154135741567), powerIntervalFromScaled (6879917355343589/31250000000000000:ℚ) (1096087621695,1099599838472)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB7T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18822887516600,18877830493790), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19602951976389,19663851217334)⟩,⟨powerIntervalFromScaled (140991351800435063/1000000000000000000:ℚ) (571630343085,574002512096), powerIntervalFromScaled (298015272570670689/1000000000000000000:ℚ) (1705894328957,1710265483602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (19041983178646,19098584186340), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19714746779675,19776511587915)⟩,⟨powerIntervalFromScaled (129725314742335063/1000000000000000000:ℚ) (506151316070,508341240692), powerIntervalFromScaled (276105706366070689/1000000000000000000:ℚ) (1525831000451,1529987713286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6222643853/4282912000:ℚ) (22493222189701,22577405397875), powerIntervalFromScaled (7597103011/5139494400:ℚ) (23351185345395,23442623204764)⟩,⟨powerIntervalFromScaled (69018194739429311/1000000000000000000:ℚ) (201337085620,202478114958), powerIntervalFromScaled (236885846942564937/1000000000000000000:ℚ) (1219855225603,1223574593651)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19602951976389,19663851217334), powerIntervalFromScaled (14147113619/10278988800:ℚ) (19999395250803,20063377192607)⟩,⟨powerIntervalFromScaled (173632166763842177/1000000000000000000:ℚ) (774870894586,777744039939), powerIntervalFromScaled (16074890711889739/62500000000000000:ℚ) (1375631520224,1379585912333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19714746779675,19776511587915), powerIntervalFromScaled (47218348667/34263296000:ℚ) (20055855634978,20120279592776)⟩,⟨powerIntervalFromScaled (167941926746942177/1000000000000000000:ℚ) (738056495458,740845317561), powerIntervalFromScaled (15376173191352239/62500000000000000:ℚ) (1289164832277,1292992125382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7597103011/5139494400:ℚ) (23351185345395,23442623204764), powerIntervalFromScaled (25540227349/17131648000:ℚ) (23786666717428,23881843263357)⟩,⟨powerIntervalFromScaled (7351567844397761/62500000000000000:ℚ) (438691193528,440680449171), powerIntervalFromScaled (208214440311157823/1000000000000000000:ℚ) (1010323708657,1013680616760)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (14147113619/10278988800:ℚ) (19999395250803,20063377192607), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (34119236063851999/200000000000000000:ℚ) (755158484510,757986802058), powerIntervalFromScaled (127720237459962769/500000000000000000:ℚ) (1361919166653,1365853941378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (20055855634978,20120279592776), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (34119236063851999/200000000000000000:ℚ) (755158484510,757986802058), powerIntervalFromScaled (124897218251212769/500000000000000000:ℚ) (1318169111701,1322039948516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25540227349/17131648000:ℚ) (23786666717428,23881843263357), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24226489674022,24325479793212)⟩,⟨powerIntervalFromScaled (61643335871287231/500000000000000000:ℚ) (469876222670,471959984567), powerIntervalFromScaled (43045228583288001/200000000000000000:ℚ) (1060408924700,1063857758793)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB7T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB7T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T21Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T21Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (33544415080445299/40000000000000000:ℚ) (7732760023168,7735637647848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35153446581137299/40000000000000000:ℚ) (8280547166276,8282808263982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (296642737/642436800:ℚ) (1855236219448,1869627904182)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (34798372349445299/40000000000000000:ℚ) (8158649320945,8161052270554)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB7T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3183136299385,3199894911148)⟩,⟨powerIntervalFromScaled (278557879051920029/500000000000000000:ℚ) (4254706530422,4259971121112), powerIntervalFromScaled (377703248376664671/500000000000000000:ℚ) (6638084805877,6642022002149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121), powerIntervalFromScaled (371798021/856582400:ℚ) (1621185388372,1634772417624)⟩,⟨powerIntervalFromScaled (356814003728120029/500000000000000000:ℚ) (6108680484758,6113038840865), powerIntervalFromScaled (447551399382714671/500000000000000000:ℚ) (8505395927728,8507388593325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1855236219448,1869627904182), powerIntervalFromScaled (7048248803/12848736000:ℚ) (2700855743130,2717122258966)⟩,⟨powerIntervalFromScaled (302696511661020029/500000000000000000:ℚ) (4803898499215,4808997741367), powerIntervalFromScaled (404625092644764671/500000000000000000:ℚ) (7340483288740,7343768157494)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3183136299385,3199894911148), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3623818235975,3640730889911)⟩,⟨powerIntervalFromScaled (19668456967066259/31250000000000000:ℚ) (5084600049783,5089578992209), powerIntervalFromScaled (720053477900779289/1000000000000000000:ℚ) (6189195819868,6193494264255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1621185388372,1634772417624), powerIntervalFromScaled (4089778231/8565824000:ℚ) (1995578124059,2010385894027)⟩,⟨powerIntervalFromScaled (24763285079203759/31250000000000000:ℚ) (7118610168851,7122112057992), powerIntervalFromScaled (876248569002079289/1000000000000000000:ℚ) (8244955186587,8247257972302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/12848736000:ℚ) (2700855743130,2717122258966), powerIntervalFromScaled (894817157/1511616000:ℚ) (3188587600063,3205349752863)⟩,⟨powerIntervalFromScaled (21029023020341259/31250000000000000:ℚ) (5606504184969,5611200746082), powerIntervalFromScaled (768281533526279289/1000000000000000000:ℚ) (6804008007334,6807800400944)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3623818235975,3640730889911), powerIntervalFromScaled (331943657/513949440:ℚ) (3855794415992,3872687290811)⟩,⟨powerIntervalFromScaled (650053352983378597/1000000000000000000:ℚ) (5330284459265,5335139664516), powerIntervalFromScaled (694315843630764339/1000000000000000000:ℚ) (5868699911763,5873227653963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (1995578124059,2010385894027), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2198639230188,2213969405420)⟩,⟨powerIntervalFromScaled (815925141522478597/1000000000000000000:ℚ) (7429099502173,7432294966873), powerIntervalFromScaled (857139854822364339/1000000000000000000:ℚ) (7983621388907,7986223403821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/1511616000:ℚ) (3188587600063,3205349752863), powerIntervalFromScaled (31539177401/51394944000:ℚ) (3448953373647,3465836120253)⟩,⟨powerIntervalFromScaled (690738470039178597/1000000000000000000:ℚ) (5824580239221,5829137595100), powerIntervalFromScaled (737838907221964339/1000000000000000000:ℚ) (6413784172037,6417907556005)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3855794415992,3872687290811), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4095580945168,4112386103918)⟩,⟨powerIntervalFromScaled (644552775063824383/1000000000000000000:ℚ) (5264524677261,5269414639215), powerIntervalFromScaled (343597275924335033/500000000000000000:ℚ) (5780976873309,5785563021500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2198639230188,2213969405420), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2412391542382,2428178478137)⟩,⟨powerIntervalFromScaled (812973537641924383/1000000000000000000:ℚ) (7389872864947,7393108094609), powerIntervalFromScaled (426455035214535033/500000000000000000:ℚ) (7926134147236,7928800340233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/51394944000:ℚ) (3448953373647,3465836120253), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3720415367638,3737327820034)⟩,⟨powerIntervalFromScaled (682058603452224383/1000000000000000000:ℚ) (5717969385505,5722596297884), powerIntervalFromScaled (363939328041585033/500000000000000000:ℚ) (6287698319785,6291921410216)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4095580945168,4112386103918), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4343216831932,4359863845056)⟩,⟨powerIntervalFromScaled (159005252514573149/250000000000000000:ℚ) (5163037931841,5167979196745), powerIntervalFromScaled (677085370263711463/1000000000000000000:ℚ) (5657166069250,5661831367915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2412391542382,2428178478137), powerIntervalFromScaled (371798021/685265920:ℚ) (2636917298063,2653090287750)⟩,⟨powerIntervalFromScaled (201674591447223149/250000000000000000:ℚ) (7306694277142,7310012829057), powerIntervalFromScaled (845404310542311463/1000000000000000000:ℚ) (7824446204237,7827224441791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3720415367638,3737327820034), powerIntervalFromScaled (33769965527/51394944000:ℚ) (4003043226721,4019890077763)⟩,⟨powerIntervalFromScaled (167504596696898149/250000000000000000:ℚ) (5571117940961,5575835945868), powerIntervalFromScaled (714601928016711463/1000000000000000000:ℚ) (6120862947688,6125212336816)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4343216831932,4359863845056), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4598740220966,4615156211748)⟩,⟨powerIntervalFromScaled (312249621537766077/500000000000000000:ℚ) (5026978096986,5031983604427), powerIntervalFromScaled (664036936404492897/1000000000000000000:ℚ) (5498613272942,5503374197529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2636917298063,2653090287750), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2872295969787,2888779384036)⟩,⟨powerIntervalFromScaled (398568462923366077/500000000000000000:ℚ) (7180528269335,7183970587140), powerIntervalFromScaled (834666889791392897/1000000000000000000:ℚ) (7679698091887,7682632518608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/51394944000:ℚ) (4003043226721,4019890077763), powerIntervalFromScaled (3488535959/5139494400:ℚ) (4296904670771,4313586294645)⟩,⟨powerIntervalFromScaled (327328117392916077/500000000000000000:ℚ) (5385509725433,5390334834840), powerIntervalFromScaled (698054296925592897/1000000000000000000:ℚ) (5914918243326,5919414448854)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4598740220966,4615156211748), powerIntervalFromScaled (157715779/214145600:ℚ) (5133598010907,5149323753758)⟩,⟨powerIntervalFromScaled (582931111182858733/1000000000000000000:ℚ) (4545762517046,4550951468807), powerIntervalFromScaled (655697347021515971/1000000000000000000:ℚ) (5398025843472,5402844017884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2872295969787,2888779384036), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3375917295714,3392775622263)⟩,⟨powerIntervalFromScaled (758585924332358733/1000000000000000000:ℚ) (6678938487466,6682840581099), powerIntervalFromScaled (828341772139415971/1000000000000000000:ℚ) (7594831046687,7597855219185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/5139494400:ℚ) (4296904670771,4313586294645), powerIntervalFromScaled (9279036929/12848736000:ℚ) (4918590244574,4934625732392)⟩,⟨powerIntervalFromScaled (604400913319458733/1000000000000000000:ℚ) (4792402368363,4797506040850), powerIntervalFromScaled (685880902041015971/1000000000000000000:ℚ) (5764840376356,5769437059469)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5133598010907,5149323753758), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (484024445127270289/1000000000000000000:ℚ) (3464534188922,3469852465397), powerIntervalFromScaled (307165099454762769/500000000000000000:ℚ) (4907849123217,4912906509992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3375917295714,3392775622263), powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576)⟩,⟨powerIntervalFromScaled (662004263164670289/1000000000000000000:ℚ) (5474042351476,5478817508234), powerIntervalFromScaled (395049135214412769/500000000000000000:ℚ) (7088095322119,7091626283574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/12848736000:ℚ) (4918590244574,4934625732392), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (484024445127270289/1000000000000000000:ℚ) (3464534188922,3469852465397), powerIntervalFromScaled (317915487771412769/500000000000000000:ℚ) (5160784543887,5165726915375)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T21Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7595635667405,7605223756913)⟩,⟨powerIntervalFromScaled (3671676243087/10000000000000:ℚ) (2313881171008,2318787143933), powerIntervalFromScaled (510107749437029711/1000000000000000000:ℚ) (3740622765485,3745949214637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5838842250275,5853271076703)⟩,⟨powerIntervalFromScaled (5423628923297/10000000000000:ℚ) (4091126880845,4096421457421), powerIntervalFromScaled (688400551775029711/1000000000000000000:ℚ) (5795803551395,5800379962372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (2301965011/2569747200:ℚ) (7867090215009,7875752273797)⟩,⟨powerIntervalFromScaled (3401147726203/10000000000000:ℚ) (2069115385969,2073837892421), powerIntervalFromScaled (510107749437029711/1000000000000000000:ℚ) (3740622765485,3745949214637)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7595635667405,7605223756913), powerIntervalFromScaled (510724979/535364000:ℚ) (9023867264980,9028119920060)⟩,⟨powerIntervalFromScaled (236996638875884029/1000000000000000000:ℚ) (1220688760222,1224409459478), powerIntervalFromScaled (105952259673901851/250000000000000000:ℚ) (2853377641478,2858560429394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5838842250275,5853271076703), powerIntervalFromScaled (371798021/428291200:ℚ) (7346459206258,7356858315925)⟩,⟨powerIntervalFromScaled (404122799289384029/1000000000000000000:ℚ) (2661847069043,2666950103760), powerIntervalFromScaled (149872095102151851/250000000000000000:ℚ) (4735606353846,4740731326947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2301965011/2569747200:ℚ) (7867090215009,7875752273797), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9624654982102,9626344171595)⟩,⟨powerIntervalFromScaled (177174213722384029/1000000000000000000:ℚ) (798070584930,800995558082), powerIntervalFromScaled (99165895983801851/250000000000000000:ℚ) (2590380118105,2595448356441)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9023867264980,9028119920060), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10583379431804,10586145113078)⟩,⟨powerIntervalFromScaled (61995747622164967/500000000000000000:ℚ) (473805551421,475901003789), powerIntervalFromScaled (5617649399449683/15625000000000000:ℚ) (2243902634356,2248760165639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7346459206258,7356858315925), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9043033194385,9047206830290)⟩,⟨powerIntervalFromScaled (138942661761564967/500000000000000000:ℚ) (1540219016743,1544393950915), powerIntervalFromScaled (1029824936400351/1953125000000000:ℚ) (3925890128059,3931205383029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9624654982102,9626344171595), powerIntervalFromScaled (13740613181/12848736000:ℚ) (11567677869069,11575443597863)⟩,⟨powerIntervalFromScaled (12530823382914967/500000000000000000:ℚ) (45838037130,46196634803), powerIntervalFromScaled (2339459295723279/7812500000000000:ℚ) (1717911518020,1722295970072)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10583379431804,10586145113078), powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174)⟩,⟨powerIntervalFromScaled (16090621474135329/500000000000000000:ℚ) (66048380815,66529911982), powerIntervalFromScaled (159968403800479971/500000000000000000:ℚ) (1892270402077,1896834497828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9043033194385,9047206830290), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10927371196659,10931838013564)⟩,⟨powerIntervalFromScaled (83711195704635329/500000000000000000:ℚ) (734723495950,737504554291), powerIntervalFromScaled (236985715671429971/500000000000000000:ℚ) (3359922035718,3365229028591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13740613181/12848736000:ℚ) (11567677869069,11575443597863), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (110753481937229971/500000000000000000:ℚ) (1105917128726,1109446509311)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB7T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174), powerIntervalFromScaled (429003239/377904000:ℚ) (13168054297503,13184765181245)⟩,⟨powerIntervalFromScaled (2322692693882701/40000000000000000:ℚ) (156428205495,157372188310), powerIntervalFromScaled (55996097079994781/250000000000000000:ℚ) (1124032643225,1127593325290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10927371196659,10931838013564), powerIntervalFromScaled (371798021/342632960:ℚ) (11939526955504,11949284455341)⟩,⟨powerIntervalFromScaled (7264615597498701/40000000000000000:ℚ) (827462531640,830451764896), powerIntervalFromScaled (89628366413844781/250000000000000000:ℚ) (2234644561616,2239495449531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105), powerIntervalFromScaled (30827408551/25697472000:ℚ) (14843323680024,14870364846718)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4419705968009299/40000000000000000:ℚ) (400380756562,402249479065)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13168054297503,13184765181245), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14097532469857,14119860269564)⟩,⟨powerIntervalFromScaled (2338015759422877/62500000000000000:ℚ) (82290313138,82863889494), powerIntervalFromScaled (217561341517181357/1000000000000000000:ℚ) (1077258306736,1080737286853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11939526955504,11949284455341), powerIntervalFromScaled (4833374273/4282912000:ℚ) (13000183025607,13015911271896)⟩,⟨powerIntervalFromScaled (9237696994847877/62500000000000000:ℚ) (612420125062,614900231836), powerIntervalFromScaled (340414075717081357/1000000000000000000:ℚ) (2071775853670,2076500571220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30827408551/25697472000:ℚ) (14843323680024,14870364846718), powerIntervalFromScaled (15971401307/12848736000:ℚ) (16033460912576,16068380361038)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9840234812289623/62500000000000000:ℚ) (671640954494,674270817947)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14097532469857,14119860269564), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14575111008265,14600436604461)⟩,⟨powerIntervalFromScaled (72416200022144619/1000000000000000000:ℚ) (215980434294,217182385814), powerIntervalFromScaled (170032213083491453/1000000000000000000:ℚ) (751514377915,754334327272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (13000183025607,13015911271896), powerIntervalFromScaled (19705295113/17131648000:ℚ) (13548800498912,13567776659415)⟩,⟨powerIntervalFromScaled (175682194526744619/1000000000000000000:ℚ) (788271851637,791175055535), powerIntervalFromScaled (279767157508491453/1000000000000000000:ℚ) (1555479701283,1559673749185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15971401307/12848736000:ℚ) (16033460912576,16068380361038), powerIntervalFromScaled (65000999291/51394944000:ℚ) (16647123842483,16686267699785)⟩,⟨powerIntervalFromScaled (23560631188408547/1000000000000000000:ℚ) (41883469000,42216640845), powerIntervalFromScaled (136166909510255381/1000000000000000000:ℚ) (543283138260,545577824145)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14575111008265,14600436604461), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15061279131434,15089730982063)⟩,⟨powerIntervalFromScaled (17228019960300453/250000000000000000:ℚ) (200885040121,202024164703), powerIntervalFromScaled (17029575676840067/100000000000000000:ℚ) (753216588393,756040449825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19705295113/17131648000:ℚ) (13548800498912,13567776659415), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14109663933621,14132066965353)⟩,⟨powerIntervalFromScaled (41169620378050453/250000000000000000:ℚ) (717199556208,719939431825), powerIntervalFromScaled (27292680770370067/100000000000000000:ℚ) (1500236231304,1504360043212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65000999291/51394944000:ℚ) (16647123842483,16686267699785), powerIntervalFromScaled (33058196677/25697472000:ℚ) (17273231915431,17316794038858)⟩,⟨powerIntervalFromScaled (3690552665339933/100000000000000000:ℚ) (80679809997,81244484539), powerIntervalFromScaled (38448556459574547/250000000000000000:ℚ) (649019905147,651593497181)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15061279131434,15089730982063), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15556058948081,15587767163476)⟩,⟨powerIntervalFromScaled (16789935615271923/250000000000000000:ℚ) (193466719328,194574372130), powerIntervalFromScaled (86161860897055341/500000000000000000:ℚ) (766355625270,769209496461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14109663933621,14132066965353), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14682812307049,14708824066803)⟩,⟨powerIntervalFromScaled (38763513032096923/250000000000000000:ℚ) (656801093493,659394168840), powerIntervalFromScaled (133742620787705341/500000000000000000:ℚ) (1456742173833,1460808619053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33058196677/25697472000:ℚ) (17273231915431,17316794038858), powerIntervalFromScaled (67231787417/51394944000:ℚ) (17911821181228,17959998146500)⟩,⟨powerIntervalFromScaled (24435778302794659/500000000000000000:ℚ) (121600284824,122378687778), powerIntervalFromScaled (42515838960328077/250000000000000000:ℚ) (751715463533,754535875323)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15556058948081,15587767163476), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16059472293218,16094568619164)⟩,⟨powerIntervalFromScaled (537431427960341/8000000000000000:ℚ) (193547463385,194655460936), powerIntervalFromScaled (11008362637783797/62500000000000000:ℚ) (791233722743,794143525379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14682812307049,14708824066803), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15268284001883,15298089209631)⟩,⟨powerIntervalFromScaled (1174614955586741/8000000000000000:ℚ) (606519765075,608984508604), powerIntervalFromScaled (16466154144233797/62500000000000000:ℚ) (1424817489200,1428840632786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67231787417/51394944000:ℚ) (17911821181228,17959998146500), powerIntervalFromScaled (100510561/75580800:ℚ) (18562927188345,18615918258266)⟩,⟨powerIntervalFromScaled (3715151319384953/62500000000000000:ℚ) (161869116770,162837876571), powerIntervalFromScaled (1479648283321259/8000000000000000:ℚ) (849790867484,852827902540)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245)⟩ ![
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16059472293218,16094568619164), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16314423289387,16351263581830)⟩,⟨powerIntervalFromScaled (94878093334141579/1000000000000000000:ℚ) (320489533602,322089091713), powerIntervalFromScaled (30686751238480481/200000000000000000:ℚ) (646798890059,649366896138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15268284001883,15298089209631), powerIntervalFromScaled (42013176373/34263296000:ℚ) (15565652931679,15597425018421)⟩,⟨powerIntervalFromScaled (170261949675041579/1000000000000000000:ℚ) (752998162790,755821522541), powerIntervalFromScaled (46510517065180481/200000000000000000:ℚ) (1187395626062,1191062506397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100510561/75580800:ℚ) (18562927188345,18615918258266), powerIntervalFromScaled (137809757023/102789888000:ℚ) (18893184945448,18948658622596)⟩,⟨powerIntervalFromScaled (19382346664059519/200000000000000000:ℚ) (330574000573,332208996497), powerIntervalFromScaled (164861410742458421/1000000000000000000:ℚ) (718363673969,721106304453)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16314423289387,16351263581830), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16571540735512,16610158536729)⟩,⟨powerIntervalFromScaled (24170092746721621/250000000000000000:ℚ) (329421753931,331052723612), powerIntervalFromScaled (156247913585407327/1000000000000000000:ℚ) (664201796053,666813277908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42013176373/34263296000:ℚ) (15565652931679,15597425018421), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15866116825830,15899903029222)⟩,⟨powerIntervalFromScaled (41926480434396621/250000000000000000:ℚ) (736541851546,739327148208), powerIntervalFromScaled (231124949356207327/1000000000000000000:ℚ) (1176762135429,1180411543247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137809757023/102789888000:ℚ) (18893184945448,18948658622596), powerIntervalFromScaled (69462575543/51394944000:ℚ) (19226584999038,19284592092997)⟩,⟨powerIntervalFromScaled (101628252020692673/1000000000000000000:ℚ) (354337756384,356054517137), powerIntervalFromScaled (42690746159978379/250000000000000000:ℚ) (756237365256,759068155407)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005)⟩ ![
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16571540735512,16610158536729), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16830827287217,16871256339336)⟩,⟨powerIntervalFromScaled (98937340840727539/1000000000000000000:ℚ) (340716055523,342386241031), powerIntervalFromScaled (31903138535270169/200000000000000000:ℚ) (684591835669,687253415369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15866116825830,15899903029222), powerIntervalFromScaled (8551354483/6852659200:ℚ) (16169680323517,16205528229299)⟩,⟨powerIntervalFromScaled (165510151844427539/1000000000000000000:ℚ) (722496904334,725249293970), powerIntervalFromScaled (46011616728910169/200000000000000000:ℚ) (1168835505144,1172471797712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69462575543/51394944000:ℚ) (19226584999038,19284592092997), powerIntervalFromScaled (140040545149/102789888000:ℚ) (19563131658292,19623723306091)⟩,⟨powerIntervalFromScaled (21197746735249831/200000000000000000:ℚ) (376765064918,378556865472), powerIntervalFromScaled (176309355834772461/1000000000000000000:ℚ) (792386037518,795298403042)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16830827287217,16871256339336), powerIntervalFromScaled (548302621/428291200:ℚ) (17092285584348,17134559828364)⟩,⟨powerIntervalFromScaled (101651178175354057/1000000000000000000:ℚ) (354454533110,356171689815), powerIntervalFromScaled (32647817649024007/200000000000000000:ℚ) (708060418223,710778570635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/6852659200:ℚ) (16169680323517,16205528229299), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16476348030268,16514305570173)⟩,⟨powerIntervalFromScaled (163676603994454057/1000000000000000000:ℚ) (710834424042,713559188091), powerIntervalFromScaled (45870756923024007/200000000000000000:ℚ) (1163611953515,1167239560737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140040545149/102789888000:ℚ) (19563131658292,19623723306091), powerIntervalFromScaled (35288984803/25697472000:ℚ) (19902829203767,19966056868072)⟩,⟨powerIntervalFromScaled (21998269772475993/200000000000000000:ℚ) (397729921398,399590112524), powerIntervalFromScaled (181498525795445943/1000000000000000000:ℚ) (826684831655,829672384354)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB7T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17092285584348,17134559828364), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17355918251176,17400071825979)⟩,⟨powerIntervalFromScaled (20964803983078153/200000000000000000:ℚ) (370732160730,372503971242), powerIntervalFromScaled (167420060153519427/1000000000000000000:ℚ) (734708550864,737489574342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16476348030268,16514305570173), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16786124518490,16826239968183)⟩,⟨powerIntervalFromScaled (32441441138998153/200000000000000000:ℚ) (701531485214,704234014076), powerIntervalFromScaled (229013815561519427/1000000000000000000:ℚ) (1161093158744,1164716565757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35288984803/25697472000:ℚ) (19902829203767,19966056868072), powerIntervalFromScaled (5690853331/4111595520:ℚ) (20245681887813,20311597355148)⟩,⟨powerIntervalFromScaled (113634301788380573/1000000000000000000:ℚ) (417119358047,419041370006), powerIntervalFromScaled (37265706600301847/200000000000000000:ℚ) (859018613237,862075153837)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17355918251176,17400071825979), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17621727896600,17667795138014)⟩,⟨powerIntervalFromScaled (108457966026165827/1000000000000000000:ℚ) (389656101608,391490149413), powerIntervalFromScaled (172060534599711781/1000000000000000000:ℚ) (764646410387,767496396312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16786124518490,16826239968183), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17099014327986,17141336305035)⟩,⟨powerIntervalFromScaled (161103849324065827/1000000000000000000:ℚ) (694571467988,697257244647), powerIntervalFromScaled (229039907868311781/1000000000000000000:ℚ) (1161286412876,1164910142430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5690853331/4111595520:ℚ) (20245681887813,20311597355148), powerIntervalFromScaled (71693363669/51394944000:ℚ) (20591693934980,20660349313969)⟩,⟨powerIntervalFromScaled (116915829063988219/1000000000000000000:ℚ) (434832348668,436809690851), powerIntervalFromScaled (190797451569334173/1000000000000000000:ℚ) (889281364780,892400873942)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17621727896600,17667795138014), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17889717114340,17937732554174)⟩,⟨powerIntervalFromScaled (112555080833019333/1000000000000000000:ℚ) (411344946326,413248686909), powerIntervalFromScaled (7086496212190877/40000000000000000:ℚ) (797992884155,800917685373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17099014327986,17141336305035), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17415021966469,17459599428339)⟩,⟨powerIntervalFromScaled (160368393416519333/1000000000000000000:ℚ) (689944358730,692618942385), powerIntervalFromScaled (9177350486646877/40000000000000000:ℚ) (1164204748860,1167833343446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71693363669/51394944000:ℚ) (20591693934980,20660349313969), powerIntervalFromScaled (144502121401/102789888000:ℚ) (20940869542420,21012317262049)⟩,⟨powerIntervalFromScaled (4793367941329123/40000000000000000:ℚ) (450778943652,452805201029), powerIntervalFromScaled (194903389954480667/1000000000000000000:ℚ) (917375682226,920552310044)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17889717114340,17937732554174), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18159888483137,18209886848244)⟩,⟨powerIntervalFromScaled (58558697135535811/500000000000000000:ℚ) (435927908398,437908637950), powerIntervalFromScaled (182727534637766567/1000000000000000000:ℚ) (834875091089,837880289322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17415021966469,17459599428339), powerIntervalFromScaled (1115394063/856582400:ℚ) (17734151910055,17781034152134)⟩,⟨powerIntervalFromScaled (80001331941035811/500000000000000000:ℚ) (687647012316,690316021974), powerIntervalFromScaled (230197049424866567/1000000000000000000:ℚ) (1169867039581,1173505043306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144502121401/102789888000:ℚ) (20940869542420,21012317262049), powerIntervalFromScaled (18202189433/12848736000:ℚ) (21293212880269,21367505688179)⟩,⟨powerIntervalFromScaled (122387708170233433/1000000000000000000:ℚ) (464879586491,466948413550), powerIntervalFromScaled (99322244861214189/500000000000000000:ℚ) (943212357786,946440412005)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB7T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18159888483137,18209886848244), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18432244566935,18484260778288)⟩,⟨powerIntervalFromScaled (1908545360446383/15625000000000000:ℚ) (463544003493,465608825355), powerIntervalFromScaled (94378877340690729/500000000000000000:ℚ) (875427892764,878518765079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17734151910055,17781034152134), powerIntervalFromScaled (44987560541/34263296000:ℚ) (18056408603746,18105645257400)⟩,⟨powerIntervalFromScaled (2500132111833883/15625000000000000:ℚ) (687683371632,690352469594), powerIntervalFromScaled (115665705994790729/500000000000000000:ℚ) (1178298068225,1181950008402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18202189433/12848736000:ℚ) (21293212880269,21367505688179), powerIntervalFromScaled (146732909527/102789888000:ℚ) (21648728092033,21725919052825)⟩,⟨powerIntervalFromScaled (62287342515909271/500000000000000000:ℚ) (477064576485,479169689150), powerIntervalFromScaled (6313091387035359/31250000000000000:ℚ) (966710035378,969983968526)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18432244566935,18484260778288), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18706787915074,18760857086847)⟩,⟨powerIntervalFromScaled (63822785935166711/500000000000000000:ℚ) (494341234591,496497023693), powerIntervalFromScaled (24406858530610141/125000000000000000:ℚ) (919793403465,922974887908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (18056408603746,18105645257400), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18381796461906,18433437492557)⟩,⟨powerIntervalFromScaled (80193765649666711/500000000000000000:ℚ) (690064640733,692739515920), powerIntervalFromScaled (29104808070472641/125000000000000000:ℚ) (1189528569735,1193198938176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (146732909527/102789888000:ℚ) (21648728092033,21725919052825), powerIntervalFromScaled (14784830359/10278988800:ℚ) (22007419294957,22087561788524)⟩,⟨powerIntervalFromScaled (15799185533114859/125000000000000000:ℚ) (487273651838,489408817771), powerIntervalFromScaled (102512449148683289/500000000000000000:ℚ) (987794927913,991109323496)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18706787915074,18760857086847), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18983521062464,19039678501126)⟩,⟨powerIntervalFromScaled (1043869799249259/7812500000000000:ℚ) (528475800974,530729166524), powerIntervalFromScaled (202220649825560879/1000000000000000000:ℚ) (968120506719,971397167246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18381796461906,18433437492557), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18710319868720,18764415573952)⟩,⟨powerIntervalFromScaled (2517837922207893/15625000000000000:ℚ) (694809409105,697495760134), powerIntervalFromScaled (234719795142360879/1000000000000000000:ℚ) (1203595243641,1207288477629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14784830359/10278988800:ℚ) (22007419294957,22087561788524), powerIntervalFromScaled (148963697653/102789888000:ℚ) (22369290580392,22452438300269)⟩,⟨powerIntervalFromScaled (127842488162739121/1000000000000000000:ℚ) (495455674268,497614701859), powerIntervalFromScaled (6489395175324839/31250000000000000:ℚ) (1006400588048,1009750145932)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18983521062464,19039678501126), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19262446529774,19320727733190)⟩,⟨powerIntervalFromScaled (4376815437267613/31250000000000000:ℚ) (566111344431,568468591173), powerIntervalFromScaled (41931369304789283/200000000000000000:ℚ) (1020564384506,1023940375326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18710319868720,18764415573952), powerIntervalFromScaled (11525738651/8565824000:ℚ) (19041983178646,19098584186340)⟩,⟨powerIntervalFromScaled (5071014021173863/31250000000000000:ℚ) (701943725664,704647243604), powerIntervalFromScaled (47395393179669283/200000000000000000:ℚ) (1220540738969,1224261201886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148963697653/102789888000:ℚ) (22369290580392,22452438300269), powerIntervalFromScaled (37519772929/25697472000:ℚ) (22734346014146,22820552965886)⟩,⟨powerIntervalFromScaled (25784021053770717/200000000000000000:ℚ) (501568401340,503745127639), powerIntervalFromScaled (6560138414907387/31250000000000000:ℚ) (1022467725812,1025847246900)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB7T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19262446529774,19320727733190), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19543566823598,19604007480145)⟩,⟨powerIntervalFromScaled (146975725519335063/1000000000000000000:ℚ) (607418241983,609885330304), powerIntervalFromScaled (108782589456756781/500000000000000000:ℚ) (1077286063963,1080765093425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (19041983178646,19098584186340), powerIntervalFromScaled (371798021/274106368:ℚ) (19376790716859,19435947983344)⟩,⟨powerIntervalFromScaled (163781675199435063/1000000000000000000:ℚ) (711501122288,714227473021), powerIntervalFromScaled (119805757013156781/500000000000000000:ℚ) (1240413612376,1244165573992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37519772929/25697472000:ℚ) (22734346014146,22820552965886), powerIntervalFromScaled (151194485779/102789888000:ℚ) (23102589636840,23191910136404)⟩,⟨powerIntervalFromScaled (64812384761843219/500000000000000000:ℚ) (505578336665,507766614470), powerIntervalFromScaled (211814540106564937/1000000000000000000:ℚ) (1035944068019,1039348438297)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19543566823598,19604007480145), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19826884436632,19889520424323)⟩,⟨powerIntervalFromScaled (154370075344249239/1000000000000000000:ℚ) (652572950759,655155455954), powerIntervalFromScaled (225947341870870689/1000000000000000000:ℚ) (1138451985215,1142037279372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19376790716859,19435947983344), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19714746779675,19776511587915)⟩,⟨powerIntervalFromScaled (165670958985049239/1000000000000000000:ℚ) (723522587926,726277394030), powerIntervalFromScaled (242624952544770689/1000000000000000000:ℚ) (1263268261055,1267055877446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151194485779/102789888000:ℚ) (23102589636840,23191910136404), powerIntervalFromScaled (76154939921/51394944000:ℚ) (23474025464244,23566514136414)⟩,⟨powerIntervalFromScaled (129954939453329311/1000000000000000000:ℚ) (507460651213,509654335501), powerIntervalFromScaled (213329295864850761/1000000000000000000:ℚ) (1046784255487,1050208429517)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19826884436632,19889520424323), powerIntervalFromScaled (35459738953/25697472000:ℚ) (20112401847843,20177269233456)⟩,⟨powerIntervalFromScaled (162242962678942177/1000000000000000000:ℚ) (701757407716,704460478672), powerIntervalFromScaled (14675312835370989/62500000000000000:ℚ) (1204233592817,1207927858776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19714746779675,19776511587915), powerIntervalFromScaled (47218348667/34263296000:ℚ) (20055855634978,20120279592776)⟩,⟨powerIntervalFromScaled (167941926746942177/1000000000000000000:ℚ) (738056495458,740845317561), powerIntervalFromScaled (15376173191352239/62500000000000000:ℚ) (1289164832277,1292992125382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76154939921/51394944000:ℚ) (23474025464244,23566514136414), powerIntervalFromScaled (30685054781/20557977600:ℚ) (23848657487615,23944369264425)⟩,⟨powerIntervalFromScaled (8119318587204011/62500000000000000:ℚ) (507199171552,509392105411), powerIntervalFromScaled (214467040417957823/1000000000000000000:ℚ) (1054949775124,1058388759047)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (35459738953/25697472000:ℚ) (20112401847843,20177269233456), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (34119236063851999/200000000000000000:ℚ) (755158484510,757986802058), powerIntervalFromScaled (122069907607962769/500000000000000000:ℚ) (1274806952336,1278612341517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (20055855634978,20120279592776), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (34119236063851999/200000000000000000:ℚ) (755158484510,757986802058), powerIntervalFromScaled (124897218251212769/500000000000000000:ℚ) (1318169111701,1322039948516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30685054781/20557977600:ℚ) (23848657487615,23944369264425), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24226489674022,24325479793212)⟩,⟨powerIntervalFromScaled (64742874380637231/500000000000000000:ℚ) (504786433100,506972433320), powerIntervalFromScaled (43045228583288001/200000000000000000:ℚ) (1060408924700,1063857758793)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB7T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T21Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T21Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T21Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T21Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T21Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T21Pack4Fast.wy smallRowParametersB7T21Pack4Fast.wz smallRowParametersB7T21Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB7T22Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)]⟩,(8140413273129/8000000000000:ℚ),(7839381273129/8000000000000:ℚ),(-61587/100000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (18788821/107072800:ℚ) (225112911365,229064717717)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36786370316629299/40000000000000000:ℚ) (8848408648842,8849975337982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (672942137492,681324446805)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35153446581137299/40000000000000000:ℚ) (8280547166276,8282808263982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35153446581137299/40000000000000000:ℚ) (8280547166276,8282808263982)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB7T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (225112911365,229064717717), powerIntervalFromScaled (1776981197/6424368000:ℚ) (607069313351,614921610760)⟩,⟨powerIntervalFromScaled (407806544071320029/500000000000000000:ℚ) (7424949235498,7428148921612), powerIntervalFromScaled (486131258048914671/500000000000000000:ℚ) (9597405370983,9597976075749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (672942137492,681324446805), powerIntervalFromScaled (232871063/642436800:ℚ) (1094564986631,1105729001258)⟩,⟨powerIntervalFromScaled (383266174546420029/500000000000000000:ℚ) (6781390144235,6785202624245), powerIntervalFromScaled (463739796742564671/500000000000000000:ℚ) (8958540247641,8959966055724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121), powerIntervalFromScaled (371798021/856582400:ℚ) (1621185388372,1634772417624)⟩,⟨powerIntervalFromScaled (356814003728120029/500000000000000000:ℚ) (6108680484758,6113038840865), powerIntervalFromScaled (447551399382714671/500000000000000000:ℚ) (8505395927728,8507388593325)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (607069313351,614921610760), powerIntervalFromScaled (1401204777/4282912000:ℚ) (875350851770,885185994983)⟩,⟨powerIntervalFromScaled (28279534763716259/31250000000000000:ℚ) (8642362667502,8644187592128), powerIntervalFromScaled (977660176504179289/1000000000000000000:ℚ) (9675339918119,9675802019127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1094564986631,1105729001258), powerIntervalFromScaled (2561581693/6424368000:ℚ) (1347341246936,1359786819732)⟩,⟨powerIntervalFromScaled (13398203593187817/15625000000000000:ℚ) (7988318464797,7990915209451), powerIntervalFromScaled (928910609176179289/1000000000000000000:ℚ) (8978739306543,8980139062802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1621185388372,1634772417624), powerIntervalFromScaled (4089778231/8565824000:ℚ) (1995578124059,2010385894027)⟩,⟨powerIntervalFromScaled (24763285079203759/31250000000000000:ℚ) (7118610168851,7122112057992), powerIntervalFromScaled (876248569002079289/1000000000000000000:ℚ) (8244955186587,8247257972302)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (875350851770,885185994983), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1197398458068,1209113186070)⟩,⟨powerIntervalFromScaled (916410763457478597/1000000000000000000:ℚ) (8802787517968,8804411987073), powerIntervalFromScaled (492619454135435033/500000000000000000:ℚ) (9785100985208,9785408594617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/6424368000:ℚ) (1347341246936,1359786819732), powerIntervalFromScaled (232871063/535364000:ℚ) (1628758398193,1642373785221)⟩,⟨powerIntervalFromScaled (873084703542378597/1000000000000000000:ℚ) (8201502481940,8203855861585), powerIntervalFromScaled (469019934377135033/500000000000000000:ℚ) (9107937709049,9109169283967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (1995578124059,2010385894027), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2412391542382,2428178478137)⟩,⟨powerIntervalFromScaled (794504234250778597/1000000000000000000:ℚ) (7145911050825,7149386769383), powerIntervalFromScaled (436608090520985033/500000000000000000:ℚ) (8203306758363,8205658043818)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1197398458068,1209113186070), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1574625138818,1588034210798)⟩,⟨powerIntervalFromScaled (228300993371023149/250000000000000000:ℚ) (8757825110793,8759506191249), powerIntervalFromScaled (978618773790892897/1000000000000000000:ℚ) (9689201478422,9689644167765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1628758398193,1642373785221), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1939269020263,1953915486174)⟩,⟨powerIntervalFromScaled (219153961486623149/250000000000000000:ℚ) (8250004078934,8252300964500), powerIntervalFromScaled (935482779778392897/1000000000000000000:ℚ) (9071690788234,9072969815759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2412391542382,2428178478137), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2872295969787,2888779384036)⟩,⟨powerIntervalFromScaled (195782364040073149/250000000000000000:ℚ) (6996952612739,7000569274280), powerIntervalFromScaled (857119465359492897/1000000000000000000:ℚ) (7983343960341,7985946286414)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1574625138818,1588034210798), powerIntervalFromScaled (1025428357/2141456000:ℚ) (2008295640720,2023138822238)⟩,⟨powerIntervalFromScaled (895549604334858733/1000000000000000000:ℚ) (8511598754738,8513583892363), powerIntervalFromScaled (958108855236315971/1000000000000000000:ℚ) (9393993833308,9394843669753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1939269020263,1953915486174), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2279295690769,2294808965368)⟩,⟨powerIntervalFromScaled (868382590021858733/1000000000000000000:ℚ) (8137057383309,8139485186024), powerIntervalFromScaled (921644467091815971/1000000000000000000:ℚ) (8876325080142,8877856244866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2872295969787,2888779384036), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3375917295714,3392775622263)⟩,⟨powerIntervalFromScaled (758585924332358733/1000000000000000000:ℚ) (6678938487466,6682840581099), powerIntervalFromScaled (828341772139415971/1000000000000000000:ℚ) (7594831046687,7597855219185)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (2008295640720,2023138822238), powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810)⟩,⟨powerIntervalFromScaled (808704791041270289/1000000000000000000:ℚ) (7333257513068,7336549603896), powerIntervalFromScaled (463430217964112769/500000000000000000:ℚ) (8949805169850,8951242223660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2279295690769,2294808965368), powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810)⟩,⟨powerIntervalFromScaled (808704791041270289/1000000000000000000:ℚ) (7333257513068,7336549603896), powerIntervalFromScaled (449880215461662769/500000000000000000:ℚ) (8570126021576,8572039807428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3375917295714,3392775622263), powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576)⟩,⟨powerIntervalFromScaled (662004263164670289/1000000000000000000:ℚ) (5474042351476,5478817508234), powerIntervalFromScaled (395049135214412769/500000000000000000:ℚ) (7088095322119,7091626283574)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T22Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810), powerIntervalFromScaled (51477517/75580800:ℚ) (4329017201949,4345675068711)⟩,⟨powerIntervalFromScaled (6931224931289/10000000000000:ℚ) (5853970673152,5858508355315), powerIntervalFromScaled (835117147756529711/1000000000000000000:ℚ) (7685750746143,7688678720293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810), powerIntervalFromScaled (698613189/1070728000:ℚ) (3942172397715,3959041339310)⟩,⟨powerIntervalFromScaled (731785866069/1000000000000:ℚ) (6337065156787,6341249640259), powerIntervalFromScaled (835117147756529711/1000000000000000000:ℚ) (7685750746143,7688678720293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5838842250275,5853271076703)⟩,⟨powerIntervalFromScaled (5423628923297/10000000000000:ℚ) (4091126880845,4096421457421), powerIntervalFromScaled (688400551775029711/1000000000000000000:ℚ) (5795803551395,5800379962372)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4329017201949,4345675068711), powerIntervalFromScaled (837540147/1070728000:ℚ) (5853986457722,5868382977870)⟩,⟨powerIntervalFromScaled (552970333094884029/1000000000000000000:ℚ) (4208537949321,4213811940298), powerIntervalFromScaled (187617721310301851/250000000000000000:ℚ) (6574822138494,6578812973713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (3942172397715,3959041339310), powerIntervalFromScaled (232871063/321218400:ℚ) (4960060139060,4976039178523)⟩,⟨powerIntervalFromScaled (642204713029584029/1000000000000000000:ℚ) (5236531973679,5241436371271), powerIntervalFromScaled (197288841416151851/250000000000000000:ℚ) (7075741642517,7079284319693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5838842250275,5853271076703), powerIntervalFromScaled (371798021/428291200:ℚ) (7346459206258,7356858315925)⟩,⟨powerIntervalFromScaled (404122799289384029/1000000000000000000:ℚ) (2661847069043,2666950103760), powerIntervalFromScaled (149872095102151851/250000000000000000:ℚ) (4735606353846,4740731326947)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB7T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5853986457722,5868382977870), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7630577579553,7640048923571)⟩,⟨powerIntervalFromScaled (209300557097514967/500000000000000000:ℚ) (2802301380758,2807464773848), powerIntervalFromScaled (2642647040197577/3906250000000000:ℚ) (5650238013193,5654907625884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (4960060139060,4976039178523), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6105524746596,6119358795626)⟩,⟨powerIntervalFromScaled (285335063494764967/500000000000000000:ℚ) (4406768395867,4411996942417), powerIntervalFromScaled (11967348033699683/15625000000000000:ℚ) (6773352121205,6777171713348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7346459206258,7356858315925), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9043033194385,9047206830290)⟩,⟨powerIntervalFromScaled (138942661761564967/500000000000000000:ℚ) (1540219016743,1544393950915), powerIntervalFromScaled (1029824936400351/1953125000000000:ℚ) (3925890128059,3931205383029)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7630577579553,7640048923571), powerIntervalFromScaled (159992501/171316480:ℚ) (8614995541393,8620888977929)⟩,⟨powerIntervalFromScaled (199258647486385329/500000000000000000:ℚ) (2608083234730,2613160355464), powerIntervalFromScaled (552180102346763723/1000000000000000000:ℚ) (4199755011576,4205030708114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6105524746596,6119358795626), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6726795642281,6739041093828)⟩,⟨powerIntervalFromScaled (293351041691435329/500000000000000000:ℚ) (4588784306825,4593959748194), powerIntervalFromScaled (704685385642463723/1000000000000000000:ℚ) (5997178836945,6001617623373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9043033194385,9047206830290), powerIntervalFromScaled (8551354483/8565824000:ℚ) (9963211813843,9963380257630)⟩,⟨powerIntervalFromScaled (132134083501335329/500000000000000000:ℚ) (1431218939585,1435250848240), powerIntervalFromScaled (410934540863563723/1000000000000000000:ℚ) (2727644027946,2732776640328)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (159992501/171316480:ℚ) (8614995541393,8620888977929), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9664369250885,9665882829291)⟩,⟨powerIntervalFromScaled (10847048445653889/31250000000000000:ℚ) (2131536093219,2136309185147), powerIntervalFromScaled (258387598321029971/500000000000000000:ℚ) (3812260863185,3817584523168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6726795642281,6739041093828), powerIntervalFromScaled (232871063/267682000:ℚ) (7380776569416,7391066248368)⟩,⟨powerIntervalFromScaled (2244481282629783/3906250000000000:ℚ) (4451025468850,4456242086855), powerIntervalFromScaled (352797593276629971/500000000000000000:ℚ) (6008493113146,6012923873896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/8565824000:ℚ) (9963211813843,9963380257630), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10927371196659,10931838013564)⟩,⟨powerIntervalFromScaled (1722734623700191/7812500000000000:ℚ) (1098653572372,1102170281965), powerIntervalFromScaled (190976784698529971/500000000000000000:ℚ) (2451256267531,2456248506239)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB7T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB7T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9664369250885,9665882829291), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10775608317484,10779318347345)⟩,⟨powerIntervalFromScaled (11944480029482701/40000000000000000:ℚ) (1710886505346,1715263198837), powerIntervalFromScaled (121203415058194781/250000000000000000:ℚ) (3472789540202,3478108510672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7380776569416,7391066248368), powerIntervalFromScaled (232871063/256974720:ℚ) (8067719135597,8075669171857)⟩,⟨powerIntervalFromScaled (22759076731434701/40000000000000000:ℚ) (4387680944615,4392914437693), powerIntervalFromScaled (178293232094919781/250000000000000000:ℚ) (6102990670423,6107353202524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10927371196659,10931838013564), powerIntervalFromScaled (371798021/342632960:ℚ) (11939526955504,11949284455341)⟩,⟨powerIntervalFromScaled (7264615597498701/40000000000000000:ℚ) (827462531640,830451764896), powerIntervalFromScaled (89628366413844781/250000000000000000:ℚ) (2234644561616,2239495449531)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10775608317484,10779318347345), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11950619133776,11960436880291)⟩,⟨powerIntervalFromScaled (15834411942379127/62500000000000000:ℚ) (1345672562139,1349583834775), powerIntervalFromScaled (456805939519081357/1000000000000000000:ℚ) (3183655692264,3188932930349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8067719135597,8075669171857), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8787866489242,8793076784335)⟩,⟨powerIntervalFromScaled (35630412542104127/62500000000000000:ℚ) (4400187383468,4405417649029), powerIntervalFromScaled (727594857707781357/1000000000000000000:ℚ) (6284117329652,6288343198820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11939526955504,11949284455341), powerIntervalFromScaled (4833374273/4282912000:ℚ) (13000183025607,13015911271896)⟩,⟨powerIntervalFromScaled (9237696994847877/62500000000000000:ℚ) (612420125062,614900231836), powerIntervalFromScaled (340414075717081357/1000000000000000000:ℚ) (2071775853670,2076500571220)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB7T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11950619133776,11960436880291), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13191446940577,13208295543950)⟩,⟨powerIntervalFromScaled (211630306073244619/1000000000000000000:ℚ) (1034628046875,1038030001777), powerIntervalFromScaled (43274494421730067/100000000000000000:ℚ) (2941690519758,2946903732790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8787866489242,8793076784335), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9541453926219,9543508589465)⟩,⟨powerIntervalFromScaled (578109001521744619/1000000000000000000:ℚ) (4490935285896,4496140601002), powerIntervalFromScaled (74902020867070067/100000000000000000:ℚ) (6556264327719,6560270731100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (13000183025607,13015911271896), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14109663933621,14132066965353)⟩,⟨powerIntervalFromScaled (119253163932944619/1000000000000000000:ℚ) (447589620836,449606161612), powerIntervalFromScaled (32778855503420067/100000000000000000:ℚ) (1960492186049,1965120111729)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13191446940577,13208295543950), powerIntervalFromScaled (9948580861/8565824000:ℚ) (13836702795313,13857424864496)⟩,⟨powerIntervalFromScaled (60048493089771923/250000000000000000:ℚ) (1244820848373,1248579732723), powerIntervalFromScaled (179653470439905341/500000000000000000:ℚ) (2241873211846,2246729291607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9541453926219,9543508589465), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9930859193233,9931175258960)⟩,⟨powerIntervalFromScaled (158204733228171923/250000000000000000:ℚ) (5125109872056,5130069572488), powerIntervalFromScaled (362153121157805341/500000000000000000:ℚ) (6242668298618,6246926115794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14109663933621,14132066965353), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14682812307049,14708824066803)⟩,⟨powerIntervalFromScaled (38763513032096923/250000000000000000:ℚ) (656801093493,659394168840), powerIntervalFromScaled (133742620787705341/500000000000000000:ℚ) (1456742173833,1460808619053)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (9948580861/8565824000:ℚ) (13836702795313,13857424864496), powerIntervalFromScaled (762384863/642436800:ℚ) (14498603216449,14523443623089)⟩,⟨powerIntervalFromScaled (1794331424820341/8000000000000000:ℚ) (1126284249610,1129848792475), powerIntervalFromScaled (21754338592583797/62500000000000000:ℚ) (2140188272707,2144968165640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9930859193233,9931175258960), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10327177188898,10328709431592)⟩,⟨powerIntervalFromScaled (5150118778017941/8000000000000000:ℚ) (5255126053372,5260020886192), powerIntervalFromScaled (46165861105583797/62500000000000000:ℚ) (6424134434790,6428249473810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14682812307049,14708824066803), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15268284001883,15298089209631)⟩,⟨powerIntervalFromScaled (1174614955586741/8000000000000000:ℚ) (606519765075,608984508604), powerIntervalFromScaled (16466154144233797/62500000000000000:ℚ) (1424817489200,1428840632786)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB7T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14498603216449,14523443623089), powerIntervalFromScaled (31145046457/25697472000:ℚ) (15177209250167,15206417414807)⟩,⟨powerIntervalFromScaled (209362710036441579/1000000000000000000:ℚ) (1018473455238,1021845561923), powerIntervalFromScaled (337829920879207327/1000000000000000000:ℚ) (2048841211114,2053546704634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10327177188898,10328709431592), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10731539951700,10735032076812)⟩,⟨powerIntervalFromScaled (656501243835941579/1000000000000000000:ℚ) (5407696456599,5412509243920), powerIntervalFromScaled (754972523634307327/1000000000000000000:ℚ) (6632514655229,6636456609421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15268284001883,15298089209631), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15866116825830,15899903029222)⟩,⟨powerIntervalFromScaled (140014148594941579/1000000000000000000:ℚ) (565851881588,568208424879), powerIntervalFromScaled (260861842335807327/1000000000000000000:ℚ) (1404349907662,1408344745810)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (31145046457/25697472000:ℚ) (15177209250167,15206417414807), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15872580872471,15906410698542)⟩,⟨powerIntervalFromScaled (195421904920127539/1000000000000000000:ℚ) (920943105684,924126896371), powerIntervalFromScaled (65720178390024007/200000000000000000:ℚ) (1967593764002,1972228134403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10731539951700,10735032076812), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11144288743487,11149854165542)⟩,⟨powerIntervalFromScaled (671077558220127539/1000000000000000000:ℚ) (5583987970192,5588698213463), powerIntervalFromScaled (154633564359364007/200000000000000000:ℚ) (6867315961333,6871051555822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15866116825830,15899903029222), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16476348030268,16514305570173)⟩,⟨powerIntervalFromScaled (134632417757027539/1000000000000000000:ℚ) (534362677611,536632541843), powerIntervalFromScaled (51942026876764007/200000000000000000:ℚ) (1395301663952,1399283851506)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15872580872471,15906410698542), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16584777029706,16623486839785)⟩,⟨powerIntervalFromScaled (36496503706958153/200000000000000000:ℚ) (833240242890,836241928263), powerIntervalFromScaled (320394272470211781/1000000000000000000:ℚ) (1896224243880,1900792134976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11144288743487,11149854165542), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11565448396090,11573202348201)⟩,⟨powerIntervalFromScaled (137502193538638153/200000000000000000:ℚ) (5784865760497,5789449360029), powerIntervalFromScaled (793223485368611781/1000000000000000000:ℚ) (7129089597432,7132581458877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16476348030268,16514305570173), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17099014327986,17141336305035)⟩,⟨powerIntervalFromScaled (26139514401958153/200000000000000000:ℚ) (511702488197,513908319026), powerIntervalFromScaled (260017556690511781/1000000000000000000:ℚ) (1397715081859,1401700651970)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16584777029706,16623486839785), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17313855676742,17357708150955)⟩,⟨powerIntervalFromScaled (170557521154919333/1000000000000000000:ℚ) (754908508624,757736252953), powerIntervalFromScaled (313221543101166567/1000000000000000000:ℚ) (1834531548029,1839038843055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11565448396090,11573202348201), powerIntervalFromScaled (232871063/214145600:ℚ) (11995043388464,12005102901019)⟩,⟨powerIntervalFromScaled (705818046148519333/1000000000000000000:ℚ) (6011265618715,6015694408112), powerIntervalFromScaled (815154406462766567/1000000000000000000:ℚ) (7418850160973,7422056044631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17099014327986,17141336305035), powerIntervalFromScaled (1115394063/856582400:ℚ) (17734151910055,17781034152134)⟩,⟨powerIntervalFromScaled (128224921037019333/1000000000000000000:ℚ) (497622297626,499787610881), powerIntervalFromScaled (261797813273166567/1000000000000000000:ℚ) (1411716817058,1415721892666)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB7T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17313855676742,17357708150955), powerIntervalFromScaled (2249576947/1713164800:ℚ) (18059873813018,18109135929483)⟩,⟨powerIntervalFromScaled (4989355873408391/31250000000000000:ℚ) (685492909610,688156682706), powerIntervalFromScaled (38386719658022641/125000000000000000:ℚ) (1782339111473,1786792798879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11995043388464,12005102901019), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12433097857556,12445581737499)⟩,⟨powerIntervalFromScaled (22687962723358391/31250000000000000:ℚ) (6264191898422,6268433175179), powerIntervalFromScaled (104871873261497641/125000000000000000:ℚ) (7737671869953,7740544209900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17734151910055,17781034152134), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18381796461906,18433437492557)⟩,⟨powerIntervalFromScaled (3975913488802141/31250000000000000:ℚ) (491987582407,494136519954), powerIntervalFromScaled (33133016741610141/125000000000000000:ℚ) (1437520627755,1441561124357)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (18059873813018,18109135929483), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18822887516600,18877830493790)⟩,⟨powerIntervalFromScaled (1170313554980509/7812500000000000:ℚ) (624545253597,627056673534), powerIntervalFromScaled (60404314293709283/200000000000000000:ℚ) (1739498749910,1743906783630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12433097857556,12445581737499), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12879635608668,12894664419352)⟩,⟨powerIntervalFromScaled (11689324101270393/15625000000000000:ℚ) (6544715082362,6548731136087), powerIntervalFromScaled (172939833402949283/200000000000000000:ℚ) (8086686170769,8089171630257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18381796461906,18433437492557), powerIntervalFromScaled (11525738651/8565824000:ℚ) (19041983178646,19098584186340)⟩,⟨powerIntervalFromScaled (1995699465351643/15625000000000000:ℚ) (494789334116,496946425803), powerIntervalFromScaled (53965861315949283/200000000000000000:ℚ) (1475428620221,1479519939334)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB7T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18822887516600,18877830493790), powerIntervalFromScaled (23145421407/17131648000:ℚ) (19210784986550,19268671410835)⟩,⟨powerIntervalFromScaled (180509332450335063/1000000000000000000:ℚ) (820111261254,823084566431), powerIntervalFromScaled (130760540115456781/500000000000000000:ℚ) (1409537420253,1413539473068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12879635608668,12894664419352), powerIntervalFromScaled (232871063/205579776:ℚ) (13106093065896,13122440096709)⟩,⟨powerIntervalFromScaled (795132463862935063/1000000000000000000:ℚ) (7154166836859,7157634611714), powerIntervalFromScaled (427923135512056781/500000000000000000:ℚ) (7966026308679,7968648030274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (19041983178646,19098584186340), powerIntervalFromScaled (371798021/274106368:ℚ) (19376790716859,19435947983344)⟩,⟨powerIntervalFromScaled (163781675199435063/1000000000000000000:ℚ) (711501122288,714227473021), powerIntervalFromScaled (119805757013156781/500000000000000000:ℚ) (1240413612376,1244165573992)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (23145421407/17131648000:ℚ) (19210784986550,19268671410835), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19602951976389,19663851217334)⟩,⟨powerIntervalFromScaled (176936996043149239/1000000000000000000:ℚ) (796510122426,799431640529), powerIntervalFromScaled (259225525575670689/1000000000000000000:ℚ) (1391499916867,1395476763760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13106093065896,13122440096709), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13334680125341,13352376166919)⟩,⟨powerIntervalFromScaled (808084501084649239/1000000000000000000:ℚ) (7325042194166,7328342483602), powerIntervalFromScaled (869694717641070689/1000000000000000000:ℚ) (8155024691272,8157431818736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19376790716859,19435947983344), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19714746779675,19776511587915)⟩,⟨powerIntervalFromScaled (165670958985049239/1000000000000000000:ℚ) (723522587926,726277394030), powerIntervalFromScaled (242624952544770689/1000000000000000000:ℚ) (1263268261055,1267055877446)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19602951976389,19663851217334), powerIntervalFromScaled (14147113619/10278988800:ℚ) (19999395250803,20063377192607)⟩,⟨powerIntervalFromScaled (173632166763842177/1000000000000000000:ℚ) (774870894586,777744039939), powerIntervalFromScaled (16074890711889739/62500000000000000:ℚ) (1375631520224,1379585912333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13334680125341,13352376166919), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13565399673719,13584475730821)⟩,⟨powerIntervalFromScaled (821522312942442177/1000000000000000000:ℚ) (7503665196721,7506784248207), powerIntervalFromScaled (55251589780939739/62500000000000000:ℚ) (8352070363697,8354247020379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19714746779675,19776511587915), powerIntervalFromScaled (47218348667/34263296000:ℚ) (20055855634978,20120279592776)⟩,⟨powerIntervalFromScaled (167941926746942177/1000000000000000000:ℚ) (738056495458,740845317561), powerIntervalFromScaled (15376173191352239/62500000000000000:ℚ) (1289164832277,1292992125382)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (14147113619/10278988800:ℚ) (19999395250803,20063377192607), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (34119236063851999/200000000000000000:ℚ) (755158484510,757986802058), powerIntervalFromScaled (127720237459962769/500000000000000000:ℚ) (1361919166653,1365853941378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13565399673719,13584475730821), powerIntervalFromScaled (232871063/200761500:ℚ) (13798254578791,13818741869136)⟩,⟨powerIntervalFromScaled (167089529898231999/200000000000000000:ℚ) (7690194518100,7693117750478), powerIntervalFromScaled (449420016314162769/500000000000000000:ℚ) (8557322387376,8559251831898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (20055855634978,20120279592776), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (34119236063851999/200000000000000000:ℚ) (755158484510,757986802058), powerIntervalFromScaled (124897218251212769/500000000000000000:ℚ) (1318169111701,1322039948516)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB7T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB7T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T22Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T22Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (33544415080445299/40000000000000000:ℚ) (7732760023168,7735637647848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (672942137492,681324446805)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35153446581137299/40000000000000000:ℚ) (8280547166276,8282808263982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35153446581137299/40000000000000000:ℚ) (8280547166276,8282808263982)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB7T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2393673104810,2409423636867), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3183136299385,3199894911148)⟩,⟨powerIntervalFromScaled (278557879051920029/500000000000000000:ℚ) (4254706530422,4259971121112), powerIntervalFromScaled (377703248376664671/500000000000000000:ℚ) (6638084805877,6642022002149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (672942137492,681324446805), powerIntervalFromScaled (232871063/642436800:ℚ) (1094564986631,1105729001258)⟩,⟨powerIntervalFromScaled (383266174546420029/500000000000000000:ℚ) (6781390144235,6785202624245), powerIntervalFromScaled (463739796742564671/500000000000000000:ℚ) (8958540247641,8959966055724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (996710084689,1007308673121), powerIntervalFromScaled (371798021/856582400:ℚ) (1621185388372,1634772417624)⟩,⟨powerIntervalFromScaled (356814003728120029/500000000000000000:ℚ) (6108680484758,6113038840865), powerIntervalFromScaled (447551399382714671/500000000000000000:ℚ) (8505395927728,8507388593325)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3183136299385,3199894911148), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4095580945168,4112386103918)⟩,⟨powerIntervalFromScaled (1137158401455899/1953125000000000:ℚ) (4537722102742,4542913514323), powerIntervalFromScaled (377230181754685033/500000000000000000:ℚ) (6625942853304,6629890412310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1094564986631,1105729001258), powerIntervalFromScaled (232871063/535364000:ℚ) (1628758398193,1642373785221)⟩,⟨powerIntervalFromScaled (25913322919222509/31250000000000000:ℚ) (7606681714686,7609693437258), powerIntervalFromScaled (481658747392385033/500000000000000000:ℚ) (9468690700096,9469438765983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1621185388372,1634772417624), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2412391542382,2428178478137)⟩,⟨powerIntervalFromScaled (23457683253860009/31250000000000000:ℚ) (6577061677634,6581050628977), powerIntervalFromScaled (455327727305335033/500000000000000000:ℚ) (8722144164447,8723869932799)⟩⟩])

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4095580945168,4112386103918), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4598740220966,4615156211748)⟩,⟨powerIntervalFromScaled (152622943347273149/250000000000000000:ℚ) (4863117403908,4868193196111), powerIntervalFromScaled (688800525080892897/1000000000000000000:ℚ) (5800723506209,5805296673948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1628758398193,1642373785221), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1939269020263,1953915486174)⟩,⟨powerIntervalFromScaled (219153961486623149/250000000000000000:ℚ) (8250004078934,8252300964500), powerIntervalFromScaled (935482779778392897/1000000000000000000:ℚ) (9071690788234,9072969815759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2412391542382,2428178478137), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2872295969787,2888779384036)⟩,⟨powerIntervalFromScaled (195782364040073149/250000000000000000:ℚ) (6996952612739,7000569274280), powerIntervalFromScaled (857119465359492897/1000000000000000000:ℚ) (7983343960341,7985946286414)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4598740220966,4615156211748), powerIntervalFromScaled (157715779/214145600:ℚ) (5133598010907,5149323753758)⟩,⟨powerIntervalFromScaled (582931111182858733/1000000000000000000:ℚ) (4545762517046,4550951468807), powerIntervalFromScaled (655697347021515971/1000000000000000000:ℚ) (5398025843472,5402844017884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1939269020263,1953915486174), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2279295690769,2294808965368)⟩,⟨powerIntervalFromScaled (868382590021858733/1000000000000000000:ℚ) (8137057383309,8139485186024), powerIntervalFromScaled (921644467091815971/1000000000000000000:ℚ) (8876325080142,8877856244866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2872295969787,2888779384036), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3375917295714,3392775622263)⟩,⟨powerIntervalFromScaled (758585924332358733/1000000000000000000:ℚ) (6678938487466,6682840581099), powerIntervalFromScaled (828341772139415971/1000000000000000000:ℚ) (7594831046687,7597855219185)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5133598010907,5149323753758), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (484024445127270289/1000000000000000000:ℚ) (3464534188922,3469852465397), powerIntervalFromScaled (307165099454762769/500000000000000000:ℚ) (4907849123217,4912906509992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2279295690769,2294808965368), powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810)⟩,⟨powerIntervalFromScaled (808704791041270289/1000000000000000000:ℚ) (7333257513068,7336549603896), powerIntervalFromScaled (449880215461662769/500000000000000000:ℚ) (8570126021576,8572039807428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3375917295714,3392775622263), powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576)⟩,⟨powerIntervalFromScaled (662004263164670289/1000000000000000000:ℚ) (5474042351476,5478817508234), powerIntervalFromScaled (395049135214412769/500000000000000000:ℚ) (7088095322119,7091626283574)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T22Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7595635667405,7605223756913)⟩,⟨powerIntervalFromScaled (3671676243087/10000000000000:ℚ) (2313881171008,2318787143933), powerIntervalFromScaled (510107749437029711/1000000000000000000:ℚ) (3740622765485,3745949214637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3049461213212,3066119398810), powerIntervalFromScaled (698613189/1070728000:ℚ) (3942172397715,3959041339310)⟩,⟨powerIntervalFromScaled (731785866069/1000000000000:ℚ) (6337065156787,6341249640259), powerIntervalFromScaled (835117147756529711/1000000000000000000:ℚ) (7685750746143,7688678720293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5838842250275,5853271076703)⟩,⟨powerIntervalFromScaled (5423628923297/10000000000000:ℚ) (4091126880845,4096421457421), powerIntervalFromScaled (688400551775029711/1000000000000000000:ℚ) (5795803551395,5800379962372)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7595635667405,7605223756913), powerIntervalFromScaled (510724979/535364000:ℚ) (9023867264980,9028119920060)⟩,⟨powerIntervalFromScaled (236996638875884029/1000000000000000000:ℚ) (1220688760222,1224409459478), powerIntervalFromScaled (105952259673901851/250000000000000000:ℚ) (2853377641478,2858560429394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (3942172397715,3959041339310), powerIntervalFromScaled (232871063/321218400:ℚ) (4960060139060,4976039178523)⟩,⟨powerIntervalFromScaled (642204713029584029/1000000000000000000:ℚ) (5236531973679,5241436371271), powerIntervalFromScaled (197288841416151851/250000000000000000:ℚ) (7075741642517,7079284319693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5838842250275,5853271076703), powerIntervalFromScaled (371798021/428291200:ℚ) (7346459206258,7356858315925)⟩,⟨powerIntervalFromScaled (404122799289384029/1000000000000000000:ℚ) (2661847069043,2666950103760), powerIntervalFromScaled (149872095102151851/250000000000000000:ℚ) (4735606353846,4740731326947)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB7T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9023867264980,9028119920060), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10583379431804,10586145113078)⟩,⟨powerIntervalFromScaled (61995747622164967/500000000000000000:ℚ) (473805551421,475901003789), powerIntervalFromScaled (5617649399449683/15625000000000000:ℚ) (2243902634356,2248760165639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (4960060139060,4976039178523), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6105524746596,6119358795626)⟩,⟨powerIntervalFromScaled (285335063494764967/500000000000000000:ℚ) (4406768395867,4411996942417), powerIntervalFromScaled (11967348033699683/15625000000000000:ℚ) (6773352121205,6777171713348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7346459206258,7356858315925), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9043033194385,9047206830290)⟩,⟨powerIntervalFromScaled (138942661761564967/500000000000000000:ℚ) (1540219016743,1544393950915), powerIntervalFromScaled (1029824936400351/1953125000000000:ℚ) (3925890128059,3931205383029)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10583379431804,10586145113078), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11411167935072,11418111793066)⟩,⟨powerIntervalFromScaled (59397506729535329/500000000000000000:ℚ) (445079856837,447088728178), powerIntervalFromScaled (256899917121663723/1000000000000000000:ℚ) (1373301172846,1377252245102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6105524746596,6119358795626), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6726795642281,6739041093828)⟩,⟨powerIntervalFromScaled (293351041691435329/500000000000000000:ℚ) (4588784306825,4593959748194), powerIntervalFromScaled (704685385642463723/1000000000000000000:ℚ) (5997178836945,6001617623373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9043033194385,9047206830290), powerIntervalFromScaled (8551354483/8565824000:ℚ) (9963211813843,9963380257630)⟩,⟨powerIntervalFromScaled (132134083501335329/500000000000000000:ℚ) (1431218939585,1435250848240), powerIntervalFromScaled (410934540863563723/1000000000000000000:ℚ) (2727644027946,2732776640328)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11411167935072,11418111793066), powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174)⟩,⟨powerIntervalFromScaled (1332326302697257/15625000000000000:ℚ) (274199929507,275630667692), powerIntervalFromScaled (118578978637079971/500000000000000000:ℚ) (1221902747928,1225625384526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6726795642281,6739041093828), powerIntervalFromScaled (232871063/267682000:ℚ) (7380776569416,7391066248368)⟩,⟨powerIntervalFromScaled (2244481282629783/3906250000000000:ℚ) (4451025468850,4456242086855), powerIntervalFromScaled (352797593276629971/500000000000000000:ℚ) (6008493113146,6012923873896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/8565824000:ℚ) (9963211813843,9963380257630), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10927371196659,10931838013564)⟩,⟨powerIntervalFromScaled (1722734623700191/7812500000000000:ℚ) (1098653572372,1102170281965), powerIntervalFromScaled (190976784698529971/500000000000000000:ℚ) (2451256267531,2456248506239)⟩⟩]))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB7T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB7T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174), powerIntervalFromScaled (429003239/377904000:ℚ) (13168054297503,13184765181245)⟩,⟨powerIntervalFromScaled (2322692693882701/40000000000000000:ℚ) (156428205495,157372188310), powerIntervalFromScaled (55996097079994781/250000000000000000:ℚ) (1124032643225,1127593325290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7380776569416,7391066248368), powerIntervalFromScaled (232871063/256974720:ℚ) (8067719135597,8075669171857)⟩,⟨powerIntervalFromScaled (22759076731434701/40000000000000000:ℚ) (4387680944615,4392914437693), powerIntervalFromScaled (178293232094919781/250000000000000000:ℚ) (6102990670423,6107353202524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10927371196659,10931838013564), powerIntervalFromScaled (371798021/342632960:ℚ) (11939526955504,11949284455341)⟩,⟨powerIntervalFromScaled (7264615597498701/40000000000000000:ℚ) (827462531640,830451764896), powerIntervalFromScaled (89628366413844781/250000000000000000:ℚ) (2234644561616,2239495449531)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13168054297503,13184765181245), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14097532469857,14119860269564)⟩,⟨powerIntervalFromScaled (2338015759422877/62500000000000000:ℚ) (82290313138,82863889494), powerIntervalFromScaled (217561341517181357/1000000000000000000:ℚ) (1077258306736,1080737286853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8067719135597,8075669171857), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8787866489242,8793076784335)⟩,⟨powerIntervalFromScaled (35630412542104127/62500000000000000:ℚ) (4400187383468,4405417649029), powerIntervalFromScaled (727594857707781357/1000000000000000000:ℚ) (6284117329652,6288343198820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11939526955504,11949284455341), powerIntervalFromScaled (4833374273/4282912000:ℚ) (13000183025607,13015911271896)⟩,⟨powerIntervalFromScaled (9237696994847877/62500000000000000:ℚ) (612420125062,614900231836), powerIntervalFromScaled (340414075717081357/1000000000000000000:ℚ) (2071775853670,2076500571220)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14097532469857,14119860269564), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14575111008265,14600436604461)⟩,⟨powerIntervalFromScaled (72416200022144619/1000000000000000000:ℚ) (215980434294,217182385814), powerIntervalFromScaled (170032213083491453/1000000000000000000:ℚ) (751514377915,754334327272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8787866489242,8793076784335), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9160465782848,9164151219095)⟩,⟨powerIntervalFromScaled (616044738558744619/1000000000000000000:ℚ) (4927871491730,4932920448669), powerIntervalFromScaled (700998811144991453/1000000000000000000:ℚ) (5951401559344,5955872501776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (13000183025607,13015911271896), powerIntervalFromScaled (19705295113/17131648000:ℚ) (13548800498912,13567776659415)⟩,⟨powerIntervalFromScaled (175682194526744619/1000000000000000000:ℚ) (788271851637,791175055535), powerIntervalFromScaled (279767157508491453/1000000000000000000:ℚ) (1555479701283,1559673749185)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14575111008265,14600436604461), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15061279131434,15089730982063)⟩,⟨powerIntervalFromScaled (17228019960300453/250000000000000000:ℚ) (200885040121,202024164703), powerIntervalFromScaled (17029575676840067/100000000000000000:ℚ) (753216588393,756040449825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9160465782848,9164151219095), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9541453926219,9543508589465)⟩,⟨powerIntervalFromScaled (155883579775250453/250000000000000000:ℚ) (5015635486585,5020646111033), powerIntervalFromScaled (71176027931010067/100000000000000000:ℚ) (6085339100265,6089714538750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19705295113/17131648000:ℚ) (13548800498912,13567776659415), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14109663933621,14132066965353)⟩,⟨powerIntervalFromScaled (41169620378050453/250000000000000000:ℚ) (717199556208,719939431825), powerIntervalFromScaled (27292680770370067/100000000000000000:ℚ) (1500236231304,1504360043212)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15061279131434,15089730982063), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15556058948081,15587767163476)⟩,⟨powerIntervalFromScaled (16789935615271923/250000000000000000:ℚ) (193466719328,194574372130), powerIntervalFromScaled (86161860897055341/500000000000000000:ℚ) (766355625270,769209496461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9541453926219,9543508589465), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9930859193233,9931175258960)⟩,⟨powerIntervalFromScaled (158204733228171923/250000000000000000:ℚ) (5125109872056,5130069572488), powerIntervalFromScaled (362153121157805341/500000000000000000:ℚ) (6242668298618,6246926115794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14109663933621,14132066965353), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14682812307049,14708824066803)⟩,⟨powerIntervalFromScaled (38763513032096923/250000000000000000:ℚ) (656801093493,659394168840), powerIntervalFromScaled (133742620787705341/500000000000000000:ℚ) (1456742173833,1460808619053)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15556058948081,15587767163476), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16059472293218,16094568619164)⟩,⟨powerIntervalFromScaled (537431427960341/8000000000000000:ℚ) (193547463385,194655460936), powerIntervalFromScaled (11008362637783797/62500000000000000:ℚ) (791233722743,794143525379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9930859193233,9931175258960), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10327177188898,10328709431592)⟩,⟨powerIntervalFromScaled (5150118778017941/8000000000000000:ℚ) (5255126053372,5260020886192), powerIntervalFromScaled (46165861105583797/62500000000000000:ℚ) (6424134434790,6428249473810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14682812307049,14708824066803), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15268284001883,15298089209631)⟩,⟨powerIntervalFromScaled (1174614955586741/8000000000000000:ℚ) (606519765075,608984508604), powerIntervalFromScaled (16466154144233797/62500000000000000:ℚ) (1424817489200,1428840632786)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16059472293218,16094568619164), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16571540735512,16610158536729)⟩,⟨powerIntervalFromScaled (68988597844241579/1000000000000000000:ℚ) (201210971723,202351469811), powerIntervalFromScaled (181743013202307327/1000000000000000000:ℚ) (828312094216,831303162107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10327177188898,10328709431592), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10731539951700,10735032076812)⟩,⟨powerIntervalFromScaled (656501243835941579/1000000000000000000:ℚ) (5407696456599,5412509243920), powerIntervalFromScaled (754972523634307327/1000000000000000000:ℚ) (6632514655229,6636456609421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15268284001883,15298089209631), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15866116825830,15899903029222)⟩,⟨powerIntervalFromScaled (140014148594941579/1000000000000000000:ℚ) (565851881588,568208424879), powerIntervalFromScaled (260861842335807327/1000000000000000000:ℚ) (1404349907662,1408344745810)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16571540735512,16610158536729), powerIntervalFromScaled (548302621/428291200:ℚ) (17092285584348,17134559828364)⟩,⟨powerIntervalFromScaled (72606991937927539/1000000000000000000:ℚ) (216812201159,218017568907), powerIntervalFromScaled (37833548683124007/200000000000000000:ℚ) (878206993190,881303635580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10731539951700,10735032076812), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11144288743487,11149854165542)⟩,⟨powerIntervalFromScaled (671077558220127539/1000000000000000000:ℚ) (5583987970192,5588698213463), powerIntervalFromScaled (154633564359364007/200000000000000000:ℚ) (6867315961333,6871051555822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15866116825830,15899903029222), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16476348030268,16514305570173)⟩,⟨powerIntervalFromScaled (134632417757027539/1000000000000000000:ℚ) (534362677611,536632541843), powerIntervalFromScaled (51942026876764007/200000000000000000:ℚ) (1395301663952,1399283851506)⟩⟩])

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB7T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17092285584348,17134559828364), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17355918251176,17400071825979)⟩,⟨powerIntervalFromScaled (20964803983078153/200000000000000000:ℚ) (370732160730,372503971242), powerIntervalFromScaled (167420060153519427/1000000000000000000:ℚ) (734708550864,737489574342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11144288743487,11149854165542), powerIntervalFromScaled (9081971457/8565824000:ℚ) (11353815674111,11360460844233)⟩,⟨powerIntervalFromScaled (141757023617998153/200000000000000000:ℚ) (6048216168408,6052618508401), powerIntervalFromScaled (762219744239619427/1000000000000000000:ℚ) (6725727541675,6729588989112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16476348030268,16514305570173), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16786124518490,16826239968183)⟩,⟨powerIntervalFromScaled (32441441138998153/200000000000000000:ℚ) (701531485214,704234014076), powerIntervalFromScaled (229013815561519427/1000000000000000000:ℚ) (1161093158744,1164716565757)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17355918251176,17400071825979), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17621727896600,17667795138014)⟩,⟨powerIntervalFromScaled (108457966026165827/1000000000000000000:ℚ) (389656101608,391490149413), powerIntervalFromScaled (172060534599711781/1000000000000000000:ℚ) (764646410387,767496396312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9081971457/8565824000:ℚ) (11353815674111,11360460844233), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11565448396090,11573202348201)⟩,⟨powerIntervalFromScaled (717917245007465827/1000000000000000000:ℚ) (6162390533016,6166709092462), powerIntervalFromScaled (772270792306211781/1000000000000000000:ℚ) (6855679970526,6859426068205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16786124518490,16826239968183), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17099014327986,17141336305035)⟩,⟨powerIntervalFromScaled (161103849324065827/1000000000000000000:ℚ) (694571467988,697257244647), powerIntervalFromScaled (229039907868311781/1000000000000000000:ℚ) (1161286412876,1164910142430)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17621727896600,17667795138014), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17889717114340,17937732554174)⟩,⟨powerIntervalFromScaled (112555080833019333/1000000000000000000:ℚ) (411344946326,413248686909), powerIntervalFromScaled (7086496212190877/40000000000000000:ℚ) (797992884155,800917685373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11565448396090,11573202348201), powerIntervalFromScaled (1630097441/1511616000:ℚ) (11779189958354,11788081950376)⟩,⟨powerIntervalFromScaled (727520141212819333/1000000000000000000:ℚ) (6283174658088,6287401258250), powerIntervalFromScaled (31311614214230877/40000000000000000:ℚ) (6992527132703,6996147911941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17099014327986,17141336305035), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17415021966469,17459599428339)⟩,⟨powerIntervalFromScaled (160368393416519333/1000000000000000000:ℚ) (689944358730,692618942385), powerIntervalFromScaled (9177350486646877/40000000000000000:ℚ) (1164204748860,1167833343446)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17889717114340,17937732554174), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18159888483137,18209886848244)⟩,⟨powerIntervalFromScaled (58558697135535811/500000000000000000:ℚ) (435927908398,437908637950), powerIntervalFromScaled (182727534637766567/1000000000000000000:ℚ) (834875091089,837880289322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1511616000:ℚ) (11779189958354,11788081950376), powerIntervalFromScaled (232871063/214145600:ℚ) (11995043388464,12005102901019)⟩,⟨powerIntervalFromScaled (368797894496785811/500000000000000000:ℚ) (6410697170368,6414823038571), powerIntervalFromScaled (793780250236366567/1000000000000000000:ℚ) (7136400652980,7139885505335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17415021966469,17459599428339), powerIntervalFromScaled (1115394063/856582400:ℚ) (17734151910055,17781034152134)⟩,⟨powerIntervalFromScaled (80001331941035811/500000000000000000:ℚ) (687647012316,690316021974), powerIntervalFromScaled (230197049424866567/1000000000000000000:ℚ) (1169867039581,1173505043306)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB7T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18159888483137,18209886848244), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18432244566935,18484260778288)⟩,⟨powerIntervalFromScaled (1908545360446383/15625000000000000:ℚ) (463544003493,465608825355), powerIntervalFromScaled (94378877340690729/500000000000000000:ℚ) (875427892764,878518765079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (11995043388464,12005102901019), powerIntervalFromScaled (28177398623/25697472000:ℚ) (12213011692934,12224268428074)⟩,⟨powerIntervalFromScaled (5844891703827879/7812500000000000:ℚ) (6545090753031,6549106493315), powerIntervalFromScaled (402621132074340729/500000000000000000:ℚ) (7287435874677,7290773523669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17734151910055,17781034152134), powerIntervalFromScaled (44987560541/34263296000:ℚ) (18056408603746,18105645257400)⟩,⟨powerIntervalFromScaled (2500132111833883/15625000000000000:ℚ) (687683371632,690352469594), powerIntervalFromScaled (115665705994790729/500000000000000000:ℚ) (1178298068225,1181950008402)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18432244566935,18484260778288), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18706787915074,18760857086847)⟩,⟨powerIntervalFromScaled (63822785935166711/500000000000000000:ℚ) (494341234591,496497023693), powerIntervalFromScaled (24406858530610141/125000000000000000:ℚ) (919793403465,922974887908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28177398623/25697472000:ℚ) (12213011692934,12224268428074), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12433097857556,12445581737499)⟩,⟨powerIntervalFromScaled (379586553402566711/500000000000000000:ℚ) (6686492065415,6690387629157), powerIntervalFromScaled (102147269455622641/125000000000000000:ℚ) (7445771780750,7448950253606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (18056408603746,18105645257400), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18381796461906,18433437492557)⟩,⟨powerIntervalFromScaled (80193765649666711/500000000000000000:ℚ) (690064640733,692739515920), powerIntervalFromScaled (29104808070472641/125000000000000000:ℚ) (1189528569735,1193198938176)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18706787915074,18760857086847), powerIntervalFromScaled (34528254701/25697472000:ℚ) (18983521062464,19039678501126)⟩,⟨powerIntervalFromScaled (1043869799249259/7812500000000000:ℚ) (528475800974,530729166524), powerIntervalFromScaled (202220649825560879/1000000000000000000:ℚ) (968120506719,971397167246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12433097857556,12445581737499), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12655304847710,12669046013601)⟩,⟨powerIntervalFromScaled (24083705720512661/31250000000000000:ℚ) (6835041659206,6838806315726), powerIntervalFromScaled (829589655577360879/1000000000000000000:ℚ) (7611550912477,7614557511890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18381796461906,18433437492557), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18710319868720,18764415573952)⟩,⟨powerIntervalFromScaled (2517837922207893/15625000000000000:ℚ) (694809409105,697495760134), powerIntervalFromScaled (234719795142360879/1000000000000000000:ℚ) (1203595243641,1207288477629)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (18983521062464,19039678501126), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19262446529774,19320727733190)⟩,⟨powerIntervalFromScaled (4376815437267613/31250000000000000:ℚ) (566111344431,568468591173), powerIntervalFromScaled (41931369304789283/200000000000000000:ℚ) (1020564384506,1023940375326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12655304847710,12669046013601), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12879635608668,12894664419352)⟩,⟨powerIntervalFromScaled (24458263293011363/31250000000000000:ℚ) (6990883891727,6994506198892), powerIntervalFromScaled (168495693599869283/200000000000000000:ℚ) (7784919286209,7787740562153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18710319868720,18764415573952), powerIntervalFromScaled (11525738651/8565824000:ℚ) (19041983178646,19098584186340)⟩,⟨powerIntervalFromScaled (5071014021173863/31250000000000000:ℚ) (701943725664,704647243604), powerIntervalFromScaled (47395393179669283/200000000000000000:ℚ) (1220540738969,1224261201886)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB7T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19262446529774,19320727733190), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19543566823598,19604007480145)⟩,⟨powerIntervalFromScaled (146975725519335063/1000000000000000000:ℚ) (607418241983,609885330304), powerIntervalFromScaled (108782589456756781/500000000000000000:ℚ) (1077286063963,1080765093425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12879635608668,12894664419352), powerIntervalFromScaled (232871063/205579776:ℚ) (13106093065896,13122440096709)⟩,⟨powerIntervalFromScaled (795132463862935063/1000000000000000000:ℚ) (7154166836859,7157634611714), powerIntervalFromScaled (427923135512056781/500000000000000000:ℚ) (7966026308679,7968648030274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (19041983178646,19098584186340), powerIntervalFromScaled (371798021/274106368:ℚ) (19376790716859,19435947983344)⟩,⟨powerIntervalFromScaled (163781675199435063/1000000000000000000:ℚ) (711501122288,714227473021), powerIntervalFromScaled (119805757013156781/500000000000000000:ℚ) (1240413612376,1244165573992)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19543566823598,19604007480145), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19826884436632,19889520424323)⟩,⟨powerIntervalFromScaled (154370075344249239/1000000000000000000:ℚ) (652572950759,655155455954), powerIntervalFromScaled (225947341870870689/1000000000000000000:ℚ) (1138451985215,1142037279372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13106093065896,13122440096709), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13334680125341,13352376166919)⟩,⟨powerIntervalFromScaled (808084501084649239/1000000000000000000:ℚ) (7325042194166,7328342483602), powerIntervalFromScaled (869694717641070689/1000000000000000000:ℚ) (8155024691272,8157431818736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19376790716859,19435947983344), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19714746779675,19776511587915)⟩,⟨powerIntervalFromScaled (165670958985049239/1000000000000000000:ℚ) (723522587926,726277394030), powerIntervalFromScaled (242624952544770689/1000000000000000000:ℚ) (1263268261055,1267055877446)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096)⟩ ![
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19826884436632,19889520424323), powerIntervalFromScaled (35459738953/25697472000:ℚ) (20112401847843,20177269233456)⟩,⟨powerIntervalFromScaled (162242962678942177/1000000000000000000:ℚ) (701757407716,704460478672), powerIntervalFromScaled (14675312835370989/62500000000000000:ℚ) (1204233592817,1207927858776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13334680125341,13352376166919), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13565399673719,13584475730821)⟩,⟨powerIntervalFromScaled (821522312942442177/1000000000000000000:ℚ) (7503665196721,7506784248207), powerIntervalFromScaled (55251589780939739/62500000000000000:ℚ) (8352070363697,8354247020379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19714746779675,19776511587915), powerIntervalFromScaled (47218348667/34263296000:ℚ) (20055855634978,20120279592776)⟩,⟨powerIntervalFromScaled (167941926746942177/1000000000000000000:ℚ) (738056495458,740845317561), powerIntervalFromScaled (15376173191352239/62500000000000000:ℚ) (1289164832277,1292992125382)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9662512183355,9664033990096), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (35459738953/25697472000:ℚ) (20112401847843,20177269233456), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (34119236063851999/200000000000000000:ℚ) (755158484510,757986802058), powerIntervalFromScaled (122069907607962769/500000000000000000:ℚ) (1274806952336,1278612341517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13565399673719,13584475730821), powerIntervalFromScaled (232871063/200761500:ℚ) (13798254578791,13818741869136)⟩,⟨powerIntervalFromScaled (167089529898231999/200000000000000000:ℚ) (7690194518100,7693117750478), powerIntervalFromScaled (449420016314162769/500000000000000000:ℚ) (8557322387376,8559251831898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (20055855634978,20120279592776), powerIntervalFromScaled (371798021/267682000:ℚ) (20400121522630,20467256560855)⟩,⟨powerIntervalFromScaled (34119236063851999/200000000000000000:ℚ) (755158484510,757986802058), powerIntervalFromScaled (124897218251212769/500000000000000000:ℚ) (1318169111701,1322039948516)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB7T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T22Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T22Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T22Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T22Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T22Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T22Pack4Fast.wy smallRowParametersB7T22Pack4Fast.wz smallRowParametersB7T22Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB7T23Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(317/100:ℚ), (159/50:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)]⟩,(7100998273129/8000000000000:ℚ),(5732670273129/8000000000000:ℚ),(-203681/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (747574441/3212184000:ℚ) (416621603306,422739905129)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36786370316629299/40000000000000000:ℚ) (8848408648842,8849975337982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (232871063/803046000:ℚ) (672942137492,681324446805)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35516299658941299/40000000000000000:ℚ) (8405703038502,8407815794677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1390159061790,1402798819766)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (35153446581137299/40000000000000000:ℚ) (8280547166276,8282808263982)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB7T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (416621603306,422739905129), powerIntervalFromScaled (7463809213/25697472000:ℚ) (675293981669,683694644415)⟩,⟨powerIntervalFromScaled (404367892388570029/500000000000000000:ℚ) (7333668080230,7336959760977), powerIntervalFromScaled (14062875101240243/15625000000000000:ℚ) (8573793725662,8575703020867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (672942137492,681324446805), powerIntervalFromScaled (51477517/151161600:ℚ) (955309113787,965655369889)⟩,⟨powerIntervalFromScaled (390269856114870029/500000000000000000:ℚ) (6963177213903,6966825199236), powerIntervalFromScaled (6831187133287309/7812500000000000:ℚ) (8219447538159,8221780063805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1390159061790,1402798819766), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1797119654476,1811324934164)⟩,⟨powerIntervalFromScaled (347986377901120029/500000000000000000:ℚ) (5889170130228,5893683969445), powerIntervalFromScaled (12541722822358993/15625000000000000:ℚ) (7253457754671,7256828917616)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (675293981669,683694644415), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1002531809064,1013165235787)⟩,⟨powerIntervalFromScaled (838825616119236277/1000000000000000000:ℚ) (7735659507019,7738534012644), powerIntervalFromScaled (463622204533714671/500000000000000000:ℚ) (8955221948138,8956652029722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51477517/151161600:ℚ) (955309113787,965655369889), powerIntervalFromScaled (837540147/2141456000:ℚ) (1291832846618,1304017315042)⟩,⟨powerIntervalFromScaled (809740408193736277/1000000000000000000:ℚ) (7346980030157,7350258396718), powerIntervalFromScaled (449621447927814671/500000000000000000:ℚ) (8562925863009,8564848457961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1797119654476,1811324934164), powerIntervalFromScaled (649651937/1284873600:ℚ) (2261144532505,2276617762977)⟩,⟨powerIntervalFromScaled (712480363400236277/1000000000000000000:ℚ) (6094334800765,6098703671058), powerIntervalFromScaled (407530920893364671/500000000000000000:ℚ) (7417619523403,7420826656688)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB7T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1002531809064,1013165235787), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1192589188506,1204279097210)⟩,⟨powerIntervalFromScaled (6820592204814221/7812500000000000:ℚ) (8200831437006,8203185595374), powerIntervalFromScaled (229371477143342929/250000000000000000:ℚ) (8817878378748,8819483772747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/2141456000:ℚ) (1291832846618,1304017315042), powerIntervalFromScaled (10700133701/25697472000:ℚ) (1480837453636,1493868611365)⟩,⟨powerIntervalFromScaled (26377401587522509/31250000000000000:ℚ) (7806504948434,7809302756960), powerIntervalFromScaled (222138951204492929/250000000000000000:ℚ) (8414670383151,8416772406860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2261144532505,2276617762977), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2514901589325,2530876183921)⟩,⟨powerIntervalFromScaled (23136752923285009/31250000000000000:ℚ) (6446028136309,6450125444037), powerIntervalFromScaled (197906159057317929/250000000000000000:ℚ) (7108107750986,7111619667445)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1192589188506,1204279097210), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1400619576313,1413305843356)⟩,⟨powerIntervalFromScaled (437614056756970643/500000000000000000:ℚ) (8230932281471,8233251430940), powerIntervalFromScaled (919108188988679289/1000000000000000000:ℚ) (8840664321462,8842240842931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10700133701/25697472000:ℚ) (1480837453636,1493868611365), powerIntervalFromScaled (5674892819/12848736000:ℚ) (1683883423224,1697700392369)⟩,⟨powerIntervalFromScaled (423394329306320643/500000000000000000:ℚ) (7843170166665,7845927916032), powerIntervalFromScaled (890283362475679289/1000000000000000000:ℚ) (8438580347199,8440653687065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2514901589325,2530876183921), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2783327925830,2799704831963)⟩,⟨powerIntervalFromScaled (368294107326620643/500000000000000000:ℚ) (6397908461219,6402044598107), powerIntervalFromScaled (786876948906779289/1000000000000000000:ℚ) (7045918528434,7049489360021)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1400619576313,1413305843356), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1626863354709,1640471660825)⟩,⟨powerIntervalFromScaled (873274915981978597/1000000000000000000:ℚ) (8204112823181,8206463172865), powerIntervalFromScaled (916635709596964339/1000000000000000000:ℚ) (8805944213324,8807564695403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/12848736000:ℚ) (1683883423224,1697700392369), powerIntervalFromScaled (159992501/342632960:ℚ) (1901120594353,1915653518297)⟩,⟨powerIntervalFromScaled (845756730234778597/1000000000000000000:ℚ) (7829211507640,7831984537028), powerIntervalFromScaled (888309324905864339/1000000000000000000:ℚ) (8411260765359,8413366871460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2783327925830,2799704831963), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3066546929149,3083219425976)⟩,⟨powerIntervalFromScaled (729000139466878597/1000000000000000000:ℚ) (6301855579314,6306067655291), powerIntervalFromScaled (778364874645264339/1000000000000000000:ℚ) (6934852877013,6938526948194)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1626863354709,1640471660825), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1871547255355,1885989739568)⟩,⟨powerIntervalFromScaled (867192411498824383/1000000000000000000:ℚ) (8120770773082,8123217267498), powerIntervalFromScaled (455043828988485033/500000000000000000:ℚ) (8714200898468,8715936586528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159992501/342632960:ℚ) (1901120594353,1915653518297), powerIntervalFromScaled (1581136189/3212184000:ℚ) (2132691923753,2147862302458)⟩,⟨powerIntervalFromScaled (841005155209824383/1000000000000000000:ℚ) (7765039362930,7767882175328), powerIntervalFromScaled (441330967006285033/500000000000000000:ℚ) (8333258560284,8335457512485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3066546929149,3083219425976), powerIntervalFromScaled (649651937/1070728000:ℚ) (3364677467146,3381531395693)⟩,⟨powerIntervalFromScaled (717638245886324383/1000000000000000000:ℚ) (6158892384027,6163213556111), powerIntervalFromScaled (383059650266485033/500000000000000000:ℚ) (6776052680302,6779869884498)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB7T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB7T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1871547255355,1885989739568), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2134885970219,2150061814521)⟩,⟨powerIntervalFromScaled (214250303277948149/250000000000000000:ℚ) (7981735024933,7984339155280), powerIntervalFromScaled (899488739245011463/1000000000000000000:ℚ) (8566345898295,8568264310064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/3212184000:ℚ) (2132691923753,2147862302458), powerIntervalFromScaled (13298741449/25697472000:ℚ) (2378734150791,2394455147030)⟩,⟨powerIntervalFromScaled (208140469965223149/250000000000000000:ℚ) (7651421173267,7654385653799), powerIntervalFromScaled (873374272405211463/1000000000000000000:ℚ) (8205476424776,8207825191179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3364677467146,3381531395693), powerIntervalFromScaled (649651937/1027898880:ℚ) (3677834240273,3694748217403)⟩,⟨powerIntervalFromScaled (175633143205898149/250000000000000000:ℚ) (5970433285844,5974890921156), powerIntervalFromScaled (750175718065911463/1000000000000000000:ℚ) (6571044865393,6575038875515)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2134885970219,2150061814521), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2417083485566,2432879441396)⟩,⟨powerIntervalFromScaled (421363460055366077/500000000000000000:ℚ) (7788273316901,7791090952093), powerIntervalFromScaled (884870022575792897/1000000000000000000:ℚ) (8363729554451,8365892362055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/25697472000:ℚ) (2378734150791,2394455147030), powerIntervalFromScaled (2324732231/4282912000:ℚ) (2639378367793,2655555088118)⟩,⟨powerIntervalFromScaled (410229677719266077/500000000000000000:ℚ) (7489486379987,7492620044400), powerIntervalFromScaled (860485204518592897/1000000000000000000:ℚ) (8029180936468,8031731664030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3677834240273,3694748217403), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4006128092694,4022973710665)⟩,⟨powerIntervalFromScaled (341858746591916077/500000000000000000:ℚ) (5738296717967,5742910588274), powerIntervalFromScaled (730575195570392897/1000000000000000000:ℚ) (6321755550936,6325952066856)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2417083485566,2432879441396), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3038823870602,3055472924383)⟩,⟨powerIntervalFromScaled (792316194120358733/1000000000000000000:ℚ) (7117180735442,7120683990670), powerIntervalFromScaled (873863020561515971/1000000000000000000:ℚ) (8212185212613,8214526184656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/4282912000:ℚ) (2639378367793,2655555088118), powerIntervalFromScaled (762384863/1284873600:ℚ) (3204971800638,3221744339022)⟩,⟨powerIntervalFromScaled (775689052656458733/1000000000000000000:ℚ) (6900053905221,6903759796150), powerIntervalFromScaled (851633532338815971/1000000000000000000:ℚ) (7908810407663,7911495822706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4006128092694,4022973710665), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4708552760311,4724849259856)⟩,⟨powerIntervalFromScaled (625378560573058733/1000000000000000000:ℚ) (5037321445564,5042322254525), powerIntervalFromScaled (714958559848715971/1000000000000000000:ℚ) (6125325856749,6129671952146)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3038823870602,3055472924383), powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576)⟩,⟨powerIntervalFromScaled (662004263164670289/1000000000000000000:ℚ) (5474042351476,5478817508234), powerIntervalFromScaled (411903806470012769/500000000000000000:ℚ) (7534177498529,7537264972268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/1284873600:ℚ) (3204971800638,3221744339022), powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576)⟩,⟨powerIntervalFromScaled (662004263164670289/1000000000000000000:ℚ) (5474042351476,5478817508234), powerIntervalFromScaled (403596409968212769/500000000000000000:ℚ) (7313237574176,7316549620896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4708552760311,4724849259856), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (484024445127270289/1000000000000000000:ℚ) (3464534188922,3469852465397), powerIntervalFromScaled (328417361984562769/500000000000000000:ℚ) (5411709714513,5416520258870)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB7T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB7T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB7T23Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8443982108595,8450535750661)⟩,⟨powerIntervalFromScaled (2826364249339/10000000000000:ℚ) (1578839084448,1583061970119), powerIntervalFromScaled (182927472033351851/250000000000000000:ℚ) (6336104029775,6340289270211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4516627173027,4533124677576), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7884885179755,7893485021604)⟩,⟨powerIntervalFromScaled (845853744599/2500000000000:ℚ) (2053375113448,2058084436682), powerIntervalFromScaled (182927472033351851/250000000000000000:ℚ) (6336104029775,6340289270211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (649651937/642436800:ℚ) (10245312522514,10246456812809)⟩,⟨powerIntervalFromScaled (1030443187191/10000000000000:ℚ) (361573361247,363314550821), powerIntervalFromScaled (138354271448851851/250000000000000000:ℚ) (4213505896361,4218778910864)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8443982108595,8450535750661), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (266938269960929971/500000000000000000:ℚ) (3997951637733,4003259087559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7884885179755,7893485021604), powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (294893116402929971/500000000000000000:ℚ) (4624065248789,4629229174973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10245312522514,10246456812809), powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (176871749264979971/500000000000000000:ℚ) (2191345223816,2196164300039)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB7T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16845540032465,16886072419192)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12482536257905299/40000000000000000:ℚ) (1824630925798,1829128218949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12272661970013,12284249498174), powerIntervalFromScaled (453519761/377904000:ℚ) (14855796993003,14882918492964)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (307100574266181357/1000000000000000000:ℚ) (1782396909700,1786850657685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18104322827445,18153911834586)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (17553893919481299/40000000000000000:ℚ) (3002485921366,3007717841764)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16845540032465,16886072419192), powerIntervalFromScaled (34161655543/25697472000:ℚ) (18548861647582,18601747586549)⟩,⟨powerIntervalFromScaled (5674714565159933/100000000000000000:ℚ) (151260202262,152180396216), powerIntervalFromScaled (327714898186655381/1000000000000000000:ℚ) (1959848666865,1964476006709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (453519761/377904000:ℚ) (14855796993003,14882918492964), powerIntervalFromScaled (16069323811/12848736000:ℚ) (16247543791458,16283924800984)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14222715829460067/100000000000000000:ℚ) (578964456962,581356336439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18104322827445,18153911834586), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19649408807390,19710667380119)⟩,⟨powerIntervalFromScaled (18262542514959933/100000000000000000:ℚ) (834193651738,837197386302), powerIntervalFromScaled (438606877543655381/1000000000000000000:ℚ) (3000082810030,3005314025031)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (34161655543/25697472000:ℚ) (18548861647582,18601747586549), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20340956663415,20407623847697)⟩,⟨powerIntervalFromScaled (7696654234097453/62500000000000000:ℚ) (469095829560,471177263982), powerIntervalFromScaled (103706481490253077/250000000000000000:ℚ) (2765458997165,2770607565101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16069323811/12848736000:ℚ) (16247543791458,16283924800984), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17706710975788,17753393983023)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (37350734873403077/250000000000000000:ℚ) (622127622321,624632826194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19649408807390,19710667380119), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21262926994699,21336974180895)⟩,⟨powerIntervalFromScaled (14575073982897453/62500000000000000:ℚ) (1192236553115,1195911342068), powerIntervalFromScaled (126940239820203077/250000000000000000:ℚ) (3715509986077,3720836944956)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB7T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20340956663415,20407623847697), powerIntervalFromScaled (37128082913/25697472000:ℚ) (22222468973036,22304394081634)⟩,⟨powerIntervalFromScaled (37554769874935993/200000000000000000:ℚ) (868769858923,871846855458), powerIntervalFromScaled (500434956646258421/1000000000000000000:ℚ) (3637459473592,3642786441210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17706710975788,17753393983023), powerIntervalFromScaled (3473725537/2569747200:ℚ) (19233754422743,19291816291740)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (199177177656858421/1000000000000000000:ℚ) (946909562341,950144891039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21262926994699,21336974180895), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22945301859963,23033289108052)⟩,⟨powerIntervalFromScaled (55994176500615993/200000000000000000:ℚ) (1557134649138,1561330756755), powerIntervalFromScaled (573324459288058421/1000000000000000000:ℚ) (4436743086611,4441963624004)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (22222468973036,22304394081634), powerIntervalFromScaled (25246459837/17131648000:ℚ) (23196951802864,23287074554935)⟩,⟨powerIntervalFromScaled (314594537586288219/1000000000000000000:ℚ) (1846290807101,1850809881125), powerIntervalFromScaled (96775250596041847/200000000000000000:ℚ) (3462984760087,3468302903137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3473725537/2569747200:ℚ) (19233754422743,19291816291740), powerIntervalFromScaled (11795635769/8565824000:ℚ) (20022868219458,20087033836210)⟩,⟨powerIntervalFromScaled (15723082556988219/1000000000000000000:ℚ) (23197921518,23402454417), powerIntervalFromScaled (32774436221541847/200000000000000000:ℚ) (712075558790,714803275904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22945301859963,23033289108052), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23812439779901,23907838760432)⟩,⟨powerIntervalFromScaled (386877826278988219/1000000000000000000:ℚ) (2497558677821,2502577448517), powerIntervalFromScaled (109190534705981847/200000000000000000:ℚ) (4130743875408,4136032044058)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (25246459837/17131648000:ℚ) (23196951802864,23287074554935), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24194020590849,24292727903144)⟩,⟨powerIntervalFromScaled (347995934214633433/1000000000000000000:ℚ) (2139528258978,2144307634898), powerIntervalFromScaled (522944454063980667/1000000000000000000:ℚ) (3878926770633,3884246084380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11795635769/8565824000:ℚ) (20022868219458,20087033836210), powerIntervalFromScaled (9009139811/6424368000:ℚ) (20829115529309,20899666592854)⟩,⟨powerIntervalFromScaled (30587575874033433/1000000000000000000:ℚ) (61325282455,61779012002), powerIntervalFromScaled (183638323034980667/1000000000000000000:ℚ) (840961099862,843979334597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23812439779901,23907838760432), powerIntervalFromScaled (649651937/428291200:ℚ) (24696945467472,24800055838009)⟩,⟨powerIntervalFromScaled (409544731918333433/1000000000000000000:ℚ) (2714178266969,2719305014934), powerIntervalFromScaled (573677247550480667/1000000000000000000:ℚ) (4440731856945,4445951306420)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB7T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24194020590849,24292727903144), powerIntervalFromScaled (78705806881/51394944000:ℚ) (25213749928614,25321434466357)⟩,⟨powerIntervalFromScaled (47615341768314859/125000000000000000:ℚ) (2441598057387,2446584602958), powerIntervalFromScaled (17549077054322859/31250000000000000:ℚ) (4304496420298,4309750061285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9009139811/6424368000:ℚ) (20829115529309,20899666592854), powerIntervalFromScaled (36686211181/25697472000:ℚ) (21652549424702,21729771685068)⟩,⟨powerIntervalFromScaled (5554028499064859/125000000000000000:ℚ) (105807752040,106506500252), powerIntervalFromScaled (3162565431397367/15625000000000000:ℚ) (969404372809,972683513313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24696945467472,24800055838009), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25598868618943,25709993872713)⟩,⟨powerIntervalFromScaled (53901902726102359/125000000000000000:ℚ) (2926512223230,2931720483481), powerIntervalFromScaled (18763325199185359/31250000000000000:ℚ) (4746434789456,4751555777153)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (25213749928614,25321434466357), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26256213227851,26373273328996)⟩,⟨powerIntervalFromScaled (82673208018210717/200000000000000000:ℚ) (2751253146871,2756395809164), powerIntervalFromScaled (9371002320048357/15625000000000000:ℚ) (4738558129695,4743682019943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36686211181/25697472000:ℚ) (21652549424702,21729771685068), powerIntervalFromScaled (6222643853/4282912000:ℚ) (22493222189701,22577405397875)⟩,⟨powerIntervalFromScaled (11449197939970717/200000000000000000:ℚ) (153206558663,154135741567), powerIntervalFromScaled (6879917355343589/31250000000000000:ℚ) (1096087621695,1099599838472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25598868618943,25709993872713), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26518258247745,26637705669741)⟩,⟨powerIntervalFromScaled (90375581824790717/200000000000000000:ℚ) (3133607975105,3138874223273), powerIntervalFromScaled (19568355704924839/31250000000000000:ℚ) (5046841480102,5051837937425)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26256213227851,26373273328996), powerIntervalFromScaled (81672234251/51394944000:ℚ) (27321482760710,27448322362562)⟩,⟨powerIntervalFromScaled (445317298554429311/1000000000000000000:ℚ) (3067369818058,3072619739017), powerIntervalFromScaled (637455762722364937/1000000000000000000:ℚ) (5180060928243,5184993787651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6222643853/4282912000:ℚ) (22493222189701,22577405397875), powerIntervalFromScaled (7597103011/5139494400:ℚ) (23351185345395,23442623204764)⟩,⟨powerIntervalFromScaled (69018194739429311/1000000000000000000:ℚ) (201337085620,202478114958), powerIntervalFromScaled (236885846942564937/1000000000000000000:ℚ) (1219855225603,1223574593651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26518258247745,26637705669741), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27455162704827,27583243329100)⟩,⟨powerIntervalFromScaled (471521800543829311/1000000000000000000:ℚ) (3334584800388,3339888356734), powerIntervalFromScaled (650947859376164937/1000000000000000000:ℚ) (5341002662886,5345852091542)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (27321482760710,27448322362562), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (238384138035387231/500000000000000000:ℚ) (3388924465368,3394235052586), powerIntervalFromScaled (674695940592457823/1000000000000000000:ℚ) (5628025651624,5632709012804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7597103011/5139494400:ℚ) (23351185345395,23442623204764), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24226489674022,24325479793212)⟩,⟨powerIntervalFromScaled (39869267269637231/500000000000000000:ℚ) (248613430427,249946089264), powerIntervalFromScaled (252578093296657823/1000000000000000000:ℚ) (1339682810011,1343585346428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27455162704827,27583243329100), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (245068135241237231/500000000000000000:ℚ) (3528626643856,3533949566050), powerIntervalFromScaled (674695940592457823/1000000000000000000:ℚ) (5628025651624,5632709012804)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB7T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB7T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB7T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB7T23Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB7T23Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (402257875173,408230933873), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1376277711346,1388855190244)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (485149760965558421/1000000000000000000:ℚ) (3476307103838,3481626361383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (88768557923,90713269451), powerIntervalFromScaled (1851033307/6424368000:ℚ) (663579154247,671888018180)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (516498692690558421/1000000000000000000:ℚ) (3809281466915,3814605281975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (306774392290,311716866026)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525375548482858421/1000000000000000000:ℚ) (3905297487658,3910614622983)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1376277711346,1388855190244), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3007032521865,3023653262453)⟩,⟨powerIntervalFromScaled (13829686046378703/62500000000000000:ℚ) (1104225543862,1107751979738), powerIntervalFromScaled (29648335735753299/40000000000000000:ℚ) (6456616567254,6460705261017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/6424368000:ℚ) (663579154247,671888018180), powerIntervalFromScaled (296642737/642436800:ℚ) (1855236219448,1869627904182)⟩,⟨powerIntervalFromScaled (21042344535572453/62500000000000000:ℚ) (2038639467542,2043336290631), powerIntervalFromScaled (32499129964149299/40000000000000000:ℚ) (7383296931818,7386538798242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (306774392290,311716866026), powerIntervalFromScaled (649651937/1606092000:ℚ) (1390159061790,1402798819766)⟩,⟨powerIntervalFromScaled (23960026313172453/62500000000000000:ℚ) (2464456881966,2469456812845), powerIntervalFromScaled (33926349011977299/40000000000000000:ℚ) (7861714860515,7864452254167)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB7T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3007032521865,3023653262453), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3522836349369,3539736578651)⟩,⟨powerIntervalFromScaled (261565795676770029/500000000000000000:ℚ) (3880954694695,3886273850105), powerIntervalFromScaled (20030716081983611/31250000000000000:ℚ) (5221984791852,5226896605935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1855236219448,1869627904182), powerIntervalFromScaled (12981103543/25697472000:ℚ) (2256619014966,2272082157363)⟩,⟨powerIntervalFromScaled (324948516741170029/500000000000000000:ℚ) (5328412096452,5333268307620), powerIntervalFromScaled (369219992609949/488281250000000:ℚ) (6647792390067,6651721278152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1390159061790,1402798819766), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1797119654476,1811324934164)⟩,⟨powerIntervalFromScaled (347986377901120029/500000000000000000:ℚ) (5889170130228,5893683969445), powerIntervalFromScaled (12541722822358993/15625000000000000:ℚ) (7253457754671,7256828917616)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1649423451392,1663115397867), powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3522836349369,3539736578651), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3797376195638,3814280238152)⟩,⟨powerIntervalFromScaled (558714115882736277/1000000000000000000:ℚ) (4272550215314,4277810978258), powerIntervalFromScaled (617150693007725311/1000000000000000000:ℚ) (4940800447248,4945843898272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12981103543/25697472000:ℚ) (2256619014966,2272082157363), powerIntervalFromScaled (27077601149/51394944000:ℚ) (2473339545811,2489240414969)⟩,⟨powerIntervalFromScaled (691218098201036277/1000000000000000000:ℚ) (5830489384421,5835042801956), powerIntervalFromScaled (743772426448025311/1000000000000000000:ℚ) (6489270359377,6493332330506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1797119654476,1811324934164), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2021928448834,2036809179168)⟩,⟨powerIntervalFromScaled (736461221781136277/1000000000000000000:ℚ) (6396297166897,6400434594952), powerIntervalFromScaled (789722362497025311/1000000000000000000:ℚ) (7083169464665,7086705101335)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1403361491681,1416059890052), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3797376195638,3814280238152), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4083100802954,4099912148656)⟩,⟨powerIntervalFromScaled (139502781848281503/250000000000000000:ℚ) (4264699317592,4269961777984), powerIntervalFromScaled (307518093835264671/500000000000000000:ℚ) (4916090534984,4921144466231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27077601149/51394944000:ℚ) (2473339545811,2489240414969), powerIntervalFromScaled (7048248803/12848736000:ℚ) (2700855743130,2717122258966)⟩,⟨powerIntervalFromScaled (174072529090531503/250000000000000000:ℚ) (5893093506559,5897604669333), powerIntervalFromScaled (373719926326614671/500000000000000000:ℚ) (6536066432364,6540089693454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2021928448834,2036809179168), powerIntervalFromScaled (649651937/1284873600:ℚ) (2261144532505,2276617762977)⟩,⟨powerIntervalFromScaled (185085141490256503/250000000000000000:ℚ) (6445576280144,6449673954909), powerIntervalFromScaled (396290481175464671/500000000000000000:ℚ) (7120655363320,7124155297178)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB7T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4083100802954,4099912148656), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4380077380035,4396695226994)⟩,⟨powerIntervalFromScaled (4326517103420471/7812500000000000:ℚ) (4217700773461,4222972956843), powerIntervalFromScaled (152357252296092929/250000000000000000:ℚ) (4850755166089,4855835940155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/12848736000:ℚ) (2700855743130,2717122258966), powerIntervalFromScaled (1172335571/2055797760:ℚ) (2939246351563,2955801548014)⟩,⟨powerIntervalFromScaled (1363053822530899/1953125000000000:ℚ) (5912804903515,5917302562486), powerIntervalFromScaled (186913378791692929/250000000000000000:ℚ) (6538796017672,6542817005844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2261144532505,2276617762977), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2514901589325,2530876183921)⟩,⟨powerIntervalFromScaled (23136752923285009/31250000000000000:ℚ) (6446028136309,6450125444037), powerIntervalFromScaled (197906159057317929/250000000000000000:ℚ) (7108107750986,7111619667445)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (975010069436,985477410906), powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4380077380035,4396695226994), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4688371354760,4704690702819)⟩,⟨powerIntervalFromScaled (273044813783820643/500000000000000000:ℚ) (4132257690185,4137545603042), powerIntervalFromScaled (600359369835779289/1000000000000000000:ℚ) (4745660670559,4750781944358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1172335571/2055797760:ℚ) (2939246351563,2955801548014), powerIntervalFromScaled (894817157/1511616000:ℚ) (3188587600063,3205349752863)⟩,⟨powerIntervalFromScaled (348011861281620643/500000000000000000:ℚ) (5889800152282,5894313561966), powerIntervalFromScaled (744442472682979289/1000000000000000000:ℚ) (6497812175509,6501867117087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2514901589325,2530876183921), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2783327925830,2799704831963)⟩,⟨powerIntervalFromScaled (368294107326620643/500000000000000000:ℚ) (6397908461219,6402044598107), powerIntervalFromScaled (786876948906779289/1000000000000000000:ℚ) (7045918528434,7049489360021)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (792087294919,801354254587), powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4688371354760,4704690702819), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5008046475649,5023958215261)⟩,⟨powerIntervalFromScaled (534926260538378597/1000000000000000000:ℚ) (4009440224170,4014746255063), powerIntervalFromScaled (587860531752264339/1000000000000000000:ℚ) (4602026310219,4607197475430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/1511616000:ℚ) (3188587600063,3205349752863), powerIntervalFromScaled (31539177401/51394944000:ℚ) (3448953373647,3465836120253)⟩,⟨powerIntervalFromScaled (690738470039178597/1000000000000000000:ℚ) (5824580239221,5829137595100), powerIntervalFromScaled (737838907221964339/1000000000000000000:ℚ) (6413784172037,6417907556005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2783327925830,2799704831963), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3066546929149,3083219425976)⟩,⟨powerIntervalFromScaled (729000139466878597/1000000000000000000:ℚ) (6301855579314,6306067655291), powerIntervalFromScaled (778364874645264339/1000000000000000000:ℚ) (6934852877013,6938526948194)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (629537663469,637574284993), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5008046475649,5023958215261), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5339164904655,5354555901287)⟩,⟨powerIntervalFromScaled (520335795326924383/1000000000000000000:ℚ) (3850692738720,3856014097217), powerIntervalFromScaled (285984672941485033/500000000000000000:ℚ) (4421432131089,4426656796257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/51394944000:ℚ) (3448953373647,3465836120253), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3720415367638,3737327820034)⟩,⟨powerIntervalFromScaled (682058603452224383/1000000000000000000:ℚ) (5717969385505,5722596297884), powerIntervalFromScaled (363939328041585033/500000000000000000:ℚ) (6287698319785,6291921410216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3066546929149,3083219425976), powerIntervalFromScaled (649651937/1070728000:ℚ) (3364677467146,3381531395693)⟩,⟨powerIntervalFromScaled (717638245886324383/1000000000000000000:ℚ) (6158892384027,6163213556111), powerIntervalFromScaled (383059650266485033/500000000000000000:ℚ) (6776052680302,6779869884498)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB7T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB7T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5339164904655,5354555901287), powerIntervalFromScaled (39655079479/51394944000:ℚ) (5681787302238,5696540476672)⟩,⟨powerIntervalFromScaled (125588336724173149/250000000000000000:ℚ) (3657847265085,3663174462177), powerIntervalFromScaled (552726974315011463/1000000000000000000:ℚ) (4205832546626,4211107065794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3720415367638,3737327820034), powerIntervalFromScaled (33769965527/51394944000:ℚ) (4003043226721,4019890077763)⟩,⟨powerIntervalFromScaled (167504596696898149/250000000000000000:ℚ) (5571117940961,5575835945868), powerIntervalFromScaled (714601928016711463/1000000000000000000:ℚ) (6120862947688,6125212336816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3364677467146,3381531395693), powerIntervalFromScaled (649651937/1027898880:ℚ) (3677834240273,3694748217403)⟩,⟨powerIntervalFromScaled (175633143205898149/250000000000000000:ℚ) (5970433285844,5974890921156), powerIntervalFromScaled (750175718065911463/1000000000000000000:ℚ) (6571044865393,6575038875515)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (363987755673,369561987334), powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843)⟩ ![
    ⟨⟨powerIntervalFromScaled (39655079479/51394944000:ℚ) (5681787302238,5696540476672), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6035972905582,6049967310433)⟩,⟨powerIntervalFromScaled (240509066603516077/500000000000000000:ℚ) (3433144395878,3438459773045), powerIntervalFromScaled (530179889373892897/1000000000000000000:ℚ) (3957576843738,3962888900345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/51394944000:ℚ) (4003043226721,4019890077763), powerIntervalFromScaled (3488535959/5139494400:ℚ) (4296904670771,4313586294645)⟩,⟨powerIntervalFromScaled (327328117392916077/500000000000000000:ℚ) (5385509725433,5390334834840), powerIntervalFromScaled (698054296925592897/1000000000000000000:ℚ) (5914918243326,5919414448854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3677834240273,3694748217403), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4006128092694,4022973710665)⟩,⟨powerIntervalFromScaled (341858746591916077/500000000000000000:ℚ) (5738296717967,5742910588274), powerIntervalFromScaled (730575195570392897/1000000000000000000:ℚ) (6321755550936,6325952066856)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (260101449887,264492133843), powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919)⟩ ![
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6035972905582,6049967310433), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6779263988811,6791362901455)⟩,⟨powerIntervalFromScaled (418727196413158733/1000000000000000000:ℚ) (2803534479820,2808698356923), powerIntervalFromScaled (511974078559915971/1000000000000000000:ℚ) (3760632230451,3765958098747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/5139494400:ℚ) (4296904670771,4313586294645), powerIntervalFromScaled (9279036929/12848736000:ℚ) (4918590244574,4934625732392)⟩,⟨powerIntervalFromScaled (604400913319458733/1000000000000000000:ℚ) (4792402368363,4797506040850), powerIntervalFromScaled (685880902041015971/1000000000000000000:ℚ) (5764840376356,5769437059469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4006128092694,4022973710665), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4708552760311,4724849259856)⟩,⟨powerIntervalFromScaled (625378560573058733/1000000000000000000:ℚ) (5037321445564,5042322254525), powerIntervalFromScaled (714958559848715971/1000000000000000000:ℚ) (6125325856749,6129671952146)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (107464204541,109722255919), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6779263988811,6791362901455), powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236)⟩,⟨powerIntervalFromScaled (273940436198670289/1000000000000000000:ℚ) (1508382580663,1512516932467), powerIntervalFromScaled (224881800559562769/500000000000000000:ℚ) (3112212473284,3117473671289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/12848736000:ℚ) (4918590244574,4934625732392), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (484024445127270289/1000000000000000000:ℚ) (3464534188922,3469852465397), powerIntervalFromScaled (317915487771412769/500000000000000000:ℚ) (5160784543887,5165726915375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4708552760311,4724849259856), powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950)⟩,⟨powerIntervalFromScaled (484024445127270289/1000000000000000000:ℚ) (3464534188922,3469852465397), powerIntervalFromScaled (328417361984562769/500000000000000000:ℚ) (5411709714513,5416520258870)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB7T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB7T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB7T23Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8407068865725,8413762947236), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12227685805536,12239023791609)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85666429715901851/250000000000000000:ℚ) (2091824956900,2096566178439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9624654982102,9626344171595)⟩,⟨powerIntervalFromScaled (330111165681/2000000000000:ℚ) (719599990057,722345543268), powerIntervalFromScaled (138354271448851851/250000000000000000:ℚ) (4213505896361,4218778910864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6299555196407,6312922857950), powerIntervalFromScaled (649651937/642436800:ℚ) (10245312522514,10246456812809)⟩,⟨powerIntervalFromScaled (1030443187191/10000000000000:ℚ) (361573361247,363314550821), powerIntervalFromScaled (138354271448851851/250000000000000000:ℚ) (4213505896361,4218778910864)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (486977862286,493775819916), powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12227685805536,12239023791609), powerIntervalFromScaled (894817157/755808000:ℚ) (14424823743407,14449198035871)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (131156898517485033/500000000000000000:ℚ) (1415783255929,1419793958601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9624654982102,9626344171595), powerIntervalFromScaled (13740613181/12848736000:ℚ) (11567677869069,11575443597863)⟩,⟨powerIntervalFromScaled (12530823382914967/500000000000000000:ℚ) (45838037130,46196634803), powerIntervalFromScaled (2339459295723279/7812500000000000:ℚ) (1717911518020,1722295970072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10245312522514,10246456812809), powerIntervalFromScaled (7146171307/6424368000:ℚ) (12599326703290,12612749418677)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (463642648069101/1953125000000000:ℚ) (1223612252807,1227337614554)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1178658964482,1190276477248), powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14424823743407,14449198035871), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426)⟩,⟨powerIntervalFromScaled (32103811779670029/500000000000000000:ℚ) (181170436944,182225004904), powerIntervalFromScaled (212656626938464671/500000000000000000:ℚ) (2868184172884,2873372334672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13740613181/12848736000:ℚ) (11567677869069,11575443597863), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (110753481937229971/500000000000000000:ℚ) (1105917128726,1109446509311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/6424368000:ℚ) (12599326703290,12612749418677), powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (132054679967064671/500000000000000000:ℚ) (1429962705898,1433992897756)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB7T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2206757490725,2222106702918), powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16818849495962,16859194466426), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18090445758008,18139932654788)⟩,⟨powerIntervalFromScaled (57658591068730219/250000000000000000:ℚ) (1173115073101,1176758456204), powerIntervalFromScaled (17497977200289299/40000000000000000:ℚ) (2988524499137,2993752282400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13702521169738,13722426038105), powerIntervalFromScaled (30827408551/25697472000:ℚ) (14843323680024,14870364846718)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4419705968009299/40000000000000000:ℚ) (400380756562,402249479065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15217682351854,15247155526998), powerIntervalFromScaled (649651937/513949440:ℚ) (16627231323102,16666236574386)⟩,⟨powerIntervalFromScaled (17629412466030219/250000000000000000:ℚ) (207758835824,208926766348), powerIntervalFromScaled (11603192878681299/40000000000000000:ℚ) (1639946731171,1644242706022)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2852772296528,2869233435796), powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18090445758008,18139932654788), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18745015896329,18799372416585)⟩,⟨powerIntervalFromScaled (317515290110292849/1000000000000000000:ℚ) (1871384797825,1875928646058), powerIntervalFromScaled (26908935159458373/62500000000000000:ℚ) (2919849734261,2925055784545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30827408551/25697472000:ℚ) (14843323680024,14870364846718), powerIntervalFromScaled (12554042233/10278988800:ℚ) (15432206558707,15463092704925)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6057186961583373/62500000000000000:ℚ) (330590235673,332225288285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16627231323102,16666236574386), powerIntervalFromScaled (649651937/503872000:ℚ) (17357305667329,17401469181874)⟩,⟨powerIntervalFromScaled (171193846619692849/1000000000000000000:ℚ) (759026403024,761863574816), powerIntervalFromScaled (18172039942514623/62500000000000000:ℚ) (1645506294988,1649808753881)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3209636848626,3226412273679), powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18745015896329,18799372416585), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19412147440905,19471576232683)⟩,⟨powerIntervalFromScaled (340134818365418643/1000000000000000000:ℚ) (2069293536386,2074016191053), powerIntervalFromScaled (228760042742797303/500000000000000000:ℚ) (3190929088305,3196207828348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12554042233/10278988800:ℚ) (15432206558707,15463092704925), powerIntervalFromScaled (15971401307/12848736000:ℚ) (16033460912576,16068380361038)⟩,⟨powerIntervalFromScaled (8853884603218643/1000000000000000000:ℚ) (10025651252,10126331500), powerIntervalFromScaled (58600249160547303/500000000000000000:ℚ) (436379853810,438361979570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/503872000:ℚ) (17357305667329,17401469181874), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18104322827445,18153911834586)⟩,⟨powerIntervalFromScaled (201363795465418643/1000000000000000000:ℚ) (962133828491,965398892220), powerIntervalFromScaled (162876822837947303/500000000000000000:ℚ) (1942738294355,1947349944980)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB7T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3589371728651,3606281613453), powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19412147440905,19471576232683), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20091874854314,20156581184520)⟩,⟨powerIntervalFromScaled (361429284021308547/1000000000000000000:ℚ) (2261244148552,2266113975023), powerIntervalFromScaled (483198257983755381/1000000000000000000:ℚ) (3455898745890,3461216265953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15971401307/12848736000:ℚ) (16033460912576,16068380361038), powerIntervalFromScaled (65000999291/51394944000:ℚ) (16647123842483,16686267699785)⟩,⟨powerIntervalFromScaled (23560631188408547/1000000000000000000:ℚ) (41883469000,42216640845), powerIntervalFromScaled (136166909510255381/1000000000000000000:ℚ) (543283138260,545577824145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18104322827445,18153911834586), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18868338828291,18923624794384)⟩,⟨powerIntervalFromScaled (230646822675308547/1000000000000000000:ℚ) (1173207645989,1176851182220), powerIntervalFromScaled (359902618970155381/1000000000000000000:ℚ) (2247304744723,2252164703368)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3992189148148,4009040251037), powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20091874854314,20156581184520), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20436472656800,20503895541841)⟩,⟨powerIntervalFromScaled (20285898792306631/50000000000000000:ℚ) (2677209946595,2682320095962), powerIntervalFromScaled (118126094034149547/250000000000000000:ℚ) (3344740594480,3350045561612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65000999291/51394944000:ℚ) (16647123842483,16686267699785), powerIntervalFromScaled (26223478529/20557977600:ℚ) (16958619971031,16999948558588)⟩,⟨powerIntervalFromScaled (3062143733151631/50000000000000000:ℚ) (169081074808,170082268300), powerIntervalFromScaled (30527419452824547/250000000000000000:ℚ) (463337648375,465401850914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18868338828291,18923624794384), powerIntervalFromScaled (69512757259/51394944000:ℚ) (19256738658282,19314976212528)⟩,⟨powerIntervalFromScaled (14168218662191631/50000000000000000:ℚ) (1584782927646,1589013070934), powerIntervalFromScaled (88403110801324547/250000000000000000:ℚ) (2190159347334,2194977534981)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4202317771704,4219062948020), powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20436472656800,20503895541841), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20784232144816,20854423870539)⟩,⟨powerIntervalFromScaled (41584040808509933/100000000000000000:ℚ) (2775344296061,2780496911139), powerIntervalFromScaled (60482651782076453/125000000000000000:ℚ) (3462827534340,3468145663795)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26223478529/20557977600:ℚ) (16958619971031,16999948558588), powerIntervalFromScaled (33058196677/25697472000:ℚ) (17273231915431,17316794038858)⟩,⟨powerIntervalFromScaled (6805513950819933/100000000000000000:ℚ) (197246280294,198370018332), powerIntervalFromScaled (16262278886063953/125000000000000000:ℚ) (508278250021,510474279501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69512757259/51394944000:ℚ) (19256738658282,19314976212528), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19649408807390,19710667380119)⟩,⟨powerIntervalFromScaled (29786700823329933/100000000000000000:ℚ) (1704654676224,1709024452191), powerIntervalFromScaled (46185695651826453/125000000000000000:ℚ) (2335251397215,2340171548191)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB7T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4418292782668,4434878890430), powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20784232144816,20854423870539), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21135157500540,21208170672208)⟩,⟨powerIntervalFromScaled (85124630393498869/200000000000000000:ℚ) (2871237613262,2876426869483), powerIntervalFromScaled (123720152103028077/250000000000000000:ℚ) (3578633537441,3583958912750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33058196677/25697472000:ℚ) (17273231915431,17316794038858), powerIntervalFromScaled (133348180771/102789888000:ℚ) (17590964165874,17636808969592)⟩,⟨powerIntervalFromScaled (14904625805798869/200000000000000000:ℚ) (225221347334,226460995679), powerIntervalFromScaled (34436109537628077/250000000000000000:ℚ) (552502201560,554822316679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19649408807390,19710667380119), powerIntervalFromScaled (70812061133/51394944000:ℚ) (20046356034149,20110705569940)⟩,⟨powerIntervalFromScaled (62428163644978869/200000000000000000:ℚ) (1825292172585,1829790136166), powerIntervalFromScaled (96283524546328077/250000000000000000:ℚ) (2481131289260,2486140790268)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4640138425936,4656510765495), powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21135157500540,21208170672208), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21489252879347,21565140419937)⟩,⟨powerIntervalFromScaled (217532057558244659/500000000000000000:ℚ) (2964749107162,2969969627632), powerIntervalFromScaled (31597516989957701/62500000000000000:ℚ) (3692009179886,3697336393334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (133348180771/102789888000:ℚ) (17590964165874,17636808969592), powerIntervalFromScaled (67231787417/51394944000:ℚ) (17911821181228,17959998146500)⟩,⟨powerIntervalFromScaled (40322390824944659/500000000000000000:ℚ) (252751864115,254100636077), powerIntervalFromScaled (9065377780976451/62500000000000000:ℚ) (595803532809,598240160069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70812061133/51394944000:ℚ) (20046356034149,20110705569940), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20447587045351,20515097999763)⟩,⟨powerIntervalFromScaled (163091984238694659/500000000000000000:ℚ) (1946488465103,1951103573027), powerIntervalFromScaled (25034751863870201/62500000000000000:ℚ) (2627597207969,2632683918154)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4867878498625,4883980836378), powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21489252879347,21565140419937), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21846522410189,21925337558715)⟩,⟨powerIntervalFromScaled (222080624184841761/500000000000000000:ℚ) (3055744286666,3060991129700), powerIntervalFromScaled (4127183723680459/8000000000000000:ℚ) (3802811020310,3808135160541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67231787417/51394944000:ℚ) (17911821181228,17959998146500), powerIntervalFromScaled (135578968897/102789888000:ℚ) (18235807389507,18286366332512)⟩,⟨powerIntervalFromScaled (43209039278891761/500000000000000000:ℚ) (279615115841,281066155630), powerIntervalFromScaled (1216006742718059/8000000000000000:ℚ) (637993863067,640539614849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20447587045351,20515097999763), powerIntervalFromScaled (24037121669/17131648000:ℚ) (20853108496908,20923851833259)⟩,⟨powerIntervalFromScaled (169997332485041761/500000000000000000:ℚ) (2068048067383,2072769685402), powerIntervalFromScaled (3325995143315659/8000000000000000:ℚ) (2774456973361,2779609227245)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5101536368031,5117310959262), powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21846522410189,21925337558715), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22206970195957,22288766505811)⟩,⟨powerIntervalFromScaled (28307034000391203/62500000000000000:ℚ) (3144094682788,3149363328917), powerIntervalFromScaled (525891495894612161/1000000000000000000:ℚ) (3910901350224,3916217989375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (135578968897/102789888000:ℚ) (18235807389507,18286366332512), powerIntervalFromScaled (100510561/75580800:ℚ) (18562927188345,18615918258266)⟩,⟨powerIntervalFromScaled (5740065121128703/62500000000000000:ℚ) (305614233776,307160673013), powerIntervalFromScaled (158606671140112161/1000000000000000000:ℚ) (678900282576,681547968040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/17131648000:ℚ) (20853108496908,20923851833259), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21262926994699,21336974180895)⟩,⟨powerIntervalFromScaled (22098197042384953/62500000000000000:ℚ) (2189785764902,2194603672432), powerIntervalFromScaled (430712263403012161/1000000000000000000:ℚ) (2921527155057,2926733763817)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB7T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB7T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB7T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5341134988491,5356522599408), powerIntervalFromScaled (97/128:ℚ) (5463169144598,5478340593187)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22206970195957,22288766505811), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22388387209556,22471694280391)⟩,⟨powerIntervalFromScaled (475220029242595197/1000000000000000000:ℚ) (3372859899386,3378168540258), powerIntervalFromScaled (517164976521958421/1000000000000000000:ℚ) (3816462082519,3821785518103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100510561/75580800:ℚ) (18562927188345,18615918258266), powerIntervalFromScaled (274504119983/205579776000:ℚ) (18727663550289,18781889593161)⟩,⟨powerIntervalFromScaled (110815728481395197/1000000000000000000:ℚ) (402092114253,403966331000), powerIntervalFromScaled (148184507798958421/1000000000000000000:ℚ) (614729815254,617215913451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21262926994699,21336974180895), powerIntervalFromScaled (1948955811/1370531840:ℚ) (21469449686789,21545175755203)⟩,⟨powerIntervalFromScaled (380815709116795197/1000000000000000000:ℚ) (2440595996651,2445581948382), powerIntervalFromScaled (424513124003158421/1000000000000000000:ℚ) (2860305196969,2865490512977)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5463169144598,5478340593187), powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245)⟩ ![
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22388387209556,22471694280391), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22570600313847,22655431651163)⟩,⟨powerIntervalFromScaled (95891547088279519/200000000000000000:ℚ) (3416887390715,3422201103288), powerIntervalFromScaled (260888521924564069/500000000000000000:ℚ) (3866283614533,3871603880811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (274504119983/205579776000:ℚ) (18727663550289,18781889593161), powerIntervalFromScaled (137809757023/102789888000:ℚ) (18893184945448,18948658622596)⟩,⟨powerIntervalFromScaled (22677073902939519/200000000000000000:ℚ) (415785184649,417702985388), powerIntervalFromScaled (75549870496214069/500000000000000000:ℚ) (632476270289,635007986917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/1370531840:ℚ) (21469449686789,21545175755203), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21677049095386,21754472100802)⟩,⟨powerIntervalFromScaled (77512796632939519/200000000000000000:ℚ) (2504032223260,2509054603835), powerIntervalFromScaled (215840544406514069/500000000000000000:ℚ) (2931132051312,2936341831080)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5586696917236,5601636846245), powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22570600313847,22655431651163), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22753610014521,22839979162657)⟩,⟨powerIntervalFromScaled (15112751811527469/31250000000000000:ℚ) (3460181192553,3465499091631), powerIntervalFromScaled (131575422901478379/250000000000000000:ℚ) (3915358419580,3920674655799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137809757023/102789888000:ℚ) (18893184945448,18948658622596), powerIntervalFromScaled (276734908109/205579776000:ℚ) (19059491915182,19116225929030)⟩,⟨powerIntervalFromScaled (1810414392640297/15625000000000000:ℚ) (429143157444,431102844521), powerIntervalFromScaled (38481592060803379/250000000000000000:ℚ) (649834695126,652410333629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21677049095386,21754472100802), powerIntervalFromScaled (147470989699/102789888000:ℚ) (21885726032515,21964864091921)⟩,⟨powerIntervalFromScaled (3080101063459211/7812500000000000:ℚ) (2567415182887,2572471637576), powerIntervalFromScaled (109697546133078379/250000000000000000:ℚ) (3001914610528,3007146363479)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5711721066461,5726413938368), powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22753610014521,22839979162657), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22937416815707,23025337357744)⟩,⟨powerIntervalFromScaled (487670758927992673/1000000000000000000:ℚ) (3502727147294,3508048396755), powerIntervalFromScaled (530738662830659491/1000000000000000000:ℚ) (3963671466567,3968982865819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (276734908109/205579776000:ℚ) (19059491915182,19116225929030), powerIntervalFromScaled (69462575543/51394944000:ℚ) (19226584999038,19284592092997)⟩,⟨powerIntervalFromScaled (118258948994092673/1000000000000000000:ℚ) (442148935812,444148824719), powerIntervalFromScaled (156664136355959491/1000000000000000000:ℚ) (666788087959,669405973983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147470989699/102789888000:ℚ) (21885726032515,21964864091921), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22095481307223,22176352599621)⟩,⟨powerIntervalFromScaled (400882360727392673/1000000000000000000:ℚ) (2630724977591,2635813205258), powerIntervalFromScaled (445840187018359491/1000000000000000000:ℚ) (3072632687800,3077883981149)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB7T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5838244329331,5852674427583), powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22937416815707,23025337357744), powerIntervalFromScaled (302506152043/205579776000:ℚ) (23122021219983,23211506777643)⟩,⟨powerIntervalFromScaled (491645602673786591/1000000000000000000:ℚ) (3544511420084,3549835231972), powerIntervalFromScaled (535087702989972461/1000000000000000000:ℚ) (4011208041124,4016513849447)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69462575543/51394944000:ℚ) (19226584999038,19284592092997), powerIntervalFromScaled (55793139247/41115955200:ℚ) (19394464734756,19453757693113)⟩,⟨powerIntervalFromScaled (120562421006886591/1000000000000000000:ℚ) (454786258530,456824678204), powerIntervalFromScaled (159312794536972461/1000000000000000000:ℚ) (683320153552,685978634793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22095481307223,22176352599621), powerIntervalFromScaled (148770293573/102789888000:ℚ) (22306315725607,22388938491823)⟩,⟨powerIntervalFromScaled (407452051825386591/1000000000000000000:ℚ) (2693942144457,2699059897441), powerIntervalFromScaled (452830874407972461/1000000000000000000:ℚ) (3143266505779,3148534964375)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5966269420325,5980420850561), powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (23122021219983,23211506777643), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23307423728386,23398487961933)⟩,⟨powerIntervalFromScaled (99106471154149831/200000000000000000:ℚ) (3585520493869,3590846127478), powerIntervalFromScaled (21573942397306803/40000000000000000:ℚ) (4057953740846,4063253256316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55793139247/41115955200:ℚ) (19394464734756,19453757693113), powerIntervalFromScaled (140040545149/102789888000:ℚ) (19563131658292,19623723306091)⟩,⟨powerIntervalFromScaled (24555341449609831/200000000000000000:ℚ) (467039660014,469114953002), powerIntervalFromScaled (6474883773938803/40000000000000000:ℚ) (699415274910,702112720867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148770293573/102789888000:ℚ) (22306315725607,22388938491823), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22518230090831,22602622633330)⟩,⟨powerIntervalFromScaled (82792361266629831/200000000000000000:ℚ) (2757047638495,2762192722461), powerIntervalFromScaled (18390481082894803/40000000000000000:ℚ) (3213796681378,3219079987522)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6095799031753,6109655723005), powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23307423728386,23398487961933), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23493624840419,23586281448563)⟩,⟨powerIntervalFromScaled (249665393475704003/500000000000000000:ℚ) (3625741164724,3631067925670), powerIntervalFromScaled (543520983844545943/1000000000000000000:ℚ) (4103894470794,4109187042610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140040545149/102789888000:ℚ) (19563131658292,19623723306091), powerIntervalFromScaled (281196484361/205579776000:ℚ) (19732586303824,19794489506760)⟩,⟨powerIntervalFromScaled (62450789971004003/500000000000000000:ℚ) (478894434712,481004957205), powerIntervalFromScaled (164341789664245943/1000000000000000000:ℚ) (715058487660,717793289312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22518230090831,22602622633330), powerIntervalFromScaled (50023199149/34263296000:ℚ) (22731225203158,22817405885858)⟩,⟨powerIntervalFromScaled (210205711597954003/500000000000000000:ℚ) (2820022816682,2825193090443), powerIntervalFromScaled (466633427574045943/1000000000000000000:ℚ) (3284204211534,3289500104770)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6226835834155,6240381540026), powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23493624840419,23586281448563), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23680625054068,23774887773866)⟩,⟨powerIntervalFromScaled (100608133415015993/200000000000000000:ℚ) (3665160537443,3670487776728), powerIntervalFromScaled (109520945440954961/200000000000000000:ℚ) (4149016439247,4154301466798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (281196484361/205579776000:ℚ) (19732586303824,19794489506760), powerIntervalFromScaled (35288984803/25697472000:ℚ) (19902829203767,19966056868072)⟩,⟨powerIntervalFromScaled (25387362683115993/200000000000000000:ℚ) (490336605282,492480727037), powerIntervalFromScaled (33344327325074961/200000000000000000:ℚ) (730235456868,733006026274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50023199149/34263296000:ℚ) (22731225203158,22817405885858), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22945301859963,23033289108052)⟩,⟨powerIntervalFromScaled (85360140669795993/200000000000000000:ℚ) (2882849423049,2888042798363), powerIntervalFromScaled (94688972124674961/200000000000000000:ℚ) (3354470459858,3359776736745)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB7T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB7T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6359382476685,6372600776515), powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23680625054068,23774887773866), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23868424865806,23964307472566)⟩,⟨powerIntervalFromScaled (506661769089650807/1000000000000000000:ℚ) (3703766021396,3709093134461), powerIntervalFromScaled (110319908948661847/200000000000000000:ℚ) (4193306153687,4198583085616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35288984803/25697472000:ℚ) (19902829203767,19966056868072), powerIntervalFromScaled (283427272487/205579776000:ℚ) (20073860888787,20138425961120)⟩,⟨powerIntervalFromScaled (128882184059550807/1000000000000000000:ℚ) (501352894139,503528998307), powerIntervalFromScaled (33802278719741847/200000000000000000:ℚ) (744932456033,747737225875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22945301859963,23033289108052), powerIntervalFromScaled (151368901321/102789888000:ℚ) (23160460855765,23250273155516)⟩,⟨powerIntervalFromScaled (433129449679150807/1000000000000000000:ℚ) (2945509574729,2950724016070), powerIntervalFromScaled (96039222607661847/200000000000000000:ℚ) (3424577144122,3429891657986)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6493441587493,6506315887497), powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23868424865806,23964307472566), powerIntervalFromScaled (154041561179/102789888000:ℚ) (24057024770606,24154541077790)⟩,⟨powerIntervalFromScaled (510193867992280573/1000000000000000000:ℚ) (3741545326606,3746871752376), powerIntervalFromScaled (555505193399001883/1000000000000000000:ℚ) (4236750417000,4242018750260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (283427272487/205579776000:ℚ) (20073860888787,20138425961120), powerIntervalFromScaled (5690853331/4111595520:ℚ) (20245681887813,20311597355148)⟩,⟨powerIntervalFromScaled (130737470290380573/1000000000000000000:ℚ) (511930697982,514137180842), powerIntervalFromScaled (171210821134801883/1000000000000000000:ℚ) (759136348043,761973771098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151368901321/102789888000:ℚ) (23160460855765,23250273155516), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23376702982244,23468358880836)⟩,⟨powerIntervalFromScaled (439397466988180573/1000000000000000000:ℚ) (3007985748885,3013219273202), powerIntervalFromScaled (486886973703601883/1000000000000000000:ℚ) (3494506324487,3499826985155)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6629015774083,6641529308483), powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (24057024770606,24154541077790), powerIntervalFromScaled (309198516421/205579776000:ℚ) (24246425261951,24345589121081)⟩,⟨powerIntervalFromScaled (102727348158585191/200000000000000000:ℚ) (3778486460071,3783811679990), powerIntervalFromScaled (559321432280534173/1000000000000000000:ℚ) (4279336323912,4284595602809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5690853331/4111595520:ℚ) (20245681887813,20311597355148), powerIntervalFromScaled (285658060613/205579776000:ℚ) (20418292728047,20485571617567)⟩,⟨powerIntervalFromScaled (26500490502725191/200000000000000000:ℚ) (522058064975,524293335590), powerIntervalFromScaled (173319681929134173/1000000000000000000:ℚ) (772834567912,775703116479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23376702982244,23468358880836), powerIntervalFromScaled (30533641039/20557977600:ℚ) (23594029028265,23687547133602)⟩,⟨powerIntervalFromScaled (89120912391345191/200000000000000000:ℚ) (3070260770461,3075511446905), powerIntervalFromScaled (493517233532634173/1000000000000000000:ℚ) (3564240392453,3569565165965)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6766107623677,6778243455805), powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (24246425261951,24345589121081), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24436626831843,24537452132404)⟩,⟨powerIntervalFromScaled (516990166477788219/1000000000000000000:ℚ) (3814577722292,3819901259353), powerIntervalFromScaled (563048022625968387/1000000000000000000:ℚ) (4321051257599,4326301072826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (285658060613/205579776000:ℚ) (20418292728047,20485571617567), powerIntervalFromScaled (71693363669/51394944000:ℚ) (20591693934980,20660349313969)⟩,⟨powerIntervalFromScaled (134176913087388219/1000000000000000000:ℚ) (531723674305,533986154112), powerIntervalFromScaled (175337740782468387/1000000000000000000:ℚ) (786015107119,788913272395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/20557977600:ℚ) (23594029028265,23687547133602), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23812439779901,23907838760432)⟩,⟨powerIntervalFromScaled (451750543109188219/1000000000000000000:ℚ) (3132317800664,3137583750305), powerIntervalFromScaled (500086685428768387/1000000000000000000:ℚ) (3633762060437,3639088968753)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB7T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6904719703557,6916460726949), powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24436626831843,24537452132404), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24819435167929,24923625171197)⟩,⟨powerIntervalFromScaled (20173099528781123/40000000000000000:ℚ) (3678865044283,3684192305809), powerIntervalFromScaled (586034180869280667/1000000000000000000:ℚ) (4581155112719,4586332992648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71693363669/51394944000:ℚ) (20591693934980,20660349313969), powerIntervalFromScaled (144502121401/102789888000:ℚ) (20940869542420,21012317262049)⟩,⟨powerIntervalFromScaled (4793367941329123/40000000000000000:ℚ) (450778943652,452805201029), powerIntervalFromScaled (194903389954480667/1000000000000000000:ℚ) (917375682226,920552310044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23812439779901,23907838760432), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24252518530467,24351735508033)⟩,⟨powerIntervalFromScaled (17676351321013123/40000000000000000:ℚ) (3033132974963,3038373647956), powerIntervalFromScaled (528845214552880667/1000000000000000000:ℚ) (3943031332042,3948344902586)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7186514725638,7197414138325), powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24819435167929,24923625171197), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25205453685637,25313064402771)⟩,⟨powerIntervalFromScaled (510244270721133433/1000000000000000000:ℚ) (3742085308553,3747411720485), powerIntervalFromScaled (296600180590814189/500000000000000000:ℚ) (4663220226428,4668370917237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144502121401/102789888000:ℚ) (20940869542420,21012317262049), powerIntervalFromScaled (18202189433/12848736000:ℚ) (21293212880269,21367505688179)⟩,⟨powerIntervalFromScaled (122387708170233433/1000000000000000000:ℚ) (464879586491,466948413550), powerIntervalFromScaled (99322244861214189/500000000000000000:ℚ) (943212357786,946440412005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24252518530467,24351735508033), powerIntervalFromScaled (649651937/428291200:ℚ) (24696945467472,24800055838009)⟩,⟨powerIntervalFromScaled (453552606974933433/1000000000000000000:ℚ) (3150587674601,3155857780074), powerIntervalFromScaled (270949752352714189/500000000000000000:ℚ) (4086021696584,4091317058648)⟩⟩])

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB7T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB7T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB7T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7474420992448,7484408357543), powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25205453685637,25313064402771), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25594686268659,25705774011172)⟩,⟨powerIntervalFromScaled (257899382784309271/500000000000000000:ℚ) (3801742869901,3807067062280), powerIntervalFromScaled (9375069065934867/15625000000000000:ℚ) (4741562477115,4746685262494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18202189433/12848736000:ℚ) (21293212880269,21367505688179), powerIntervalFromScaled (146732909527/102789888000:ℚ) (21648728092033,21725919052825)⟩,⟨powerIntervalFromScaled (62287342515909271/500000000000000000:ℚ) (477064576485,479169689150), powerIntervalFromScaled (6313091387035359/31250000000000000:ℚ) (966710035378,969983968526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24696945467472,24800055838009), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25145726781120,25252806418619)⟩,⟨powerIntervalFromScaled (232473971876059271/500000000000000000:ℚ) (3266889446905,3272182449081), powerIntervalFromScaled (17334614405141609/31250000000000000:ℚ) (4227867636862,4233137780873)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7768458357838,7777461917682), powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25594686268659,25705774011172), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25987136777913,26101758156199)⟩,⟨powerIntervalFromScaled (65123662740939859/125000000000000000:ℚ) (3857759660779,3863080535498), powerIntervalFromScaled (303222267532433289/500000000000000000:ℚ) (4816092431698,4821186931109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (146732909527/102789888000:ℚ) (21648728092033,21725919052825), powerIntervalFromScaled (14784830359/10278988800:ℚ) (22007419294957,22087561788524)⟩,⟨powerIntervalFromScaled (15799185533114859/125000000000000000:ℚ) (487273651838,489408817771), powerIntervalFromScaled (102512449148683289/500000000000000000:ℚ) (987794927913,991109323496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25145726781120,25252806418619), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25598868618943,25709993872713)⟩,⟨powerIntervalFromScaled (59511669146702359/125000000000000000:ℚ) (3381918523776,3387228275752), powerIntervalFromScaled (283634053358133289/500000000000000000:ℚ) (4368444124036,4373682480811)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8068646387008,8076593079112), powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25987136777913,26101758156199), powerIntervalFromScaled (160733925557/102789888000:ℚ) (26382809051829,26501020973714)⟩,⟨powerIntervalFromScaled (525814236458339121/1000000000000000000:ℚ) (3910062050511,3915378764714), powerIntervalFromScaled (1196326001865029/1953125000000000:ℚ) (4886724907671,4891791060087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14784830359/10278988800:ℚ) (22007419294957,22087561788524), powerIntervalFromScaled (148963697653/102789888000:ℚ) (22369290580392,22452438300269)⟩,⟨powerIntervalFromScaled (127842488162739121/1000000000000000000:ℚ) (495455674268,497614701859), powerIntervalFromScaled (6489395175324839/31250000000000000:ℚ) (1006400588048,1009750145932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25598868618943,25709993872713), powerIntervalFromScaled (26635729417/17131648000:ℚ) (26056377086448,26171624778404)⟩,⟨powerIntervalFromScaled (486987420561339121/1000000000000000000:ℚ) (3495559532615,3500880270278), powerIntervalFromScaled (9055926459748357/15625000000000000:ℚ) (4507630210752,4512830645203)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8375004365664,8381819838191), powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (26382809051829,26501020973714), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26781706906638,26903566575952)⟩,⟨powerIntervalFromScaled (106054390482510717/200000000000000000:ℚ) (3958580785025,3963892734283), powerIntervalFromScaled (19319555946363637/31250000000000000:ℚ) (4953378911346,4958416958749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148963697653/102789888000:ℚ) (22369290580392,22452438300269), powerIntervalFromScaled (37519772929/25697472000:ℚ) (22734346014146,22820552965886)⟩,⟨powerIntervalFromScaled (25784021053770717/200000000000000000:ℚ) (501568401340,503745127639), powerIntervalFromScaled (6560138414907387/31250000000000000:ℚ) (1022467725812,1025847246900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (26056377086448,26171624778404), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26518258247745,26637705669741)⟩,⟨powerIntervalFromScaled (99525751174890717/200000000000000000:ℚ) (3607701268697,3613027604288), powerIntervalFromScaled (9244370307227131/15625000000000000:ℚ) (4645308836232,4650465640805)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB7T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8687551308727,8693159935535), powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26781706906638,26903566575952), powerIntervalFromScaled (162964713683/102789888000:ℚ) (27183834136655,27309399051810)⟩,⟨powerIntervalFromScaled (267180429386443219/500000000000000000:ℚ) (4003250935894,4008557737141), powerIntervalFromScaled (623563431647164937/1000000000000000000:ℚ) (5015977584160,5020988054818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37519772929/25697472000:ℚ) (22734346014146,22820552965886), powerIntervalFromScaled (151194485779/102789888000:ℚ) (23102589636840,23191910136404)⟩,⟨powerIntervalFromScaled (64812384761843219/500000000000000000:ℚ) (505578336665,507766614470), powerIntervalFromScaled (211814540106564937/1000000000000000000:ℚ) (1035944068019,1039348438297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26518258247745,26637705669741), powerIntervalFromScaled (649651937/411159552:ℚ) (26984518126157,27108243037356)⟩,⟨powerIntervalFromScaled (254007996441793219/500000000000000000:ℚ) (3718236491182,3723563406576), powerIntervalFromScaled (603447830201764937/1000000000000000000:ℚ) (4781366650309,4786474538175)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9006305968631,9010630863898), powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681)⟩ ![
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (27183834136655,27309399051810), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27589194514553,27718522467144)⟩,⟨powerIntervalFromScaled (538079389434829311/1000000000000000000:ℚ) (4044011858086,4049313332338), powerIntervalFromScaled (628530128937850761/1000000000000000000:ℚ) (5074448156552,5079431848078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151194485779/102789888000:ℚ) (23102589636840,23191910136404), powerIntervalFromScaled (76154939921/51394944000:ℚ) (23474025464244,23566514136414)⟩,⟨powerIntervalFromScaled (129954939453329311/1000000000000000000:ℚ) (507460651213,509654335501), powerIntervalFromScaled (213329295864850761/1000000000000000000:ℚ) (1046784255487,1050208429517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26984518126157,27108243037356), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27455162704827,27583243329100)⟩,⟨powerIntervalFromScaled (518147788385029311/1000000000000000000:ℚ) (3827061739843,3832384579547), powerIntervalFromScaled (615002215133450761/1000000000000000000:ℚ) (4915693854180,4920747952209)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9331286843233,9334249875681), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27589194514553,27718522467144), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (251769725727537231/500000000000000000:ℚ) (3670470622419,3675797879107), powerIntervalFromScaled (674695940592457823/1000000000000000000:ℚ) (5628025651624,5632709012804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76154939921/51394944000:ℚ) (23474025464244,23566514136414), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24226489674022,24325479793212)⟩,⟨powerIntervalFromScaled (46011273212087231/500000000000000000:ℚ) (306496950419,308046570643), powerIntervalFromScaled (252578093296657823/1000000000000000000:ℚ) (1339682810011,1343585346428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27455162704827,27583243329100), powerIntervalFromScaled (649651937/401523000:ℚ) (28409629698083,28546658266170)⟩,⟨powerIntervalFromScaled (245068135241237231/500000000000000000:ℚ) (3528626643856,3533949566050), powerIntervalFromScaled (674695940592457823/1000000000000000000:ℚ) (5628025651624,5632709012804)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB7T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB7T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB7T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB7T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB7T23Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB7T23Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB7T23Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB7T23Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB7T23Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB7T23Pack4Fast.wy smallRowParametersB7T23Pack4Fast.wz smallRowParametersB7T23Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6749639273129/8000000000000:ℚ)):ℝ)*|u|^p+(((6474039273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-244687/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7910058273129/8000000000000:ℚ)):ℝ)*|u|^p+(((6829170273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-447387/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8140413273129/8000000000000:ℚ)):ℝ)*|u|^p+(((7839381273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-61587/100000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((317/100:ℚ)):ℝ)≤p → p≤(((159/50:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7100998273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5732670273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-203681/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB7T20Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB7T21Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB7T22Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB7T23Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
