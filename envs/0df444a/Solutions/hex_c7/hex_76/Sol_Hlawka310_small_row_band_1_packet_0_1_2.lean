-- Prove2me | solution 1 for Hlawka310.small_row_band_1_packet_0_1_2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T07:47:18.049891+00:00
-- url     : https://prove2.me/submissions/04dd0f8f-3f74-4edc-88e8-99fc019de316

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

def smallRowParametersB1T0Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(311/100:ℚ), (78/25:ℚ)⟩ : RatInterval),⟨![(296642737/321218400:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(4962723273129/8000000000000:ℚ),(3934819273129/8000000000000:ℚ),(279321/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (101094864829,103309616917), powerIntervalFromScaled (232871063/1606092000:ℚ) (166744541672,169995793603)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525219760867343423/1000000000000000000:ℚ) (3870804831860,3876381053012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (507846965730,515036366718)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (514888799175643423/1000000000000000000:ℚ) (3759107495476,3764689996153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (519/2000:ℚ) (572758057917,580536906279)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (514888799175643423/1000000000000000000:ℚ) (3759107495476,3764689996153)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (166744541672,169995793603), powerIntervalFromScaled (882523/3212184:ℚ) (646431201316,654836764772)⟩,⟨powerIntervalFromScaled (447639665268837463/1000000000000000000:ℚ) (3058382936597,3063883330458), powerIntervalFromScaled (173667154110147319/250000000000000000:ℚ) (5845084538516,5849847014392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (507846965730,515036366718), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1199627274353,1211687010678)⟩,⟨powerIntervalFromScaled (391954640678237463/1000000000000000000:ℚ) (2514528568661,2519799063662), powerIntervalFromScaled (165139593508697319/250000000000000000:ℚ) (5427015495628,5432048721791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/2000:ℚ) (572758057917,580536906279), powerIntervalFromScaled (1557/4000:ℚ) (1352959127943,1365785163948)⟩,⟨powerIntervalFromScaled (376544825351237463/1000000000000000000:ℚ) (2370183315464,2375364238220), powerIntervalFromScaled (163516816204022319/250000000000000000:ℚ) (5348594477246,5353673162245)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (646431201316,654836764772), powerIntervalFromScaled (1090913437/3212184000:ℚ) (1013207832216,1024209122014)⟩,⟨powerIntervalFromScaled (606960706891692207/1000000000000000000:ℚ) (4790634940961,4795985154209), powerIntervalFromScaled (730042852403531363/1000000000000000000:ℚ) (6289042645979,6293468015453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1199627274353,1211687010678), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1663311251032,1677444571038)⟩,⟨powerIntervalFromScaled (541637161989292207/1000000000000000000:ℚ) (4050456100837,4056012025751), powerIntervalFromScaled (674723245099831363/1000000000000000000:ℚ) (5599413999710,5604341285831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/4000:ℚ) (1352959127943,1365785163948), powerIntervalFromScaled (3633/8000:ℚ) (1875909449382,1890776156118)⟩,⟨powerIntervalFromScaled (520304003481292207/1000000000000000000:ℚ) (3817525015327,3823104850385), powerIntervalFromScaled (659390059740831363/1000000000000000000:ℚ) (5412873673589,5417915225115)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (1013207832216,1024209122014), powerIntervalFromScaled (649651937/1606092000:ℚ) (1467742520341,1481087691218)⟩,⟨powerIntervalFromScaled (644655695103911731/1000000000000000000:ℚ) (5235544597979,5240685741221), powerIntervalFromScaled (766947613845242591/1000000000000000000:ℚ) (6763200904238,6767213821806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1663311251032,1677444571038), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2207580009954,2223367159152)⟩,⟨powerIntervalFromScaled (570427748310511731/1000000000000000000:ℚ) (4371756100895,4377245924523), powerIntervalFromScaled (701937271963642591/1000000000000000000:ℚ) (5935453371896,5940151250018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/8000:ℚ) (1875909449382,1890776156118), powerIntervalFromScaled (519/1000:ℚ) (2489744597331,2506127286352)⟩,⟨powerIntervalFromScaled (542151735590511731/1000000000000000000:ℚ) (4056129177541,4061684261834), powerIntervalFromScaled (680677452128642591/1000000000000000000:ℚ) (5672397485395,5677277484074)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1467742520341,1481087691218), powerIntervalFromScaled (561399637/1284873600:ℚ) (1728513794661,1742885001730)⟩,⟨powerIntervalFromScaled (692175476948590937/1000000000000000000:ℚ) (5814190983455,5818975058697), powerIntervalFromScaled (754667489764512659/1000000000000000000:ℚ) (6604195585026,6608352611337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2207580009954,2223367159152), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2510347263811,2526767296206)⟩,⟨powerIntervalFromScaled (613787247500990937/1000000000000000000:ℚ) (4870262752855,4875579989676), powerIntervalFromScaled (680683740803212659/1000000000000000000:ℚ) (5672474729136,5677354677010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2489744597331,2506127286352), powerIntervalFromScaled (8823/16000:ℚ) (2831210424681,2848112800991)⟩,⟨powerIntervalFromScaled (581652697022490937/1000000000000000000:ℚ) (4499144861347,4504598410893), powerIntervalFromScaled (652467282065512659/1000000000000000000:ℚ) (5329321067093,5334410658599)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1728513794661,1742885001730), powerIntervalFromScaled (1507694311/3212184000:ℚ) (2011904254114,2027179380490)⟩,⟨powerIntervalFromScaled (174250760574257683/250000000000000000:ℚ) (5874059084185,5878801077453), powerIntervalFromScaled (759376227789829217/1000000000000000000:ℚ) (6665021366897,6669123943574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2510347263811,2526767296206), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2833738693901,2850644161698)⟩,⟨powerIntervalFromScaled (153664141044057683/250000000000000000:ℚ) (4880433109265,4885745991385), powerIntervalFromScaled (681192880874829217/1000000000000000000:ℚ) (5678729614671,5683605443272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8823/16000:ℚ) (2831210424681,2848112800991), powerIntervalFromScaled (4671/8000:ℚ) (3195936533026,3213179203400)⟩,⟨powerIntervalFromScaled (144600765001507683/250000000000000000:ℚ) (4462144743781,4467609399673), powerIntervalFromScaled (649106564787829217/1000000000000000000:ℚ) (5288910758190,5294022873759)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (2011904254114,2027179380490), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2318109263751,2334148882913)⟩,⟨powerIntervalFromScaled (17429754396930781/25000000000000000:ℚ) (5876383752121,5881124092639), powerIntervalFromScaled (379727633220547671/500000000000000000:ℚ) (6666043889023,6670145543154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2833738693901,2850644161698), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3177896316292,3195126970036)⟩,⟨powerIntervalFromScaled (15277309179123281/25000000000000000:ℚ) (4838778055920,4844108569298), powerIntervalFromScaled (338635911231197671/500000000000000000:ℚ) (5630615893697,5635523138856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4671/8000:ℚ) (3195936533026,3213179203400), powerIntervalFromScaled (9861/16000:ℚ) (3584083090394,3601472141029)⟩,⟨powerIntervalFromScaled (14261446251640781/25000000000000000:ℚ) (4372096141252,4377585875474), powerIntervalFromScaled (320526019274947671/500000000000000000:ℚ) (5192464257278,5197628232259)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2318109263751,2334148882913), powerIntervalFromScaled (429021187/803046000:ℚ) (2647312631663,2663960915255)⟩,⟨powerIntervalFromScaled (692738090154527301/1000000000000000000:ℚ) (5821157963558,5825937189485), powerIntervalFromScaled (377453024651660959/500000000000000000:ℚ) (6607272897055,6611427188960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3177896316292,3195126970036), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3542955359692,3560338691597)⟩,⟨powerIntervalFromScaled (603100312520327301/1000000000000000000:ℚ) (4745792800832,4751160703561), powerIntervalFromScaled (334463672024610959/500000000000000000:ℚ) (5528663496592,5533635247112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9861/16000:ℚ) (3584083090394,3601472141029), powerIntervalFromScaled (519/800:ℚ) (3995802609920,4013130223202)⟩,⟨powerIntervalFromScaled (557821159359827301/1000000000000000000:ℚ) (4230097977411,4235621520508), powerIntervalFromScaled (314154333319510959/500000000000000000:ℚ) (5041043759598,5046283654932)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2647312631663,2663960915255), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2999687978949,3016773503282)⟩,⟨powerIntervalFromScaled (136730023495632283/200000000000000000:ℚ) (5708948388762,5713804169334), powerIntervalFromScaled (14914653000685429/20000000000000000:ℚ) (6489272761366,6493530339915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3542955359692,3560338691597), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3929044923217,3946396660904)⟩,⟨powerIntervalFromScaled (118137560343192283/200000000000000000:ℚ) (4602532522551,4607952604319), powerIntervalFromScaled (13123367544627429/20000000000000000:ℚ) (5373938454240,5379002637322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/800:ℚ) (3995802609920,4013130223202), powerIntervalFromScaled (10899/16000:ℚ) (4431240691683,4448285706637)⟩,⟨powerIntervalFromScaled (108099779428532283/200000000000000000:ℚ) (4037916020343,4043473760633), powerIntervalFromScaled (12217673044171429/20000000000000000:ℚ) (4836342348072,4841673875630)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2999687978949,3016773503282), powerIntervalFromScaled (384895037/642436800:ℚ) (3375399875442,3392736343335)⟩,⟨powerIntervalFromScaled (33496589184002179/50000000000000000:ℚ) (5540903948302,5545868103784), powerIntervalFromScaled (45746367275289339/62500000000000000:ℚ) (6313170132010,6317575788814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3929044923217,3946396660904), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4336288541232,4353413098600)⟩,⟨powerIntervalFromScaled (28693205407677179/50000000000000000:ℚ) (4410629339542,4416108683239), powerIntervalFromScaled (39937886373614339/62500000000000000:ℚ) (5168057808048,5173234477823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10899/16000:ℚ) (4431240691683,4448285706637), powerIntervalFromScaled (5709/8000:ℚ) (4890536659747,4907065083810)⟩,⟨powerIntervalFromScaled (25924945481627179/50000000000000000:ℚ) (3798020056342,3803600933222), powerIntervalFromScaled (36799162820701839/62500000000000000:ℚ) (4580714656526,4586142096819)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3375399875442,3392736343335), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4197451908361,4214675068300)⟩,⟨powerIntervalFromScaled (609322605185623191/1000000000000000000:ℚ) (4818137407326,4823476456088), powerIntervalFromScaled (29218834944993879/40000000000000000:ℚ) (6294478149099,6298899089873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4336288541232,4353413098600), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5214707124311,5230747342914)⟩,⟨powerIntervalFromScaled (507715377724223191/1000000000000000000:ℚ) (3682170381918,3687754288903), powerIntervalFromScaled (25375280281833879/40000000000000000:ℚ) (5113029245342,5118233895354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/8000:ℚ) (4890536659747,4907065083810), powerIntervalFromScaled (1557/2000:ℚ) (5881231407640,5895975655721)⟩,⟨powerIntervalFromScaled (441192546443523191/1000000000000000000:ℚ) (2993680834805,2999162129553), powerIntervalFromScaled (23158287807773879/40000000000000000:ℚ) (4468447134193,4473909931058)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4197451908361,4214675068300), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (8870952787164441/40000000000000000:ℚ) (1086213376957,1089876750219), powerIntervalFromScaled (353972404582062769/500000000000000000:ℚ) (6010478816017,6015121478494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5214707124311,5230747342914), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9596216634534,9598082473089)⟩,⟨powerIntervalFromScaled (4294780965096441/40000000000000000:ℚ) (372891889474,374756727459), powerIntervalFromScaled (303109643784562769/500000000000000000:ℚ) (4782012135698,4787365800104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5881231407640,5895975655721), powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (269783429618112769/500000000000000000:ℚ) (4027657223595,4033216405096)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14255809721890,14279786340417)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13738835576219559/40000000000000000:ℚ) (2069819898369,2074770634601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9596216634534,9598082473089), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15369672189957,15401012423013)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4124112423013/10000000000000:ℚ) (2710333129127,2715705151918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832), powerIntervalFromScaled (519/400:ℚ) (17324333814587,17369511999899)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6092611999899/10000000000000:ℚ) (4817421750903,4822761093204)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14255809721890,14279786340417), powerIntervalFromScaled (527096249/401523000:ℚ) (17756556229874,17804940879714)⟩,⟨powerIntervalFromScaled (31105687999072283/200000000000000000:ℚ) (643844948469,646529031333), powerIntervalFromScaled (23724997965617879/40000000000000000:ℚ) (4630549591542,4635959994101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15369672189957,15401012423013), powerIntervalFromScaled (34653708991/25697472000:ℚ) (18793305364702,18849583726925)⟩,⟨powerIntervalFromScaled (53382937360412283/200000000000000000:ℚ) (1427286253913,1431506908208), powerIntervalFromScaled (27903569354461879/40000000000000000:ℚ) (5881342039841,5886078850552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/400:ℚ) (17324333814587,17369511999899), powerIntervalFromScaled (5709/4000:ℚ) (21183372787242,21258866738443)⟩,⟨powerIntervalFromScaled (92476169853012283/200000000000000000:ℚ) (3207982490430,3213519163561), powerIntervalFromScaled (37540701400533879/40000000000000000:ℚ) (9107137910674,9108429878265)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (527096249/401523000:ℚ) (17756556229874,17804940879714), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21663545125060,21743059950900)⟩,⟨powerIntervalFromScaled (386739600108990937/1000000000000000000:ℚ) (2465371981923,2470613422660), powerIntervalFromScaled (452821485384210959/500000000000000000:ℚ) (8640870657652,8642785377835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (18793305364702,18849583726925), powerIntervalFromScaled (3150337181/2141456000:ℚ) (22580680921965,22668016119415)⟩,⟨powerIntervalFromScaled (490414513591790937/1000000000000000000:ℚ) (3498733447534,3504310772562), powerIntervalFromScaled (499069293809960959/500000000000000000:ℚ) (9972576122349,9972617659537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/4000:ℚ) (21183372787242,21258866738443), powerIntervalFromScaled (1557/1000:ℚ) (25452413637579,25565356821071)⟩,⟨powerIntervalFromScaled (729421255845790937/1000000000000000000:ℚ) (6281151590929,6285583377147), powerIntervalFromScaled (643936328892760959/500000000000000000:ℚ) (14511081238749,14519290624113)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21663545125060,21743059950900), powerIntervalFromScaled (4841941303/3212184000:ℚ) (23770718732854,23868465783600)⟩,⟨powerIntervalFromScaled (703738976731711731/1000000000000000000:ℚ) (5957922235644,5962603727553), powerIntervalFromScaled (999734975426842591/1000000000000000000:ℚ) (9996093958970,9996099882165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (22580680921965,22668016119415), powerIntervalFromScaled (3150337181/2055797760:ℚ) (24611876787800,24717156009187)⟩,⟨powerIntervalFromScaled (795452556422211731/1000000000000000000:ℚ) (7136940002872,7140592118285), powerIntervalFromScaled (1084603997985542591/1000000000000000000:ℚ) (11269601513311,11271647795886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/1000:ℚ) (25452413637579,25565356821071), powerIntervalFromScaled (519/320:ℚ) (27741929951762,27876410077004)⟩,⟨powerIntervalFromScaled (1082625827983611731/1000000000000000000:ℚ) (11239364924857,11241359840721), powerIntervalFromScaled (1400529404767242591/1000000000000000000:ℚ) (16417158874785,16429526324953)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (23770718732854,23868465783600), powerIntervalFromScaled (252516587/160609200:ℚ) (25981015856718,26098847088389)⟩,⟨powerIntervalFromScaled (831073492378492207/1000000000000000000:ℚ) (7612965337825,7616115145661), powerIntervalFromScaled (1149190681374031363/1000000000000000000:ℚ) (12270971100458,12274786358468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (24611876787800,24717156009187), powerIntervalFromScaled (40954383353/25697472000:ℚ) (26735301011982,26860196040809)⟩,⟨powerIntervalFromScaled (915189297873092207/1000000000000000000:ℚ) (8775455511662,8777194302927), powerIntervalFromScaled (1225325576616031363/1000000000000000000:ℚ) (13485888487066,13492016189607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/320:ℚ) (27741929951762,27876410077004), powerIntervalFromScaled (6747/4000:ℚ) (30135403907162,30293365438322)⟩,⟨powerIntervalFromScaled (1228194614269292207/1000000000000000000:ℚ) (13532385249216,13538604862279), powerIntervalFromScaled (1568642516367331363/1000000000000000000:ℚ) (19397790978904,19417323947410)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118)⟩ ![
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (25981015856718,26098847088389), powerIntervalFromScaled (10309053917/6424368000:ℚ) (27124986189230,27253570646052)⟩,⟨powerIntervalFromScaled (503372399915299629/500000000000000000:ℚ) (10099420808003,10099572579414), powerIntervalFromScaled (295330033803247319/250000000000000000:ℚ) (12779188311038,12783949613203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (26735301011982,26860196040809), powerIntervalFromScaled (166967870593/102789888000:ℚ) (27831723935030,27967067661667)⟩,⟨powerIntervalFromScaled (541086657678499629/500000000000000000:ℚ) (11232451869957,11234435059114), powerIntervalFromScaled (313167459193622319/250000000000000000:ℚ) (13931117948462,13938135637919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6747/4000:ℚ) (30135403907162,30293365438322), powerIntervalFromScaled (27507/16000:ℚ) (31371266096419,31541713233440)⟩,⟨powerIntervalFromScaled (711091802437499629/500000000000000000:ℚ) (16792082821607,16805309125427), powerIntervalFromScaled (402533598487947319/250000000000000000:ℚ) (20157589746108,20179065489445)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309053917/6424368000:ℚ) (27124986189230,27253570646052), powerIntervalFromScaled (5258722177/3212184000:ℚ) (28294915731081,28434736165931)⟩,⟨powerIntervalFromScaled (26833024826071951/25000000000000000:ℚ) (11097489156795,11099244708783), powerIntervalFromScaled (250813150050021449/200000000000000000:ℚ) (13953970815101,13961034776427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (27831723935030,27967067661667), powerIntervalFromScaled (28353034629/17131648000:ℚ) (28951352444157,29097579295843)⟩,⟨powerIntervalFromScaled (28599869190571951/25000000000000000:ℚ) (12189406113166,12193072487436), powerIntervalFromScaled (264070012648261449/200000000000000000:ℚ) (15052821333750,15062175782581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27507/16000:ℚ) (31371266096419,31541713233440), powerIntervalFromScaled (14013/8000:ℚ) (32633285077742,32816722619608)⟩,⟨powerIntervalFromScaled (37448724594044451/25000000000000000:ℚ) (18125025954801,18141407012591), powerIntervalFromScaled (338452879123561449/200000000000000000:ℚ) (21688835966934,21714357973085)⟩⟩])

private theorem firstRRLRLChecked : firstRRLRL.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (28294915731081,28434736165931), powerIntervalFromScaled (10725834791/6424368000:ℚ) (29490861695191,29642407229132)⟩,⟨powerIntervalFromScaled (45600721397633741/40000000000000000:ℚ) (12127097624458,12130650823920), powerIntervalFromScaled (1326976021622767147/1000000000000000000:ℚ) (15164125011308,15173718431120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (28951352444157,29097579295843), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30094234304737,30251784031448)⟩,⟨powerIntervalFromScaled (48226468249937741/40000000000000000:ℚ) (13168592748066,13174099807357), powerIntervalFromScaled (1387913701854367147/1000000000000000000:ℚ) (16199983364220,16211859265340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14013/8000:ℚ) (32633285077742,32816722619608), powerIntervalFromScaled (5709/3200:ℚ) (33921514691141,34118453470463)⟩,⟨powerIntervalFromScaled (62954198784277741/40000000000000000:ℚ) (19492726606316,19512499879385), powerIntervalFromScaled (1774580645755867147/1000000000000000000:ℚ) (23259144215772,23288986761394)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (47/64:ℚ) (5196918594155,5212988119210)⟩ ![
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (29490861695191,29642407229132), powerIntervalFromScaled (21660060019/12848736000:ℚ) (30098608440107,30256201906898)⟩,⟨powerIntervalFromScaled (123353271230390751/100000000000000000:ℚ) (13619032952833,13625424491245), powerIntervalFromScaled (1337998835931787633/1000000000000000000:ℚ) (15349868789190,15359863769160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30094234304737,30251784031448), powerIntervalFromScaled (116562475697/68526592000:ℚ) (30674409954226,30837787666826)⟩,⟨powerIntervalFromScaled (129386997325850751/100000000000000000:ℚ) (14610639845104,14619057389543), powerIntervalFromScaled (1396157411924587633/1000000000000000000:ℚ) (16341791410352,16353987777352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/3200:ℚ) (33921514691141,34118453470463), powerIntervalFromScaled (57609/32000:ℚ) (34575475068345,34779357890063)⟩,⟨powerIntervalFromScaled (167659801189890751/100000000000000000:ℚ) (21393983553746,21418713250180), powerIntervalFromScaled (1790314434248287633/1000000000000000000:ℚ) (23563271805434,23593970144390)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5196918594155,5212988119210), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (21660060019/12848736000:ℚ) (30098608440107,30256201906898), powerIntervalFromScaled (2733556307/1606092000:ℚ) (30712880294201,30876646317526)⟩,⟨powerIntervalFromScaled (1267604185756737463/1000000000000000000:ℚ) (14176233726009,14183750676612), powerIntervalFromScaled (274784663761666961/200000000000000000:ℚ) (15960229905673,15971568305655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (30674409954226,30837787666826), powerIntervalFromScaled (22052360267/12848736000:ℚ) (31260416501206,31429734098304)⟩,⟨powerIntervalFromScaled (1325184337168637463/1000000000000000000:ℚ) (15134002152506,15143530774877), powerIntervalFromScaled (285846419377226961/200000000000000000:ℚ) (16914705486544,16928215467026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57609/32000:ℚ) (34575475068345,34779357890063), powerIntervalFromScaled (3633/2000:ℚ) (35236007896367,35446964691644)⟩,⟨powerIntervalFromScaled (1715290848580537463/1000000000000000000:ℚ) (22124550439865,22151254425320), powerIntervalFromScaled (366191031244026961/200000000000000000:ℚ) (24354672098557,24387625217261)⟩⟩]))

private theorem firstRRLRRChecked : firstRRLRR.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split firstRRLRL firstRRLRR

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRLRLChecked firstRRLRRChecked

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (49/64:ℚ) (5676937917106,5692119168340)⟩ ![
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (30712880294201,30876646317526), powerIntervalFromScaled (22076840893/12848736000:ℚ) (31333684133734,31503748106028)⟩,⟨powerIntervalFromScaled (65085172146278327/50000000000000000:ℚ) (14741007702576,14749699383062), powerIntervalFromScaled (1409883609778443423/1000000000000000000:ℚ) (16578785970155,16591522084775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (31260416501206,31429734098304), powerIntervalFromScaled (355988101453/205579776000:ℚ) (31852259701077,32027629725276)⟩,⟨powerIntervalFromScaled (67822853181303327/50000000000000000:ℚ) (15662523517373,15673202132908), powerIntervalFromScaled (1462271771703243423/1000000000000000000:ℚ) (17493291694751,17508158281742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/2000:ℚ) (35236007896367,35446964691644), powerIntervalFromScaled (58647/32000:ℚ) (35903119662561,36121281092550)⟩,⟨powerIntervalFromScaled (87700810157108327/50000000000000000:ℚ) (22863556650086,22892295116736), powerIntervalFromScaled (1871636908430643423/1000000000000000000:ℚ) (25155214001255,25190487804536)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5676937917106,5692119168340), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (22076840893/12848736000:ℚ) (31333684133734,31503748106028), powerIntervalFromScaled (2228523133/1284873600:ℚ) (31961026776894,32137514853569)⟩,⟨powerIntervalFromScaled (1335829752781274169/1000000000000000000:ℚ) (15313260643048,15323176207694), powerIntervalFromScaled (722939436691386743/500000000000000000:ℚ) (17205441955157,17219629919792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (31852259701077,32027629725276), powerIntervalFromScaled (59856406439/34263296000:ℚ) (32449945263684,32631480897053)⟩,⟨powerIntervalFromScaled (1387687309515574169/1000000000000000000:ℚ) (16196094562001,16207961701532), powerIntervalFromScaled (747637738865586743/500000000000000000:ℚ) (18077437828176,18093703619364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58647/32000:ℚ) (35903119662561,36121281092550), powerIntervalFromScaled (29583/16000:ℚ) (36576816802929,36802314253633)⟩,⟨powerIntervalFromScaled (1792773305663974169/1000000000000000000:ℚ) (23610915063404,23641748010795), powerIntervalFromScaled (956179406694586743/500000000000000000:ℚ) (25964808733912,26002468940211)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547)⟩ ![
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (31961026776894,32137514853569), powerIntervalFromScaled (22493621767/12848736000:ℚ) (32594914984826,32777954078600)⟩,⟨powerIntervalFromScaled (1369982404028603357/1000000000000000000:ℚ) (15892901492931,15904089932514), powerIntervalFromScaled (185238537105855621/125000000000000000:ℚ) (17840105914280,17855799704799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (32449945263684,32631480897053), powerIntervalFromScaled (72457755163/41115955200:ℚ) (33053478854076,33241293913688)⟩,⟨powerIntervalFromScaled (1418874252707603357/1000000000000000000:ℚ) (16734608730737,16747702541995), powerIntervalFromScaled (191030285044455621/125000000000000000:ℚ) (18667034449854,18684741648620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29583/16000:ℚ) (36576816802929,36802314253633), powerIntervalFromScaled (11937/6400:ℚ) (37257105702981,37490071280198)⟩,⟨powerIntervalFromScaled (1831561406632103357/1000000000000000000:ℚ) (24366540965760,24399528201473), powerIntervalFromScaled (244140002125830621/125000000000000000:ℚ) (26783369894535,26823482036271)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (22493621767/12848736000:ℚ) (32594914984826,32777954078600), powerIntervalFromScaled (5675503051/3212184000:ℚ) (33235355462636,33425073237954)⟩,⟨powerIntervalFromScaled (280832140850237607/200000000000000000:ℚ) (16479842188054,16492352329882), powerIntervalFromScaled (1517971089088997457/1000000000000000000:ℚ) (18482688799973,18499942232585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (33053478854076,33241293913688), powerIntervalFromScaled (91359778249/51394944000:ℚ) (33662866093245,33857075026788)⟩,⟨powerIntervalFromScaled (290003418235237607/200000000000000000:ℚ) (17277962140931,17292320389910), powerIntervalFromScaled (1561171267972397457/1000000000000000000:ℚ) (19261974750539,19281165167061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/6400:ℚ) (37257105702981,37490071280198), powerIntervalFromScaled (15051/8000:ℚ) (37943992698568,38184559222907)⟩,⟨powerIntervalFromScaled (374075955213337607/200000000000000000:ℚ) (25130351927883,25165553068243), powerIntervalFromScaled (1993919687584297457/1000000000000000000:ℚ) (27610813340867,27653442764839)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928)⟩ ![
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (33235355462636,33425073237954), powerIntervalFromScaled (22910402641/12848736000:ℚ) (33882354860371,34078879727915)⟩,⟨powerIntervalFromScaled (179795497388584171/125000000000000000:ℚ) (17073997476415,17087877984448), powerIntervalFromScaled (1554066479789364279/1000000000000000000:ℚ) (19133104296291,19151971027490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (33662866093245,33857075026788), powerIntervalFromScaled (122863150059/68526592000:ℚ) (34278112558846,34478830440302)⟩,⟨powerIntervalFromScaled (185139380271196671/125000000000000000:ℚ) (17826053445280,17841713517658), powerIntervalFromScaled (1594061551028064279/1000000000000000000:ℚ) (19862154417159,19882869469572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15051/8000:ℚ) (37943992698568,38184559222907), powerIntervalFromScaled (60723/32000:ℚ) (38637484076691,38885785078676)⟩,⟨powerIntervalFromScaled (238653462837734171/125000000000000000:ℚ) (25902267691828,25939742162636), powerIntervalFromScaled (2034757014865464279/1000000000000000000:ℚ) (28447057080734,28492268948573)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (22910402641/12848736000:ℚ) (33882354860371,34078879727915), powerIntervalFromScaled (11559396539/6424368000:ℚ) (34535919773965,34739380885257)⟩,⟨powerIntervalFromScaled (1472591571581505501/1000000000000000000:ℚ) (17675284754754,17690584129819), powerIntervalFromScaled (1590193718512794967/1000000000000000000:ℚ) (19791268665052,19811802191641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (34278112558846,34478830440302), powerIntervalFromScaled (185869893679/102789888000:ℚ) (34899223785904,35106566311290)⟩,⟨powerIntervalFromScaled (1512167341429005501/1000000000000000000:ℚ) (18378783704448,18395782607054), powerIntervalFromScaled (1626912261116094967/1000000000000000000:ℚ) (20467471510826,20489752226441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60723/32000:ℚ) (38637484076691,38885785078676), powerIntervalFromScaled (30621/16000:ℚ) (39337586076300,39593755791537)⟩,⟨powerIntervalFromScaled (1948104493213505501/1000000000000000000:ℚ) (26682210065392,26722017102691), powerIntervalFromScaled (2075631209140794967/1000000000000000000:ℚ) (29292021169818,29339880458465)⟩⟩])

private theorem firstRRRLRLChecked : firstRRRLRL.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (109/128:ℚ) (7113102058473,7124540747794)⟩ ![
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (34535919773965,34739380885257), powerIntervalFromScaled (46445976593/25697472000:ℚ) (34865166345872,35072144240916)⟩,⟨powerIntervalFromScaled (761237320904259207/500000000000000000:ℚ) (18563445628692,18580897500976), powerIntervalFromScaled (318581619829954139/200000000000000000:ℚ) (19841006609634,19861667465881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (34899223785904,35106566311290), powerIntervalFromScaled (248876637299/137053184000:ℚ) (35211980403185,35422678829783)⟩,⟨powerIntervalFromScaled (779402521501209207/500000000000000000:ℚ) (19219024103673,19238106494276), powerIntervalFromScaled (325592311607294139/200000000000000000:ℚ) (20486901978030,20509233406890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30621/16000:ℚ) (39337586076300,39593755791537), powerIntervalFromScaled (123003/64000:ℚ) (39690117995885,39950272625137)⟩,⟨powerIntervalFromScaled (1001320636021009207/500000000000000000:ℚ) (27788736760193,27831912444931), powerIntervalFromScaled (416144187514374139/200000000000000000:ℚ) (29397791406752,29445984730033)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7113102058473,7124540747794), powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253)⟩ ![
    ⟨⟨powerIntervalFromScaled (46445976593/25697472000:ℚ) (34865166345872,35072144240916), powerIntervalFromScaled (4665436703/2569747200:ℚ) (35196056746171,35406583988261)⟩,⟨powerIntervalFromScaled (1539767498448354443/1000000000000000000:ℚ) (18874583980376,18892805377825), powerIntervalFromScaled (1610830992794158263/1000000000000000000:ℚ) (20170425526103,20191934469360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (35211980403185,35422678829783), powerIntervalFromScaled (22052360267/12092928000:ℚ) (35526205267495,35740288750676)⟩,⟨powerIntervalFromScaled (1574448904179654443/1000000000000000000:ℚ) (19503553499962,19523354223259), powerIntervalFromScaled (1644201469035658263/1000000000000000000:ℚ) (20788378377047,20811500234710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123003/64000:ℚ) (39690117995885,39950272625137), powerIntervalFromScaled (61761/32000:ℚ) (40044304889065,40308478253489)⟩,⟨powerIntervalFromScaled (2022262663449654443/1000000000000000000:ℚ) (28190356325740,28234771427715), powerIntervalFromScaled (2101020419316958263/1000000000000000000:ℚ) (29820850448284,29870385618611)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253), powerIntervalFromScaled (111/128:ℚ) (7392640366588,7403182393155)⟩ ![
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (35196056746171,35406583988261), powerIntervalFromScaled (46862757467/25697472000:ℚ) (35528591784544,35742701028099)⟩,⟨powerIntervalFromScaled (311413239864680761/200000000000000000:ℚ) (19187480993874,19206484142927), powerIntervalFromScaled (1628761309850976379/1000000000000000000:ℚ) (20501715435083,20524085545713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (35526205267495,35740288750676), powerIntervalFromScaled (752930586259/411159552000:ℚ) (35841899059024,36059396830746)⟩,⟨powerIntervalFromScaled (318016210291160761/200000000000000000:ℚ) (19789205034130,19809733281912), powerIntervalFromScaled (1660430890115676379/1000000000000000000:ℚ) (21091066553092,21114988715695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61761/32000:ℚ) (40044304889065,40308478253489), powerIntervalFromScaled (124041/64000:ℚ) (40400147522534,40668373530098)⟩,⟨powerIntervalFromScaled (408378202722560761/200000000000000000:ℚ) (28593961649091,28639631079670), powerIntervalFromScaled (2121328560050876379/1000000000000000000:ℚ) (30246023665886,30296916603577)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7392640366588,7403182393155), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (46862757467/25697472000:ℚ) (35528591784544,35742701028099), powerIntervalFromScaled (367743343/200761500:ℚ) (35862772267461,36080496257702)⟩,⟨powerIntervalFromScaled (787185333749439277/500000000000000000:ℚ) (19502127205371,19521924311953), powerIntervalFromScaled (411674741067609457/250000000000000000:ℚ) (20834866766223,20858111104917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (35841899059024,36059396830746), powerIntervalFromScaled (3150337181/1713164800:ℚ) (36159062455423,36380003823977)⟩,⟨powerIntervalFromScaled (802850697473439277/500000000000000000:ℚ) (20075967111232,20097232028091), powerIntervalFromScaled (419162430224484457/250000000000000000:ℚ) (21394954624185,21419686919910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124041/64000:ℚ) (40400147522534,40668373530098), powerIntervalFromScaled (1557/800:ℚ) (40757646660126,41029959305320)⟩,⟨powerIntervalFromScaled (1030763120648939277/500000000000000000:ℚ) (28999543619924,29046482266816), powerIntervalFromScaled (535411317258059457/250000000000000000:ℚ) (30673301810212,30725568412921)⟩⟩]))

private theorem firstRRRLRRChecked : firstRRRLRR.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split firstRRRLRL firstRRRLRR

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRLRLChecked firstRRRLRRChecked

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (113/128:ℚ) (7677877249538,7687453110039)⟩ ![
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (35862772267461,36080496257702), powerIntervalFromScaled (47279538341/25697472000:ℚ) (36198598998206,36419970570840)⟩,⟨powerIntervalFromScaled (1591680826980112009/1000000000000000000:ℚ) (19818513284240,19839116533791), powerIntervalFromScaled (166464387105258253/100000000000000000:ℚ) (21169870080863,21194001688650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (36159062455423,36380003823977), powerIntervalFromScaled (759231260621/411159552000:ℚ) (36477696131825,36702110481581)⟩,⟨powerIntervalFromScaled (1621309845776312009/1000000000000000000:ℚ) (20363828261379,20385838944804), powerIntervalFromScaled (169285786212668253/100000000000000000:ℚ) (21700030832756,21725583041909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/800:ℚ) (40757646660126,41029959305320), powerIntervalFromScaled (125079/64000:ℚ) (41116803062835,41393236426383)⟩,⟨powerIntervalFromScaled (2081168266246612009/1000000000000000000:ℚ) (29407093235880,29455315963184), powerIntervalFromScaled (216197045660688253/100000000000000000:ℚ) (31102675739443,31156331882197)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7677877249538,7687453110039), powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125)⟩ ![
    ⟨⟨powerIntervalFromScaled (47279538341/25697472000:ℚ) (36198598998206,36419970570840), powerIntervalFromScaled (23743964389/12848736000:ℚ) (36536072776905,36761124857807)⟩,⟨powerIntervalFromScaled (12871972821548959/8000000000000000:ℚ) (20136630029532,20158051587037), powerIntervalFromScaled (841297973113774639/500000000000000000:ℚ) (21506716068634,21531747966902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (36477696131825,36702110481581), powerIntervalFromScaled (381190798901/205579776000:ℚ) (36797800760864,37025717552021)⟩,⟨powerIntervalFromScaled (13095250528444159/8000000000000000:ℚ) (20652777136896,20675542637379), powerIntervalFromScaled (854527607824474639/500000000000000000:ℚ) (22006283542881,22032665397980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125079/64000:ℚ) (41116803062835,41393236426383), powerIntervalFromScaled (62799/32000:ℚ) (41477617488837,41758205737418)⟩,⟨powerIntervalFromScaled (16806536073252159/8000000000000000:ℚ) (29816601600134,29866123248397), powerIntervalFromScaled (1091152017094324639/500000000000000000:ℚ) (31534136416950,31589197952188)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125), powerIntervalFromScaled (115/128:ℚ) (7968824932546,7977363967235)⟩ ![
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (36536072776905,36761124857807), powerIntervalFromScaled (9539263843/5139494400:ℚ) (36875194400550,37103960005450)⟩,⟨powerIntervalFromScaled (325263584093875257/200000000000000000:ℚ) (20456468366611,20478720376632), powerIntervalFromScaled (1700555106834230403/1000000000000000000:ℚ) (21845395544156,21871340734665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (36797800760864,37025717552021), powerIntervalFromScaled (255177311661/137053184000:ℚ) (37119377012695,37350825781032)⟩,⟨powerIntervalFromScaled (330498143773055257/200000000000000000:ℚ) (20942802509579,20966331830712), powerIntervalFromScaled (1725241684392430403/1000000000000000000:ℚ) (22313701237566,22340922423426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62799/32000:ℚ) (41477617488837,41758205737418), powerIntervalFromScaled (126117/64000:ℚ) (41840090693516,42124868079474)⟩,⟨powerIntervalFromScaled (424094478332515257/200000000000000000:ℚ) (30228059919067,30278895305335), powerIntervalFromScaled (2202645914236630403/1000000000000000000:ℚ) (31967674908955,32024157666557)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7968824932546,7977363967235), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (9539263843/5139494400:ℚ) (36875194400550,37103960005450), powerIntervalFromScaled (11976177413/6424368000:ℚ) (37215964663028,37448476897197)⟩,⟨powerIntervalFromScaled (82182235351145769/50000000000000000:ℚ) (20778019343904,20801113930610), powerIntervalFromScaled (859260635450710063/500000000000000000:ℚ) (22185899443877,22212770908781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (37119377012695,37350825781032), powerIntervalFromScaled (192170568041/102789888000:ℚ) (37442425555011,37677435911641)⟩,⟨powerIntervalFromScaled (83403148411870769/50000000000000000:ℚ) (21233893268038,21258195366617), powerIntervalFromScaled (870708586172910063/500000000000000000:ℚ) (22622272516157,22650342669973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126117/64000:ℚ) (41840090693516,42124868079474), powerIntervalFromScaled (31659/16000:ℚ) (42204223429480,42493224290553)⟩,⟨powerIntervalFromScaled (107006716815975769/50000000000000000:ℚ) (30641459500009,30693623417882), powerIntervalFromScaled (1111498005118510063/500000000000000000:ℚ) (32403282382333,32461202169663)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (117/128:ℚ) (8265495451865,8272925860511)⟩ ![
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (37215964663028,37448476897197), powerIntervalFromScaled (48113100089/25697472000:ℚ) (37558384355144,37794676413089)⟩,⟨powerIntervalFromScaled (1660976889938835041/1000000000000000000:ℚ) (21101274129774,21125223396979), powerIntervalFromScaled (434123589357284343/250000000000000000:ℚ) (22528218823036,22556029524898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (37442425555011,37677435911641), powerIntervalFromScaled (154366521869/82231910400:ℚ) (37766947053066,38005548684192)⟩,⟨powerIntervalFromScaled (1683622979137135041/1000000000000000000:ℚ) (21526038415133,21551122201260), powerIntervalFromScaled (439395396134859343/250000000000000000:ℚ) (22931986091821,22960914803259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31659/16000:ℚ) (42204223429480,42493224290553), powerIntervalFromScaled (25431/12800:ℚ) (42570016446588,42863275205623)⟩,⟨powerIntervalFromScaled (2159802766584035041/1000000000000000000:ℚ) (31056791749043,31110298968725), powerIntervalFromScaled (560838559170634343/250000000000000000:ℚ) (32840950102434,32900322704377)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8265495451865,8272925860511), powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692)⟩ ![
    ⟨⟨powerIntervalFromScaled (48113100089/25697472000:ℚ) (37558384355144,37794676413089), powerIntervalFromScaled (24160745263/12848736000:ℚ) (37902454264648,38142559429801)⟩,⟨powerIntervalFromScaled (419578599413396963/250000000000000000:ℚ) (21426224009500,21451040040694), powerIntervalFromScaled (350894857273747163/200000000000000000:ℚ) (22872344852681,22901107734499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (37766947053066,38005548684192), powerIntervalFromScaled (129163824421/68526592000:ℚ) (38092942169691,38335164836361)⟩,⟨powerIntervalFromScaled (424792666861446963/250000000000000000:ℚ) (21819227065494,21845101402682), powerIntervalFromScaled (354746965404947163/200000000000000000:ℚ) (23242830789088,23272627600370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25431/12800:ℚ) (42570016446588,42863275205623), powerIntervalFromScaled (63837/32000:ℚ) (42937470491966,43235021656648)⟩,⟨powerIntervalFromScaled (544869401699496963/250000000000000000:ℚ) (31474048168879,31528913437237), powerIntervalFromScaled (452744101810687163/200000000000000000:ℚ) (33280669430988,33341510609984)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692), powerIntervalFromScaled (119/128:ℚ) (8567900660916,8574149518260)⟩ ![
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (37902454264648,38142559429801), powerIntervalFromScaled (48529880963/25697472000:ℚ) (38248175176257,38492126820675)⟩,⟨powerIntervalFromScaled (84782857972006903/50000000000000000:ℚ) (21752860382379,21778555240763), powerIntervalFromScaled (443115244651532749/250000000000000000:ℚ) (23218268816863,23247996802087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (38092942169691,38335164836361), powerIntervalFromScaled (778133283707/411159552000:ℚ) (38420411565314,38666285103179)⟩,⟨powerIntervalFromScaled (85735297497221903/50000000000000000:ℚ) (22113448443125,22140122148398), powerIntervalFromScaled (447469201714132749/250000000000000000:ℚ) (23554795541511,23585469947502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63837/32000:ℚ) (42937470491966,43235021656648), powerIntervalFromScaled (128193/64000:ℚ) (43306586310034,43608464472610)⟩,⟨powerIntervalFromScaled (109957939108596903/50000000000000000:ℚ) (31893220356809,31949458397421), powerIntervalFromScaled (571023685949907749/250000000000000000:ℚ) (33722431824087,33784757320171)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8567900660916,8574149518260), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (48529880963/25697472000:ℚ) (38248175176257,38492126820675), powerIntervalFromScaled (243691357/128487360:ℚ) (38595547871684,38843379455743)⟩,⟨powerIntervalFromScaled (1713005105391216383/1000000000000000000:ℚ) (22081174758902,22107760487425), powerIntervalFromScaled (447613588985865899/250000000000000000:ℚ) (23565982109870,23596688102426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (38420411565314,38666285103179), powerIntervalFromScaled (97660452611/51394944000:ℚ) (38749355897978,38998910217055)⟩,⟨powerIntervalFromScaled (1730228744296916383/1000000000000000000:ℚ) (22408691879070,22436173723069), powerIntervalFromScaled (451501858018665899/250000000000000000:ℚ) (23867869389373,23899430837672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128193/64000:ℚ) (43306586310034,43608464472610), powerIntervalFromScaled (16089/8000:ℚ) (43677364642522,43983604479529)⟩,⟨powerIntervalFromScaled (2218846218768916383/1000000000000000000:ℚ) (32314300002699,32371925515915), powerIntervalFromScaled (576119214580515899/250000000000000000:ℚ) (34166228830199,34230054361042)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (121/128:ℚ) (8876052236115,8881045506863)⟩ ![
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (38595547871684,38843379455743), powerIntervalFromScaled (48946661837/25697472000:ℚ) (38944573129660,39196318201759)⟩,⟨powerIntervalFromScaled (1730358166404966353/1000000000000000000:ℚ) (22411158758061,22438647379457), powerIntervalFromScaled (1808454341082564861/1000000000000000000:ℚ) (23915476233594,23947173117909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (38749355897978,38998910217055), powerIntervalFromScaled (261477986023/137053184000:ℚ) (39079775823357,39333040907790)⟩,⟨powerIntervalFromScaled (1745738969034366353/1000000000000000000:ℚ) (22704946809171,22733245516256), powerIntervalFromScaled (1822126611685664861/1000000000000000000:ℚ) (24182041477467,24214499368495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16089/8000:ℚ) (43677364642522,43983604479529), powerIntervalFromScaled (129231/64000:ℚ) (44049806228492,44360442500488)⟩,⟨powerIntervalFromScaled (2238539843488766353/1000000000000000000:ℚ) (32737278887060,32796306550050), powerIntervalFromScaled (2324866770955464861/1000000000000000000:ℚ) (34612052088269,34677393349212)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8876052236115,8881045506863), powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193)⟩ ![
    ⟨⟨powerIntervalFromScaled (48946661837/25697472000:ℚ) (38944573129660,39196318201759), powerIntervalFromScaled (24577526137/12848736000:ℚ) (39295251725957,39550943922217)⟩,⟨powerIntervalFromScaled (1747716274169439583/1000000000000000000:ℚ) (22742804104726,22771207621552), powerIntervalFromScaled (365292171521449513/200000000000000000:ℚ) (24266742794952,24299443435975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (39079775823357,39333040907790), powerIntervalFromScaled (3150337181/1644638208:ℚ) (39411671994780,39668677902602)⟩,⟨powerIntervalFromScaled (1761236543539139583/1000000000000000000:ℚ) (23002202771877,23031327020234), powerIntervalFromScaled (367646851129149513/200000000000000000:ℚ) (24497301052957,24530664740044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129231/64000:ℚ) (44049806228492,44360442500488), powerIntervalFromScaled (519/256:ℚ) (44423911804359,44738979355656)⟩,⟨powerIntervalFromScaled (2258239584052639583/1000000000000000000:ℚ) (33162148879166,33222593345977), powerIntervalFromScaled (469052880190229513/200000000000000000:ℚ) (35059893325856,35126765989953)⟩⟩])

private theorem firstRRRRRLLChecked : firstRRRRRLL.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193), powerIntervalFromScaled (123/128:ℚ) (9189961682432,9193624235803)⟩ ![
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (39295251725957,39550943922217), powerIntervalFromScaled (49363442711/25697472000:ℚ) (39647584433414,39907257477385)⟩,⟨powerIntervalFromScaled (1765079361148431493/1000000000000000000:ℚ) (23076102627125,23105433021795), powerIntervalFromScaled (922236914984105947/500000000000000000:ℚ) (24619773503436,24653490746666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (39411671994780,39668677902602), powerIntervalFromScaled (790734632431/411159552000:ℚ) (39745045063241,40005821926143)⟩,⟨powerIntervalFromScaled (1776721388030731493/1000000000000000000:ℚ) (23300449406156,23330407827896), powerIntervalFromScaled (927165137422005947/500000000000000000:ℚ) (24813637463299,24847916252778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/256:ℚ) (44423911804359,44738979355656), powerIntervalFromScaled (130269/64000:ℚ) (44799682103909,45119215862305)⟩,⟨powerIntervalFromScaled (2277945368988631493/1000000000000000000:ℚ) (33588901935239,33650777836849), powerIntervalFromScaled (1182834834230105947/500000000000000000:ℚ) (35509744357331,35578164075387)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9189961682432,9193624235803), powerIntervalFromScaled (247/256:ℚ) (9269340043718,9272658051534)⟩ ![
    ⟨⟨powerIntervalFromScaled (49363442711/25697472000:ℚ) (39647584433414,39907257477385), powerIntervalFromScaled (98935275859/51394944000:ℚ) (39824371319544,40086047460943)⟩,⟨powerIntervalFromScaled (895700033763981177/500000000000000000:ℚ) (23584303306061,23615061048099), powerIntervalFromScaled (57642873660253931/31250000000000000:ℚ) (24621701139163,24655423954565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (39745045063241,40005821926143), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (39912285636664,40174959299444)⟩,⟨powerIntervalFromScaled (900573065255331177/500000000000000000:ℚ) (23773378597741,23804671659326), powerIntervalFromScaled (14480180788892389/7812500000000000:ℚ) (24796562478718,24830791715877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (130269/64000:ℚ) (44799682103909,45119215862305), powerIntervalFromScaled (261057/128000:ℚ) (44988191753661,45309971739548)⟩,⟨powerIntervalFromScaled (1153304917288731177/500000000000000000:ℚ) (34212779317040,34276762699739), powerIntervalFromScaled (18491909257723639/7812500000000000:ℚ) (35538349420994,35606867807807)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9269340043718,9272658051534), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (98935275859/51394944000:ℚ) (39824371319544,40086047460943), powerIntervalFromScaled (12392958287/6424368000:ℚ) (40001572021960,40265259724328)⟩,⟨powerIntervalFromScaled (900063024589970211/500000000000000000:ℚ) (23753566180302,23784803040210), powerIntervalFromScaled (926770882521382429/500000000000000000:ℚ) (24798110532678,24832344261616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (39912285636664,40174959299444), powerIntervalFromScaled (66157080801/34263296000:ℚ) (40079895677423,40344473700518)⟩,⟨powerIntervalFromScaled (904458740445970211/500000000000000000:ℚ) (23924490462043,23956213007068), powerIntervalFromScaled (930731581330882429/500000000000000000:ℚ) (24954236073011,24988923564939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261057/128000:ℚ) (44988191753661,45309971739548), powerIntervalFromScaled (32697/16000:ℚ) (45177117858324,45501152834838)⟩,⟨powerIntervalFromScaled (1158254046295820211/500000000000000000:ℚ) (34429066463633,34493784536332), powerIntervalFromScaled (1188565538046882429/500000000000000000:ℚ) (35763225515431,35832520797840)⟩⟩]))

private theorem firstRRRRRLRChecked : firstRRRRRLR.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split firstRRRRRLL firstRRRRRLR

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRRLLChecked firstRRRRRLRChecked

private def firstRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (249/256:ℚ) (9429179197197,9431793756934)⟩ ![
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (40001572021960,40265259724328), powerIntervalFromScaled (99352056733/51394944000:ℚ) (40179186636454,40444894374178)⟩,⟨powerIntervalFromScaled (904426626010154877/500000000000000000:ℚ) (23923240291303,23954959277172), powerIntervalFromScaled (1862513129963307459/1000000000000000000:ℚ) (24974953800006,25009701617937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (40079895677423,40344473700518), powerIntervalFromScaled (318184055281/164463820800:ℚ) (40247875266245,40514365219235)⟩,⟨powerIntervalFromScaled (908342808783304877/500000000000000000:ℚ) (24075846182707,24108000361736), powerIntervalFromScaled (1869460214469007459/1000000000000000000:ℚ) (25112170919525,25147318947038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32697/16000:ℚ) (45177117858324,45501152834838), powerIntervalFromScaled (52419/25600:ℚ) (45366460508890,45692759249533)⟩,⟨powerIntervalFromScaled (1163203917828354877/500000000000000000:ℚ) (34645822531963,34711278965222), powerIntervalFromScaled (2387299617498807459/1000000000000000000:ℚ) (35988596782966,36058672834136)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9429179197197,9431793756934), powerIntervalFromScaled (125/128:ℚ) (9509640338676,9511895962529)⟩ ![
    ⟨⟨powerIntervalFromScaled (99352056733/51394944000:ℚ) (40179186636454,40444894374178), powerIntervalFromScaled (9956044717/5139494400:ℚ) (40357215258635,40624951516931)⟩,⟨powerIntervalFromScaled (1817581667846967199/1000000000000000000:ℚ) (24093324652519,24125528769922), powerIntervalFromScaled (1871486042804391507/1000000000000000000:ℚ) (25152229943724,25187495023697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (40247875266245,40514365219235), powerIntervalFromScaled (797035306793/411159552000:ℚ) (40416224483714,40684633945306)⟩,⟨powerIntervalFromScaled (1824450530826067199/1000000000000000000:ℚ) (24227444497696,24260032455546), powerIntervalFromScaled (1877454285641891507/1000000000000000000:ℚ) (25270365726051,25305976564148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52419/25600:ℚ) (45366460508890,45692759249533), powerIntervalFromScaled (131307/64000:ℚ) (45556219796194,45884791084808)⟩,⟨powerIntervalFromScaled (2336309055090567199/1000000000000000000:ℚ) (34863046545270,34929245006773), powerIntervalFromScaled (2397469999592091507/1000000000000000000:ℚ) (36214462234338,36285322924679)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9509640338676,9511895962529), powerIntervalFromScaled (251/256:ℚ) (9590462755145,9592354613061)⟩ ![
    ⟨⟨powerIntervalFromScaled (9956044717/5139494400:ℚ) (40357215258635,40624951516931), powerIntervalFromScaled (99768837607/51394944000:ℚ) (40535657983938,40805431258832)⟩,⟨powerIntervalFromScaled (1826311288503224091/1000000000000000000:ℚ) (24263818283308,24296510535303), powerIntervalFromScaled (470115123632761539/250000000000000000:ℚ) (25329937972290,25365723484948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (40416224483714,40684633945306), powerIntervalFromScaled (532406983589/274106368000:ℚ) (40584943410272,40855279968286)⟩,⟨powerIntervalFromScaled (1832212211011124091/1000000000000000000:ℚ) (24379284150795,24412308026544), powerIntervalFromScaled (471361341369111539/250000000000000000:ℚ) (25428819206190,25464895124060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131307/64000:ℚ) (45556219796194,45884791084808), powerIntervalFromScaled (263133/128000:ℚ) (45746395810906,46077248441668)⟩,⟨powerIntervalFromScaled (2346211742259124091/1000000000000000000:ℚ) (35080737531848,35147681686403), powerIntervalFromScaled (601910553203661539/250000000000000000:ℚ) (36440820885324,36512470082496)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9590462755145,9592354613061), powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088)⟩ ![
    ⟨⟨powerIntervalFromScaled (99768837607/51394944000:ℚ) (40535657983938,40805431258832), powerIntervalFromScaled (24994307011/12848736000:ℚ) (40714514907616,40986333705927)⟩,⟨powerIntervalFromScaled (28672532904338927/15625000000000000:ℚ) (24434720208870,24467903596002), powerIntervalFromScaled (377887295231550699/200000000000000000:ℚ) (25508076899973,25544386013552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (40584943410272,40855279968286), powerIntervalFromScaled (400092821987/205579776000:ℚ) (40754032126219,41026303377576)⟩,⟨powerIntervalFromScaled (14374770691492901/7812500000000000:ℚ) (24531363891547,24564825818542), powerIntervalFromScaled (378686688664530699/200000000000000000:ℚ) (25587530079304,25624073340332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263133/128000:ℚ) (45746395810906,46077248441668), powerIntervalFromScaled (65913/32000:ℚ) (45936988643541,46270131420938)⟩,⟨powerIntervalFromScaled (36814310758976427/15625000000000000:ℚ) (35298894524960,35366588034505), powerIntervalFromScaled (483563249531770699/200000000000000000:ℚ) (36667671756671,36740113325586)⟩⟩]))

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088), powerIntervalFromScaled (253/256:ℚ) (9753192104877,9754341874615)⟩ ![
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (40714514907616,40986333705927), powerIntervalFromScaled (100185618481/51394944000:ℚ) (40893786124748,41167658964070)⟩,⟨powerIntervalFromScaled (368754822380628213/200000000000000000:ℚ) (24606029460165,24639706980471), powerIntervalFromScaled (1898413978748810241/1000000000000000000:ℚ) (25686645746796,25723481627131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (40754032126219,41026303377576), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (40923490711717,41197704262420)⟩,⟨powerIntervalFromScaled (369545166752688213/200000000000000000:ℚ) (24683682475197,24717584581059), powerIntervalFromScaled (1901418508583810241/1000000000000000000:ℚ) (25746497070458,25783509932229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65913/32000:ℚ) (45936988643541,46270131420938), powerIntervalFromScaled (264171/128000:ℚ) (46127998384454,46463440123270)⟩,⟨powerIntervalFromScaled (473204297099128213/200000000000000000:ℚ) (35517516562816,35585963086422), powerIntervalFromScaled (2427992094668810241/1000000000000000000:ℚ) (36895013874064,36968251676888)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9753192104877,9754341874615), powerIntervalFromScaled (127/128:ℚ) (9835099382543,9835870797095)⟩ ![
    ⟨⟨powerIntervalFromScaled (100185618481/51394944000:ℚ) (40893786124748,41167658964070), powerIntervalFromScaled (50197004459/25697472000:ℚ) (41073471730237,41349407138920)⟩,⟨powerIntervalFromScaled (370501459711438789/200000000000000000:ℚ) (24777745073869,24811919722879), powerIntervalFromScaled (1907392993417125587/1000000000000000000:ℚ) (25865643538463,25903009348987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (40923490711717,41197704262420), powerIntervalFromScaled (3150337181/1612390400:ℚ) (41093319246786,41369482711909)⟩,⟨powerIntervalFromScaled (371095551450818789/200000000000000000:ℚ) (24836238662650,24870583069281), powerIntervalFromScaled (1909400550716025587/1000000000000000000:ℚ) (25905718910364,25943203624669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (264171/128000:ℚ) (46127998384454,46463440123270), powerIntervalFromScaled (26469/12800:ℚ) (46319425123841,46657174649141)⟩,⟨powerIntervalFromScaled (475185704905558789/200000000000000000:ℚ) (35736602688516,35805805882390), powerIntervalFromScaled (2438169744439225587/1000000000000000000:ℚ) (37122846268065,37196884164222)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9835099382543,9835870797095), powerIntervalFromScaled (255/256:ℚ) (9917368624013,9917756787435)⟩ ![
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (41073471730237,41349407138920), powerIntervalFromScaled (20120479871/10278988800:ℚ) (41253571818808,41531578335943)⟩,⟨powerIntervalFromScaled (372248331572288497/200000000000000000:ℚ) (24949866092302,24984540863039), powerIntervalFromScaled (1916373511324308433/1000000000000000000:ℚ) (26045069306300,26082968208046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (41093319246786,41369482711909), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (41263517811304,41541638814978)⟩,⟨powerIntervalFromScaled (372645281903268497/200000000000000000:ℚ) (24989031220404,25023820043994), powerIntervalFromScaled (1917379559227808433/1000000000000000000:ℚ) (26065194335326,26103153148169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/12800:ℚ) (46319425123841,46657174649141), powerIntervalFromScaled (265209/128000:ℚ) (46511268951740,46851335098857)⟩,⟨powerIntervalFromScaled (477167399444368497/200000000000000000:ℚ) (35956151950003,36026115467491), powerIntervalFromScaled (2448349187615708433/1000000000000000000:ℚ) (37351167974082,37426009820254)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9917368624013,9917756787435), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (20120479871/10278988800:ℚ) (41253571818808,41531578335943), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41434086485013,41714172660412)⟩,⟨powerIntervalFromScaled (934988590940287231/500000000000000000:ℚ) (25122391563353,25157569446341), powerIntervalFromScaled (1925355523679878003/1000000000000000000:ℚ) (26224922087190,26263357238792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (41263517811304,41541638814978), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41434086485013,41714172660412)⟩,⟨powerIntervalFromScaled (935485890565087231/500000000000000000:ℚ) (25142058920490,25177294271523), powerIntervalFromScaled (1925355523679878003/1000000000000000000:ℚ) (26224922087190,26263357238792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265209/128000:ℚ) (46511268951740,46851335098857), powerIntervalFromScaled (519/250:ℚ) (46703529958034,47045921572547)⟩,⟨powerIntervalFromScaled (1197873447586887231/500000000000000000:ℚ) (36176163400007,36246890891599), powerIntervalFromScaled (2458530414893378003/1000000000000000000:ℚ) (37579978032299,37655627682431)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB1T0Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB1T0Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (101094864829,103309616917), powerIntervalFromScaled (739617643/2141456000:ℚ) (1050006497712,1061228746317)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (504779312692743423/1000000000000000000:ℚ) (3650828070895,3656411854677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (507846965730,515036366718)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (514888799175643423/1000000000000000000:ℚ) (3759107495476,3764689996153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (519/2000:ℚ) (572758057917,580536906279)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (514888799175643423/1000000000000000000:ℚ) (3759107495476,3764689996153)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (1050006497712,1061228746317), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1934999949739,1950049656778)⟩,⟨powerIntervalFromScaled (318118376068237463/1000000000000000000:ℚ) (1848625038992,1853364379476), powerIntervalFromScaled (151585605209147319/250000000000000000:ℚ) (4783443846046,4788796939061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (507846965730,515036366718), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1199627274353,1211687010678)⟩,⟨powerIntervalFromScaled (391954640678237463/1000000000000000000:ℚ) (2514528568661,2519799063662), powerIntervalFromScaled (165139593508697319/250000000000000000:ℚ) (5427015495628,5432048721791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/2000:ℚ) (572758057917,580536906279), powerIntervalFromScaled (1557/4000:ℚ) (1352959127943,1365785163948)⟩,⟨powerIntervalFromScaled (376544825351237463/1000000000000000000:ℚ) (2370183315464,2375364238220), powerIntervalFromScaled (163516816204022319/250000000000000000:ℚ) (5348594477246,5353673162245)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1934999949739,1950049656778), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2485023479906,2501397498442)⟩,⟨powerIntervalFromScaled (459241869248892207/1000000000000000000:ℚ) (3175934663530,3181464472783), powerIntervalFromScaled (601185977561231363/1000000000000000000:ℚ) (4723606335603,4728982753357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1199627274353,1211687010678), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1663311251032,1677444571038)⟩,⟨powerIntervalFromScaled (541637161989292207/1000000000000000000:ℚ) (4050456100837,4056012025751), powerIntervalFromScaled (674723245099831363/1000000000000000000:ℚ) (5599413999710,5604341285831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/4000:ℚ) (1352959127943,1365785163948), powerIntervalFromScaled (3633/8000:ℚ) (1875909449382,1890776156118)⟩,⟨powerIntervalFromScaled (520304003481292207/1000000000000000000:ℚ) (3817525015327,3823104850385), powerIntervalFromScaled (659390059740831363/1000000000000000000:ℚ) (5412873673589,5417915225115)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716)⟩ ![
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2485023479906,2501397498442), powerIntervalFromScaled (1654901131/3023232000:ℚ) (2787386697914,2804233785405)⟩,⟨powerIntervalFromScaled (512341085685211731/1000000000000000000:ℚ) (3731723938816,3737307216333), powerIntervalFromScaled (58418665174653941/100000000000000000:ℚ) (4528064361449,4533508908788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1663311251032,1677444571038), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1925287356354,1940307577390)⟩,⟨powerIntervalFromScaled (598733706486711731/1000000000000000000:ℚ) (4695234269050,4700621345512), powerIntervalFromScaled (66635787463393941/100000000000000000:ℚ) (5497390691448,5502381659575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/8000:ℚ) (1875909449382,1890776156118), powerIntervalFromScaled (1557/3200:ℚ) (2171370356761,2187069168310)⟩,⟨powerIntervalFromScaled (574057547394711731/1000000000000000000:ℚ) (4412820875997,4418299613361), powerIntervalFromScaled (64509805479893941/100000000000000000:ℚ) (5240840721771,5245979020991)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2615976024110,2632575103716), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654901131/3023232000:ℚ) (2787386697914,2804233785405), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3108145177935,3125324797490)⟩,⟨powerIntervalFromScaled (129571164595012599/250000000000000000:ℚ) (3795707096039,3801288086401), powerIntervalFromScaled (589529727275442591/1000000000000000000:ℚ) (4589238653683,4594663237796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1925287356354,1940307577390), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2207580009954,2223367159152)⟩,⟨powerIntervalFromScaled (152120105553462599/250000000000000000:ℚ) (4808325035878,4813668095302), powerIntervalFromScaled (675739661431442591/1000000000000000000:ℚ) (5611851165880,5616770495120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/3200:ℚ) (2171370356761,2187069168310), powerIntervalFromScaled (519/1000:ℚ) (2489744597331,2506127286352)⟩,⟨powerIntervalFromScaled (145051102373462599/250000000000000000:ℚ) (4482642635825,4488101196078), powerIntervalFromScaled (651131361390742591/1000000000000000000:ℚ) (5313245699595,5318344307087)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3108145177935,3125324797490), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3447412728280,3464774035787)⟩,⟨powerIntervalFromScaled (519986573542890937/1000000000000000000:ℚ) (3814092695530,3819672724899), powerIntervalFromScaled (590627224005112659/1000000000000000000:ℚ) (4601836827201,4607257146031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2207580009954,2223367159152), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2510347263811,2526767296206)⟩,⟨powerIntervalFromScaled (613787247500990937/1000000000000000000:ℚ) (4870262752855,4875579989676), powerIntervalFromScaled (680683740803212659/1000000000000000000:ℚ) (5672474729136,5677354677010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2489744597331,2506127286352), powerIntervalFromScaled (8823/16000:ℚ) (2831210424681,2848112800991)⟩,⟨powerIntervalFromScaled (581652697022490937/1000000000000000000:ℚ) (4499144861347,4504598410893), powerIntervalFromScaled (652467282065512659/1000000000000000000:ℚ) (5329321067093,5334410658599)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3447412728280,3464774035787), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3805298243853,3822680483295)⟩,⟨powerIntervalFromScaled (129363233004132683/250000000000000000:ℚ) (3786732446267,3792313856707), powerIntervalFromScaled (587486334427929217/1000000000000000000:ℚ) (4565812140114,4571244516068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2510347263811,2526767296206), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2833738693901,2850644161698)⟩,⟨powerIntervalFromScaled (153664141044057683/250000000000000000:ℚ) (4880433109265,4885745991385), powerIntervalFromScaled (681192880874829217/1000000000000000000:ℚ) (5678729614671,5683605443272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8823/16000:ℚ) (2831210424681,2848112800991), powerIntervalFromScaled (4671/8000:ℚ) (3195936533026,3213179203400)⟩,⟨powerIntervalFromScaled (144600765001507683/250000000000000000:ℚ) (4462144743781,4467609399673), powerIntervalFromScaled (649106564787829217/1000000000000000000:ℚ) (5288910758190,5294022873759)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971)⟩ ![
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3805298243853,3822680483295), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4181906138386,4199139004389)⟩,⟨powerIntervalFromScaled (12767279093240781/25000000000000000:ℚ) (3714024482434,3719608100050), powerIntervalFromScaled (290057933733597671/500000000000000000:ℚ) (4481634393839,4487093257251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2833738693901,2850644161698), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3177896316292,3195126970036)⟩,⟨powerIntervalFromScaled (15277309179123281/25000000000000000:ℚ) (4838778055920,4844108569298), powerIntervalFromScaled (338635911231197671/500000000000000000:ℚ) (5630615893697,5635523138856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4671/8000:ℚ) (3195936533026,3213179203400), powerIntervalFromScaled (9861/16000:ℚ) (3584083090394,3601472141029)⟩,⟨powerIntervalFromScaled (14261446251640781/25000000000000000:ℚ) (4372096141252,4377585875474), powerIntervalFromScaled (320526019274947671/500000000000000000:ℚ) (5192464257278,5197628232259)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4181906138386,4199139004389), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4577336720987,4594240692679)⟩,⟨powerIntervalFromScaled (499710112412127301/1000000000000000000:ℚ) (3596917906545,3602500521722), powerIntervalFromScaled (284263180919910959/500000000000000000:ℚ) (4350294592606,4355789977831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3177896316292,3195126970036), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3542955359692,3560338691597)⟩,⟨powerIntervalFromScaled (603100312520327301/1000000000000000000:ℚ) (4745792800832,4751160703561), powerIntervalFromScaled (334463672024610959/500000000000000000:ℚ) (5528663496592,5533635247112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9861/16000:ℚ) (3584083090394,3601472141029), powerIntervalFromScaled (519/800:ℚ) (3995802609920,4013130223202)⟩,⟨powerIntervalFromScaled (557821159359827301/1000000000000000000:ℚ) (4230097977411,4235621520508), powerIntervalFromScaled (314154333319510959/500000000000000000:ℚ) (5041043759598,5046283654932)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4577336720987,4594240692679), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5425048605516,5440720884276)⟩,⟨powerIntervalFromScaled (88251075875752283/200000000000000000:ℚ) (2994309265325,2999790755706), powerIntervalFromScaled (35886062637551839/62500000000000000:ℚ) (4414174393397,4419652755458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3542955359692,3560338691597), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4336288541232,4353413098600)⟩,⟨powerIntervalFromScaled (109997231589272283/200000000000000000:ℚ) (4142816726823,4148357479142), powerIntervalFromScaled (42350946145645589/62500000000000000:ℚ) (5634823323367,5639727846011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/800:ℚ) (3995802609920,4013130223202), powerIntervalFromScaled (5709/8000:ℚ) (4890536659747,4907065083810)⟩,⟨powerIntervalFromScaled (98924191885072283/200000000000000000:ℚ) (3543055644790,3548635868447), powerIntervalFromScaled (39520650831720589/62500000000000000:ℚ) (5088675622283,5093892369299)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5425048605516,5440720884276), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6349165894066,6362785114715)⟩,⟨powerIntervalFromScaled (394511600544123191/1000000000000000000:ℚ) (2538744026921,2544028296641), powerIntervalFromScaled (21020240024697879/40000000000000000:ℚ) (3873914572523,3879490548242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4336288541232,4353413098600), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5214707124311,5230747342914)⟩,⟨powerIntervalFromScaled (507715377724223191/1000000000000000000:ℚ) (3682170381918,3687754288903), powerIntervalFromScaled (25375280281833879/40000000000000000:ℚ) (5113029245342,5118233895354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/8000:ℚ) (4890536659747,4907065083810), powerIntervalFromScaled (1557/2000:ℚ) (5881231407640,5895975655721)⟩,⟨powerIntervalFromScaled (441192546443523191/1000000000000000000:ℚ) (2993680834805,2999162129553), powerIntervalFromScaled (23158287807773879/40000000000000000:ℚ) (4468447134193,4473909931058)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6349165894066,6362785114715), powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (246386705296812769/500000000000000000:ℚ) (3523566423624,3529145476928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5214707124311,5230747342914), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9596216634534,9598082473089)⟩,⟨powerIntervalFromScaled (4294780965096441/40000000000000000:ℚ) (372891889474,374756727459), powerIntervalFromScaled (303109643784562769/500000000000000000:ℚ) (4782012135698,4787365800104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5881231407640,5895975655721), powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (269783429618112769/500000000000000000:ℚ) (4027657223595,4033216405096)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16527698201322,16567102370499)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5290202370499/10000000000000:ℚ) (3912158997780,3917731646455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9596216634534,9598082473089), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15369672189957,15401012423013)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4124112423013/10000000000000:ℚ) (2710333129127,2715705151918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832), powerIntervalFromScaled (519/400:ℚ) (17324333814587,17369511999899)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6092611999899/10000000000000:ℚ) (4817421750903,4822761093204)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16527698201322,16567102370499), powerIntervalFromScaled (5928876341/4282912000:ℚ) (19861046989279,19925740558320)⟩,⟨powerIntervalFromScaled (76543457587712283/200000000000000000:ℚ) (2427671762729,2432889914194), powerIntervalFromScaled (32208196680041879/40000000000000000:ℚ) (7266282922257,7269803183192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15369672189957,15401012423013), powerIntervalFromScaled (34653708991/25697472000:ℚ) (18793305364702,18849583726925)⟩,⟨powerIntervalFromScaled (53382937360412283/200000000000000000:ℚ) (1427286253913,1431506908208), powerIntervalFromScaled (27903569354461879/40000000000000000:ℚ) (5881342039841,5886078850552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/400:ℚ) (17324333814587,17369511999899), powerIntervalFromScaled (5709/4000:ℚ) (21183372787242,21258866738443)⟩,⟨powerIntervalFromScaled (92476169853012283/200000000000000000:ℚ) (3207982490430,3213519163561), powerIntervalFromScaled (37540701400533879/40000000000000000:ℚ) (9107137910674,9108429878265)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (19861046989279,19925740558320), powerIntervalFromScaled (37056471731/25697472000:ℚ) (21648830132737,21728220976640)⟩,⟨powerIntervalFromScaled (16533244077410781/25000000000000000:ℚ) (5436359249895,5441386944686), powerIntervalFromScaled (452079536671210959/500000000000000000:ℚ) (8620010691761,8621952397055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (18793305364702,18849583726925), powerIntervalFromScaled (72457755163/51394944000:ℚ) (20641300096896,20712317401381)⟩,⟨powerIntervalFromScaled (13863890015968281/25000000000000000:ℚ) (4193648830641,4199179895778), powerIntervalFromScaled (401284357908260959/500000000000000000:ℚ) (7231246067562,7234802392808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/4000:ℚ) (21183372787242,21258866738443), powerIntervalFromScaled (11937/8000:ℚ) (23266389082739,23359688036576)⟩,⟨powerIntervalFromScaled (19839058572318281/25000000000000000:ℚ) (7111957160738,7115634336820), powerIntervalFromScaled (533652889668010959/500000000000000000:ℚ) (11006079955362,11007682747194)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (21648830132737,21728220976640), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23517842724562,23613352990830)⟩,⟨powerIntervalFromScaled (775966990395290937/1000000000000000000:ℚ) (6880757540418,6884660264875), powerIntervalFromScaled (1038182906338929217/1000000000000000000:ℚ) (10566964042260,10567849273520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (20641300096896,20712317401381), powerIntervalFromScaled (3150337181/2141456000:ℚ) (22580680921965,22668016119415)⟩,⟨powerIntervalFromScaled (675213986811190937/1000000000000000000:ℚ) (5605417750385,5610341200730), powerIntervalFromScaled (943649219197429217/1000000000000000000:ℚ) (9180629762523,9181820226030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/8000:ℚ) (23266389082739,23359688036576), powerIntervalFromScaled (1557/1000:ℚ) (25452413637579,25565356821071)⟩,⟨powerIntervalFromScaled (937722885395490937/1000000000000000000:ℚ) (9095774571353,9097082153546), powerIntervalFromScaled (1233383289363029217/1000000000000000000:ℚ) (13616605117629,13622991827308)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23517842724562,23613352990830), powerIntervalFromScaled (13340966367/8565824000:ℚ) (25468436271130,25581526851593)⟩,⟨powerIntervalFromScaled (889168736681911731/1000000000000000000:ℚ) (8410195140525,8412403985848), powerIntervalFromScaled (1171041082226142591/1000000000000000000:ℚ) (12615877869352,12620331755857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (22580680921965,22668016119415), powerIntervalFromScaled (3150337181/2055797760:ℚ) (24611876787800,24717156009187)⟩,⟨powerIntervalFromScaled (795452556422211731/1000000000000000000:ℚ) (7136940002872,7140592118285), powerIntervalFromScaled (1084603997985542591/1000000000000000000:ℚ) (11269601513311,11271647795886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/1000:ℚ) (25452413637579,25565356821071), powerIntervalFromScaled (519/320:ℚ) (27741929951762,27876410077004)⟩,⟨powerIntervalFromScaled (1082625827983611731/1000000000000000000:ℚ) (11239364924857,11241359840721), powerIntervalFromScaled (1400529404767242591/1000000000000000000:ℚ) (16417158874785,16429526324953)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317)⟩ ![
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (25468436271130,25581526851593), powerIntervalFromScaled (81529011887/51394944000:ℚ) (26474432486236,26596872846439)⟩,⟨powerIntervalFromScaled (1043754400971449227/1000000000000000000:ℚ) (10650527351017,10651547028862), powerIntervalFromScaled (1198993257179031363/1000000000000000000:ℚ) (13061541921626,13066842196527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (24611876787800,24717156009187), powerIntervalFromScaled (3150337181/2015488000:ℚ) (25662035100607,25776910456159)⟩,⟨powerIntervalFromScaled (958098452638449227/1000000000000000000:ℚ) (9388577119355,9389475569698), powerIntervalFromScaled (1116997018151031363/1000000000000000000:ℚ) (11768417251410,11771328509684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/320:ℚ) (27741929951762,27876410077004), powerIntervalFromScaled (26469/16000:ℚ) (28925643758040,29071618357996)⟩,⟨powerIntervalFromScaled (1271103769034649227/1000000000000000000:ℚ) (14233869856820,14241505143842), powerIntervalFromScaled (1446467808334731363/1000000000000000000:ℚ) (17215756776240,17229968932718)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (26474432486236,26596872846439), powerIntervalFromScaled (20753056393/12848736000:ℚ) (27500950433294,27633119803774)⟩,⟨powerIntervalFromScaled (1101444867716692207/1000000000000000000:ℚ) (11528067747850,11530558123615), powerIntervalFromScaled (1262174606959156387/1000000000000000000:ℚ) (14086960179828,14094294541842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (25662035100607,25776910456159), powerIntervalFromScaled (40954383353/25697472000:ℚ) (26735301011982,26860196040809)⟩,⟨powerIntervalFromScaled (1020205129153792207/1000000000000000000:ℚ) (10298770521621,10299231082894), powerIntervalFromScaled (1184882230662656387/1000000000000000000:ℚ) (12835938659414,12840807534182)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/16000:ℚ) (28925643758040,29071618357996), powerIntervalFromScaled (6747/4000:ℚ) (30135403907162,30293365438322)⟩,⟨powerIntervalFromScaled (1346565994897092207/1000000000000000000:ℚ) (15494732331790,15505042869820), powerIntervalFromScaled (1528199170413956387/1000000000000000000:ℚ) (18666259495010,18683964780406)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118)⟩ ![
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (27500950433294,27633119803774), powerIntervalFromScaled (28165146419/17131648000:ℚ) (28548030853063,28690312993426)⟩,⟨powerIntervalFromScaled (579369128744099629/500000000000000000:ℚ) (12421301775955,12425393596061), powerIntervalFromScaled (331248592487597319/250000000000000000:ℚ) (15130809437086,15140331196936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (26735301011982,26860196040809), powerIntervalFromScaled (166967870593/102789888000:ℚ) (27831723935030,27967067661667)⟩,⟨powerIntervalFromScaled (541086657678499629/500000000000000000:ℚ) (11232451869957,11234435059114), powerIntervalFromScaled (313167459193622319/250000000000000000:ℚ) (13931117948462,13938135637919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6747/4000:ℚ) (30135403907162,30293365438322), powerIntervalFromScaled (27507/16000:ℚ) (31371266096419,31541713233440)⟩,⟨powerIntervalFromScaled (711091802437499629/500000000000000000:ℚ) (16792082821607,16805309125427), powerIntervalFromScaled (402533598487947319/250000000000000000:ℚ) (20157589746108,20179065489445)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118), powerIntervalFromScaled (43/64:ℚ) (4303795042728,4320944580372)⟩ ![
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (28548030853063,28690312993426), powerIntervalFromScaled (170474092199/102789888000:ℚ) (29079294545335,29226778378411)⟩,⟨powerIntervalFromScaled (309961121480582483/250000000000000000:ℚ) (13721713710788,13728310073042), powerIntervalFromScaled (266653994299621449/200000000000000000:ℚ) (15270094646998,15279916741334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (27831723935030,27967067661667), powerIntervalFromScaled (337086078367/205579776000:ℚ) (28388634487372,28529365138616)⟩,⟨powerIntervalFromScaled (292053448529757483/250000000000000000:ℚ) (12571076976117,12575447090007), powerIntervalFromScaled (252705729503721449/200000000000000000:ℚ) (14109206495907,14116586277317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27507/16000:ℚ) (31371266096419,31541713233440), powerIntervalFromScaled (55533/32000:ℚ) (31999002602078,32175881462456)⟩,⟨powerIntervalFromScaled (380542002564482483/250000000000000000:ℚ) (18557943592229,18575381927628), powerIntervalFromScaled (325636055980521449/200000000000000000:ℚ) (20490952927638,20513294932956)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4303795042728,4320944580372), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (29079294545335,29226778378411), powerIntervalFromScaled (42989326471/25697472000:ℚ) (29615713843450,29768496978877)⟩,⟨powerIntervalFromScaled (31718795716334451/25000000000000000:ℚ) (14195126486381,14202682187690), powerIntervalFromScaled (170478129339288271/125000000000000000:ℚ) (15787888951796,15798844364718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337086078367/205579776000:ℚ) (28388634487372,28529365138616), powerIntervalFromScaled (28353034629/17131648000:ℚ) (28951352444157,29097579295843)⟩,⟨powerIntervalFromScaled (29992145571426951/25000000000000000:ℚ) (13072646870432,13077968534283), powerIntervalFromScaled (162091658301363271/125000000000000000:ℚ) (14658248912174,14666766363999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55533/32000:ℚ) (31999002602078,32175881462456), powerIntervalFromScaled (14013/8000:ℚ) (32633285077742,32816722619608)⟩,⟨powerIntervalFromScaled (39018065858191951/25000000000000000:ℚ) (19253828994574,19272998912346), powerIntervalFromScaled (208580949848425771/125000000000000000:ℚ) (21244846778407,21269178075156)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (45/64:ℚ) (4739243077121,4755965099137)⟩ ![
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (29615713843450,29768496978877), powerIntervalFromScaled (57813506523/34263296000:ℚ) (30157293662674,30315474258691)⟩,⟨powerIntervalFromScaled (1297555956080419647/1000000000000000000:ℚ) (14671937264919,14680483485282), powerIntervalFromScaled (1394282724578667147/1000000000000000000:ℚ) (16309508307606,16321631554126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (28951352444157,29097579295843), powerIntervalFromScaled (343386752729/205579776000:ℚ) (29519883751004,29671716741836)⟩,⟨powerIntervalFromScaled (1231119816151119647/1000000000000000000:ℚ) (13579845007780,13586158685687), powerIntervalFromScaled (1329906972893167147/1000000000000000000:ℚ) (15213443266359,15223142971503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14013/8000:ℚ) (32633285077742,32816722619608), powerIntervalFromScaled (56571/32000:ℚ) (33274120225176,33464244158053)⟩,⟨powerIntervalFromScaled (1599313079509619647/1000000000000000000:ℚ) (19958529073221,19979491541734), powerIntervalFromScaled (1709159714514867147/1000000000000000000:ℚ) (22008263825535,22034651066490)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4739243077121,4755965099137), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (30157293662674,30315474258691), powerIntervalFromScaled (87461866627/51394944000:ℚ) (30704038880682,30867715640396)⟩,⟨powerIntervalFromScaled (53050233124005741/40000000000000000:ℚ) (15152014384400,15161581742019), powerIntervalFromScaled (1424641861475741951/1000000000000000000:ℚ) (16834816650289,16848141660767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343386752729/205579776000:ℚ) (29519883751004,29671716741836), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30094234304737,30251784031448)⟩,⟨powerIntervalFromScaled (50500593477325741/40000000000000000:ℚ) (14092548956578,14099894723943), powerIntervalFromScaled (1363048700580941951/1000000000000000000:ℚ) (15774664596642,15785590739480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56571/32000:ℚ) (33274120225176,33464244158053), powerIntervalFromScaled (5709/3200:ℚ) (33921514691141,34118453470463)⟩,⟨powerIntervalFromScaled (65517539374013741/40000000000000000:ℚ) (20671945651364,20694761444209), powerIntervalFromScaled (1749715644482441951/1000000000000000000:ℚ) (22781104405976,22809614056704)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (47/64:ℚ) (5196918594155,5212988119210)⟩ ![
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (30704038880682,30867715640396), powerIntervalFromScaled (176406946939/102789888000:ℚ) (31255954338167,31425226505883)⟩,⟨powerIntervalFromScaled (135485043085300751/100000000000000000:ℚ) (15635229360827,15645847915009), powerIntervalFromScaled (1454901295830287633/1000000000000000000:ℚ) (17363681054455,17378241177160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30094234304737,30251784031448), powerIntervalFromScaled (116562475697/68526592000:ℚ) (30674409954226,30837787666826)⟩,⟨powerIntervalFromScaled (129386997325850751/100000000000000000:ℚ) (14610639845104,14619057389543), powerIntervalFromScaled (1396157411924587633/1000000000000000000:ℚ) (16341791410352,16353987777352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/3200:ℚ) (33921514691141,34118453470463), powerIntervalFromScaled (57609/32000:ℚ) (34575475068345,34779357890063)⟩,⟨powerIntervalFromScaled (167659801189890751/100000000000000000:ℚ) (21393983553746,21418713250180), powerIntervalFromScaled (1790314434248287633/1000000000000000000:ℚ) (23563271805434,23593970144390)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5196918594155,5212988119210), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (31255954338167,31425226505883), powerIntervalFromScaled (3706045013/2141456000:ℚ) (31813044839426,31988012197033)⟩,⟨powerIntervalFromScaled (1383338775562737463/1000000000000000000:ℚ) (16121456730085,16133155984215), powerIntervalFromScaled (297011981351806961/200000000000000000:ℚ) (17895971581434,17911799585170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (30674409954226,30837787666826), powerIntervalFromScaled (22052360267/12848736000:ℚ) (31260416501206,31429734098304)⟩,⟨powerIntervalFromScaled (1325184337168637463/1000000000000000000:ℚ) (15134002152506,15143530774877), powerIntervalFromScaled (285846419377226961/200000000000000000:ℚ) (16914705486544,16928215467026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57609/32000:ℚ) (34575475068345,34779357890063), powerIntervalFromScaled (3633/2000:ℚ) (35236007896367,35446964691644)⟩,⟨powerIntervalFromScaled (1715290848580537463/1000000000000000000:ℚ) (22124550439865,22151254425320), powerIntervalFromScaled (366191031244026961/200000000000000000:ℚ) (24354672098557,24387625217261)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (49/64:ℚ) (5676937917106,5692119168340)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (31813044839426,31988012197033), powerIntervalFromScaled (179373374309/102789888000:ℚ) (32375315152937,32556078016344)⟩,⟨powerIntervalFromScaled (70585994872403327/50000000000000000:ℚ) (16610573901716,16623382806290), powerIntervalFromScaled (1515116600810043423/1000000000000000000:ℚ) (18431561138424,18448689215239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (31260416501206,31429734098304), powerIntervalFromScaled (355988101453/205579776000:ℚ) (31852259701077,32027629725276)⟩,⟨powerIntervalFromScaled (67822853181303327/50000000000000000:ℚ) (15662523517373,15673202132908), powerIntervalFromScaled (1462271771703243423/1000000000000000000:ℚ) (17493291694751,17508158281742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/2000:ℚ) (35236007896367,35446964691644), powerIntervalFromScaled (58647/32000:ℚ) (35903119662561,36121281092550)⟩,⟨powerIntervalFromScaled (87700810157108327/50000000000000000:ℚ) (22863556650086,22892295116736), powerIntervalFromScaled (1871636908430643423/1000000000000000000:ℚ) (25155214001255,25190487804536)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5676937917106,5692119168340), powerIntervalFromScaled (99/128:ℚ) (5800447186898,5815368298508)⟩ ![
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (32375315152937,32556078016344), powerIntervalFromScaled (120076654101/68526592000:ℚ) (32658394219782,32842092620476)⟩,⟨powerIntervalFromScaled (363512061909812837/250000000000000000:ℚ) (17348700064874,17363224859801), powerIntervalFromScaled (758168325036736743/500000000000000000:ℚ) (18453408280115,18470589895788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (31852259701077,32027629725276), powerIntervalFromScaled (715126540087/411159552000:ℚ) (32150371831932,32328810473166)⟩,⟨powerIntervalFromScaled (350435675613312837/250000000000000000:ℚ) (16438094242053,16450509308821), powerIntervalFromScaled (732504217671236743/500000000000000000:ℚ) (17541494818902,17556475755751)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58647/32000:ℚ) (35903119662561,36121281092550), powerIntervalFromScaled (117813/64000:ℚ) (36239144660705,36460957632697)⟩,⟨powerIntervalFromScaled (451707174650412837/250000000000000000:ℚ) (23883844487954,23915451367466), powerIntervalFromScaled (939111575647786743/500000000000000000:ℚ) (25285597598416,25321253078257)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5800447186898,5815368298508), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (32658394219782,32842092620476), powerIntervalFromScaled (90428293997/51394944000:ℚ) (32942770011924,33129429227553)⟩,⟨powerIntervalFromScaled (1468300761386074169/1000000000000000000:ℚ) (17599541591771,17614660497697), powerIntervalFromScaled (765571146967999719/500000000000000000:ℚ) (18719189473100,18737025555564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (715126540087/411159552000:ℚ) (32150371831932,32328810473166), powerIntervalFromScaled (59856406439/34263296000:ℚ) (32449945263684,32631480897053)⟩,⟨powerIntervalFromScaled (1417498522601074169/1000000000000000000:ℚ) (16710734780319,16723773644268), powerIntervalFromScaled (740673730442999719/500000000000000000:ℚ) (17830170364215,17845840313171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117813/64000:ℚ) (36239144660705,36460957632697), powerIntervalFromScaled (29583/16000:ℚ) (36576816802929,36802314253633)⟩,⟨powerIntervalFromScaled (1826375805478374169/1000000000000000000:ℚ) (24265079764240,24297775634756), powerIntervalFromScaled (949215398271999719/500000000000000000:ℚ) (25686980639104,25723817509131)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (101/128:ℚ) (6051683084797,6066037108217)⟩ ![
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (32942770011924,33129429227553), powerIntervalFromScaled (363196389673/205579776000:ℚ) (33228443115599,33418088489584)⟩,⟨powerIntervalFromScaled (1482526062535877127/1000000000000000000:ℚ) (17851052062127,17866772129015), powerIntervalFromScaled (193240217243155621/125000000000000000:ℚ) (18985712179410,19004210325193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (32449945263684,32631480897053), powerIntervalFromScaled (721427214449/411159552000:ℚ) (32750980703071,32935641782911)⟩,⟨powerIntervalFromScaled (1433243587711877127/1000000000000000000:ℚ) (16984620986604,16998293316877), powerIntervalFromScaled (187209633409743121/125000000000000000:ℚ) (18120184038375,18136553359511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29583/16000:ℚ) (36576816802929,36802314253633), powerIntervalFromScaled (118851/64000:ℚ) (36916136885850,37145351841794)⟩,⟨powerIntervalFromScaled (1845930741636377127/1000000000000000000:ℚ) (24648398431045,24682198443325), powerIntervalFromScaled (239831009145780621/125000000000000000:ℚ) (26090576847472,26128611256404)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6051683084797,6066037108217), powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547)⟩ ![
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (33228443115599,33418088489584), powerIntervalFromScaled (3575290229/2015488000:ℚ) (33515414114904,33708071056229)⟩,⟨powerIntervalFromScaled (1496724037899103357/1000000000000000000:ℚ) (18103217069808,18119545279093), powerIntervalFromScaled (1560674855833427107/1000000000000000000:ℚ) (19252961554588,19272129289762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (721427214449/411159552000:ℚ) (32750980703071,32935641782911), powerIntervalFromScaled (72457755163/41115955200:ℚ) (33053478854076,33241293913688)⟩,⟨powerIntervalFromScaled (1448977796646303357/1000000000000000000:ℚ) (17259739834690,17274055252276), powerIntervalFromScaled (1513997141579327107/1000000000000000000:ℚ) (18411522538113,18428601542771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (118851/64000:ℚ) (36916136885850,37145351841794), powerIntervalFromScaled (11937/6400:ℚ) (37257105702981,37490071280198)⟩,⟨powerIntervalFromScaled (1865493414924203357/1000000000000000000:ℚ) (25033790146514,25068709427161), powerIntervalFromScaled (1938874878230327107/1000000000000000000:ℚ) (26496375749085,26535623822671)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547), powerIntervalFromScaled (103/128:ℚ) (6308553358436,6322276830604)⟩ ![
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (33515414114904,33708071056229), powerIntervalFromScaled (366162817043/205579776000:ℚ) (33803683591821,33999377574817)⟩,⟨powerIntervalFromScaled (377723643895004381/250000000000000000:ℚ) (18356022359214,18372965623996), powerIntervalFromScaled (1575401522775297457/1000000000000000000:ℚ) (19520922904332,19540767684686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (33053478854076,33241293913688), powerIntervalFromScaled (242575962937/137053184000:ℚ) (33357440417953,33548438069325)⟩,⟨powerIntervalFromScaled (366175262374304381/250000000000000000:ℚ) (17536078458185,17551046536005), powerIntervalFromScaled (1530307572226097457/1000000000000000000:ℚ) (18704172718611,18721971669477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/6400:ℚ) (37257105702981,37490071280198), powerIntervalFromScaled (119889/64000:ℚ) (37599724044760,37836473448478)⟩,⟨powerIntervalFromScaled (471265933596929381/250000000000000000:ℚ) (25421244705883,25457298357387), powerIntervalFromScaled (1959111110141397457/1000000000000000000:ℚ) (26904367005721,26944844846763)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6308553358436,6322276830604), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (33803683591821,33999377574817), powerIntervalFromScaled (45955753841/25697472000:ℚ) (34093252126224,34292008690364)⟩,⟨powerIntervalFromScaled (305007512990137607/200000000000000000:ℚ) (18609453822013,18627018987262), powerIntervalFromScaled (397525403839732679/250000000000000000:ℚ) (19789581681287,19810110892515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (242575962937/137053184000:ℚ) (33357440417953,33548438069325), powerIntervalFromScaled (91359778249/51394944000:ℚ) (33662866093245,33857075026788)⟩,⟨powerIntervalFromScaled (296082649512777607/200000000000000000:ℚ) (17813624146429,17829254409431), powerIntervalFromScaled (386652062250332679/250000000000000000:ℚ) (18998121589528,19016650700698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119889/64000:ℚ) (37599724044760,37836473448478), powerIntervalFromScaled (15051/8000:ℚ) (37943992698568,38184559222907)⟩,⟨powerIntervalFromScaled (380928322048917607/200000000000000000:ℚ) (25810752038086,25847955138871), powerIntervalFromScaled (494839167153307679/250000000000000000:ℚ) (27314540412029,27356264100410)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (105/128:ℚ) (6571071281954,6584099495404)⟩ ![
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (34093252126224,34292008690364), powerIntervalFromScaled (123043081471/68526592000:ℚ) (34384120295905,34585965045593)⟩,⟨powerIntervalFromScaled (384788224156296581/250000000000000000:ℚ) (18863497493993,18881691336750), powerIntervalFromScaled (1604775011557164279/1000000000000000000:ℚ) (20058923481950,20080144439829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (33662866093245,33857075026788), powerIntervalFromScaled (734028563173/411159552000:ℚ) (33969756575811,34167205560087)⟩,⟨powerIntervalFromScaled (374028573331821581/250000000000000000:ℚ) (18092364340561,18108666265812), powerIntervalFromScaled (1562899063006564279/1000000000000000000:ℚ) (19293356311135,19312625748194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15051/8000:ℚ) (37943992698568,38184559222907), powerIntervalFromScaled (120927/64000:ℚ) (38289912448761,38534329476428)⟩,⟨powerIntervalFromScaled (481056738464896581/250000000000000000:ℚ) (26202302202477,26240669806952), powerIntervalFromScaled (1999611454640664279/1000000000000000000:ℚ) (27726885892319,27769871485035)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6571071281954,6584099495404), powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928)⟩ ![
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (34384120295905,34585965045593), powerIntervalFromScaled (185306229049/102789888000:ℚ) (34676288676583,34881247280946)⟩,⟨powerIntervalFromScaled (194155057804446671/125000000000000000:ℚ) (19118139552030,19136968781607), powerIntervalFromScaled (809710795349964687/500000000000000000:ℚ) (20328934043670,20350853994244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (33969756575811,34167205560087), powerIntervalFromScaled (122863150059/68526592000:ℚ) (34278112558846,34478830440302)⟩,⟨powerIntervalFromScaled (188975511303271671/125000000000000000:ℚ) (18372286629740,18389269646520), powerIntervalFromScaled (789589953317764687/500000000000000000:ℚ) (19589864190628,19609884070720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120927/64000:ℚ) (38289912448761,38534329476428), powerIntervalFromScaled (60723/32000:ℚ) (38637484076691,38885785078676)⟩,⟨powerIntervalFromScaled (242977459715146671/125000000000000000:ℚ) (26595885385683,26635432524291), powerIntervalFromScaled (1009937685236464687/500000000000000000:ℚ) (28141393497456,28185657028641)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928), powerIntervalFromScaled (107/128:ℚ) (6839249904550,6851516926202)⟩ ![
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (34676288676583,34881247280946), powerIntervalFromScaled (372095671783/205579776000:ℚ) (34969757841921,35177856034606)⟩,⟨powerIntervalFromScaled (783650077703713331/500000000000000000:ℚ) (19373366311137,19392837569321), powerIntervalFromScaled (1634041233447694967/1000000000000000000:ℚ) (20599599241760,20622225361524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (34278112558846,34478830440302), powerIntervalFromScaled (148065847507/82231910400:ℚ) (34587934732900,34791950435606)⟩,⟨powerIntervalFromScaled (763741271816863331/500000000000000000:ℚ) (18653378747493,18671052237388), powerIntervalFromScaled (1595450673547694967/1000000000000000000:ℚ) (19887632678545,19908413070458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60723/32000:ℚ) (38637484076691,38885785078676), powerIntervalFromScaled (24393/12800:ℚ) (38986708360731,39238926896010)⟩,⟨powerIntervalFromScaled (981709847709113331/500000000000000000:ℚ) (26991491898552,27032233577817), powerIntervalFromScaled (2040148319588094967/1000000000000000000:ℚ) (28558053401870,28603610882832)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6839249904550,6851516926202), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (34969757841921,35177856034606), powerIntervalFromScaled (31131573789/17131648000:ℚ) (35264528363544,35475791942514)⟩,⟨powerIntervalFromScaled (1581331869736505501/1000000000000000000:ℚ) (19629164221617,19649284082872), powerIntervalFromScaled (32972676435304021/20000000000000000:ℚ) (20870905086687,20894244482770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (34587934732900,34791950435606), powerIntervalFromScaled (185869893679/102789888000:ℚ) (34899223785904,35106566311290)⟩,⟨powerIntervalFromScaled (1543149558834405501/1000000000000000000:ℚ) (18935628568191,18954001865194), powerIntervalFromScaled (32234225172856021/20000000000000000:ℚ) (20186649365334,20208200289570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24393/12800:ℚ) (38986708360731,39238926896010), powerIntervalFromScaled (30621/16000:ℚ) (39337586076300,39593755791537)⟩,⟨powerIntervalFromScaled (1983026921617505501/1000000000000000000:ℚ) (27389112173206,27431063375785), powerIntervalFromScaled (41208604133350021/20000000000000000:ℚ) (28976855900649,29023723319898)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (109/128:ℚ) (7113102058473,7124540747794)⟩ ![
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (35264528363544,35475791942514), powerIntervalFromScaled (375062099153/205579776000:ℚ) (35560600811051,35775055638381)⟩,⟨powerIntervalFromScaled (797667750383209207/500000000000000000:ℚ) (19885519866317,19906294837990), powerIntervalFromScaled (332639847779254139/200000000000000000:ℚ) (21142837721364,21166897431718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (34899223785904,35106566311290), powerIntervalFromScaled (248876637299/137053184000:ℚ) (35211980403185,35422678829783)⟩,⟨powerIntervalFromScaled (779402521501209207/500000000000000000:ℚ) (19219024103673,19238106494276), powerIntervalFromScaled (325592311607294139/200000000000000000:ℚ) (20486901978030,20509233406890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30621/16000:ℚ) (39337586076300,39593755791537), powerIntervalFromScaled (123003/64000:ℚ) (39690117995885,39950272625137)⟩,⟨powerIntervalFromScaled (1001320636021009207/500000000000000000:ℚ) (27788736760193,27831912444931), powerIntervalFromScaled (416144187514374139/200000000000000000:ℚ) (29397791406752,29445984730033)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7113102058473,7124540747794), powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253)⟩ ![
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (35560600811051,35775055638381), powerIntervalFromScaled (188272656419/102789888000:ℚ) (35857975752034,36075647753710)⟩,⟨powerIntervalFromScaled (1609310944966254443/1000000000000000000:ℚ) (20142419957960,20163856480481), powerIntervalFromScaled (1677737369339058263/1000000000000000000:ℚ) (21415383418522,21440170412104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (35211980403185,35422678829783), powerIntervalFromScaled (22052360267/12092928000:ℚ) (35526205267495,35740288750676)⟩,⟨powerIntervalFromScaled (1574448904179654443/1000000000000000000:ℚ) (19503553499962,19523354223259), powerIntervalFromScaled (1644201469035658263/1000000000000000000:ℚ) (20788378377047,20811500234710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123003/64000:ℚ) (39690117995885,39950272625137), powerIntervalFromScaled (61761/32000:ℚ) (40044304889065,40308478253489)⟩,⟨powerIntervalFromScaled (2022262663449654443/1000000000000000000:ℚ) (28190356325740,28234771427715), powerIntervalFromScaled (2101020419316958263/1000000000000000000:ℚ) (29820850448284,29870385618611)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253), powerIntervalFromScaled (111/128:ℚ) (7392640366588,7403182393155)⟩ ![
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (35857975752034,36075647753710), powerIntervalFromScaled (126009508841/68526592000:ℚ) (36156653752089,36377568917809)⟩,⟨powerIntervalFromScaled (324651619981940761/200000000000000000:ℚ) (20399851336571,20421955783660), powerIntervalFromScaled (1692248098821976379/1000000000000000000:ℚ) (21688528578163,21714049755124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (35526205267495,35740288750676), powerIntervalFromScaled (752930586259/411159552000:ℚ) (35841899059024,36059396830746)⟩,⟨powerIntervalFromScaled (318016210291160761/200000000000000000:ℚ) (19789205034130,19809733281912), powerIntervalFromScaled (1660430890115676379/1000000000000000000:ℚ) (21091066553092,21114988715695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61761/32000:ℚ) (40044304889065,40308478253489), powerIntervalFromScaled (124041/64000:ℚ) (40400147522534,40668373530098)⟩,⟨powerIntervalFromScaled (408378202722560761/200000000000000000:ℚ) (28593961649091,28639631079670), powerIntervalFromScaled (2121328560050876379/1000000000000000000:ℚ) (30246023665886,30296916603577)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7392640366588,7403182393155), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (36156653752089,36377568917809), powerIntervalFromScaled (23719483763/12848736000:ℚ) (36456635374833,36680819757809)⟩,⟨powerIntervalFromScaled (818588432126689277/500000000000000000:ℚ) (20657800966967,20680579645836), powerIntervalFromScaled (426682828570284457/250000000000000000:ℚ) (21962259725110,21988521916983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (35841899059024,36059396830746), powerIntervalFromScaled (3150337181/1713164800:ℚ) (36159062455423,36380003823977)⟩,⟨powerIntervalFromScaled (802850697473439277/500000000000000000:ℚ) (20075967111232,20097232028091), powerIntervalFromScaled (419162430224484457/250000000000000000:ℚ) (21394954624185,21419686919910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124041/64000:ℚ) (40400147522534,40668373530098), powerIntervalFromScaled (1557/800:ℚ) (40757646660126,41029959305320)⟩,⟨powerIntervalFromScaled (1030763120648939277/500000000000000000:ℚ) (28999543619924,29046482266816), powerIntervalFromScaled (535411317258059457/250000000000000000:ℚ) (30673301810212,30725568412921)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (113/128:ℚ) (7677877249538,7687453110039)⟩ ![
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (36456635374833,36680819757809), powerIntervalFromScaled (380994953893/205579776000:ℚ) (36757921181918,36985400898680)⟩,⟨powerIntervalFromScaled (1651067137717312009/1000000000000000000:ℚ) (20916255936349,20939715087908), powerIntervalFromScaled (172118690383658253/100000000000000000:ℚ) (22236563506600,22263573476484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (36159062455423,36380003823977), powerIntervalFromScaled (759231260621/411159552000:ℚ) (36477696131825,36702110481581)⟩,⟨powerIntervalFromScaled (1621309845776312009/1000000000000000000:ℚ) (20363828261379,20385838944804), powerIntervalFromScaled (169285786212668253/100000000000000000:ℚ) (21700030832756,21725583041909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/800:ℚ) (40757646660126,41029959305320), powerIntervalFromScaled (125079/64000:ℚ) (41116803062835,41393236426383)⟩,⟨powerIntervalFromScaled (2081168266246612009/1000000000000000000:ℚ) (29407093235880,29455315963184), powerIntervalFromScaled (216197045660688253/100000000000000000:ℚ) (31102675739443,31156331882197)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7677877249538,7687453110039), powerIntervalFromScaled (227/256:ℚ) (7750078309437,7759401632655)⟩ ![
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (36757921181918,36985400898680), powerIntervalFromScaled (763473121471/411159552000:ℚ) (36909053329572,37138190526657)⟩,⟨powerIntervalFromScaled (334616431095785661/200000000000000000:ℚ) (21327990587541,21352543796298), powerIntervalFromScaled (860151256556274639/500000000000000000:ℚ) (22219750324685,22246714311324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (36477696131825,36702110481581), powerIntervalFromScaled (507204286141/274106368000:ℚ) (36637564535322,36863726418524)⟩,⟨powerIntervalFromScaled (329011930093925661/200000000000000000:ℚ) (20804348817078,20827512733561), powerIntervalFromScaled (846428051149624639/500000000000000000:ℚ) (21699997633483,21725549753054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125079/64000:ℚ) (41116803062835,41393236426383), powerIntervalFromScaled (250677/128000:ℚ) (41297002975648,41575509505517)⟩,⟨powerIntervalFromScaled (421794068714125661/200000000000000000:ℚ) (29987061009453,30037125871561), powerIntervalFromScaled (1082017205499274639/500000000000000000:ℚ) (31146384106719,31200182207186)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7750078309437,7759401632655), powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125)⟩ ![
    ⟨⟨powerIntervalFromScaled (763473121471/411159552000:ℚ) (36909053329572,37138190526657), powerIntervalFromScaled (63746361263/34263296000:ℚ) (37060511733047,37291312963243)⟩,⟨powerIntervalFromScaled (13440336286641759/8000000000000000:ℚ) (21458691539657,21483594588350), powerIntervalFromScaled (1727472715447398947/1000000000000000000:ℚ) (22356180642675,22383518317752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (507204286141/274106368000:ℚ) (36637564535322,36863726418524), powerIntervalFromScaled (381190798901/205579776000:ℚ) (36797800760864,37025717552021)⟩,⟨powerIntervalFromScaled (13223145251241759/8000000000000000:ℚ) (20950309017201,20973858189305), powerIntervalFromScaled (1700913174325198947/1000000000000000000:ℚ) (21852165321651,21878128849668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250677/128000:ℚ) (41297002975648,41575509505517), powerIntervalFromScaled (62799/32000:ℚ) (41477617488837,41758205737418)⟩,⟨powerIntervalFromScaled (16950696003502559/8000000000000000:ℚ) (30193756371650,30244481903001), powerIntervalFromScaled (2174161992864898947/1000000000000000000:ℚ) (31361140780173,31415637731081)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125), powerIntervalFromScaled (229/256:ℚ) (7895551962885,7904356891016)⟩ ![
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (37060511733047,37291312963243), powerIntervalFromScaled (766439548841/411159552000:ℚ) (37212296462006,37444768285960)⟩,⟨powerIntervalFromScaled (210874343882714587/125000000000000000:ℚ) (21589513194521,21614767620410), powerIntervalFromScaled (1734635934885230403/1000000000000000000:ℚ) (22492745079392,22520458080308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (36797800760864,37025717552021), powerIntervalFromScaled (305582706557/164463820800:ℚ) (36958404892142,37188083975202)⟩,⟨powerIntervalFromScaled (207590456730427087/125000000000000000:ℚ) (21096539633117,21120476327681), powerIntervalFromScaled (1708967503809430403/1000000000000000000:ℚ) (22004621423146,22030998757921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62799/32000:ℚ) (41477617488837,41758205737418), powerIntervalFromScaled (50343/25600:ℚ) (41658646696739,41941325227122)⟩,⟨powerIntervalFromScaled (266088165830089587/125000000000000000:ℚ) (30400941332107,30452331261530), powerIntervalFromScaled (2184291629001430403/1000000000000000000:ℚ) (31576413550949,31631613281031)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7895551962885,7904356891016), powerIntervalFromScaled (115/128:ℚ) (7968824932546,7977363967235)⟩ ![
    ⟨⟨powerIntervalFromScaled (766439548841/411159552000:ℚ) (37212296462006,37444768285960), powerIntervalFromScaled (383961381263/205579776000:ℚ) (37364407585987,37598556572194)⟩,⟨powerIntervalFromScaled (338788057795895257/200000000000000000:ℚ) (21720453978085,21746061310182), powerIntervalFromScaled (348358431583364287/200000000000000000:ℚ) (22629442014220,22657531969929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (305582706557/164463820800:ℚ) (36958404892142,37188083975202), powerIntervalFromScaled (255177311661/137053184000:ℚ) (37119377012695,37350825781032)⟩,⟨powerIntervalFromScaled (333710226398615257/200000000000000000:ℚ) (21243039272881,21267365750869), powerIntervalFromScaled (343403815760124287/200000000000000000:ℚ) (22157364516074,22184158049988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50343/25600:ℚ) (41658646696739,41941325227122), powerIntervalFromScaled (126117/64000:ℚ) (41840090693516,42124868079474)⟩,⟨powerIntervalFromScaled (427715062490555257/200000000000000000:ℚ) (30608614801641,30660672855018), powerIntervalFromScaled (438884661728964287/200000000000000000:ℚ) (31792201317617,31848107752806)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7968824932546,7977363967235), powerIntervalFromScaled (231/256:ℚ) (8042455580368,8050724234025)⟩ ![
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (37364407585987,37598556572194), powerIntervalFromScaled (256468658737/137053184000:ℚ) (37516845174411,37752677899203)⟩,⟨powerIntervalFromScaled (68035145498077391/40000000000000000:ℚ) (21851512323423,21877474082504), powerIntervalFromScaled (874470685551010063/500000000000000000:ℚ) (22766269833684,22794738364705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (37119377012695,37350825781032), powerIntervalFromScaled (1534214207147/822319104000:ℚ) (37280717205907,37513943062302)⟩,⟨powerIntervalFromScaled (67055023204909391/40000000000000000:ℚ) (21389806551736,21414525068243), powerIntervalFromScaled (862533943705960063/500000000000000000:ℚ) (22310393185683,22337605305198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126117/64000:ℚ) (41840090693516,42124868079474), powerIntervalFromScaled (252753/128000:ℚ) (42021949573157,42308834399129)⟩,⟨powerIntervalFromScaled (85937877928193391/40000000000000000:ℚ) (30816775697281,30869505597553), powerIntervalFromScaled (1102278510547310063/500000000000000000:ℚ) (32008502984935,32065120048364)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (8042455580368,8050724234025), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (256468658737/137053184000:ℚ) (37516845174411,37752677899203), powerIntervalFromScaled (96361148737/51394944000:ℚ) (37669609296581,37907132344111)⟩,⟨powerIntervalFromScaled (85390489220450769/50000000000000000:ℚ) (21982686670656,22009004369279), powerIntervalFromScaled (109755222566786313/62500000000000000:ℚ) (22903226931369,22932075649798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1534214207147/822319104000:ℚ) (37280717205907,37513943062302), powerIntervalFromScaled (192170568041/102789888000:ℚ) (37442425555011,37677435911641)⟩,⟨powerIntervalFromScaled (84209849377930769/50000000000000000:ℚ) (21536840092008,21561952896264), powerIntervalFromScaled (108319619863848813/62500000000000000:ℚ) (22463706024315,22491339109978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252753/128000:ℚ) (42021949573157,42308834399129), powerIntervalFromScaled (31659/16000:ℚ) (42204223429480,42493224290553)⟩,⟨powerIntervalFromScaled (107916011214180769/50000000000000000:ℚ) (31025422942183,31078828409350), powerIntervalFromScaled (138418297232048813/62500000000000000:ℚ) (32225317463785,32282649075791)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (233/256:ℚ) (8190790654828,8198505013042)⟩ ![
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (37669609296581,37907132344111), powerIntervalFromScaled (772372403581/411159552000:ℚ) (37822700021678,38061919983913)⟩,⟨powerIntervalFromScaled (857366858921183351/500000000000000000:ℚ) (22113975466909,22140650609423), powerIntervalFromScaled (440804678627884343/250000000000000000:ℚ) (23040311707859,23069542217380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (37442425555011,37677435911641), powerIntervalFromScaled (513504960503/274106368000:ℚ) (37604502143087,37841304421507)⟩,⟨powerIntervalFromScaled (846007671842683351/500000000000000000:ℚ) (21684138523048,21709647858430), powerIntervalFromScaled (435289289567734343/250000000000000000:ℚ) (22617301631303,22645358057748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31659/16000:ℚ) (42204223429480,42493224290553), powerIntervalFromScaled (253791/128000:ℚ) (42386912356132,42678037858021)⟩,⟨powerIntervalFromScaled (1084097565566133351/500000000000000000:ℚ) (31234555465585,31288640216713), powerIntervalFromScaled (556207625480584343/250000000000000000:ℚ) (32442643671092,32500693749219)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8190790654828,8198505013042), powerIntervalFromScaled (117/128:ℚ) (8265495451865,8272925860511)⟩ ![
    ⟨⟨powerIntervalFromScaled (772372403581/411159552000:ℚ) (37822700021678,38061919983913), powerIntervalFromScaled (128975936211/68526592000:ℚ) (37976117418767,38217040895473)⟩,⟨powerIntervalFromScaled (1721650425803835041/1000000000000000000:ℚ) (22245377166224,22272411248780), powerIntervalFromScaled (442586704548250317/250000000000000000:ℚ) (23177522570681,23207136466576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (513504960503/274106368000:ℚ) (37604502143087,37841304421507), powerIntervalFromScaled (154366521869/82231910400:ℚ) (37766947053066,38005548684192)⟩,⟨powerIntervalFromScaled (1699830637944735041/1000000000000000000:ℚ) (21831700481148,21857608585182), powerIntervalFromScaled (437299399266225317/250000000000000000:ℚ) (22771178612912,22799660748868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253791/128000:ℚ) (42386912356132,42678037858021), powerIntervalFromScaled (25431/12800:ℚ) (42570016446588,42863275205623)⟩,⟨powerIntervalFromScaled (2178071659249235041/1000000000000000000:ℚ) (31444172202729,31498939951952), powerIntervalFromScaled (558742562302000317/250000000000000000:ℚ) (32660480529786,32719252988785)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8265495451865,8272925860511), powerIntervalFromScaled (235/256:ℚ) (8340558667874,8347700569051)⟩ ![
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (37976117418767,38217040895473), powerIntervalFromScaled (775338830951/411159552000:ℚ) (38129861556794,38372495155526)⟩,⟨powerIntervalFromScaled (1728559896405387781/1000000000000000000:ℚ) (22376890229508,22404284740076), powerIntervalFromScaled (355493571788247163/200000000000000000:ℚ) (23314857934235,23344856803400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (37766947053066,38005548684192), powerIntervalFromScaled (1546815555871/822319104000:ℚ) (37929760367724,38170168791823)⟩,⟨powerIntervalFromScaled (1707642859835287781/1000000000000000000:ℚ) (21979524609468,22005833713836), powerIntervalFromScaled (351447044514187163/200000000000000000:ℚ) (22925335582260,22954245790558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25431/12800:ℚ) (42570016446588,42863275205623), powerIntervalFromScaled (254829/128000:ℚ) (42753535794154,43048936437260)⟩,⟨powerIntervalFromScaled (2187949799187487781/1000000000000000000:ℚ) (31654272094792,31709726553316), powerIntervalFromScaled (449022397422927163/200000000000000000:ℚ) (32878826968716,32938325720549)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8340558667874,8347700569051), powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692)⟩ ![
    ⟨⟨powerIntervalFromScaled (775338830951/411159552000:ℚ) (38129861556794,38372495155526), powerIntervalFromScaled (194205511159/102789888000:ℚ) (38283932504587,38528282840677)⟩,⟨powerIntervalFromScaled (433865529454646963/250000000000000000:ℚ) (22508513124471,22536269542851), powerIntervalFromScaled (892290911825108447/500000000000000000:ℚ) (23452316219735,23482701640689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1546815555871/822319104000:ℚ) (37929760367724,38170168791823), powerIntervalFromScaled (129163824421/68526592000:ℚ) (38092942169691,38335164836361)⟩,⟨powerIntervalFromScaled (428862999727896963/250000000000000000:ℚ) (22127609557955,22154321888503), powerIntervalFromScaled (882635011609308447/500000000000000000:ℚ) (23079771159246,23109111796821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (254829/128000:ℚ) (42753535794154,43048936437260), powerIntervalFromScaled (63837/32000:ℚ) (42937470491966,43235021656648)⟩,⟨powerIntervalFromScaled (549457385388646963/250000000000000000:ℚ) (31864854088839,31920998964943), powerIntervalFromScaled (1127627852623658447/500000000000000000:ℚ) (33097681922601,33157910876444)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692), powerIntervalFromScaled (237/256:ℚ) (8491761089965,8498312232835)⟩ ![
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (38283932504587,38528282840677), powerIntervalFromScaled (259435086107/137053184000:ℚ) (38438330330859,38684404027401)⟩,⟨powerIntervalFromScaled (348471415654825977/200000000000000000:ℚ) (22640244325564,22668364123398), powerIntervalFromScaled (447922174819682749/250000000000000000:ℚ) (23589895855146,23620669398043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (38092942169691,38335164836361), powerIntervalFromScaled (91359778249/48371712000:ℚ) (38256492541445,38500536909602)⟩,⟨powerIntervalFromScaled (344651608956905977/200000000000000000:ℚ) (22275953983288,22303071760032), powerIntervalFromScaled (443325496874707749/250000000000000000:ℚ) (23234483970475,23264257388374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63837/32000:ℚ) (42937470491966,43235021656648), powerIntervalFromScaled (255867/128000:ℚ) (43121820632993,43421530967316)⟩,⟨powerIntervalFromScaled (441542175402405977/200000000000000000:ℚ) (32075917137749,32132756136790), powerIntervalFromScaled (566350348317557749/250000000000000000:ℚ) (33317044331958,33378007394201)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8491761089965,8498312232835), powerIntervalFromScaled (119/128:ℚ) (8567900660916,8574149518260)⟩ ![
    ⟨⟨powerIntervalFromScaled (259435086107/137053184000:ℚ) (38438330330859,38684404027401), powerIntervalFromScaled (22934955059/12092928000:ℚ) (38593055104205,38840858792048)⟩,⟨powerIntervalFromScaled (87462238303061903/50000000000000000:ℚ) (22772082313924,22800566954709), powerIntervalFromScaled (359757694570107383/200000000000000000:ℚ) (23727595275135,23758758501777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/48371712000:ℚ) (38256492541445,38500536909602), powerIntervalFromScaled (778133283707/411159552000:ℚ) (38420411565314,38666285103179)⟩,⟨powerIntervalFromScaled (86553049355991903/50000000000000000:ℚ) (22424556548789,22452081985922), powerIntervalFromScaled (356266220792727383/200000000000000000:ℚ) (23389472649195,23419681192582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255867/128000:ℚ) (43121820632993,43421530967316), powerIntervalFromScaled (128193/64000:ℚ) (43306586310034,43608464472610)⟩,⟨powerIntervalFromScaled (110879689813731903/50000000000000000:ℚ) (32287460200159,32344997024577), powerIntervalFromScaled (455109808181347383/200000000000000000:ℚ) (33536913143053,33598614217304)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8567900660916,8574149518260), powerIntervalFromScaled (239/256:ℚ) (8644399380588,8650341325130)⟩ ![
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (38593055104205,38840858792048), powerIntervalFromScaled (781271685691/411159552000:ℚ) (38748106893103,38997647210836)⟩,⟨powerIntervalFromScaled (175612516952691503/100000000000000000:ℚ) (22904025577300,22932876516404), powerIntervalFromScaled (451470282863190899/250000000000000000:ℚ) (23865412920993,23896967384843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (38420411565314,38666285103179), powerIntervalFromScaled (103961126973/54821273600:ℚ) (38584699323481,38832409508561)⟩,⟨powerIntervalFromScaled (173886081563781503/100000000000000000:ℚ) (22573415924358,22601351230254), powerIntervalFromScaled (447339340306315899/250000000000000000:ℚ) (23544735835219,23575381843381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128193/64000:ℚ) (43306586310034,43608464472610), powerIntervalFromScaled (51381/25600:ℚ) (43491767615722,43795822275689)⟩,⟨powerIntervalFromScaled (222747829010981503/100000000000000000:ℚ) (32499482240396,32557720589714), powerIntervalFromScaled (571424659484515899/250000000000000000:ℚ) (33757287307826,33819730294914)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8644399380588,8650341325130), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (781271685691/411159552000:ℚ) (38748106893103,38997647210836), powerIntervalFromScaled (16307393737/8565824000:ℚ) (38903485765917,39154769359858)⟩,⟨powerIntervalFromScaled (1762998277075816383/1000000000000000000:ℚ) (23036072610013,23065291294683), powerIntervalFromScaled (453241665559067957/250000000000000000:ℚ) (24003347240596,24035294486786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103961126973/54821273600:ℚ) (38584699323481,38832409508561), powerIntervalFromScaled (97660452611/51394944000:ℚ) (38749355897978,38998910217055)⟩,⟨powerIntervalFromScaled (1746657520113616383/1000000000000000000:ℚ) (22722530786417,22750878163639), powerIntervalFromScaled (449345186988992957/250000000000000000:ℚ) (23700272174865,23731357981215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51381/25600:ℚ) (43491767615722,43795822275689), powerIntervalFromScaled (16089/8000:ℚ) (43677364642522,43983604479529)⟩,⟨powerIntervalFromScaled (2237364349337716383/1000000000000000000:ℚ) (32711982228431,32770925799262), powerIntervalFromScaled (573962543550842957/250000000000000000:ℚ) (33978165783844,34041354581819)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (241/256:ℚ) (8798474988431,8803789156791)⟩ ![
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (38903485765917,39154769359858), powerIntervalFromScaled (784238113061/411159552000:ℚ) (39059191790893,39312225315080)⟩,⟨powerIntervalFromScaled (1769864077169535721/1000000000000000000:ℚ) (23168221912886,23197809782265), powerIntervalFromScaled (1820045052414664861/1000000000000000000:ℚ) (24141396688341,24173738253687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (38749355897978,38998910217055), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (38914381370690,39165787319803)⟩,⟨powerIntervalFromScaled (1754451090375635721/1000000000000000000:ℚ) (22871899817820,22900661463129), powerIntervalFromScaled (1805401252886964861/1000000000000000000:ℚ) (23856080320877,23887608252962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16089/8000:ℚ) (43677364642522,43983604479529), powerIntervalFromScaled (257943/128000:ℚ) (43863377482734,44171811186925)⟩,⟨powerIntervalFromScaled (2247251964830035721/1000000000000000000:ℚ) (32924959139805,32984611625853), powerIntervalFromScaled (2306003639599164861/1000000000000000000:ℚ) (34199547534243,34263486038381)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8798474988431,8803789156791), powerIntervalFromScaled (121/128:ℚ) (8876052236115,8881045506863)⟩ ![
    ⟨⟨powerIntervalFromScaled (784238113061/411159552000:ℚ) (39059191790893,39312225315080), powerIntervalFromScaled (392860663373/205579776000:ℚ) (39215225036165,39470015152341)⟩,⟨powerIntervalFromScaled (1776722558325866353/1000000000000000000:ℚ) (23300471993188,23330430478324), powerIntervalFromScaled (1827116289263724561/1000000000000000000:ℚ) (24279559725083,24312297138096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (38914381370690,39165787319803), powerIntervalFromScaled (261477986023/137053184000:ℚ) (39079775823357,39333040907790)⟩,⟨powerIntervalFromScaled (1762241516305566353/1000000000000000000:ℚ) (23021521707799,23050699812158), powerIntervalFromScaled (1813418864808624561/1000000000000000000:ℚ) (24012158932375,24044131311881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257943/128000:ℚ) (43863377482734,44171811186925), powerIntervalFromScaled (129231/64000:ℚ) (44049806228492,44360442500488)⟩,⟨powerIntervalFromScaled (2257141127509966353/1000000000000000000:ℚ) (33138411955580,33198777047644), powerIntervalFromScaled (2316159024078424561/1000000000000000000:ℚ) (34421431527661,34486123630465)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8876052236115,8881045506863), powerIntervalFromScaled (243/256:ℚ) (8953989351555,8958657028948)⟩ ![
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (39215225036165,39470015152341), powerIntervalFromScaled (262401513477/137053184000:ℚ) (39371585569751,39628138947353)⟩,⟨powerIntervalFromScaled (445893427279765747/250000000000000000:ℚ) (23432821364589,23463151888451), powerIntervalFromScaled (366836072024169513/200000000000000000:ℚ) (24417834818087,24450969598985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (39079775823357,39333040907790), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (39245539337571,39500671071836)⟩,⟨powerIntervalFromScaled (442507196959565747/250000000000000000:ℚ) (23171395151903,23200991900483), powerIntervalFromScaled (364286714513829513/200000000000000000:ℚ) (24168506674771,24200925817529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129231/64000:ℚ) (44049806228492,44360442500488), powerIntervalFromScaled (258981/128000:ℚ) (44236650971765,44549498522649)⟩,⟨powerIntervalFromScaled (566757957087940747/250000000000000000:ℚ) (33352339662287,33413421048264), powerIntervalFromScaled (465263263530089513/200000000000000000:ℚ) (34643816738191,34709266329394)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8953989351555,8958657028948), powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193)⟩ ![
    ⟨⟨powerIntervalFromScaled (262401513477/137053184000:ℚ) (39371585569751,39628138947353), powerIntervalFromScaled (197171938529/102789888000:ℚ) (39528273459553,39786596775704)⟩,⟨powerIntervalFromScaled (1790417518178539583/1000000000000000000:ℚ) (23565268547092,23595972524580), powerIntervalFromScaled (368247450476978841/200000000000000000:ℚ) (24556220440976,24589754101695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (39245539337571,39500671071836), powerIntervalFromScaled (3150337181/1644638208:ℚ) (39411671994780,39668677902602)⟩,⟨powerIntervalFromScaled (1777812894960539583/1000000000000000000:ℚ) (23321518851920,23351536424108), powerIntervalFromScaled (365889073014938841/200000000000000000:ℚ) (24325122219723,24357990435713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (258981/128000:ℚ) (44236650971765,44549498522649), powerIntervalFromScaled (519/256:ℚ) (44423911804359,44738979355656)⟩,⟨powerIntervalFromScaled (2276924058379939583/1000000000000000000:ℚ) (33566741251855,33628542616746), powerIntervalFromScaled (467295102076018841/200000000000000000:ℚ) (34866702145320,34932913111888)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193), powerIntervalFromScaled (245/256:ℚ) (9110943897553,9114946233153)⟩ ![
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (39528273459553,39786596775704), powerIntervalFromScaled (790170967801/411159552000:ℚ) (39685288773363,39945388712855)⟩,⟨powerIntervalFromScaled (1797253974188869343/1000000000000000000:ℚ) (23697812066986,23728890904947), powerIntervalFromScaled (924143476757605947/500000000000000000:ℚ) (24694715073668,24728649117877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (39411671994780,39668677902602), powerIntervalFromScaled (526106309227/274106368000:ℚ) (39578173876284,39837061490590)⟩,⟨powerIntervalFromScaled (1785593827711569343/1000000000000000000:ℚ) (23471891515831,23502332085236), powerIntervalFromScaled (918727115644355947/500000000000000000:ℚ) (24482004245062,24515323838421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/256:ℚ) (44423911804359,44738979355656), powerIntervalFromScaled (260019/128000:ℚ) (44611588817914,44928885101578)⟩,⟨powerIntervalFromScaled (2286817808669469343/1000000000000000000:ℚ) (33781615721577,33844140747487), powerIntervalFromScaled (1173318296193755947/500000000000000000:ℚ) (35090086733881,35157062960013)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9110943897553,9114946233153), powerIntervalFromScaled (123/128:ℚ) (9189961682432,9193624235803)⟩ ![
    ⟨⟨powerIntervalFromScaled (790170967801/411159552000:ℚ) (39685288773363,39945388712855), powerIntervalFromScaled (131942363581/68526592000:ℚ) (39842631578857,40104514834144)⟩,⟨powerIntervalFromScaled (1804083065889031493/1000000000000000000:ℚ) (23830450456787,23861905554026), powerIntervalFromScaled (1855329451031245743/1000000000000000000:ℚ) (24833317202329,24867653125439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (39578173876284,39837061490590), powerIntervalFromScaled (790734632431/411159552000:ℚ) (39745045063241,40005821926143)⟩,⟨powerIntervalFromScaled (1793371576181131493/1000000000000000000:ℚ) (23622511857720,23653377592178), powerIntervalFromScaled (1845460160231145743/1000000000000000000:ℚ) (24639151434729,24672924703756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (260019/128000:ℚ) (44611588817914,44928885101578), powerIntervalFromScaled (130269/64000:ℚ) (44799682103909,45119215862305)⟩,⟨powerIntervalFromScaled (2296713070344131493/1000000000000000000:ℚ) (33996962074028,34060214440170), powerIntervalFromScaled (2356799553847345743/1000000000000000000:ℚ) (35313969493987,35381714861121)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9189961682432,9193624235803), powerIntervalFromScaled (247/256:ℚ) (9269340043718,9272658051534)⟩ ![
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (39842631578857,40104514834144), powerIntervalFromScaled (793137395171/411159552000:ℚ) (40000301943598,40263975214783)⟩,⟨powerIntervalFromScaled (905452391036131177/500000000000000000:ℚ) (23963182255192,23995015002486), powerIntervalFromScaled (58198897891003931/31250000000000000:ℚ) (24972025319320,25006764608494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (39745045063241,40005821926143), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (39912285636664,40174959299444)⟩,⟨powerIntervalFromScaled (900573065255331177/500000000000000000:ℚ) (23773378597741,23804671659326), powerIntervalFromScaled (14480180788892389/7812500000000000:ℚ) (24796562478718,24830791715877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (130269/64000:ℚ) (44799682103909,45119215862305), powerIntervalFromScaled (261057/128000:ℚ) (44988191753661,45309971739548)⟩,⟨powerIntervalFromScaled (1153304917288731177/500000000000000000:ℚ) (34212779317040,34276762699739), powerIntervalFromScaled (18491909257723639/7812500000000000:ℚ) (35538349420994,35606867807807)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9269340043718,9272658051534), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (793137395171/411159552000:ℚ) (40000301943598,40263975214783), powerIntervalFromScaled (99327576107/51394944000:ℚ) (40158299935038,40423769929861)⟩,⟨powerIntervalFromScaled (908859555792670211/500000000000000000:ℚ) (24096006007025,24128217787132), powerIntervalFromScaled (934696392798032429/500000000000000000:ℚ) (25110837923143,25145982057313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (39912285636664,40174959299444), powerIntervalFromScaled (66157080801/34263296000:ℚ) (40079895677423,40344473700518)⟩,⟨powerIntervalFromScaled (904458740445970211/500000000000000000:ℚ) (23924490462043,23956213007068), powerIntervalFromScaled (930731581330882429/500000000000000000:ℚ) (24954236073011,24988923564939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261057/128000:ℚ) (44988191753661,45309971739548), powerIntervalFromScaled (32697/16000:ℚ) (45177117858324,45501152834838)⟩,⟨powerIntervalFromScaled (1158254046295820211/500000000000000000:ℚ) (34429066463633,34493784536332), powerIntervalFromScaled (1188565538046882429/500000000000000000:ℚ) (35763225515431,35832520797840)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (249/256:ℚ) (9429179197197,9431793756934)⟩ ![
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (40158299935038,40423769929861), powerIntervalFromScaled (265367940847/137053184000:ℚ) (40316625620516,40583899054344)⟩,⟨powerIntervalFromScaled (912263021664054877/500000000000000000:ℚ) (24228920263179,24261512450856), powerIntervalFromScaled (1876413597979907459/1000000000000000000:ℚ) (25249753518391,25285303968268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (40079895677423,40344473700518), powerIntervalFromScaled (318184055281/164463820800:ℚ) (40247875266245,40514365219235)⟩,⟨powerIntervalFromScaled (908342808783304877/500000000000000000:ℚ) (24075846182707,24108000361736), powerIntervalFromScaled (1869460214469007459/1000000000000000000:ℚ) (25112170919525,25147318947038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32697/16000:ℚ) (45177117858324,45501152834838), powerIntervalFromScaled (52419/25600:ℚ) (45366460508890,45692759249533)⟩,⟨powerIntervalFromScaled (1163203917828354877/500000000000000000:ℚ) (34645822531963,34711278965222), powerIntervalFromScaled (2387299617498807459/1000000000000000000:ℚ) (35988596782966,36058672834136)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9429179197197,9431793756934), powerIntervalFromScaled (125/128:ℚ) (9509640338676,9511895962529)⟩ ![
    ⟨⟨powerIntervalFromScaled (265367940847/137053184000:ℚ) (40316625620516,40583899054344), powerIntervalFromScaled (398793518113/205579776000:ℚ) (40475279067259,40744362663073)⟩,⟨powerIntervalFromScaled (1831325566253167199/1000000000000000000:ℚ) (24361923580571,24394897542584), powerIntervalFromScaled (1883427157418591507/1000000000000000000:ℚ) (25388770615700,25424728843784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (40247875266245,40514365219235), powerIntervalFromScaled (797035306793/411159552000:ℚ) (40416224483714,40684633945306)⟩,⟨powerIntervalFromScaled (1824450530826067199/1000000000000000000:ℚ) (24227444497696,24260032455546), powerIntervalFromScaled (1877454285641891507/1000000000000000000:ℚ) (25270365726051,25305976564148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52419/25600:ℚ) (45366460508890,45692759249533), powerIntervalFromScaled (131307/64000:ℚ) (45556219796194,45884791084808)⟩,⟨powerIntervalFromScaled (2336309055090567199/1000000000000000000:ℚ) (34863046545270,34929245006773), powerIntervalFromScaled (2397469999592091507/1000000000000000000:ℚ) (36214462234338,36285322924679)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9509640338676,9511895962529), powerIntervalFromScaled (251/256:ℚ) (9590462755145,9592354613061)⟩ ![
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (40475279067259,40744362663073), powerIntervalFromScaled (799070249911/411159552000:ℚ) (40634260342382,40905160830769)⟩,⟨powerIntervalFromScaled (1838117669365624091/1000000000000000000:ℚ) (24495014522100,24528371617235), powerIntervalFromScaled (472608362931186539/250000000000000000:ℚ) (25527887731697,25564255192291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (40416224483714,40684633945306), powerIntervalFromScaled (532406983589/274106368000:ℚ) (40584943410272,40855279968286)⟩,⟨powerIntervalFromScaled (1832212211011124091/1000000000000000000:ℚ) (24379284150795,24412308026544), powerIntervalFromScaled (471361341369111539/250000000000000000:ℚ) (25428819206190,25464895124060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131307/64000:ℚ) (45556219796194,45884791084808), powerIntervalFromScaled (263133/128000:ℚ) (45746395810906,46077248441668)⟩,⟨powerIntervalFromScaled (2346211742259124091/1000000000000000000:ℚ) (35080737531848,35147681686403), powerIntervalFromScaled (601910553203661539/250000000000000000:ℚ) (36440820885324,36512470082496)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9590462755145,9592354613061), powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088)⟩ ![
    ⟨⟨powerIntervalFromScaled (799070249911/411159552000:ℚ) (40634260342382,40905160830769), powerIntervalFromScaled (66712788633/34263296000:ℚ) (40793569512891,41066293632030)⟩,⟨powerIntervalFromScaled (28826599089407677/15625000000000000:ℚ) (24628191656579,24661933235659), powerIntervalFromScaled (379486493753610699/200000000000000000:ℚ) (25667103388949,25703881528170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (40584943410272,40855279968286), powerIntervalFromScaled (400092821987/205579776000:ℚ) (40754032126219,41026303377576)⟩,⟨powerIntervalFromScaled (14374770691492901/7812500000000000:ℚ) (24531363891547,24564825818542), powerIntervalFromScaled (378686688664530699/200000000000000000:ℚ) (25587530079304,25624073340332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263133/128000:ℚ) (45746395810906,46077248441668), powerIntervalFromScaled (65913/32000:ℚ) (45936988643541,46270131420938)⟩,⟨powerIntervalFromScaled (36814310758976427/15625000000000000:ℚ) (35298894524960,35366588034505), powerIntervalFromScaled (483563249531770699/200000000000000000:ℚ) (36667671756671,36740113325586)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088), powerIntervalFromScaled (253/256:ℚ) (9753192104877,9754341874615)⟩ ![
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (40793569512891,41066293632030), powerIntervalFromScaled (802036677281/411159552000:ℚ) (40953206645679,41227761141330)⟩,⟨powerIntervalFromScaled (370335914486128213/200000000000000000:ℚ) (24761453558700,24795580964596), powerIntervalFromScaled (1904424196474810241/1000000000000000000:ℚ) (25806416115920,25843606371711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (40754032126219,41026303377576), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (40923490711717,41197704262420)⟩,⟨powerIntervalFromScaled (369545166752688213/200000000000000000:ℚ) (24683682475197,24717584581059), powerIntervalFromScaled (1901418508583810241/1000000000000000000:ℚ) (25746497070458,25783509932229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65913/32000:ℚ) (45936988643541,46270131420938), powerIntervalFromScaled (264171/128000:ℚ) (46127998384454,46463440123270)⟩,⟨powerIntervalFromScaled (473204297099128213/200000000000000000:ℚ) (35517516562816,35585963086422), powerIntervalFromScaled (2427992094668810241/1000000000000000000:ℚ) (36895013874064,36968251676888)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9753192104877,9754341874615), powerIntervalFromScaled (127/128:ℚ) (9835099382543,9835870797095)⟩ ![
    ⟨⟨powerIntervalFromScaled (802036677281/411159552000:ℚ) (40953206645679,41227761141330), powerIntervalFromScaled (401759945483/205579776000:ℚ) (41113171807531,41389563433025)⟩,⟨powerIntervalFromScaled (371689870130058789/200000000000000000:ℚ) (24894798808982,24929313376625), powerIntervalFromScaled (1911408622827625587/1000000000000000000:ℚ) (25945824446918,25983428249061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (40923490711717,41197704262420), powerIntervalFromScaled (3150337181/1612390400:ℚ) (41093319246786,41369482711909)⟩,⟨powerIntervalFromScaled (371095551450818789/200000000000000000:ℚ) (24836238662650,24870583069281), powerIntervalFromScaled (1909400550716025587/1000000000000000000:ℚ) (25905718910364,25943203624669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (264171/128000:ℚ) (46127998384454,46463440123270), powerIntervalFromScaled (26469/12800:ℚ) (46319425123841,46657174649141)⟩,⟨powerIntervalFromScaled (475185704905558789/200000000000000000:ℚ) (35736602688516,35805805882390), powerIntervalFromScaled (2438169744439225587/1000000000000000000:ℚ) (37122846268065,37196884164222)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9835099382543,9835870797095), powerIntervalFromScaled (255/256:ℚ) (9917368624013,9917756787435)⟩ ![
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (41113171807531,41389563433025), powerIntervalFromScaled (15784374601/8061952000:ℚ) (41273465065121,41551700581348)⟩,⟨powerIntervalFromScaled (373042333118168497/200000000000000000:ℚ) (25028225993730,25063129050122), powerIntervalFromScaled (1918385735864808433/1000000000000000000:ℚ) (26085326922054,26123345692180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (41093319246786,41369482711909), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (41263517811304,41541638814978)⟩,⟨powerIntervalFromScaled (372645281903268497/200000000000000000:ℚ) (24989031220404,25023820043994), powerIntervalFromScaled (1917379559227808433/1000000000000000000:ℚ) (26065194335326,26103153148169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/12800:ℚ) (46319425123841,46657174649141), powerIntervalFromScaled (265209/128000:ℚ) (46511268951740,46851335098857)⟩,⟨powerIntervalFromScaled (477167399444368497/200000000000000000:ℚ) (35956151950003,36026115467491), powerIntervalFromScaled (2448349187615708433/1000000000000000000:ℚ) (37351167974082,37426009820254)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9917368624013,9917756787435), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (15784374601/8061952000:ℚ) (41273465065121,41551700581348), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41434086485013,41714172660412)⟩,⟨powerIntervalFromScaled (935983253255937231/500000000000000000:ℚ) (25161733704974,25197026569207), powerIntervalFromScaled (1925355523679878003/1000000000000000000:ℚ) (26224922087190,26263357238792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (41263517811304,41541638814978), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41434086485013,41714172660412)⟩,⟨powerIntervalFromScaled (935485890565087231/500000000000000000:ℚ) (25142058920490,25177294271523), powerIntervalFromScaled (1925355523679878003/1000000000000000000:ℚ) (26224922087190,26263357238792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265209/128000:ℚ) (46511268951740,46851335098857), powerIntervalFromScaled (519/250:ℚ) (46703529958034,47045921572547)⟩,⟨powerIntervalFromScaled (1197873447586887231/500000000000000000:ℚ) (36176163400007,36246890891599), powerIntervalFromScaled (2458530414893378003/1000000000000000000:ℚ) (37579978032299,37655627682431)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB1T0Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB1T0Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB1T0Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB1T0Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB1T0Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB1T0Pack4Fast.wy smallRowParametersB1T0Pack4Fast.wz smallRowParametersB1T0Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB1T1Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(311/100:ℚ), (78/25:ℚ)⟩ : RatInterval),⟨![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(5071247273129/8000000000000:ℚ),(4499479273129/8000000000000:ℚ),(9473/50000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (101094864829,103309616917), powerIntervalFromScaled (232871063/1606092000:ℚ) (166744541672,169995793603)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525219760867343423/1000000000000000000:ℚ) (3870804831860,3876381053012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (447045188522,453646633006)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (514888799175643423/1000000000000000000:ℚ) (3759107495476,3764689996153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (507846965730,515036366718)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (514888799175643423/1000000000000000000:ℚ) (3759107495476,3764689996153)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (166744541672,169995793603), powerIntervalFromScaled (882523/3212184:ℚ) (646431201316,654836764772)⟩,⟨powerIntervalFromScaled (447639665268837463/1000000000000000000:ℚ) (3058382936597,3063883330458), powerIntervalFromScaled (173667154110147319/250000000000000000:ℚ) (5845084538516,5849847014392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (447045188522,453646633006), powerIntervalFromScaled (296642737/856582400:ℚ) (1056002373173,1067260038651)⟩,⟨powerIntervalFromScaled (406397337880937463/1000000000000000000:ℚ) (2652280826816,2657625059951), powerIntervalFromScaled (166659637938897319/250000000000000000:ℚ) (5500804014228,5505792897899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (507846965730,515036366718), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1199627274353,1211687010678)⟩,⟨powerIntervalFromScaled (391954640678237463/1000000000000000000:ℚ) (2514528568661,2519799063662), powerIntervalFromScaled (165139593508697319/250000000000000000:ℚ) (5427015495628,5432048721791)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (646431201316,654836764772), powerIntervalFromScaled (1090913437/3212184000:ℚ) (1013207832216,1024209122014)⟩,⟨powerIntervalFromScaled (606960706891692207/1000000000000000000:ℚ) (4790634940961,4795985154209), powerIntervalFromScaled (730042852403531363/1000000000000000000:ℚ) (6289042645979,6293468015453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1056002373173,1067260038651), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1464171969050,1477501650132)⟩,⟨powerIntervalFromScaled (561631454079892207/1000000000000000000:ℚ) (4272755291466,4278269426792), powerIntervalFromScaled (689085735217831363/1000000000000000000:ℚ) (5775977801066,5780788248873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1199627274353,1211687010678), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1663311251032,1677444571038)⟩,⟨powerIntervalFromScaled (541637161989292207/1000000000000000000:ℚ) (4050456100837,4056012025751), powerIntervalFromScaled (674723245099831363/1000000000000000000:ℚ) (5599413999710,5604341285831)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (1013207832216,1024209122014), powerIntervalFromScaled (649651937/1606092000:ℚ) (1467742520341,1481087691218)⟩,⟨powerIntervalFromScaled (644655695103911731/1000000000000000000:ℚ) (5235544597979,5240685741221), powerIntervalFromScaled (766947613845242591/1000000000000000000:ℚ) (6763200904238,6767213821806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1464171969050,1477501650132), powerIntervalFromScaled (296642737/642436800:ℚ) (1943278365972,1958353022934)⟩,⟨powerIntervalFromScaled (596929161932311731/1000000000000000000:ℚ) (4674391344711,4679786085832), powerIntervalFromScaled (721851200161842591/1000000000000000000:ℚ) (6185307234868,6189815753456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1663311251032,1677444571038), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2207580009954,2223367159152)⟩,⟨powerIntervalFromScaled (570427748310511731/1000000000000000000:ℚ) (4371756100895,4377245924523), powerIntervalFromScaled (701937271963642591/1000000000000000000:ℚ) (5935453371896,5940151250018)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB1T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1467742520341,1481087691218), powerIntervalFromScaled (561399637/1284873600:ℚ) (1728513794661,1742885001730)⟩,⟨powerIntervalFromScaled (692175476948590937/1000000000000000000:ℚ) (5814190983455,5818975058697), powerIntervalFromScaled (754667489764512659/1000000000000000000:ℚ) (6604195585026,6608352611337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1943278365972,1958353022934), powerIntervalFromScaled (296642737/604646400:ℚ) (2209796930052,2225589395979)⟩,⟨powerIntervalFromScaled (643905037523690937/1000000000000000000:ℚ) (5226561337943,5231707286629), powerIntervalFromScaled (707113905201412659/1000000000000000000:ℚ) (6000083980936,6004734378691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2207580009954,2223367159152), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2510347263811,2526767296206)⟩,⟨powerIntervalFromScaled (613787247500990937/1000000000000000000:ℚ) (4870262752855,4875579989676), powerIntervalFromScaled (680683740803212659/1000000000000000000:ℚ) (5672474729136,5677354677010)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1728513794661,1742885001730), powerIntervalFromScaled (1507694311/3212184000:ℚ) (2011904254114,2027179380490)⟩,⟨powerIntervalFromScaled (174250760574257683/250000000000000000:ℚ) (5874059084185,5878801077453), powerIntervalFromScaled (759376227789829217/1000000000000000000:ℚ) (6665021366897,6669123943574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2209796930052,2225589395979), powerIntervalFromScaled (889928211/1713164800:ℚ) (2494470449019,2510861774850)⟩,⟨powerIntervalFromScaled (162158700715257683/250000000000000000:ℚ) (5283246066888,5288361302545), powerIntervalFromScaled (711247914250729217/1000000000000000000:ℚ) (6051858722649,6056470322767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2510347263811,2526767296206), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2833738693901,2850644161698)⟩,⟨powerIntervalFromScaled (153664141044057683/250000000000000000:ℚ) (4880433109265,4885745991385), powerIntervalFromScaled (681192880874829217/1000000000000000000:ℚ) (5678729614671,5683605443272)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (2011904254114,2027179380490), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2318109263751,2334148882913)⟩,⟨powerIntervalFromScaled (17429754396930781/25000000000000000:ℚ) (5876383752121,5881124092639), powerIntervalFromScaled (379727633220547671/500000000000000000:ℚ) (6666043889023,6670145543154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2494470449019,2510861774850), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2797423936123,2814283972250)⟩,⟨powerIntervalFromScaled (16229416673588281/25000000000000000:ℚ) (5289752677864,5294864328922), powerIntervalFromScaled (355599323475297671/500000000000000000:ℚ) (6051240852315,6055852919406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2833738693901,2850644161698), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3177896316292,3195126970036)⟩,⟨powerIntervalFromScaled (15277309179123281/25000000000000000:ℚ) (4838778055920,4844108569298), powerIntervalFromScaled (338635911231197671/500000000000000000:ℚ) (5630615893697,5635523138856)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2318109263751,2334148882913), powerIntervalFromScaled (429021187/803046000:ℚ) (2647312631663,2663960915255)⟩,⟨powerIntervalFromScaled (692738090154527301/1000000000000000000:ℚ) (5821157963558,5825937189485), powerIntervalFromScaled (377453024651660959/500000000000000000:ℚ) (6607272897055,6611427188960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2797423936123,2814283972250), powerIntervalFromScaled (296642737/513949440:ℚ) (3118776429869,3135964301109)⟩,⟨powerIntervalFromScaled (645537751569127301/1000000000000000000:ℚ) (5246106669808,5251242133164), powerIntervalFromScaled (353487291033060959/500000000000000000:ℚ) (5998341576989,6002993268678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3177896316292,3195126970036), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3542955359692,3560338691597)⟩,⟨powerIntervalFromScaled (603100312520327301/1000000000000000000:ℚ) (4745792800832,4751160703561), powerIntervalFromScaled (334463672024610959/500000000000000000:ℚ) (5528663496592,5533635247112)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB1T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2647312631663,2663960915255), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2999687978949,3016773503282)⟩,⟨powerIntervalFromScaled (136730023495632283/200000000000000000:ℚ) (5708948388762,5713804169334), powerIntervalFromScaled (14914653000685429/20000000000000000:ℚ) (6489272761366,6493530339915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3118776429869,3135964301109), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3458641573032,3476006110267)⟩,⟨powerIntervalFromScaled (127545371355932283/200000000000000000:ℚ) (5152814647234,5157999157012), powerIntervalFromScaled (13971725404273429/20000000000000000:ℚ) (5893736072122,5898464031816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3542955359692,3560338691597), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3929044923217,3946396660904)⟩,⟨powerIntervalFromScaled (118137560343192283/200000000000000000:ℚ) (4602532522551,4607952604319), powerIntervalFromScaled (13123367544627429/20000000000000000:ℚ) (5373938454240,5379002637322)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2999687978949,3016773503282), powerIntervalFromScaled (384895037/642436800:ℚ) (3375399875442,3392736343335)⟩,⟨powerIntervalFromScaled (33496589184002179/50000000000000000:ℚ) (5540903948302,5545868103784), powerIntervalFromScaled (45746367275289339/62500000000000000:ℚ) (6313170132010,6317575788814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3458641573032,3476006110267), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3817128109873,3834508244233)⟩,⟨powerIntervalFromScaled (31287729679512179/50000000000000000:ℚ) (5010869277693,5016123484722), powerIntervalFromScaled (42877907312270589/62500000000000000:ℚ) (5738468619844,5743304581708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3929044923217,3946396660904), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4336288541232,4353413098600)⟩,⟨powerIntervalFromScaled (28693205407677179/50000000000000000:ℚ) (4410629339542,4416108683239), powerIntervalFromScaled (39937886373614339/62500000000000000:ℚ) (5168057808048,5173234477823)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3375399875442,3392736343335), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4197451908361,4214675068300)⟩,⟨powerIntervalFromScaled (609322605185623191/1000000000000000000:ℚ) (4818137407326,4823476456088), powerIntervalFromScaled (29218834944993879/40000000000000000:ℚ) (6294478149099,6298899089873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3817128109873,3834508244233), powerIntervalFromScaled (296642737/428291200:ℚ) (4590378375353,4607268677615)⟩,⟨powerIntervalFromScaled (570063244254123191/1000000000000000000:ℚ) (4367639205743,4373130108643), powerIntervalFromScaled (27451922007269879/40000000000000000:ℚ) (5741569988548,5746403854894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4336288541232,4353413098600), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5214707124311,5230747342914)⟩,⟨powerIntervalFromScaled (507715377724223191/1000000000000000000:ℚ) (3682170381918,3687754288903), powerIntervalFromScaled (25375280281833879/40000000000000000:ℚ) (5113029245342,5118233895354)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB1T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB1T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4197451908361,4214675068300), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (8870952787164441/40000000000000000:ℚ) (1086213376957,1089876750219), powerIntervalFromScaled (353972404582062769/500000000000000000:ℚ) (6010478816017,6015121478494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4590378375353,4607268677615), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (8870952787164441/40000000000000000:ℚ) (1086213376957,1089876750219), powerIntervalFromScaled (334326081232462769/500000000000000000:ℚ) (5525311557124,5530285380318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5214707124311,5230747342914), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9596216634534,9598082473089)⟩,⟨powerIntervalFromScaled (4294780965096441/40000000000000000:ℚ) (372891889474,374756727459), powerIntervalFromScaled (303109643784562769/500000000000000000:ℚ) (4782012135698,4787365800104)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB1T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB1T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB1T1Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14255809721890,14279786340417)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13738835576219559/40000000000000000:ℚ) (2069819898369,2074770634601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (296642737/256974720:ℚ) (13537684889700,13557132299063)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13738835576219559/40000000000000000:ℚ) (2069819898369,2074770634601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9596216634534,9598082473089), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15369672189957,15401012423013)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4124112423013/10000000000000:ℚ) (2710333129127,2715705151918)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14255809721890,14279786340417), powerIntervalFromScaled (527096249/401523000:ℚ) (17756556229874,17804940879714)⟩,⟨powerIntervalFromScaled (31105687999072283/200000000000000000:ℚ) (643844948469,646529031333), powerIntervalFromScaled (23724997965617879/40000000000000000:ℚ) (4630549591542,4635959994101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13537684889700,13557132299063), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16553238281132,16592824766918)⟩,⟨powerIntervalFromScaled (16743191355272283/200000000000000000:ℚ) (258398998260,259835763546), powerIntervalFromScaled (18876533514433879/40000000000000000:ℚ) (3305937197922,3311491859918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15369672189957,15401012423013), powerIntervalFromScaled (34653708991/25697472000:ℚ) (18793305364702,18849583726925)⟩,⟨powerIntervalFromScaled (53382937360412283/200000000000000000:ℚ) (1427286253913,1431506908208), powerIntervalFromScaled (27903569354461879/40000000000000000:ℚ) (5881342039841,5886078850552)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (527096249/401523000:ℚ) (17756556229874,17804940879714), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21663545125060,21743059950900)⟩,⟨powerIntervalFromScaled (386739600108990937/1000000000000000000:ℚ) (2465371981923,2470613422660), powerIntervalFromScaled (452821485384210959/500000000000000000:ℚ) (8640870657652,8642785377835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16553238281132,16592824766918), powerIntervalFromScaled (296642737/214145600:ℚ) (19889177800172,19954096850736)⟩,⟨powerIntervalFromScaled (266407805234790937/1000000000000000000:ℚ) (1423292994736,1427507906542), powerIntervalFromScaled (363373330376010959/500000000000000000:ℚ) (6247234462647,6251693657846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (18793305364702,18849583726925), powerIntervalFromScaled (3150337181/2141456000:ℚ) (22580680921965,22668016119415)⟩,⟨powerIntervalFromScaled (490414513591790937/1000000000000000000:ℚ) (3498733447534,3504310772562), powerIntervalFromScaled (499069293809960959/500000000000000000:ℚ) (9972576122349,9972617659537)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB1T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21663545125060,21743059950900), powerIntervalFromScaled (4841941303/3212184000:ℚ) (23770718732854,23868465783600)⟩,⟨powerIntervalFromScaled (703738976731711731/1000000000000000000:ℚ) (5957922235644,5962603727553), powerIntervalFromScaled (999734975426842591/1000000000000000000:ℚ) (9996093958970,9996099882165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19889177800172,19954096850736), powerIntervalFromScaled (296642737/205579776:ℚ) (21678265377389,21757904277280)⟩,⟨powerIntervalFromScaled (526302244242911731/1000000000000000000:ℚ) (3882569274678,3888144547415), powerIntervalFromScaled (788678824794842591/1000000000000000000:ℚ) (7047542555824,7051283732611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (22580680921965,22668016119415), powerIntervalFromScaled (3150337181/2055797760:ℚ) (24611876787800,24717156009187)⟩,⟨powerIntervalFromScaled (795452556422211731/1000000000000000000:ℚ) (7136940002872,7140592118285), powerIntervalFromScaled (1084603997985542591/1000000000000000000:ℚ) (11269601513311,11271647795886)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (23770718732854,23868465783600), powerIntervalFromScaled (252516587/160609200:ℚ) (25981015856718,26098847088389)⟩,⟨powerIntervalFromScaled (831073492378492207/1000000000000000000:ℚ) (7612965337825,7616115145661), powerIntervalFromScaled (1149190681374031363/1000000000000000000:ℚ) (12270971100458,12274786358468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21678265377389,21757904277280), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23548588158437,23644369688312)⟩,⟨powerIntervalFromScaled (621828156831992207/1000000000000000000:ℚ) (4964595109537,4969870728592), powerIntervalFromScaled (903742941366331363/1000000000000000000:ℚ) (8614163805970,8616113061269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (24611876787800,24717156009187), powerIntervalFromScaled (40954383353/25697472000:ℚ) (26735301011982,26860196040809)⟩,⟨powerIntervalFromScaled (915189297873092207/1000000000000000000:ℚ) (8775455511662,8777194302927), powerIntervalFromScaled (1225325576616031363/1000000000000000000:ℚ) (13485888487066,13492016189607)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB1T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118)⟩ ![
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (25981015856718,26098847088389), powerIntervalFromScaled (10309053917/6424368000:ℚ) (27124986189230,27253570646052)⟩,⟨powerIntervalFromScaled (503372399915299629/500000000000000000:ℚ) (10099420808003,10099572579414), powerIntervalFromScaled (295330033803247319/250000000000000000:ℚ) (12779188311038,12783949613203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23548588158437,23644369688312), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24514323006560,24618721541936)⟩,⟨powerIntervalFromScaled (381751015001249629/500000000000000000:ℚ) (6718464159000,6722518200617), powerIntervalFromScaled (229458806200347319/250000000000000000:ℚ) (8812876202334,8814565519810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (26735301011982,26860196040809), powerIntervalFromScaled (166967870593/102789888000:ℚ) (27831723935030,27967067661667)⟩,⟨powerIntervalFromScaled (541086657678499629/500000000000000000:ℚ) (11232451869957,11234435059114), powerIntervalFromScaled (313167459193622319/250000000000000000:ℚ) (13931117948462,13938135637919)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309053917/6424368000:ℚ) (27124986189230,27253570646052), powerIntervalFromScaled (5258722177/3212184000:ℚ) (28294915731081,28434736165931)⟩,⟨powerIntervalFromScaled (26833024826071951/25000000000000000:ℚ) (11097489156795,11099244708783), powerIntervalFromScaled (250813150050021449/200000000000000000:ℚ) (13953970815101,13961034776427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24514323006560,24618721541936), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25500497452102,25613883117629)⟩,⟨powerIntervalFromScaled (20306366869396951/25000000000000000:ℚ) (7360245892314,7363668174464), powerIntervalFromScaled (194396089083981449/200000000000000000:ℚ) (9589766105238,9590375391443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (27831723935030,27967067661667), powerIntervalFromScaled (28353034629/17131648000:ℚ) (28951352444157,29097579295843)⟩,⟨powerIntervalFromScaled (28599869190571951/25000000000000000:ℚ) (12189406113166,12193072487436), powerIntervalFromScaled (264070012648261449/200000000000000000:ℚ) (15052821333750,15062175782581)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (28294915731081,28434736165931), powerIntervalFromScaled (10725834791/6424368000:ℚ) (29490861695191,29642407229132)⟩,⟨powerIntervalFromScaled (45600721397633741/40000000000000000:ℚ) (12127097624458,12130650823920), powerIntervalFromScaled (1326976021622767147/1000000000000000000:ℚ) (15164125011308,15173718431120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25500497452102,25613883117629), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26507153567045,26629901147549)⟩,⟨powerIntervalFromScaled (34423048281717741/40000000000000000:ℚ) (8014636059941,8017326805937), powerIntervalFromScaled (1025725413464467147/1000000000000000000:ℚ) (10380887206980,10381476679576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (28951352444157,29097579295843), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30094234304737,30251784031448)⟩,⟨powerIntervalFromScaled (48226468249937741/40000000000000000:ℚ) (13168592748066,13174099807357), powerIntervalFromScaled (1387913701854367147/1000000000000000000:ℚ) (16199983364220,16211859265340)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (29490861695191,29642407229132), powerIntervalFromScaled (2733556307/1606092000:ℚ) (30712880294201,30876646317526)⟩,⟨powerIntervalFromScaled (1206829511265137463/1000000000000000000:ℚ) (13187368708131,13192912172775), powerIntervalFromScaled (1400043276994587633/1000000000000000000:ℚ) (16408773173670,16421121562315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26507153567045,26629901147549), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27534332735517,27666821608322)⟩,⟨powerIntervalFromScaled (908458698450537463/1000000000000000000:ℚ) (8680497433954,8682360681750), powerIntervalFromScaled (1079060806074187633/1000000000000000000:ℚ) (11184938888333,11186841655949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30094234304737,30251784031448), powerIntervalFromScaled (22052360267/12848736000:ℚ) (31260416501206,31429734098304)⟩,⟨powerIntervalFromScaled (1267166772219737463/1000000000000000000:ℚ) (14169035047074,14176537242636), powerIntervalFromScaled (1455352055072387633/1000000000000000000:ℚ) (17371598833421,17386177635575)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB1T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB1T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (30712880294201,30876646317526), powerIntervalFromScaled (2228523133/1284873600:ℚ) (31961026776894,32137514853569)⟩,⟨powerIntervalFromScaled (1273749368827974169/1000000000000000000:ℚ) (14277491088326,14285216173132), powerIntervalFromScaled (1473260284532543423/1000000000000000000:ℚ) (17687098540304,17702426108045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27534332735517,27666821608322), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28582075677243,28724689746671)⟩,⟨powerIntervalFromScaled (955894612959574169/1000000000000000000:ℚ) (9356763675322,9357707256035), powerIntervalFromScaled (1131977773842743423/1000000000000000000:ℚ) (12001433839647,12004760272770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (31260416501206,31429734098304), powerIntervalFromScaled (59856406439/34263296000:ℚ) (32449945263684,32631480897053)⟩,⟨powerIntervalFromScaled (1328502989528474169/1000000000000000000:ℚ) (15189812446773,15199461194931), powerIntervalFromScaled (1522656888880943423/1000000000000000000:ℚ) (18566716022689,18584175942434)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547)⟩ ![
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (31961026776894,32137514853569), powerIntervalFromScaled (22493621767/12848736000:ℚ) (32594914984826,32777954078600)⟩,⟨powerIntervalFromScaled (1369982404028603357/1000000000000000000:ℚ) (15892901492931,15904089932514), powerIntervalFromScaled (185238537105855621/125000000000000000:ℚ) (17840105914280,17855799704799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28582075677243,28724689746671), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29113671111817,29261493140964)⟩,⟨powerIntervalFromScaled (1032087294063503357/1000000000000000000:ℚ) (10475781859376,10476521533272), powerIntervalFromScaled (141282775385405621/125000000000000000:ℚ) (11974674998576,11977953401960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (32449945263684,32631480897053), powerIntervalFromScaled (72457755163/41115955200:ℚ) (33053478854076,33241293913688)⟩,⟨powerIntervalFromScaled (1418874252707603357/1000000000000000000:ℚ) (16734608730737,16747702541995), powerIntervalFromScaled (191030285044455621/125000000000000000:ℚ) (18667034449854,18684741648620)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (22493621767/12848736000:ℚ) (32594914984826,32777954078600), powerIntervalFromScaled (5675503051/3212184000:ℚ) (33235355462636,33425073237954)⟩,⟨powerIntervalFromScaled (280832140850237607/200000000000000000:ℚ) (16479842188054,16492352329882), powerIntervalFromScaled (1517971089088997457/1000000000000000000:ℚ) (18482688799973,18499942232585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29113671111817,29261493140964), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29650422469797,29803550103731)⟩,⟨powerIntervalFromScaled (211207263390057607/200000000000000000:ℚ) (10835479241082,10836800027643), powerIntervalFromScaled (1155818775666697457/1000000000000000000:ℚ) (12375271029960,12379277872024)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (33053478854076,33241293913688), powerIntervalFromScaled (91359778249/51394944000:ℚ) (33662866093245,33857075026788)⟩,⟨powerIntervalFromScaled (290003418235237607/200000000000000000:ℚ) (17277962140931,17292320389910), powerIntervalFromScaled (1561171267972397457/1000000000000000000:ℚ) (19261974750539,19281165167061)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB1T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928)⟩ ![
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (33235355462636,33425073237954), powerIntervalFromScaled (22910402641/12848736000:ℚ) (33882354860371,34078879727915)⟩,⟨powerIntervalFromScaled (179795497388584171/125000000000000000:ℚ) (17073997476415,17087877984448), powerIntervalFromScaled (1554066479789364279/1000000000000000000:ℚ) (19133104296291,19151971027490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29650422469797,29803550103731), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30192334664011,30350866096157)⟩,⟨powerIntervalFromScaled (134983834978096671/125000000000000000:ℚ) (11197295534540,11199219187797), powerIntervalFromScaled (1181265116613564279/1000000000000000000:ℚ) (12778312401700,12783072046544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (33662866093245,33857075026788), powerIntervalFromScaled (122863150059/68526592000:ℚ) (34278112558846,34478830440302)⟩,⟨powerIntervalFromScaled (185139380271196671/125000000000000000:ℚ) (17826053445280,17841713517658), powerIntervalFromScaled (1594061551028064279/1000000000000000000:ℚ) (19862154417159,19882869469572)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (22910402641/12848736000:ℚ) (33882354860371,34078879727915), powerIntervalFromScaled (11559396539/6424368000:ℚ) (34535919773965,34739380885257)⟩,⟨powerIntervalFromScaled (1472591571581505501/1000000000000000000:ℚ) (17675284754754,17690584129819), powerIntervalFromScaled (1590193718512794967/1000000000000000000:ℚ) (19791268665052,19811802191641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30192334664011,30350866096157), powerIntervalFromScaled (17501921483/10278988800:ℚ) (30739412569736,30903446538151)⟩,⟨powerIntervalFromScaled (1103589551945505501/1000000000000000000:ℚ) (11561118030404,11563665832772), powerIntervalFromScaled (1206600283802194967/1000000000000000000:ℚ) (13183682514439,13189218828584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (34278112558846,34478830440302), powerIntervalFromScaled (185869893679/102789888000:ℚ) (34899223785904,35106566311290)⟩,⟨powerIntervalFromScaled (1512167341429005501/1000000000000000000:ℚ) (18378783704448,18395782607054), powerIntervalFromScaled (1626912261116094967/1000000000000000000:ℚ) (20467471510826,20489752226441)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253)⟩ ![
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (34535919773965,34739380885257), powerIntervalFromScaled (4665436703/2569747200:ℚ) (35196056746171,35406583988261)⟩,⟨powerIntervalFromScaled (1506842841257654443/1000000000000000000:ℚ) (18283623918313,18300390498385), powerIntervalFromScaled (325270414776854139/200000000000000000:ℚ) (20457100604079,20479354263271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (30739412569736,30903446538151), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31291661025302,31461296809007)⟩,⟨powerIntervalFromScaled (1127192120834754443/1000000000000000000:ℚ) (11926836798476,11930029563427), powerIntervalFromScaled (246364671191774139/200000000000000000:ℚ) (13591267488251,13597603843144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (34899223785904,35106566311290), powerIntervalFromScaled (22052360267/12092928000:ℚ) (35526205267495,35740288750676)⟩,⟨powerIntervalFromScaled (1543173242451554443/1000000000000000000:ℚ) (18936056268973,18954430631298), powerIntervalFromScaled (331944510025154139/200000000000000000:ℚ) (21077826353542,21101713370103)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (35196056746171,35406583988261), powerIntervalFromScaled (367743343/200761500:ℚ) (35862772267461,36080496257702)⟩,⟨powerIntervalFromScaled (770558581830789277/500000000000000000:ℚ) (18898937222470,18917219183020), powerIntervalFromScaled (1662540832811276379/1000000000000000000:ℚ) (21130521116314,21154548085889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31291661025302,31461296809007), powerIntervalFromScaled (296642737/171316480:ℚ) (31849084832685,32024422248052)⟩,⟨powerIntervalFromScaled (575338795787339277/500000000000000000:ℚ) (12294344548830,12298202623636), powerIntervalFromScaled (1256933431846276379/1000000000000000000:ℚ) (14000956031455,14008115306043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (35526205267495,35740288750676), powerIntervalFromScaled (3150337181/1713164800:ℚ) (36159062455423,36380003823977)⟩,⟨powerIntervalFromScaled (787066007896989277/500000000000000000:ℚ) (19497776669617,19517562745347), powerIntervalFromScaled (1692491589438776379/1000000000000000000:ℚ) (21693121422797,21718654989783)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB1T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB1T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125)⟩ ![
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (35862772267461,36080496257702), powerIntervalFromScaled (23743964389/12848736000:ℚ) (36536072776905,36761124857807)⟩,⟨powerIntervalFromScaled (12603311436952959/8000000000000000:ℚ) (19521149155036,19540994509425), powerIntervalFromScaled (169875929974928253/100000000000000000:ℚ) (21811453388736,21837306687258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (31849084832685,32024422248052), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32411688758076,32592828155272)⟩,⟨powerIntervalFromScaled (9392361489132159/8000000000000000:ℚ) (12663536503593,12668079772127), powerIntervalFromScaled (128192962949578253/100000000000000000:ℚ) (14412639319177,14420643902551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (36159062455423,36380003823977), powerIntervalFromScaled (381190798901/205579776000:ℚ) (36797800760864,37025717552021)⟩,⟨powerIntervalFromScaled (12840343587322559/8000000000000000:ℚ) (20063852515370,20085086183961), powerIntervalFromScaled (172521856917068253/100000000000000000:ℚ) (22313261253351,22340481233308)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (36536072776905,36761124857807), powerIntervalFromScaled (11976177413/6424368000:ℚ) (37215964663028,37448476897197)⟩,⟨powerIntervalFromScaled (80486627232920769/50000000000000000:ℚ) (20150186318200,20171642918129), powerIntervalFromScaled (1735006796008930403/1000000000000000000:ℚ) (22499822680180,22527555167256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32411688758076,32592828155272), powerIntervalFromScaled (18095206957/10278988800:ℚ) (32979477532449,33166519791927)⟩,⟨powerIntervalFromScaled (59864707138775769/50000000000000000:ℚ) (13034310278342,13039558163937), powerIntervalFromScaled (1306811085481930403/1000000000000000000:ℚ) (14826210880767,14835082674848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (36797800760864,37025717552021), powerIntervalFromScaled (192170568041/102789888000:ℚ) (37442425555011,37677435911641)⟩,⟨powerIntervalFromScaled (81795267152715769/50000000000000000:ℚ) (20634193398442,20656910166706), powerIntervalFromScaled (1757902697453330403/1000000000000000000:ℚ) (22938152345584,22967098215484)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692)⟩ ![
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (37215964663028,37448476897197), powerIntervalFromScaled (24160745263/12848736000:ℚ) (37902454264648,38142559429801)⟩,⟨powerIntervalFromScaled (411018107110496963/250000000000000000:ℚ) (20785977319176,20809092855168), powerIntervalFromScaled (442820664775084343/250000000000000000:ℚ) (23195556217217,23225220593803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (32979477532449,33166519791927), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33552455852104,33745502381150)⟩,⟨powerIntervalFromScaled (305105928846021963/250000000000000000:ℚ) (13406565772198,13412537240546), powerIntervalFromScaled (332894238558809343/250000000000000000:ℚ) (15241566495208,15251326917486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (37442425555011,37677435911641), powerIntervalFromScaled (129163824421/68526592000:ℚ) (38092942169691,38335164836361)⟩,⟨powerIntervalFromScaled (416679629410071963/250000000000000000:ℚ) (21208710805615,21232945809330), powerIntervalFromScaled (447635799939084343/250000000000000000:ℚ) (23567703079847,23598413932478)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (37902454264648,38142559429801), powerIntervalFromScaled (243691357/128487360:ℚ) (38595547871684,38843379455743)⟩,⟨powerIntervalFromScaled (1678433014230316383/1000000000000000000:ℚ) (21428452668785,21453274670702), powerIntervalFromScaled (451896560528232749/250000000000000000:ℚ) (23898583097366,23930231906105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33552455852104,33745502381150), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34130628379207,34329781108536)⟩,⟨powerIntervalFromScaled (1243433172975916383/1000000000000000000:ℚ) (13780205065790,13786918627882), powerIntervalFromScaled (339056601848057749/250000000000000000:ℚ) (15658604093836,15669274080144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (38092942169691,38335164836361), powerIntervalFromScaled (97660452611/51394944000:ℚ) (38749355897978,38998910217055)⟩,⟨powerIntervalFromScaled (1697481804734616383/1000000000000000000:ℚ) (21787318035426,21813106040963), powerIntervalFromScaled (455784829561032749/250000000000000000:ℚ) (24201823636315,24234338181687)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB1T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193)⟩ ![
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (38595547871684,38843379455743), powerIntervalFromScaled (24577526137/12848736000:ℚ) (39295251725957,39550943922217)⟩,⟨powerIntervalFromScaled (1712813748371839583/1000000000000000000:ℚ) (22077544687179,22104120524767), powerIntervalFromScaled (1843916913128364861/1000000000000000000:ℚ) (24608834198991,24642519824581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34130628379207,34329781108536), powerIntervalFromScaled (1483213685/822319104:ℚ) (34713999742309,34919361122706)⟩,⟨powerIntervalFromScaled (1266321799124139583/1000000000000000000:ℚ) (14155132326380,14162606041474), powerIntervalFromScaled (1380758633177264861/1000000000000000000:ℚ) (16077223669647,16088823676973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (38749355897978,38998910217055), powerIntervalFromScaled (3150337181/1644638208:ℚ) (39411671994780,39668677902602)⟩,⟨powerIntervalFromScaled (1728194551001239583/1000000000000000000:ℚ) (22369930120687,22397305526641), powerIntervalFromScaled (1855690311166864861/1000000000000000000:ℚ) (24840425919891,24874782486659)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193), powerIntervalFromScaled (123/128:ℚ) (9189961682432,9193624235803)⟩ ![
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (39295251725957,39550943922217), powerIntervalFromScaled (49363442711/25697472000:ℚ) (39647584433414,39907257477385)⟩,⟨powerIntervalFromScaled (1765079361148431493/1000000000000000000:ℚ) (23076102627125,23105433021795), powerIntervalFromScaled (922236914984105947/500000000000000000:ℚ) (24619773503436,24653490746666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (34713999742309,34919361122706), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35007636424716,35216140711310)⟩,⟨powerIntervalFromScaled (1306954162783631493/1000000000000000000:ℚ) (14828599891228,14837476746274), powerIntervalFromScaled (687681076680355947/500000000000000000:ℚ) (15984834345063,15996227654428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (39411671994780,39668677902602), powerIntervalFromScaled (790734632431/411159552000:ℚ) (39745045063241,40005821926143)⟩,⟨powerIntervalFromScaled (1776721388030731493/1000000000000000000:ℚ) (23300449406156,23330407827896), powerIntervalFromScaled (927165137422005947/500000000000000000:ℚ) (24813637463299,24847916252778)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9189961682432,9193624235803), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (49363442711/25697472000:ℚ) (39647584433414,39907257477385), powerIntervalFromScaled (12392958287/6424368000:ℚ) (40001572021960,40265259724328)⟩,⟨powerIntervalFromScaled (891223680283470211/500000000000000000:ℚ) (23411046254393,23441315489223), powerIntervalFromScaled (7275363997916507/3906250000000000:ℚ) (24974560168714,25009306840223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35007636424716,35216140711310), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35302574536857,35514247535875)⟩,⟨powerIntervalFromScaled (659226279848570211/500000000000000000:ℚ) (15020995273434,15030281621076), powerIntervalFromScaled (43355998894416431/31250000000000000:ℚ) (16191021793000,16202877505567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (39745045063241,40005821926143), powerIntervalFromScaled (66157080801/34263296000:ℚ) (40079895677423,40344473700518)⟩,⟨powerIntervalFromScaled (896096711774820211/500000000000000000:ℚ) (23599676449417,23630477630686), powerIntervalFromScaled (29225227829462903/15625000000000000:ℚ) (25131040154217,25166243305511)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB1T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (125/128:ℚ) (9509640338676,9511895962529)⟩ ![
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (40001572021960,40265259724328), powerIntervalFromScaled (9956044717/5139494400:ℚ) (40357215258635,40624951516931)⟩,⟨powerIntervalFromScaled (1799820206397567199/1000000000000000000:ℚ) (23747627014225,23778847031466), powerIntervalFromScaled (1880518844238607459/1000000000000000000:ℚ) (25331094698317,25366883604779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35302574536857,35514247535875), powerIntervalFromScaled (75050612461/41115955200:ℚ) (35598814648071,35813682229829)⟩,⟨powerIntervalFromScaled (1329920457887267199/1000000000000000000:ℚ) (15213670292981,15223370487952), powerIntervalFromScaled (1399391915528407459/1000000000000000000:ℚ) (16397539345250,16409862208527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (40079895677423,40344473700518), powerIntervalFromScaled (797035306793/411159552000:ℚ) (40416224483714,40684633945306)⟩,⟨powerIntervalFromScaled (1807652571943867199/1000000000000000000:ℚ) (23899873735545,23931526216624), powerIntervalFromScaled (1886487087076107459/1000000000000000000:ℚ) (25449498667761,25485635393475)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9509640338676,9511895962529), powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088)⟩ ![
    ⟨⟨powerIntervalFromScaled (9956044717/5139494400:ℚ) (40357215258635,40624951516931), powerIntervalFromScaled (24994307011/12848736000:ℚ) (40714514907616,40986333705927)⟩,⟨powerIntervalFromScaled (56787432292105979/31250000000000000:ℚ) (24085837030595,24118019752474), powerIntervalFromScaled (474637684810136539/250000000000000000:ℚ) (25689369095410,25726213024126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (35598814648071,35813682229829), powerIntervalFromScaled (37673627599/20557977600:ℚ) (35896357325693,36114445424391)⟩,⟨powerIntervalFromScaled (41917430384093479/31250000000000000:ℚ) (15406613630759,15416731971852), powerIntervalFromScaled (352840477771736539/250000000000000000:ℚ) (16604375277052,16617169980361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (40416224483714,40684633945306), powerIntervalFromScaled (400092821987/205579776000:ℚ) (40754032126219,41026303377576)⟩,⟨powerIntervalFromScaled (28485918060238927/15625000000000000:ℚ) (24201031192987,24233543468399), powerIntervalFromScaled (475636926601361539/250000000000000000:ℚ) (25769002640402,25806082106411)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088), powerIntervalFromScaled (127/128:ℚ) (9835099382543,9835870797095)⟩ ![
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (40714514907616,40986333705927), powerIntervalFromScaled (50197004459/25697472000:ℚ) (41073471730237,41349407138920)⟩,⟨powerIntervalFromScaled (366916035368798789/200000000000000000:ℚ) (24425668521538,24458825850300), powerIntervalFromScaled (1916588796233810241/1000000000000000000:ℚ) (26049375456622,26087287175547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (35896357325693,36114445424391), powerIntervalFromScaled (296642737/161239040:ℚ) (36195203135063,36416537748588)⟩,⟨powerIntervalFromScaled (270552883730338789/200000000000000000:ℚ) (15599814078829,15610354809093), powerIntervalFromScaled (1423301857200610241/1000000000000000000:ℚ) (16811517974555,16824789149216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (40754032126219,41026303377576), powerIntervalFromScaled (3150337181/1612390400:ℚ) (41093319246786,41369482711909)⟩,⟨powerIntervalFromScaled (367706379740858789/200000000000000000:ℚ) (24503138842850,24536519361462), powerIntervalFromScaled (1918596353532710241/1000000000000000000:ℚ) (26089541801188,26127573126732)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9835099382543,9835870797095), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (41073471730237,41349407138920), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41434086485013,41714172660412)⟩,⟨powerIntervalFromScaled (925983586511737231/500000000000000000:ℚ) (24767113797031,24801257614975), powerIntervalFromScaled (1934632943771208433/1000000000000000000:ℚ) (26411105969965,26450098227738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (36195203135063,36416537748588), powerIntervalFromScaled (296642737/160609200:ℚ) (36495352639545,36719959829271)⟩,⟨powerIntervalFromScaled (682070156753037231/500000000000000000:ℚ) (15793260538280,15804227845203), powerIntervalFromScaled (1435211660657108433/1000000000000000000:ℚ) (17018955932713,17032708152225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (41093319246786,41369482711909), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41434086485013,41714172660412)⟩,⟨powerIntervalFromScaled (926975962339187231/500000000000000000:ℚ) (24806186797129,24840443962260), powerIntervalFromScaled (1934632943771208433/1000000000000000000:ℚ) (26411105969965,26450098227738)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB1T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB1T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB1T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB1T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB1T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB1T1Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB1T1Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (101094864829,103309616917), powerIntervalFromScaled (739617643/2141456000:ℚ) (1050006497712,1061228746317)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (504779312692743423/1000000000000000000:ℚ) (3650828070895,3656411854677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (447045188522,453646633006)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (514888799175643423/1000000000000000000:ℚ) (3759107495476,3764689996153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (507846965730,515036366718)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (514888799175643423/1000000000000000000:ℚ) (3759107495476,3764689996153)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (1050006497712,1061228746317), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1934999949739,1950049656778)⟩,⟨powerIntervalFromScaled (318118376068237463/1000000000000000000:ℚ) (1848625038992,1853364379476), powerIntervalFromScaled (151585605209147319/250000000000000000:ℚ) (4783443846046,4788796939061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (447045188522,453646633006), powerIntervalFromScaled (296642737/856582400:ℚ) (1056002373173,1067260038651)⟩,⟨powerIntervalFromScaled (406397337880937463/1000000000000000000:ℚ) (2652280826816,2657625059951), powerIntervalFromScaled (166659637938897319/250000000000000000:ℚ) (5500804014228,5505792897899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (507846965730,515036366718), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1199627274353,1211687010678)⟩,⟨powerIntervalFromScaled (391954640678237463/1000000000000000000:ℚ) (2514528568661,2519799063662), powerIntervalFromScaled (165139593508697319/250000000000000000:ℚ) (5427015495628,5432048721791)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1934999949739,1950049656778), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2485023479906,2501397498442)⟩,⟨powerIntervalFromScaled (459241869248892207/1000000000000000000:ℚ) (3175934663530,3181464472783), powerIntervalFromScaled (601185977561231363/1000000000000000000:ℚ) (4723606335603,4728982753357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1056002373173,1067260038651), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1464171969050,1477501650132)⟩,⟨powerIntervalFromScaled (561631454079892207/1000000000000000000:ℚ) (4272755291466,4278269426792), powerIntervalFromScaled (689085735217831363/1000000000000000000:ℚ) (5775977801066,5780788248873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1199627274353,1211687010678), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1663311251032,1677444571038)⟩,⟨powerIntervalFromScaled (541637161989292207/1000000000000000000:ℚ) (4050456100837,4056012025751), powerIntervalFromScaled (674723245099831363/1000000000000000000:ℚ) (5599413999710,5604341285831)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2485023479906,2501397498442), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3108145177935,3125324797490)⟩,⟨powerIntervalFromScaled (480231984476711731/1000000000000000000:ℚ) (3392188912130,3397755763808), powerIntervalFromScaled (619766049076242591/1000000000000000000:ℚ) (4940347935671,4945634513705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1464171969050,1477501650132), powerIntervalFromScaled (296642737/642436800:ℚ) (1943278365972,1958353022934)⟩,⟨powerIntervalFromScaled (596929161932311731/1000000000000000000:ℚ) (4674391344711,4679786085832), powerIntervalFromScaled (721851200161842591/1000000000000000000:ℚ) (6185307234868,6189815753456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1663311251032,1677444571038), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2207580009954,2223367159152)⟩,⟨powerIntervalFromScaled (570427748310511731/1000000000000000000:ℚ) (4371756100895,4377245924523), powerIntervalFromScaled (701937271963642591/1000000000000000000:ℚ) (5935453371896,5940151250018)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3108145177935,3125324797490), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3447412728280,3464774035787)⟩,⟨powerIntervalFromScaled (519986573542890937/1000000000000000000:ℚ) (3814092695530,3819672724899), powerIntervalFromScaled (590627224005112659/1000000000000000000:ℚ) (4601836827201,4607257146031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1943278365972,1958353022934), powerIntervalFromScaled (296642737/604646400:ℚ) (2209796930052,2225589395979)⟩,⟨powerIntervalFromScaled (643905037523690937/1000000000000000000:ℚ) (5226561337943,5231707286629), powerIntervalFromScaled (707113905201412659/1000000000000000000:ℚ) (6000083980936,6004734378691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2207580009954,2223367159152), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2510347263811,2526767296206)⟩,⟨powerIntervalFromScaled (613787247500990937/1000000000000000000:ℚ) (4870262752855,4875579989676), powerIntervalFromScaled (680683740803212659/1000000000000000000:ℚ) (5672474729136,5677354677010)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3447412728280,3464774035787), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3805298243853,3822680483295)⟩,⟨powerIntervalFromScaled (129363233004132683/250000000000000000:ℚ) (3786732446267,3792313856707), powerIntervalFromScaled (587486334427929217/1000000000000000000:ℚ) (4565812140114,4571244516068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2209796930052,2225589395979), powerIntervalFromScaled (889928211/1713164800:ℚ) (2494470449019,2510861774850)⟩,⟨powerIntervalFromScaled (162158700715257683/250000000000000000:ℚ) (5283246066888,5288361302545), powerIntervalFromScaled (711247914250729217/1000000000000000000:ℚ) (6051858722649,6056470322767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2510347263811,2526767296206), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2833738693901,2850644161698)⟩,⟨powerIntervalFromScaled (153664141044057683/250000000000000000:ℚ) (4880433109265,4885745991385), powerIntervalFromScaled (681192880874829217/1000000000000000000:ℚ) (5678729614671,5683605443272)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971)⟩ ![
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3805298243853,3822680483295), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4181906138386,4199139004389)⟩,⟨powerIntervalFromScaled (12767279093240781/25000000000000000:ℚ) (3714024482434,3719608100050), powerIntervalFromScaled (290057933733597671/500000000000000000:ℚ) (4481634393839,4487093257251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2494470449019,2510861774850), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2797423936123,2814283972250)⟩,⟨powerIntervalFromScaled (16229416673588281/25000000000000000:ℚ) (5289752677864,5294864328922), powerIntervalFromScaled (355599323475297671/500000000000000000:ℚ) (6051240852315,6055852919406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2833738693901,2850644161698), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3177896316292,3195126970036)⟩,⟨powerIntervalFromScaled (15277309179123281/25000000000000000:ℚ) (4838778055920,4844108569298), powerIntervalFromScaled (338635911231197671/500000000000000000:ℚ) (5630615893697,5635523138856)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4181906138386,4199139004389), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4577336720987,4594240692679)⟩,⟨powerIntervalFromScaled (499710112412127301/1000000000000000000:ℚ) (3596917906545,3602500521722), powerIntervalFromScaled (284263180919910959/500000000000000000:ℚ) (4350294592606,4355789977831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2797423936123,2814283972250), powerIntervalFromScaled (296642737/513949440:ℚ) (3118776429869,3135964301109)⟩,⟨powerIntervalFromScaled (645537751569127301/1000000000000000000:ℚ) (5246106669808,5251242133164), powerIntervalFromScaled (353487291033060959/500000000000000000:ℚ) (5998341576989,6002993268678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3177896316292,3195126970036), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3542955359692,3560338691597)⟩,⟨powerIntervalFromScaled (603100312520327301/1000000000000000000:ℚ) (4745792800832,4751160703561), powerIntervalFromScaled (334463672024610959/500000000000000000:ℚ) (5528663496592,5533635247112)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4577336720987,4594240692679), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4991686526282,5008073175837)⟩,⟨powerIntervalFromScaled (96904030044532283/200000000000000000:ℚ) (3436928810663,3442500669485), powerIntervalFromScaled (11054604822037429/20000000000000000:ℚ) (4173318977431,4178854029626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3118776429869,3135964301109), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3458641573032,3476006110267)⟩,⟨powerIntervalFromScaled (127545371355932283/200000000000000000:ℚ) (5152814647234,5157999157012), powerIntervalFromScaled (13971725404273429/20000000000000000:ℚ) (5893736072122,5898464031816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3542955359692,3560338691597), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3929044923217,3946396660904)⟩,⟨powerIntervalFromScaled (118137560343192283/200000000000000000:ℚ) (4602532522551,4607952604319), powerIntervalFromScaled (13123367544627429/20000000000000000:ℚ) (5373938454240,5379002637322)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4991686526282,5008073175837), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5425048605516,5440720884276)⟩,⟨powerIntervalFromScaled (23256666479297179/50000000000000000:ℚ) (3236169296374,3241711604836), powerIntervalFromScaled (33296376354458089/62500000000000000:ℚ) (3952793590415,3958362082971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3458641573032,3476006110267), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3817128109873,3834508244233)⟩,⟨powerIntervalFromScaled (31287729679512179/50000000000000000:ℚ) (5010869277693,5016123484722), powerIntervalFromScaled (42877907312270589/62500000000000000:ℚ) (5738468619844,5743304581708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3929044923217,3946396660904), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4336288541232,4353413098600)⟩,⟨powerIntervalFromScaled (28693205407677179/50000000000000000:ℚ) (4410629339542,4416108683239), powerIntervalFromScaled (39937886373614339/62500000000000000:ℚ) (5168057808048,5173234477823)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5425048605516,5440720884276), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6349165894066,6362785114715)⟩,⟨powerIntervalFromScaled (394511600544123191/1000000000000000000:ℚ) (2538744026921,2544028296641), powerIntervalFromScaled (21020240024697879/40000000000000000:ℚ) (3873914572523,3879490548242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3817128109873,3834508244233), powerIntervalFromScaled (296642737/428291200:ℚ) (4590378375353,4607268677615)⟩,⟨powerIntervalFromScaled (570063244254123191/1000000000000000000:ℚ) (4367639205743,4373130108643), powerIntervalFromScaled (27451922007269879/40000000000000000:ℚ) (5741569988548,5746403854894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4336288541232,4353413098600), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5214707124311,5230747342914)⟩,⟨powerIntervalFromScaled (507715377724223191/1000000000000000000:ℚ) (3682170381918,3687754288903), powerIntervalFromScaled (25375280281833879/40000000000000000:ℚ) (5113029245342,5118233895354)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6349165894066,6362785114715), powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (246386705296812769/500000000000000000:ℚ) (3523566423624,3529145476928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4590378375353,4607268677615), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (8870952787164441/40000000000000000:ℚ) (1086213376957,1089876750219), powerIntervalFromScaled (334326081232462769/500000000000000000:ℚ) (5525311557124,5530285380318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5214707124311,5230747342914), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9596216634534,9598082473089)⟩,⟨powerIntervalFromScaled (4294780965096441/40000000000000000:ℚ) (372891889474,374756727459), powerIntervalFromScaled (303109643784562769/500000000000000000:ℚ) (4782012135698,4787365800104)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16527698201322,16567102370499)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5290202370499/10000000000000:ℚ) (3912158997780,3917731646455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (296642737/256974720:ℚ) (13537684889700,13557132299063)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13738835576219559/40000000000000000:ℚ) (2069819898369,2074770634601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9596216634534,9598082473089), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15369672189957,15401012423013)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4124112423013/10000000000000:ℚ) (2710333129127,2715705151918)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16527698201322,16567102370499), powerIntervalFromScaled (5928876341/4282912000:ℚ) (19861046989279,19925740558320)⟩,⟨powerIntervalFromScaled (76543457587712283/200000000000000000:ℚ) (2427671762729,2432889914194), powerIntervalFromScaled (32208196680041879/40000000000000000:ℚ) (7266282922257,7269803183192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13537684889700,13557132299063), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16553238281132,16592824766918)⟩,⟨powerIntervalFromScaled (16743191355272283/200000000000000000:ℚ) (258398998260,259835763546), powerIntervalFromScaled (18876533514433879/40000000000000000:ℚ) (3305937197922,3311491859918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15369672189957,15401012423013), powerIntervalFromScaled (34653708991/25697472000:ℚ) (18793305364702,18849583726925)⟩,⟨powerIntervalFromScaled (53382937360412283/200000000000000000:ℚ) (1427286253913,1431506908208), powerIntervalFromScaled (27903569354461879/40000000000000000:ℚ) (5881342039841,5886078850552)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (19861046989279,19925740558320), powerIntervalFromScaled (37056471731/25697472000:ℚ) (21648830132737,21728220976640)⟩,⟨powerIntervalFromScaled (16533244077410781/25000000000000000:ℚ) (5436359249895,5441386944686), powerIntervalFromScaled (452079536671210959/500000000000000000:ℚ) (8620010691761,8621952397055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16553238281132,16592824766918), powerIntervalFromScaled (6822782951/5139494400:ℚ) (18180961374577,18232543388584)⟩,⟨powerIntervalFromScaled (8263722307043281/25000000000000000:ℚ) (1956074222320,1960920992216), powerIntervalFromScaled (277295657268410959/500000000000000000:ℚ) (4194046909195,4199577894767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (18793305364702,18849583726925), powerIntervalFromScaled (72457755163/51394944000:ℚ) (20641300096896,20712317401381)⟩,⟨powerIntervalFromScaled (13863890015968281/25000000000000000:ℚ) (4193648830641,4199179895778), powerIntervalFromScaled (401284357908260959/500000000000000000:ℚ) (7231246067562,7234802392808)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (21648830132737,21728220976640), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23517842724562,23613352990830)⟩,⟨powerIntervalFromScaled (775966990395290937/1000000000000000000:ℚ) (6880757540418,6884660264875), powerIntervalFromScaled (1038182906338929217/1000000000000000000:ℚ) (10566964042260,10567849273520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/5139494400:ℚ) (18180961374577,18232543388584), powerIntervalFromScaled (296642737/214145600:ℚ) (19889177800172,19954096850736)⟩,⟨powerIntervalFromScaled (429180114579290937/1000000000000000000:ℚ) (2874320102702,2879760561716), powerIntervalFromScaled (672257292329529217/1000000000000000000:ℚ) (5569276788204,5574223181253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (20641300096896,20712317401381), powerIntervalFromScaled (3150337181/2141456000:ℚ) (22580680921965,22668016119415)⟩,⟨powerIntervalFromScaled (675213986811190937/1000000000000000000:ℚ) (5605417750385,5610341200730), powerIntervalFromScaled (943649219197429217/1000000000000000000:ℚ) (9180629762523,9181820226030)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23517842724562,23613352990830), powerIntervalFromScaled (13340966367/8565824000:ℚ) (25468436271130,25581526851593)⟩,⟨powerIntervalFromScaled (889168736681911731/1000000000000000000:ℚ) (8410195140525,8412403985848), powerIntervalFromScaled (1171041082226142591/1000000000000000000:ℚ) (12615877869352,12620331755857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19889177800172,19954096850736), powerIntervalFromScaled (296642737/205579776:ℚ) (21678265377389,21757904277280)⟩,⟨powerIntervalFromScaled (526302244242911731/1000000000000000000:ℚ) (3882569274678,3888144547415), powerIntervalFromScaled (788678824794842591/1000000000000000000:ℚ) (7047542555824,7051283732611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (22580680921965,22668016119415), powerIntervalFromScaled (3150337181/2055797760:ℚ) (24611876787800,24717156009187)⟩,⟨powerIntervalFromScaled (795452556422211731/1000000000000000000:ℚ) (7136940002872,7140592118285), powerIntervalFromScaled (1084603997985542591/1000000000000000000:ℚ) (11269601513311,11271647795886)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317)⟩ ![
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (25468436271130,25581526851593), powerIntervalFromScaled (81529011887/51394944000:ℚ) (26474432486236,26596872846439)⟩,⟨powerIntervalFromScaled (1043754400971449227/1000000000000000000:ℚ) (10650527351017,10651547028862), powerIntervalFromScaled (1198993257179031363/1000000000000000000:ℚ) (13061541921626,13066842196527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21678265377389,21757904277280), powerIntervalFromScaled (296642737/201548800:ℚ) (22603250123151,22690780042035)⟩,⟨powerIntervalFromScaled (664737311597349227/1000000000000000000:ℚ) (5477696304361,5482699236696), powerIntervalFromScaled (808383976738631363/1000000000000000000:ℚ) (7308607082850,7312083437211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (24611876787800,24717156009187), powerIntervalFromScaled (3150337181/2015488000:ℚ) (25662035100607,25776910456159)⟩,⟨powerIntervalFromScaled (958098452638449227/1000000000000000000:ℚ) (9388577119355,9389475569698), powerIntervalFromScaled (1116997018151031363/1000000000000000000:ℚ) (11768417251410,11771328509684)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (26474432486236,26596872846439), powerIntervalFromScaled (20753056393/12848736000:ℚ) (27500950433294,27633119803774)⟩,⟨powerIntervalFromScaled (1101444867716692207/1000000000000000000:ℚ) (11528067747850,11530558123615), powerIntervalFromScaled (1262174606959156387/1000000000000000000:ℚ) (14086960179828,14094294541842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (22603250123151,22690780042035), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23548588158437,23644369688312)⟩,⟨powerIntervalFromScaled (714326631408192207/1000000000000000000:ℚ) (6090509693545,6095091892430), powerIntervalFromScaled (863299595412956387/1000000000000000000:ℚ) (8052047752950,8054694165168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (25662035100607,25776910456159), powerIntervalFromScaled (40954383353/25697472000:ℚ) (26735301011982,26860196040809)⟩,⟨powerIntervalFromScaled (1020205129153792207/1000000000000000000:ℚ) (10298770521621,10299231082894), powerIntervalFromScaled (1184882230662656387/1000000000000000000:ℚ) (12835938659414,12840807534182)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118)⟩ ![
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (27500950433294,27633119803774), powerIntervalFromScaled (28165146419/17131648000:ℚ) (28548030853063,28690312993426)⟩,⟨powerIntervalFromScaled (579369128744099629/500000000000000000:ℚ) (12421301775955,12425393596061), powerIntervalFromScaled (331248592487597319/250000000000000000:ℚ) (15130809437086,15140331196936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23548588158437,23644369688312), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24514323006560,24618721541936)⟩,⟨powerIntervalFromScaled (381751015001249629/500000000000000000:ℚ) (6718464159000,6722518200617), powerIntervalFromScaled (229458806200347319/250000000000000000:ℚ) (8812876202334,8814565519810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (26735301011982,26860196040809), powerIntervalFromScaled (166967870593/102789888000:ℚ) (27831723935030,27967067661667)⟩,⟨powerIntervalFromScaled (541086657678499629/500000000000000000:ℚ) (11232451869957,11234435059114), powerIntervalFromScaled (313167459193622319/250000000000000000:ℚ) (13931117948462,13938135637919)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (28548030853063,28690312993426), powerIntervalFromScaled (42989326471/25697472000:ℚ) (29615713843450,29768496978877)⟩,⟨powerIntervalFromScaled (30390636485654451/25000000000000000:ℚ) (13329065027798,13334884540380), powerIntervalFromScaled (277488366308941449/200000000000000000:ℚ) (16191878258891,16203735900571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24514323006560,24618721541936), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25500497452102,25613883117629)⟩,⟨powerIntervalFromScaled (20306366869396951/25000000000000000:ℚ) (7360245892314,7363668174464), powerIntervalFromScaled (194396089083981449/200000000000000000:ℚ) (9589766105238,9590375391443)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (27831723935030,27967067661667), powerIntervalFromScaled (28353034629/17131648000:ℚ) (28951352444157,29097579295843)⟩,⟨powerIntervalFromScaled (28599869190571951/25000000000000000:ℚ) (12189406113166,12193072487436), powerIntervalFromScaled (264070012648261449/200000000000000000:ℚ) (15052821333750,15062175782581)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (45/64:ℚ) (4739243077121,4755965099137)⟩ ![
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (29615713843450,29768496978877), powerIntervalFromScaled (57813506523/34263296000:ℚ) (30157293662674,30315474258691)⟩,⟨powerIntervalFromScaled (1297555956080419647/1000000000000000000:ℚ) (14671937264919,14680483485282), powerIntervalFromScaled (1394282724578667147/1000000000000000000:ℚ) (16309508307606,16321631554126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25500497452102,25613883117629), powerIntervalFromScaled (32334058333/20557977600:ℚ) (26001262698549,26119282184871)⟩,⟨powerIntervalFromScaled (886034316945619647/1000000000000000000:ℚ) (8366534126522,8368797571456), powerIntervalFromScaled (974663517196667147/1000000000000000000:ℚ) (9628809229728,9629361655308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (28951352444157,29097579295843), powerIntervalFromScaled (343386752729/205579776000:ℚ) (29519883751004,29671716741836)⟩,⟨powerIntervalFromScaled (1231119816151119647/1000000000000000000:ℚ) (13579845007780,13586158685687), powerIntervalFromScaled (1329906972893167147/1000000000000000000:ℚ) (15213443266359,15223142971503)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4739243077121,4755965099137), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (30157293662674,30315474258691), powerIntervalFromScaled (87461866627/51394944000:ℚ) (30704038880682,30867715640396)⟩,⟨powerIntervalFromScaled (53050233124005741/40000000000000000:ℚ) (15152014384400,15161581742019), powerIntervalFromScaled (1424641861475741951/1000000000000000000:ℚ) (16834816650289,16848141660767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (26001262698549,26119282184871), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26507153567045,26629901147549)⟩,⟨powerIntervalFromScaled (36426109267505741/40000000000000000:ℚ) (8711415258840,8713238156199), powerIntervalFromScaled (1000860412191041951/1000000000000000000:ℚ) (10012665239193,10012684490121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343386752729/205579776000:ℚ) (29519883751004,29671716741836), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30094234304737,30251784031448)⟩,⟨powerIntervalFromScaled (50500593477325741/40000000000000000:ℚ) (14092548956578,14099894723943), powerIntervalFromScaled (1363048700580941951/1000000000000000000:ℚ) (15774664596642,15785590739480)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (47/64:ℚ) (5196918594155,5212988119210)⟩ ![
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (30704038880682,30867715640396), powerIntervalFromScaled (176406946939/102789888000:ℚ) (31255954338167,31425226505883)⟩,⟨powerIntervalFromScaled (135485043085300751/100000000000000000:ℚ) (15635229360827,15645847915009), powerIntervalFromScaled (1454901295830287633/1000000000000000000:ℚ) (17363681054455,17378241177160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26507153567045,26629901147549), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27018175209302,27145745729343)⟩,⟨powerIntervalFromScaled (93516189948930751/100000000000000000:ℚ) (9059184015593,9060541731402), powerIntervalFromScaled (1026953218176287633/1000000000000000000:ℚ) (10399179744291,10399798068397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30094234304737,30251784031448), powerIntervalFromScaled (116562475697/68526592000:ℚ) (30674409954226,30837787666826)⟩,⟨powerIntervalFromScaled (129386997325850751/100000000000000000:ℚ) (14610639845104,14619057389543), powerIntervalFromScaled (1396157411924587633/1000000000000000000:ℚ) (16341791410352,16353987777352)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5196918594155,5212988119210), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (31255954338167,31425226505883), powerIntervalFromScaled (3706045013/2141456000:ℚ) (31813044839426,31988012197033)⟩,⟨powerIntervalFromScaled (1383338775562737463/1000000000000000000:ℚ) (16121456730085,16133155984215), powerIntervalFromScaled (297011981351806961/200000000000000000:ℚ) (17895971581434,17911799585170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27018175209302,27145745729343), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27534332735517,27666821608322)⟩,⟨powerIntervalFromScaled (959560862676237463/1000000000000000000:ℚ) (9409706839523,9410575225100), powerIntervalFromScaled (210588169577586961/200000000000000000:ℚ) (10788768799367,10790013082930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (30674409954226,30837787666826), powerIntervalFromScaled (22052360267/12848736000:ℚ) (31260416501206,31429734098304)⟩,⟨powerIntervalFromScaled (1325184337168637463/1000000000000000000:ℚ) (15134002152506,15143530774877), powerIntervalFromScaled (285846419377226961/200000000000000000:ℚ) (16914705486544,16928215467026)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (49/64:ℚ) (5676937917106,5692119168340)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (31813044839426,31988012197033), powerIntervalFromScaled (179373374309/102789888000:ℚ) (32375315152937,32556078016344)⟩,⟨powerIntervalFromScaled (70585994872403327/50000000000000000:ℚ) (16610573901716,16623382806290), powerIntervalFromScaled (1515116600810043423/1000000000000000000:ℚ) (18431561138424,18448689215239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27534332735517,27666821608322), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28055631215078,28193134417718)⟩,⟨powerIntervalFromScaled (49192434352858327/50000000000000000:ℚ) (9762854091969,9763209482023), powerIntervalFromScaled (1078822240947443423/1000000000000000000:ℚ) (11181299815542,11183196436226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (31260416501206,31429734098304), powerIntervalFromScaled (355988101453/205579776000:ℚ) (31852259701077,32027629725276)⟩,⟨powerIntervalFromScaled (67822853181303327/50000000000000000:ℚ) (15662523517373,15673202132908), powerIntervalFromScaled (1462271771703243423/1000000000000000000:ℚ) (17493291694751,17508158281742)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5676937917106,5692119168340), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (32375315152937,32556078016344), powerIntervalFromScaled (90428293997/51394944000:ℚ) (32942770011924,33129429227553)⟩,⟨powerIntervalFromScaled (1439992854701574169/1000000000000000000:ℚ) (17102461023437,17116407979143), powerIntervalFromScaled (772535155390586743/500000000000000000:ℚ) (18970325347778,18988785115723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28055631215078,28193134417718), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28582075677243,28724689746671)⟩,⟨powerIntervalFromScaled (1008024460915674169/1000000000000000000:ℚ) (10118319028662,10118499818125), powerIntervalFromScaled (552298181346486743/500000000000000000:ℚ) (11576643768341,11579218597152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (31852259701077,32027629725276), powerIntervalFromScaled (59856406439/34263296000:ℚ) (32449945263684,32631480897053)⟩,⟨powerIntervalFromScaled (1387687309515574169/1000000000000000000:ℚ) (16196094562001,16207961701532), powerIntervalFromScaled (747637738865586743/500000000000000000:ℚ) (18077437828176,18093703619364)⟩⟩])

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547)⟩ ![
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (32942770011924,33129429227553), powerIntervalFromScaled (3575290229/2015488000:ℚ) (33515414114904,33708071056229)⟩,⟨powerIntervalFromScaled (1468156727531603357/1000000000000000000:ℚ) (17597000855427,17612113716270), powerIntervalFromScaled (196864999326218121/125000000000000000:ℚ) (19512142425443,19531964931390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28582075677243,28724689746671), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29113671111817,29261493140964)⟩,⟨powerIntervalFromScaled (1032087294063503357/1000000000000000000:ℚ) (10475781859376,10476521533272), powerIntervalFromScaled (141282775385405621/125000000000000000:ℚ) (11974674998576,11977953401960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (32449945263684,32631480897053), powerIntervalFromScaled (72457755163/41115955200:ℚ) (33053478854076,33241293913688)⟩,⟨powerIntervalFromScaled (1418874252707603357/1000000000000000000:ℚ) (16734608730737,16747702541995), powerIntervalFromScaled (191030285044455621/125000000000000000:ℚ) (18667034449854,18684741648620)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547), powerIntervalFromScaled (103/128:ℚ) (6308553358436,6322276830604)⟩ ![
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (33515414114904,33708071056229), powerIntervalFromScaled (366162817043/205579776000:ℚ) (33803683591821,33999377574817)⟩,⟨powerIntervalFromScaled (377723643895004381/250000000000000000:ℚ) (18356022359214,18372965623996), powerIntervalFromScaled (1575401522775297457/1000000000000000000:ℚ) (19520922904332,19540767684686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29113671111817,29261493140964), powerIntervalFromScaled (22841490749/13705318400:ℚ) (29381401992442,29531864583989)⟩,⟨powerIntervalFromScaled (267680068817829381/250000000000000000:ℚ) (11057938044808,11059627359070), powerIntervalFromScaled (1128650223692497457/1000000000000000000:ℚ) (11949549389138,11952782777117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (33053478854076,33241293913688), powerIntervalFromScaled (242575962937/137053184000:ℚ) (33357440417953,33548438069325)⟩,⟨powerIntervalFromScaled (366175262374304381/250000000000000000:ℚ) (17536078458185,17551046536005), powerIntervalFromScaled (1530307572226097457/1000000000000000000:ℚ) (18704172718611,18721971669477)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6308553358436,6322276830604), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (33803683591821,33999377574817), powerIntervalFromScaled (45955753841/25697472000:ℚ) (34093252126224,34292008690364)⟩,⟨powerIntervalFromScaled (305007512990137607/200000000000000000:ℚ) (18609453822013,18627018987262), powerIntervalFromScaled (397525403839732679/250000000000000000:ℚ) (19789581681287,19810110892515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (29381401992442,29531864583989), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29650422469797,29803550103731)⟩,⟨powerIntervalFromScaled (216561881002557607/200000000000000000:ℚ) (11242169827725,11244169503429), powerIntervalFromScaled (285313939173907679/250000000000000000:ℚ) (12146479601741,12150067953816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (242575962937/137053184000:ℚ) (33357440417953,33548438069325), powerIntervalFromScaled (91359778249/51394944000:ℚ) (33662866093245,33857075026788)⟩,⟨powerIntervalFromScaled (296082649512777607/200000000000000000:ℚ) (17813624146429,17829254409431), powerIntervalFromScaled (386652062250332679/250000000000000000:ℚ) (18998121589528,19016650700698)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (105/128:ℚ) (6571071281954,6584099495404)⟩ ![
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (34093252126224,34292008690364), powerIntervalFromScaled (123043081471/68526592000:ℚ) (34384120295905,34585965045593)⟩,⟨powerIntervalFromScaled (384788224156296581/250000000000000000:ℚ) (18863497493993,18881691336750), powerIntervalFromScaled (1604775011557164279/1000000000000000000:ℚ) (20058923481950,20080144439829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29650422469797,29803550103731), powerIntervalFromScaled (69117757721/41115955200:ℚ) (29920733156797,30076550381533)⟩,⟨powerIntervalFromScaled (273717482745621581/250000000000000000:ℚ) (11426935057370,11429250607145), powerIntervalFromScaled (1153833545151164279/1000000000000000000:ℚ) (12344001696016,12347950959860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (33662866093245,33857075026788), powerIntervalFromScaled (734028563173/411159552000:ℚ) (33969756575811,34167205560087)⟩,⟨powerIntervalFromScaled (374028573331821581/250000000000000000:ℚ) (18092364340561,18108666265812), powerIntervalFromScaled (1562899063006564279/1000000000000000000:ℚ) (19293356311135,19312625748194)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6571071281954,6584099495404), powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928)⟩ ![
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (34384120295905,34585965045593), powerIntervalFromScaled (185306229049/102789888000:ℚ) (34676288676583,34881247280946)⟩,⟨powerIntervalFromScaled (194155057804446671/125000000000000000:ℚ) (19118139552030,19136968781607), powerIntervalFromScaled (809710795349964687/500000000000000000:ℚ) (20328934043670,20350853994244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (29920733156797,30076550381533), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30192334664011,30350866096157)⟩,⟨powerIntervalFromScaled (138362718565596671/125000000000000000:ℚ) (11612219599748,11614856476633), powerIntervalFromScaled (583191736110514687/500000000000000000:ℚ) (12542101151158,12546417212867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (33969756575811,34167205560087), powerIntervalFromScaled (122863150059/68526592000:ℚ) (34278112558846,34478830440302)⟩,⟨powerIntervalFromScaled (188975511303271671/125000000000000000:ℚ) (18372286629740,18389269646520), powerIntervalFromScaled (789589953317764687/500000000000000000:ℚ) (19589864190628,19609884070720)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928), powerIntervalFromScaled (107/128:ℚ) (6839249904550,6851516926202)⟩ ![
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (34676288676583,34881247280946), powerIntervalFromScaled (372095671783/205579776000:ℚ) (34969757841921,35177856034606)⟩,⟨powerIntervalFromScaled (783650077703713331/500000000000000000:ℚ) (19373366311137,19392837569321), powerIntervalFromScaled (1634041233447694967/1000000000000000000:ℚ) (20599599241760,20622225361524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30192334664011,30350866096157), powerIntervalFromScaled (13942208639/8223191040:ℚ) (30465227599680,30626497923808)⟩,⟨powerIntervalFromScaled (559452377075113331/500000000000000000:ℚ) (11798009495647,11800973093261), powerIntervalFromScaled (1178905422367894967/1000000000000000000:ℚ) (12740763619306,12745452303557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (34278112558846,34478830440302), powerIntervalFromScaled (148065847507/82231910400:ℚ) (34587934732900,34791950435606)⟩,⟨powerIntervalFromScaled (763741271816863331/500000000000000000:ℚ) (18653378747493,18671052237388), powerIntervalFromScaled (1595450673547694967/1000000000000000000:ℚ) (19887632678545,19908413070458)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6839249904550,6851516926202), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (34969757841921,35177856034606), powerIntervalFromScaled (31131573789/17131648000:ℚ) (35264528363544,35475791942514)⟩,⟨powerIntervalFromScaled (1581331869736505501/1000000000000000000:ℚ) (19629164221617,19649284082872), powerIntervalFromScaled (32972676435304021/20000000000000000:ℚ) (20870905086687,20894244482770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (30465227599680,30626497923808), powerIntervalFromScaled (17501921483/10278988800:ℚ) (30739412569736,30903446538151)⟩,⟨powerIntervalFromScaled (1130878845512405501/1000000000000000000:ℚ) (11984290956194,11987586608903), powerIntervalFromScaled (23827985626578021/20000000000000000:ℚ) (12939974921220,12945041991426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (34587934732900,34791950435606), powerIntervalFromScaled (185869893679/102789888000:ℚ) (34899223785904,35106566311290)⟩,⟨powerIntervalFromScaled (1543149558834405501/1000000000000000000:ℚ) (18935628568191,18954001865194), powerIntervalFromScaled (32234225172856021/20000000000000000:ℚ) (20186649365334,20208200289570)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (109/128:ℚ) (7113102058473,7124540747794)⟩ ![
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (35264528363544,35475791942514), powerIntervalFromScaled (375062099153/205579776000:ℚ) (35560600811051,35775055638381)⟩,⟨powerIntervalFromScaled (797667750383209207/500000000000000000:ℚ) (19885519866317,19906294837990), powerIntervalFromScaled (332639847779254139/200000000000000000:ℚ) (21142837721364,21166897431718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (30739412569736,30903446538151), powerIntervalFromScaled (23434776223/13705318400:ℚ) (31014890177820,31181712610334)⟩,⟨powerIntervalFromScaled (571411960692809207/500000000000000000:ℚ) (12171050358582,12174683341674), powerIntervalFromScaled (240772987218314139/200000000000000000:ℚ) (13139721042149,13145172200614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (34899223785904,35106566311290), powerIntervalFromScaled (248876637299/137053184000:ℚ) (35211980403185,35422678829783)⟩,⟨powerIntervalFromScaled (779402521501209207/500000000000000000:ℚ) (19219024103673,19238106494276), powerIntervalFromScaled (325592311607294139/200000000000000000:ℚ) (20486901978030,20509233406890)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7113102058473,7124540747794), powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253)⟩ ![
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (35560600811051,35775055638381), powerIntervalFromScaled (188272656419/102789888000:ℚ) (35857975752034,36075647753710)⟩,⟨powerIntervalFromScaled (1609310944966254443/1000000000000000000:ℚ) (20142419957960,20163856480481), powerIntervalFromScaled (1677737369339058263/1000000000000000000:ℚ) (21415383418522,21440170412104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (31014890177820,31181712610334), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31291661025302,31461296809007)⟩,⟨powerIntervalFromScaled (1154739881643154443/1000000000000000000:ℚ) (12358274241966,12362249771824), powerIntervalFromScaled (1216302274868758263/1000000000000000000:ℚ) (13339988127825,13345829015909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (35211980403185,35422678829783), powerIntervalFromScaled (22052360267/12092928000:ℚ) (35526205267495,35740288750676)⟩,⟨powerIntervalFromScaled (1574448904179654443/1000000000000000000:ℚ) (19503553499962,19523354223259), powerIntervalFromScaled (1644201469035658263/1000000000000000000:ℚ) (20788378377047,20811500234710)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253), powerIntervalFromScaled (111/128:ℚ) (7392640366588,7403182393155)⟩ ![
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (35857975752034,36075647753710), powerIntervalFromScaled (126009508841/68526592000:ℚ) (36156653752089,36377568917809)⟩,⟨powerIntervalFromScaled (324651619981940761/200000000000000000:ℚ) (20399851336571,20421955783660), powerIntervalFromScaled (1692248098821976379/1000000000000000000:ℚ) (21688528578163,21714049755124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31291661025302,31461296809007), powerIntervalFromScaled (70897614143/41115955200:ℚ) (31569725711298,31742199800342)⟩,⟨powerIntervalFromScaled (233325325447300761/200000000000000000:ℚ) (12545949303519,12550272537800), powerIntervalFromScaled (1228711187075276379/1000000000000000000:ℚ) (13540762480632,13546998678911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (35526205267495,35740288750676), powerIntervalFromScaled (752930586259/411159552000:ℚ) (35841899059024,36059396830746)⟩,⟨powerIntervalFromScaled (318016210291160761/200000000000000000:ℚ) (19789205034130,19809733281912), powerIntervalFromScaled (1660430890115676379/1000000000000000000:ℚ) (21091066553092,21114988715695)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7392640366588,7403182393155), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (36156653752089,36377568917809), powerIntervalFromScaled (23719483763/12848736000:ℚ) (36456635374833,36680819757809)⟩,⟨powerIntervalFromScaled (818588432126689277/500000000000000000:ℚ) (20657800966967,20680579645836), powerIntervalFromScaled (426682828570284457/250000000000000000:ℚ) (21962259725110,21988521916983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (31569725711298,31742199800342), powerIntervalFromScaled (296642737/171316480:ℚ) (31849084832685,32024422248052)⟩,⟨powerIntervalFromScaled (589242030087139277/500000000000000000:ℚ) (12734062394630,12738738432443), powerIntervalFromScaled (310272890826359457/250000000000000000:ℚ) (13742030555922,13748667584351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (35841899059024,36059396830746), powerIntervalFromScaled (3150337181/1713164800:ℚ) (36159062455423,36380003823977)⟩,⟨powerIntervalFromScaled (802850697473439277/500000000000000000:ℚ) (20075967111232,20097232028091), powerIntervalFromScaled (419162430224484457/250000000000000000:ℚ) (21394954624185,21419686919910)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (113/128:ℚ) (7677877249538,7687453110039)⟩ ![
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (36456635374833,36680819757809), powerIntervalFromScaled (380994953893/205579776000:ℚ) (36757921181918,36985400898680)⟩,⟨powerIntervalFromScaled (1651067137717312009/1000000000000000000:ℚ) (20916255936349,20939715087908), powerIntervalFromScaled (172118690383658253/100000000000000000:ℚ) (22236563506600,22263573476484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (31849084832685,32024422248052), powerIntervalFromScaled (71490899617/41115955200:ℚ) (32129738984124,32307964813411)⟩,⟨powerIntervalFromScaled (1190312083502512009/1000000000000000000:ℚ) (12922600517257,12927634399339), powerIntervalFromScaled (125344329530968253/100000000000000000:ℚ) (13943778958438,13950822276523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (36159062455423,36380003823977), powerIntervalFromScaled (759231260621/411159552000:ℚ) (36477696131825,36702110481581)⟩,⟨powerIntervalFromScaled (1621309845776312009/1000000000000000000:ℚ) (20363828261379,20385838944804), powerIntervalFromScaled (169285786212668253/100000000000000000:ℚ) (21700030832756,21725583041909)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7677877249538,7687453110039), powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125)⟩ ![
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (36757921181918,36985400898680), powerIntervalFromScaled (63746361263/34263296000:ℚ) (37060511733047,37291312963243)⟩,⟨powerIntervalFromScaled (13319430568518559/8000000000000000:ℚ) (21175203451950,21199349251010), powerIntervalFromScaled (867807378385574639/500000000000000000:ℚ) (22511426689983,22539191132736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (32129738984124,32307964813411), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32411688758076,32592828155272)⟩,⟨powerIntervalFromScaled (9616884810283359/8000000000000000:ℚ) (13111550820409,13116947529309), powerIntervalFromScaled (632883137987024639/500000000000000000:ℚ) (14145994438911,14153449445871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (36477696131825,36702110481581), powerIntervalFromScaled (381190798901/205579776000:ℚ) (36797800760864,37025717552021)⟩,⟨powerIntervalFromScaled (13095250528444159/8000000000000000:ℚ) (20652777136896,20675542637379), powerIntervalFromScaled (854527607824474639/500000000000000000:ℚ) (22006283542881,22032665397980)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125), powerIntervalFromScaled (115/128:ℚ) (7968824932546,7977363967235)⟩ ![
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (37060511733047,37291312963243), powerIntervalFromScaled (383961381263/205579776000:ℚ) (37364407585987,37598556572194)⟩,⟨powerIntervalFromScaled (335752363216715257/200000000000000000:ℚ) (21434630838765,21459469394246), powerIntervalFromScaled (1750014763508630403/1000000000000000000:ℚ) (22786836160473,22815361702897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32411688758076,32592828155272), powerIntervalFromScaled (24028061697/13705318400:ℚ) (32694934744814,32879012930087)⟩,⟨powerIntervalFromScaled (242775903717295257/200000000000000000:ℚ) (13300900596761,13306665057022), powerIntervalFromScaled (1278060399297930403/1000000000000000000:ℚ) (14348663890741,14356535925679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (36797800760864,37025717552021), powerIntervalFromScaled (255177311661/137053184000:ℚ) (37119377012695,37350825781032)⟩,⟨powerIntervalFromScaled (330498143773055257/200000000000000000:ℚ) (20942802509579,20966331830712), powerIntervalFromScaled (1725241684392430403/1000000000000000000:ℚ) (22313701237566,22340922423426)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7968824932546,7977363967235), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (37364407585987,37598556572194), powerIntervalFromScaled (96361148737/51394944000:ℚ) (37669609296581,37907132344111)⟩,⟨powerIntervalFromScaled (84628301278330769/50000000000000000:ℚ) (21694525537344,21720062892478), powerIntervalFromScaled (882193407796410063/500000000000000000:ℚ) (23062778918967,23092072120001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (32694934744814,32879012930087), powerIntervalFromScaled (18095206957/10278988800:ℚ) (32979477532449,33166519791927)⟩,⟨powerIntervalFromScaled (61280937072465769/50000000000000000:ℚ) (13490637279379,13496774357723), powerIntervalFromScaled (645162780187210063/500000000000000000:ℚ) (14551774346827,14560068688899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (37119377012695,37350825781032), powerIntervalFromScaled (192170568041/102789888000:ℚ) (37442425555011,37677435911641)⟩,⟨powerIntervalFromScaled (83403148411870769/50000000000000000:ℚ) (21233893268038,21258195366617), powerIntervalFromScaled (870708586172910063/500000000000000000:ℚ) (22622272516157,22650342669973)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (117/128:ℚ) (8265495451865,8272925860511)⟩ ![
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (37669609296581,37907132344111), powerIntervalFromScaled (128975936211/68526592000:ℚ) (37976117418767,38217040895473)⟩,⟨powerIntervalFromScaled (1706341353294135041/1000000000000000000:ℚ) (21954875101650,21981117234184), powerIntervalFromScaled (444682701416884343/250000000000000000:ℚ) (23339242079943,23369309430848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (32979477532449,33166519791927), powerIntervalFromScaled (14535494113/8223191040:ℚ) (33265317706937,33455349392495)⟩,⟨powerIntervalFromScaled (1237328176880935041/1000000000000000000:ℚ) (13680748438591,13687262944101), powerIntervalFromScaled (325640413842434343/250000000000000000:ℚ) (14755312976486,14764034845077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (37442425555011,37677435911641), powerIntervalFromScaled (154366521869/82231910400:ℚ) (37766947053066,38005548684192)⟩,⟨powerIntervalFromScaled (1683622979137135041/1000000000000000000:ℚ) (21526038415133,21551122201260), powerIntervalFromScaled (439395396134859343/250000000000000000:ℚ) (22931986091821,22960914803259)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8265495451865,8272925860511), powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692)⟩ ![
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (37976117418767,38217040895473), powerIntervalFromScaled (194205511159/102789888000:ℚ) (38283932504587,38528282840677)⟩,⟨powerIntervalFromScaled (430021926003971963/250000000000000000:ℚ) (22215667196988,22242620019393), powerIntervalFromScaled (358609325491267163/200000000000000000:ℚ) (23616212869398,23647060793948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (33265317706937,33455349392495), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33552455852104,33745502381150)⟩,⟨powerIntervalFromScaled (312251933208221963/250000000000000000:ℚ) (13871221778930,13878118463238), powerIntervalFromScaled (262953716300727163/200000000000000000:ℚ) (14959267082494,14968421637386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (37766947053066,38005548684192), powerIntervalFromScaled (129163824421/68526592000:ℚ) (38092942169691,38335164836361)⟩,⟨powerIntervalFromScaled (424792666861446963/250000000000000000:ℚ) (21819227065494,21845101402682), powerIntervalFromScaled (354746965404947163/200000000000000000:ℚ) (23242830789088,23272627600370)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692), powerIntervalFromScaled (119/128:ℚ) (8567900660916,8574149518260)⟩ ![
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (38283932504587,38528282840677), powerIntervalFromScaled (22934955059/12092928000:ℚ) (38593055104205,38840858792048)⟩,⟨powerIntervalFromScaled (86690249171701903/50000000000000000:ℚ) (22476889597995,22504558957667), powerIntervalFromScaled (451833543935857749/250000000000000000:ℚ) (23893678622860,23925313477536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33552455852104,33745502381150), powerIntervalFromScaled (73270756039/41115955200:ℚ) (33840892549659,34036979404924)⟩,⟨powerIntervalFromScaled (63032865909286903/50000000000000000:ℚ) (14062045136233,14069328693703), powerIntervalFromScaled (331736559257757749/250000000000000000:ℚ) (15163624098235,15173216439785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (38092942169691,38335164836361), powerIntervalFromScaled (778133283707/411159552000:ℚ) (38420411565314,38666285103179)⟩,⟨powerIntervalFromScaled (85735297497221903/50000000000000000:ℚ) (22113448443125,22140122148398), powerIntervalFromScaled (447469201714132749/250000000000000000:ℚ) (23554795541511,23585469947502)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8567900660916,8574149518260), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (38593055104205,38840858792048), powerIntervalFromScaled (16307393737/8565824000:ℚ) (38903485765917,39154769359858)⟩,⟨powerIntervalFromScaled (1747493098186016383/1000000000000000000:ℚ) (22738530186677,22766921866146), powerIntervalFromScaled (455398336588740899/250000000000000000:ℚ) (24171626783464,24204054857637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (33840892549659,34036979404924), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34130628379207,34329781108536)⟩,⟨powerIntervalFromScaled (1272276842731416383/1000000000000000000:ℚ) (14253206474791,14260881542712), powerIntervalFromScaled (334773630305690899/250000000000000000:ℚ) (15368371584925,15378406754238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (38420411565314,38666285103179), powerIntervalFromScaled (97660452611/51394944000:ℚ) (38749355897978,38998910217055)⟩,⟨powerIntervalFromScaled (1730228744296916383/1000000000000000000:ℚ) (22408691879070,22436173723069), powerIntervalFromScaled (451501858018665899/250000000000000000:ℚ) (23867869389373,23899430837672)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (121/128:ℚ) (8876052236115,8881045506863)⟩ ![
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (38903485765917,39154769359858), powerIntervalFromScaled (392860663373/205579776000:ℚ) (39215225036165,39470015152341)⟩,⟨powerIntervalFromScaled (1761151955828266353/1000000000000000000:ℚ) (23000576950516,23029696667646), powerIntervalFromScaled (1835824036140764861/1000000000000000000:ℚ) (24450044900065,24483272416194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34130628379207,34329781108536), powerIntervalFromScaled (24621347171/13705318400:ℚ) (34421663918273,34623908134412)⟩,⟨powerIntervalFromScaled (1283866217157266353/1000000000000000000:ℚ) (14444693884631,14452765043400), powerIntervalFromScaled (1351213334347864861/1000000000000000000:ℚ) (15573497228954,15583980208059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (38749355897978,38998910217055), powerIntervalFromScaled (261477986023/137053184000:ℚ) (39079775823357,39333040907790)⟩,⟨powerIntervalFromScaled (1745738969034366353/1000000000000000000:ℚ) (22704946809171,22733245516256), powerIntervalFromScaled (1822126611685664861/1000000000000000000:ℚ) (24182041477467,24214499368495)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8876052236115,8881045506863), powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193)⟩ ![
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (39215225036165,39470015152341), powerIntervalFromScaled (197171938529/102789888000:ℚ) (39528273459553,39786596775704)⟩,⟨powerIntervalFromScaled (1774781464819939583/1000000000000000000:ℚ) (23263017980616,23292871388816), powerIntervalFromScaled (370005228591189513/200000000000000000:ℚ) (24728920625413,24762953739230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (34421663918273,34623908134412), powerIntervalFromScaled (1483213685/822319104:ℚ) (34713999742309,34919361122706)⟩,⟨powerIntervalFromScaled (1295425353030739583/1000000000000000000:ℚ) (14636495578883,14644967352198), powerIntervalFromScaled (272660515531229513/200000000000000000:ℚ) (15778988839305,15789924551335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (39079775823357,39333040907790), powerIntervalFromScaled (3150337181/1644638208:ℚ) (39411671994780,39668677902602)⟩,⟨powerIntervalFromScaled (1761236543539139583/1000000000000000000:ℚ) (23002202771877,23031327020234), powerIntervalFromScaled (367646851129149513/200000000000000000:ℚ) (24497301052957,24530664740044)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193), powerIntervalFromScaled (123/128:ℚ) (9189961682432,9193624235803)⟩ ![
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (39528273459553,39786596775704), powerIntervalFromScaled (131942363581/68526592000:ℚ) (39842631578857,40104514834144)⟩,⟨powerIntervalFromScaled (1788381534508031493/1000000000000000000:ℚ) (23525841469931,23556434158353), powerIntervalFromScaled (932099782822055947/500000000000000000:ℚ) (25008241714389,25043086515092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (34713999742309,34919361122706), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35007636424716,35216140711310)⟩,⟨powerIntervalFromScaled (1306954162783631493/1000000000000000000:ℚ) (14828599891228,14837476746274), powerIntervalFromScaled (687681076680355947/500000000000000000:ℚ) (15984834345063,15996227654428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (39411671994780,39668677902602), powerIntervalFromScaled (790734632431/411159552000:ℚ) (39745045063241,40005821926143)⟩,⟨powerIntervalFromScaled (1776721388030731493/1000000000000000000:ℚ) (23300449406156,23330407827896), powerIntervalFromScaled (927165137422005947/500000000000000000:ℚ) (24813637463299,24847916252778)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9189961682432,9193624235803), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (39842631578857,40104514834144), powerIntervalFromScaled (99327576107/51394944000:ℚ) (40158299935038,40423769929861)⟩,⟨powerIntervalFromScaled (900976037555620211/500000000000000000:ℚ) (23789035711500,23820373205250), powerIntervalFromScaled (58698256375622681/31250000000000000:ℚ) (25287996022271,25323658532715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35007636424716,35216140711310), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35302574536857,35514247535875)⟩,⟨powerIntervalFromScaled (659226279848570211/500000000000000000:ℚ) (15020995273434,15030281621076), powerIntervalFromScaled (43355998894416431/31250000000000000:ℚ) (16191021793000,16202877505567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (39745045063241,40005821926143), powerIntervalFromScaled (66157080801/34263296000:ℚ) (40079895677423,40344473700518)⟩,⟨powerIntervalFromScaled (896096711774820211/500000000000000000:ℚ) (23599676449417,23630477630686), powerIntervalFromScaled (29225227829462903/15625000000000000:ℚ) (25131040154217,25166243305511)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (125/128:ℚ) (9509640338676,9511895962529)⟩ ![
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (40158299935038,40423769929861), powerIntervalFromScaled (398793518113/205579776000:ℚ) (40475279067259,40744362663073)⟩,⟨powerIntervalFromScaled (1815492997705367199/1000000000000000000:ℚ) (24052589096766,24084676857101), powerIntervalFromScaled (1892459958852807459/1000000000000000000:ℚ) (25568171503066,25604657679953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35302574536857,35514247535875), powerIntervalFromScaled (75050612461/41115955200:ℚ) (35598814648071,35813682229829)⟩,⟨powerIntervalFromScaled (1329920457887267199/1000000000000000000:ℚ) (15213670292981,15223370487952), powerIntervalFromScaled (1399391915528407459/1000000000000000000:ℚ) (16397539345250,16409862208527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (40079895677423,40344473700518), powerIntervalFromScaled (797035306793/411159552000:ℚ) (40416224483714,40684633945306)⟩,⟨powerIntervalFromScaled (1807652571943867199/1000000000000000000:ℚ) (23899873735545,23931526216624), powerIntervalFromScaled (1886487087076107459/1000000000000000000:ℚ) (25449498667761,25485635393475)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9509640338676,9511895962529), powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088)⟩ ![
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (40475279067259,40744362663073), powerIntervalFromScaled (66712788633/34263296000:ℚ) (40793569512891,41066293632030)⟩,⟨powerIntervalFromScaled (57156381694055979/31250000000000000:ℚ) (24316490113939,24349333538480), powerIntervalFromScaled (476636682962711539/250000000000000000:ℚ) (25848756207880,25886071941951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (35598814648071,35813682229829), powerIntervalFromScaled (37673627599/20557977600:ℚ) (35896357325693,36114445424391)⟩,⟨powerIntervalFromScaled (41917430384093479/31250000000000000:ℚ) (15406613630759,15416731971852), powerIntervalFromScaled (352840477771736539/250000000000000000:ℚ) (16604375277052,16617169980361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (40416224483714,40684633945306), powerIntervalFromScaled (400092821987/205579776000:ℚ) (40754032126219,41026303377576)⟩,⟨powerIntervalFromScaled (28485918060238927/15625000000000000:ℚ) (24201031192987,24233543468399), powerIntervalFromScaled (475636926601361539/250000000000000000:ℚ) (25769002640402,25806082106411)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088), powerIntervalFromScaled (127/128:ℚ) (9835099382543,9835870797095)⟩ ![
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (40793569512891,41066293632030), powerIntervalFromScaled (401759945483/205579776000:ℚ) (41113171807531,41389563433025)⟩,⟨powerIntervalFromScaled (368497127474298789/200000000000000000:ℚ) (24580727346370,24614331769299), powerIntervalFromScaled (1920604425644310241/1000000000000000000:ℚ) (26129738283319,26167889399545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (35896357325693,36114445424391), powerIntervalFromScaled (296642737/161239040:ℚ) (36195203135063,36416537748588)⟩,⟨powerIntervalFromScaled (270552883730338789/200000000000000000:ℚ) (15599814078829,15610354809093), powerIntervalFromScaled (1423301857200610241/1000000000000000000:ℚ) (16811517974555,16824789149216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (40754032126219,41026303377576), powerIntervalFromScaled (3150337181/1612390400:ℚ) (41093319246786,41369482711909)⟩,⟨powerIntervalFromScaled (367706379740858789/200000000000000000:ℚ) (24503138842850,24536519361462), powerIntervalFromScaled (1918596353532710241/1000000000000000000:ℚ) (26089541801188,26127573126732)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9835099382543,9835870797095), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (41113171807531,41389563433025), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41434086485013,41714172660412)⟩,⟨powerIntervalFromScaled (927968590376437231/500000000000000000:ℚ) (24845289471017,24879660163283), powerIntervalFromScaled (1934632943771208433/1000000000000000000:ℚ) (26411105969965,26450098227738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (36195203135063,36416537748588), powerIntervalFromScaled (296642737/160609200:ℚ) (36495352639545,36719959829271)⟩,⟨powerIntervalFromScaled (682070156753037231/500000000000000000:ℚ) (15793260538280,15804227845203), powerIntervalFromScaled (1435211660657108433/1000000000000000000:ℚ) (17018955932713,17032708152225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (41093319246786,41369482711909), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41434086485013,41714172660412)⟩,⟨powerIntervalFromScaled (926975962339187231/500000000000000000:ℚ) (24806186797129,24840443962260), powerIntervalFromScaled (1934632943771208433/1000000000000000000:ℚ) (26411105969965,26450098227738)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB1T1Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB1T1Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB1T1Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB1T1Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB1T1Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB1T1Pack4Fast.wy smallRowParametersB1T1Pack4Fast.wz smallRowParametersB1T1Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB1T2Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(311/100:ℚ), (78/25:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(5320470273129/8000000000000:ℚ),(4363102273129/8000000000000:ℚ),(37039/200000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (101094864829,103309616917), powerIntervalFromScaled (559686231/4282912000:ℚ) (133769036811,136519140471)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525219760867343423/1000000000000000000:ℚ) (3870804831860,3876381053012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (447045188522,453646633006)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (514888799175643423/1000000000000000000:ℚ) (3759107495476,3764689996153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (101094864829,103309616917), powerIntervalFromScaled (232871063/1606092000:ℚ) (166744541672,169995793603)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (525219760867343423/1000000000000000000:ℚ) (3870804831860,3876381053012)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (133769036811,136519140471), powerIntervalFromScaled (6508454567/25697472000:ℚ) (544008203987,551530551069)⟩,⟨powerIntervalFromScaled (457970286639137463/1000000000000000000:ℚ) (3162981751658,3168508647769), powerIntervalFromScaled (174491541731672319/250000000000000000:ℚ) (5886026660581,5890760130488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (447045188522,453646633006), powerIntervalFromScaled (296642737/856582400:ℚ) (1056002373173,1067260038651)⟩,⟨powerIntervalFromScaled (406397337880937463/1000000000000000000:ℚ) (2652280826816,2657625059951), powerIntervalFromScaled (166659637938897319/250000000000000000:ℚ) (5500804014228,5505792897899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (166744541672,169995793603), powerIntervalFromScaled (882523/3212184:ℚ) (646431201316,654836764772)⟩,⟨powerIntervalFromScaled (447639665268837463/1000000000000000000:ℚ) (3058382936597,3063883330458), powerIntervalFromScaled (173667154110147319/250000000000000000:ℚ) (5845084538516,5849847014392)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (6508454567/25697472000:ℚ) (544008203987,551530551069), powerIntervalFromScaled (1077816421/3426329600:ℚ) (861305448726,871324725312)⟩,⟨powerIntervalFromScaled (622249146561892207/1000000000000000000:ℚ) (4969549982764,4974823340248), powerIntervalFromScaled (740285152136431363/1000000000000000000:ℚ) (6419524323383,6423841428113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1056002373173,1067260038651), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1464171969050,1477501650132)⟩,⟨powerIntervalFromScaled (561631454079892207/1000000000000000000:ℚ) (4272755291466,4278269426792), powerIntervalFromScaled (689085735217831363/1000000000000000000:ℚ) (5775977801066,5780788248873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (646431201316,654836764772), powerIntervalFromScaled (1090913437/3212184000:ℚ) (1013207832216,1024209122014)⟩,⟨powerIntervalFromScaled (606960706891692207/1000000000000000000:ℚ) (4790634940961,4795985154209), powerIntervalFromScaled (730042852403531363/1000000000000000000:ℚ) (6289042645979,6293468015453)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (1077816421/3426329600:ℚ) (861305448726,871324725312), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1256228638428,1268581477074)⟩,⟨powerIntervalFromScaled (665906316518311731/1000000000000000000:ℚ) (5491900709695,5496895023717), powerIntervalFromScaled (782137852194242591/1000000000000000000:ℚ) (6961561617189,6965386830896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1464171969050,1477501650132), powerIntervalFromScaled (296642737/642436800:ℚ) (1943278365972,1958353022934)⟩,⟨powerIntervalFromScaled (596929161932311731/1000000000000000000:ℚ) (4674391344711,4679786085832), powerIntervalFromScaled (721851200161842591/1000000000000000000:ℚ) (6185307234868,6189815753456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (1013207832216,1024209122014), powerIntervalFromScaled (649651937/1606092000:ℚ) (1467742520341,1481087691218)⟩,⟨powerIntervalFromScaled (644655695103911731/1000000000000000000:ℚ) (5235544597979,5240685741221), powerIntervalFromScaled (766947613845242591/1000000000000000000:ℚ) (6763200904238,6767213821806)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB1T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1256228638428,1268581477074), powerIntervalFromScaled (13928501391/34263296000:ℚ) (1483336003316,1496748341014)⟩,⟨powerIntervalFromScaled (716789143020190937/1000000000000000000:ℚ) (6121481564012,6126039934638), powerIntervalFromScaled (775818877955812659/1000000000000000000:ℚ) (6878821819104,6882726382820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1943278365972,1958353022934), powerIntervalFromScaled (296642737/604646400:ℚ) (2209796930052,2225589395979)⟩,⟨powerIntervalFromScaled (643905037523690937/1000000000000000000:ℚ) (5226561337943,5231707286629), powerIntervalFromScaled (707113905201412659/1000000000000000000:ℚ) (6000083980936,6004734378691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1467742520341,1481087691218), powerIntervalFromScaled (561399637/1284873600:ℚ) (1728513794661,1742885001730)⟩,⟨powerIntervalFromScaled (692175476948590937/1000000000000000000:ℚ) (5814190983455,5818975058697), powerIntervalFromScaled (754667489764512659/1000000000000000000:ℚ) (6604195585026,6608352611337)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (13928501391/34263296000:ℚ) (1483336003316,1496748341014), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1730462003139,1744840136738)⟩,⟨powerIntervalFromScaled (181309241668057683/250000000000000000:ℚ) (6228115790296,6232590312712), powerIntervalFromScaled (783894006924329217/1000000000000000000:ℚ) (6984612894763,6988415735428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2209796930052,2225589395979), powerIntervalFromScaled (889928211/1713164800:ℚ) (2494470449019,2510861774850)⟩,⟨powerIntervalFromScaled (162158700715257683/250000000000000000:ℚ) (5283246066888,5288361302545), powerIntervalFromScaled (711247914250729217/1000000000000000000:ℚ) (6051858722649,6056470322767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1728513794661,1742885001730), powerIntervalFromScaled (1507694311/3212184000:ℚ) (2011904254114,2027179380490)⟩,⟨powerIntervalFromScaled (174250760574257683/250000000000000000:ℚ) (5874059084185,5878801077453), powerIntervalFromScaled (759376227789829217/1000000000000000000:ℚ) (6665021366897,6669123943574)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971)⟩ ![
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1730462003139,1744840136738), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1997782148059,2013016938604)⟩,⟨powerIntervalFromScaled (18232584257703281/25000000000000000:ℚ) (6279655414911,6284088416076), powerIntervalFromScaled (393799745769297671/500000000000000000:ℚ) (7033331376432,7037086553252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2494470449019,2510861774850), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2797423936123,2814283972250)⟩,⟨powerIntervalFromScaled (16229416673588281/25000000000000000:ℚ) (5289752677864,5294864328922), powerIntervalFromScaled (355599323475297671/500000000000000000:ℚ) (6051240852315,6055852919406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (2011904254114,2027179380490), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2318109263751,2334148882913)⟩,⟨powerIntervalFromScaled (17429754396930781/25000000000000000:ℚ) (5876383752121,5881124092639), powerIntervalFromScaled (379727633220547671/500000000000000000:ℚ) (6666043889023,6670145543154)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1997782148059,2013016938604), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2285461419607,2301429112450)⟩,⟨powerIntervalFromScaled (728991270435027301/1000000000000000000:ℚ) (6275694868819,6280131083476), powerIntervalFromScaled (393469380436260959/500000000000000000:ℚ) (7024636334250,7028400055474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2797423936123,2814283972250), powerIntervalFromScaled (296642737/513949440:ℚ) (3118776429869,3135964301109)⟩,⟨powerIntervalFromScaled (645537751569127301/1000000000000000000:ℚ) (5246106669808,5251242133164), powerIntervalFromScaled (353487291033060959/500000000000000000:ℚ) (5998341576989,6002993268678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2318109263751,2334148882913), powerIntervalFromScaled (429021187/803046000:ℚ) (2647312631663,2663960915255)⟩,⟨powerIntervalFromScaled (692738090154527301/1000000000000000000:ℚ) (5821157963558,5825937189485), powerIntervalFromScaled (377453024651660959/500000000000000000:ℚ) (6607272897055,6611427188960)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB1T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2285461419607,2301429112450), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2593655535235,2610218487479)⟩,⟨powerIntervalFromScaled (144861123811692283/200000000000000000:ℚ) (6216330663097,6220814589219), powerIntervalFromScaled (15638355424797429/20000000000000000:ℚ) (6958674563895,6962502571567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3118776429869,3135964301109), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3458641573032,3476006110267)⟩,⟨powerIntervalFromScaled (127545371355932283/200000000000000000:ℚ) (5152814647234,5157999157012), powerIntervalFromScaled (13971725404273429/20000000000000000:ℚ) (5893736072122,5898464031816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2647312631663,2663960915255), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2999687978949,3016773503282)⟩,⟨powerIntervalFromScaled (136730023495632283/200000000000000000:ℚ) (5708948388762,5713804169334), powerIntervalFromScaled (14914653000685429/20000000000000000:ℚ) (6489272761366,6493530339915)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2593655535235,2610218487479), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2922511993969,2939519324641)⟩,⟨powerIntervalFromScaled (35762674277472179/50000000000000000:ℚ) (6102161133649,6106734396422), powerIntervalFromScaled (48284070048501839/62500000000000000:ℚ) (6836080954119,6840025918075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3458641573032,3476006110267), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3817128109873,3834508244233)⟩,⟨powerIntervalFromScaled (31287729679512179/50000000000000000:ℚ) (5010869277693,5016123484722), powerIntervalFromScaled (42877907312270589/62500000000000000:ℚ) (5738468619844,5743304581708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2999687978949,3016773503282), powerIntervalFromScaled (384895037/642436800:ℚ) (3375399875442,3392736343335)⟩,⟨powerIntervalFromScaled (33496589184002179/50000000000000000:ℚ) (5540903948302,5545868103784), powerIntervalFromScaled (45746367275289339/62500000000000000:ℚ) (6313170132010,6317575788814)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2922511993969,2939519324641), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3642765959277,3660159321118)⟩,⟨powerIntervalFromScaled (664774179903823191/1000000000000000000:ℚ) (5478144105016,5483146766506), powerIntervalFromScaled (31030386470885879/40000000000000000:ℚ) (6878047955876,6881953254661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3817128109873,3834508244233), powerIntervalFromScaled (296642737/428291200:ℚ) (4590378375353,4607268677615)⟩,⟨powerIntervalFromScaled (570063244254123191/1000000000000000000:ℚ) (4367639205743,4373130108643), powerIntervalFromScaled (27451922007269879/40000000000000000:ℚ) (5741569988548,5746403854894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3375399875442,3392736343335), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4197451908361,4214675068300)⟩,⟨powerIntervalFromScaled (609322605185623191/1000000000000000000:ℚ) (4818137407326,4823476456088), powerIntervalFromScaled (29218834944993879/40000000000000000:ℚ) (6294478149099,6298899089873)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB1T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB1T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3642765959277,3660159321118), powerIntervalFromScaled (927505853/1070728000:ℚ) (7375500521676,7386098976672)⟩,⟨powerIntervalFromScaled (13142714950764441/40000000000000000:ℚ) (1938819887133,1943650023022), powerIntervalFromScaled (381706702036262769/500000000000000000:ℚ) (6717314718219,6721369810519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4590378375353,4607268677615), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (8870952787164441/40000000000000000:ℚ) (1086213376957,1089876750219), powerIntervalFromScaled (334326081232462769/500000000000000000:ℚ) (5525311557124,5530285380318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4197451908361,4214675068300), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (8870952787164441/40000000000000000:ℚ) (1086213376957,1089876750219), powerIntervalFromScaled (353972404582062769/500000000000000000:ℚ) (6010478816017,6015121478494)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB1T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB1T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB1T2Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7375500521676,7386098976672), powerIntervalFromScaled (14280407417/12848736000:ℚ) (12497041306590,12510250537823)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (18026087055843559/40000000000000000:ℚ) (3088768067435,3094276711201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (296642737/256974720:ℚ) (13537684889700,13557132299063)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13738835576219559/40000000000000000:ℚ) (2069819898369,2074770634601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14255809721890,14279786340417)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13738835576219559/40000000000000000:ℚ) (2069819898369,2074770634601)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (14280407417/12848736000:ℚ) (12497041306590,12510250537823), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19031857441449,19089991335835)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (28865199790101879/40000000000000000:ℚ) (6182513689489,6187024410982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13537684889700,13557132299063), powerIntervalFromScaled (296642737/214145600:ℚ) (19889177800172,19954096850736)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (32321621849705879/40000000000000000:ℚ) (7304031041060,7307512160495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14255809721890,14279786340417), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21663545125060,21743059950900)⟩,⟨powerIntervalFromScaled (36664949310590937/1000000000000000000:ℚ) (76524652832,77092305994), powerIntervalFromScaled (39477474250361879/40000000000000000:ℚ) (9808055320978,9808343638390)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB1T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19031857441449,19089991335835), powerIntervalFromScaled (24291105191/17131648000:ℚ) (20891881747531,20964960104527)⟩,⟨powerIntervalFromScaled (440570208370611731/1000000000000000000:ℚ) (2987458743114,2992938090089), powerIntervalFromScaled (709384407519542591/1000000000000000000:ℚ) (6028502272945,6033131458782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19889177800172,19954096850736), powerIntervalFromScaled (296642737/205579776:ℚ) (21678265377389,21757904277280)⟩,⟨powerIntervalFromScaled (526302244242911731/1000000000000000000:ℚ) (3882569274678,3888144547415), powerIntervalFromScaled (788678824794842591/1000000000000000000:ℚ) (7047542555824,7051283732611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21663545125060,21743059950900), powerIntervalFromScaled (4841941303/3212184000:ℚ) (23770718732854,23868465783600)⟩,⟨powerIntervalFromScaled (703738976731711731/1000000000000000000:ℚ) (5957922235644,5962603727553), powerIntervalFromScaled (999734975426842591/1000000000000000000:ℚ) (9996093958970,9996099882165)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (24291105191/17131648000:ℚ) (20891881747531,20964960104527), powerIntervalFromScaled (38011826377/25697472000:ℚ) (22843349668949,22932957754412)⟩,⟨powerIntervalFromScaled (543189793846192207/1000000000000000000:ℚ) (4067581340609,4073134691306), powerIntervalFromScaled (832601747976331363/1000000000000000000:ℚ) (7633608560419,7636735544047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21678265377389,21757904277280), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23548588158437,23644369688312)⟩,⟨powerIntervalFromScaled (621828156831992207/1000000000000000000:ℚ) (4964595109537,4969870728592), powerIntervalFromScaled (903742941366331363/1000000000000000000:ℚ) (8614163805970,8616113061269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (23770718732854,23868465783600), powerIntervalFromScaled (252516587/160609200:ℚ) (25981015856718,26098847088389)⟩,⟨powerIntervalFromScaled (831073492378492207/1000000000000000000:ℚ) (7612965337825,7616115145661), powerIntervalFromScaled (1149190681374031363/1000000000000000000:ℚ) (12270971100458,12274786358468)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB1T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (22843349668949,22932957754412), powerIntervalFromScaled (15834797987/10278988800:ℚ) (24886688020180,24994458072131)⟩,⟨powerIntervalFromScaled (16128933525369451/25000000000000000:ℚ) (5241550653115,5246688570484), powerIntervalFromScaled (238852219455222319/250000000000000000:ℚ) (9349756535247,9350710034252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23548588158437,23644369688312), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25500497452102,25613883117629)⟩,⟨powerIntervalFromScaled (17892029749089451/25000000000000000:ℚ) (6107540199780,6112109325680), powerIntervalFromScaled (254337845592672319/250000000000000000:ℚ) (10256401806245,10256796243838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (25981015856718,26098847088389), powerIntervalFromScaled (5258722177/3212184000:ℚ) (28294915731081,28434736165931)⟩,⟨powerIntervalFromScaled (23973098994791951/25000000000000000:ℚ) (9400502632147,9401384122924), powerIntervalFromScaled (324859171800222319/250000000000000000:ℚ) (14703245256607,14711857349404)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (24886688020180,24994458072131), powerIntervalFromScaled (9499901003/6046464000:ℚ) (25942937724514,26060415111120)⟩,⟨powerIntervalFromScaled (31967810554029741/40000000000000000:ℚ) (7186490170673,7190092189979), powerIntervalFromScaled (968776809821567147/1000000000000000000:ℚ) (9543214785114,9543891551815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25500497452102,25613883117629), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26507153567045,26629901147549)⟩,⟨powerIntervalFromScaled (34423048281717741/40000000000000000:ℚ) (8014636059941,8017326805937), powerIntervalFromScaled (1025725413464467147/1000000000000000000:ℚ) (10380887206980,10381476679576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (28294915731081,28434736165931), powerIntervalFromScaled (10725834791/6424368000:ℚ) (29490861695191,29642407229132)⟩,⟨powerIntervalFromScaled (45600721397633741/40000000000000000:ℚ) (12127097624458,12130650823920), powerIntervalFromScaled (1326976021622767147/1000000000000000000:ℚ) (15164125011308,15173718431120)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (9499901003/6046464000:ℚ) (25942937724514,26060415111120), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27022308146741,27149917862468)⟩,⟨powerIntervalFromScaled (852037114197437463/1000000000000000000:ℚ) (7897696894651,7900524504871), powerIntervalFromScaled (1027370431488787633/1000000000000000000:ℚ) (10405397976314,10406026119146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26507153567045,26629901147549), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27534332735517,27666821608322)⟩,⟨powerIntervalFromScaled (908458698450537463/1000000000000000000:ℚ) (8680497433954,8682360681750), powerIntervalFromScaled (1079060806074187633/1000000000000000000:ℚ) (11184938888333,11186841655949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (29490861695191,29642407229132), powerIntervalFromScaled (2733556307/1606092000:ℚ) (30712880294201,30876646317526)⟩,⟨powerIntervalFromScaled (1206829511265137463/1000000000000000000:ℚ) (13187368708131,13192912172775), powerIntervalFromScaled (1400043276994587633/1000000000000000000:ℚ) (16408773173670,16421121562315)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB1T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB1T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27022308146741,27149917862468), powerIntervalFromScaled (167798991413/102789888000:ℚ) (28124848475725,28263020978366)⟩,⟨powerIntervalFromScaled (904692154081974169/1000000000000000000:ℚ) (8627502636250,8629434658518), powerIntervalFromScaled (1085810897012243423/1000000000000000000:ℚ) (11288061907445,11290139611732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27534332735517,27666821608322), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28582075677243,28724689746671)⟩,⟨powerIntervalFromScaled (955894612959574169/1000000000000000000:ℚ) (9356763675322,9357707256035), powerIntervalFromScaled (1131977773842743423/1000000000000000000:ℚ) (12001433839647,12004760272770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (30712880294201,30876646317526), powerIntervalFromScaled (2228523133/1284873600:ℚ) (31961026776894,32137514853569)⟩,⟨powerIntervalFromScaled (1273749368827974169/1000000000000000000:ℚ) (14277491088326,14285216173132), powerIntervalFromScaled (1473260284532543423/1000000000000000000:ℚ) (17687098540304,17702426108045)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (167798991413/102789888000:ℚ) (28124848475725,28263020978366), powerIntervalFromScaled (85474664297/51394944000:ℚ) (29250607069621,29399778198313)⟩,⟨powerIntervalFromScaled (191430810668217607/200000000000000000:ℚ) (9374940027777,9375857843646), powerIntervalFromScaled (143011338602268121/125000000000000000:ℚ) (12190910608885,12194579721868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28582075677243,28724689746671), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29650422469797,29803550103731)⟩,⟨powerIntervalFromScaled (200575354698577607/200000000000000000:ℚ) (10042366131954,10042430623217), powerIntervalFromScaled (148058487419993121/125000000000000000:ℚ) (12829333503033,12834189837790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (31961026776894,32137514853569), powerIntervalFromScaled (5675503051/3212184000:ℚ) (33235355462636,33425073237954)⟩,⟨powerIntervalFromScaled (268154376691597607/200000000000000000:ℚ) (15396710972999,15406807763143), powerIntervalFromScaled (193327526597780621/125000000000000000:ℚ) (18998337870502,19016867521471)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB1T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (29250607069621,29399778198313), powerIntervalFromScaled (2321328877/1370531840:ℚ) (30399631485109,30560242381071)⟩,⟨powerIntervalFromScaled (1009416792506505501/1000000000000000000:ℚ) (10138894042154,10139106485422), powerIntervalFromScaled (1202202745104964279/1000000000000000000:ℚ) (13113029937074,13118429502634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29650422469797,29803550103731), powerIntervalFromScaled (17501921483/10278988800:ℚ) (30739412569736,30903446538151)⟩,⟨powerIntervalFromScaled (1049398332524105501/1000000000000000000:ℚ) (10735391888264,10736549127179), powerIntervalFromScaled (1236523160812964279/1000000000000000000:ℚ) (13667651144393,13674139518272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (33235355462636,33425073237954), powerIntervalFromScaled (11559396539/6424368000:ℚ) (34535919773965,34739380885257)⟩,⟨powerIntervalFromScaled (1407891631808005501/1000000000000000000:ℚ) (16544324964252,16556982272783), powerIntervalFromScaled (1620116595523564279/1000000000000000000:ℚ) (20341775231156,20363728561120)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253)⟩ ![
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (30399631485109,30560242381071), powerIntervalFromScaled (351349668731/205579776000:ℚ) (30982883025106,31149380868525)⟩,⟨powerIntervalFromScaled (1093214012372054443/1000000000000000000:ℚ) (11401509530204,11403781341171), powerIntervalFromScaled (240126352382134139/200000000000000000:ℚ) (13087819422506,13093170333018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (30739412569736,30903446538151), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31291661025302,31461296809007)⟩,⟨powerIntervalFromScaled (1127192120834754443/1000000000000000000:ℚ) (11926836798476,11930029563427), powerIntervalFromScaled (246364671191774139/200000000000000000:ℚ) (13591267488251,13597603843144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (34535919773965,34739380885257), powerIntervalFromScaled (4665436703/2569747200:ℚ) (35196056746171,35406583988261)⟩,⟨powerIntervalFromScaled (1506842841257654443/1000000000000000000:ℚ) (18283623918313,18300390498385), powerIntervalFromScaled (325270414776854139/200000000000000000:ℚ) (20457100604079,20479354263271)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (351349668731/205579776000:ℚ) (30982883025106,31149380868525), powerIntervalFromScaled (44312500739/25697472000:ℚ) (31571968505094,31744465534944)⟩,⟨powerIntervalFromScaled (559899895777539277/500000000000000000:ℚ) (11811901261543,11814889468280), powerIntervalFromScaled (1228937760535476379/1000000000000000000:ℚ) (13544437333576,13550680809806)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31291661025302,31461296809007), powerIntervalFromScaled (296642737/171316480:ℚ) (31849084832685,32024422248052)⟩,⟨powerIntervalFromScaled (575338795787339277/500000000000000000:ℚ) (12294344548830,12298202623636), powerIntervalFromScaled (1256933431846276379/1000000000000000000:ℚ) (14000956031455,14008115306043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (35196056746171,35406583988261), powerIntervalFromScaled (367743343/200761500:ℚ) (35862772267461,36080496257702)⟩,⟨powerIntervalFromScaled (770558581830789277/500000000000000000:ℚ) (18898937222470,18917219183020), powerIntervalFromScaled (1662540832811276379/1000000000000000000:ℚ) (21130521116314,21154548085889)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB1T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB1T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125)⟩ ![
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (31571968505094,31744465534944), powerIntervalFromScaled (119216781031/68526592000:ℚ) (32166893656339,32345502753192)⟩,⟨powerIntervalFromScaled (9170668427059359/8000000000000000:ℚ) (12226098584249,12229831832265), powerIntervalFromScaled (125719708928778253/100000000000000000:ℚ) (14005278438523,14012446493527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (31849084832685,32024422248052), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32411688758076,32592828155272)⟩,⟨powerIntervalFromScaled (9392361489132159/8000000000000000:ℚ) (12663536503593,12668079772127), powerIntervalFromScaled (128192962949578253/100000000000000000:ℚ) (14412639319177,14420643902551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (35862772267461,36080496257702), powerIntervalFromScaled (23743964389/12848736000:ℚ) (36536072776905,36761124857807)⟩,⟨powerIntervalFromScaled (12603311436952959/8000000000000000:ℚ) (19521149155036,19540994509425), powerIntervalFromScaled (169875929974928253/100000000000000000:ℚ) (21811453388736,21837306687258)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (119216781031/68526592000:ℚ) (32166893656339,32345502753192), powerIntervalFromScaled (180400340137/102789888000:ℚ) (32767664164959,32952498846486)⟩,⟨powerIntervalFromScaled (58640731630090769/50000000000000000:ℚ) (12644007411632,12648514020999), powerIntervalFromScaled (1285408990937830403/1000000000000000000:ℚ) (14470246337400,14478370644640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32411688758076,32592828155272), powerIntervalFromScaled (18095206957/10278988800:ℚ) (32979477532449,33166519791927)⟩,⟨powerIntervalFromScaled (59864707138775769/50000000000000000:ℚ) (13034310278342,13039558163937), powerIntervalFromScaled (1306811085481930403/1000000000000000000:ℚ) (14826210880767,14835082674848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (36536072776905,36761124857807), powerIntervalFromScaled (11976177413/6424368000:ℚ) (37215964663028,37448476897197)⟩,⟨powerIntervalFromScaled (80486627232920769/50000000000000000:ℚ) (20150186318200,20171642918129), powerIntervalFromScaled (1735006796008930403/1000000000000000000:ℚ) (22499822680180,22527555167256)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692)⟩ ![
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (32767664164959,32952498846486), powerIntervalFromScaled (72790203491/41115955200:ℚ) (33374285672663,33565460089219)⟩,⟨powerIntervalFromScaled (299810594658771963/250000000000000000:ℚ) (13065536112870,13070844079224), powerIntervalFromScaled (328393181260534343/250000000000000000:ℚ) (14939247012230,14948358906473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (32979477532449,33166519791927), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33552455852104,33745502381150)⟩,⟨powerIntervalFromScaled (305105928846021963/250000000000000000:ℚ) (13406565772198,13412537240546), powerIntervalFromScaled (332894238558809343/250000000000000000:ℚ) (15241566495208,15251326917486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (37215964663028,37448476897197), powerIntervalFromScaled (24160745263/12848736000:ℚ) (37902454264648,38142559429801)⟩,⟨powerIntervalFromScaled (411018107110496963/250000000000000000:ℚ) (20785977319176,20809092855168), powerIntervalFromScaled (442820664775084343/250000000000000000:ℚ) (23195556217217,23225220593803)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (33374285672663,33565460089219), powerIntervalFromScaled (30591779553/17131648000:ℚ) (33986763777489,34184392707753)⟩,⟨powerIntervalFromScaled (1225616155031816383/1000000000000000000:ℚ) (13490595381290,13496732376901), powerIntervalFromScaled (335421891828482749/250000000000000000:ℚ) (15412188703952,15422319182227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33552455852104,33745502381150), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34130628379207,34329781108536)⟩,⟨powerIntervalFromScaled (1243433172975916383/1000000000000000000:ℚ) (13780205065790,13786918627882), powerIntervalFromScaled (339056601848057749/250000000000000000:ℚ) (15658604093836,15669274080144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (37902454264648,38142559429801), powerIntervalFromScaled (243691357/128487360:ℚ) (38595547871684,38843379455743)⟩,⟨powerIntervalFromScaled (1678433014230316383/1000000000000000000:ℚ) (21428452668785,21453274670702), powerIntervalFromScaled (451896560528232749/250000000000000000:ℚ) (23898583097366,23930231906105)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB1T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193)⟩ ![
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (33986763777489,34184392707753), powerIntervalFromScaled (370251691817/205579776000:ℚ) (34605104034512,34809302881204)⟩,⟨powerIntervalFromScaled (1251935338952339583/1000000000000000000:ℚ) (13919098112908,13926091487818), powerIntervalFromScaled (1369752809027064861/1000000000000000000:ℚ) (15888981798628,15900161521244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34130628379207,34329781108536), powerIntervalFromScaled (1483213685/822319104:ℚ) (34713999742309,34919361122706)⟩,⟨powerIntervalFromScaled (1266321799124139583/1000000000000000000:ℚ) (14155132326380,14162606041474), powerIntervalFromScaled (1380758633177264861/1000000000000000000:ℚ) (16077223669647,16088823676973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (38595547871684,38843379455743), powerIntervalFromScaled (24577526137/12848736000:ℚ) (39295251725957,39550943922217)⟩,⟨powerIntervalFromScaled (1712813748371839583/1000000000000000000:ℚ) (22077544687179,22104120524767), powerIntervalFromScaled (1843916913128364861/1000000000000000000:ℚ) (24608834198991,24642519824581)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193), powerIntervalFromScaled (123/128:ℚ) (9189961682432,9193624235803)⟩ ![
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (34605104034512,34809302881204), powerIntervalFromScaled (49576914721/27410636800:ℚ) (34916474194483,35124001469263)⟩,⟨powerIntervalFromScaled (1296064592003931493/1000000000000000000:ℚ) (14647126165450,14655620255147), powerIntervalFromScaled (683074114578005947/500000000000000000:ℚ) (15827484293061,15838527444986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (34713999742309,34919361122706), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35007636424716,35216140711310)⟩,⟨powerIntervalFromScaled (1306954162783631493/1000000000000000000:ℚ) (14828599891228,14837476746274), powerIntervalFromScaled (687681076680355947/500000000000000000:ℚ) (15984834345063,15996227654428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (39295251725957,39550943922217), powerIntervalFromScaled (49363442711/25697472000:ℚ) (39647584433414,39907257477385)⟩,⟨powerIntervalFromScaled (1765079361148431493/1000000000000000000:ℚ) (23076102627125,23105433021795), powerIntervalFromScaled (922236914984105947/500000000000000000:ℚ) (24619773503436,24653490746666)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9189961682432,9193624235803), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (49576914721/27410636800:ℚ) (34916474194483,35124001469263), powerIntervalFromScaled (186701014499/102789888000:ℚ) (35229311956540,35440196742194)⟩,⟨powerIntervalFromScaled (654668168336920211/500000000000000000:ℚ) (14868393981301,14877355223648), powerIntervalFromScaled (21562295082081653/15625000000000000:ℚ) (16064000662582,16075571037070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35007636424716,35216140711310), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35302574536857,35514247535875)⟩,⟨powerIntervalFromScaled (659226279848570211/500000000000000000:ℚ) (15020995273434,15030281621076), powerIntervalFromScaled (43355998894416431/31250000000000000:ℚ) (16191021793000,16202877505567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49363442711/25697472000:ℚ) (39647584433414,39907257477385), powerIntervalFromScaled (12392958287/6424368000:ℚ) (40001572021960,40265259724328)⟩,⟨powerIntervalFromScaled (891223680283470211/500000000000000000:ℚ) (23411046254393,23441315489223), powerIntervalFromScaled (7275363997916507/3906250000000000:ℚ) (24974560168714,25009306840223)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB1T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (125/128:ℚ) (9509640338676,9511895962529)⟩ ![
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (35229311956540,35440196742194), powerIntervalFromScaled (749954395177/411159552000:ℚ) (35543618003292,35757889459433)⟩,⟨powerIntervalFromScaled (1322594199855567199/1000000000000000000:ℚ) (15090489184932,15099924367521), powerIntervalFromScaled (1393812638488807459/1000000000000000000:ℚ) (16301416386907,16313521320655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35302574536857,35514247535875), powerIntervalFromScaled (75050612461/41115955200:ℚ) (35598814648071,35813682229829)⟩,⟨powerIntervalFromScaled (1329920457887267199/1000000000000000000:ℚ) (15213670292981,15223370487952), powerIntervalFromScaled (1399391915528407459/1000000000000000000:ℚ) (16397539345250,16409862208527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (40001572021960,40265259724328), powerIntervalFromScaled (9956044717/5139494400:ℚ) (40357215258635,40624951516931)⟩,⟨powerIntervalFromScaled (1799820206397567199/1000000000000000000:ℚ) (23747627014225,23778847031466), powerIntervalFromScaled (1880518844238607459/1000000000000000000:ℚ) (25331094698317,25366883604779)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9509640338676,9511895962529), powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088)⟩ ![
    ⟨⟨powerIntervalFromScaled (749954395177/411159552000:ℚ) (35543618003292,35757889459433), powerIntervalFromScaled (7383379729/4030976000:ℚ) (35859393014789,36077080377600)⟩,⟨powerIntervalFromScaled (652264701080611/488281250000000:ℚ) (15313401599203,15323317469374), powerIntervalFromScaled (351906351601961539/250000000000000000:ℚ) (16539721034629,16552367823077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (35598814648071,35813682229829), powerIntervalFromScaled (37673627599/20557977600:ℚ) (35896357325693,36114445424391)⟩,⟨powerIntervalFromScaled (41917430384093479/31250000000000000:ℚ) (15406613630759,15416731971852), powerIntervalFromScaled (352840477771736539/250000000000000000:ℚ) (16604375277052,16617169980361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9956044717/5139494400:ℚ) (40357215258635,40624951516931), powerIntervalFromScaled (24994307011/12848736000:ℚ) (40714514907616,40986333705927)⟩,⟨powerIntervalFromScaled (56787432292105979/31250000000000000:ℚ) (24085837030595,24118019752474), powerIntervalFromScaled (474637684810136539/250000000000000000:ℚ) (25689369095410,25726213024126)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088), powerIntervalFromScaled (127/128:ℚ) (9835099382543,9835870797095)⟩ ![
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (35859393014789,36077080377600), powerIntervalFromScaled (756255069539/411159552000:ℚ) (36176637668542,36397770250526)⟩,⟨powerIntervalFromScaled (269813597512258789/200000000000000000:ℚ) (15537121160202,15547524425129), powerIntervalFromScaled (1421425107394410241/1000000000000000000:ℚ) (16778904286473,16792100183878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (35896357325693,36114445424391), powerIntervalFromScaled (296642737/161239040:ℚ) (36195203135063,36416537748588)⟩,⟨powerIntervalFromScaled (270552883730338789/200000000000000000:ℚ) (15599814078829,15610354809093), powerIntervalFromScaled (1423301857200610241/1000000000000000000:ℚ) (16811517974555,16824789149216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (40714514907616,40986333705927), powerIntervalFromScaled (50197004459/25697472000:ℚ) (41073471730237,41349407138920)⟩,⟨powerIntervalFromScaled (366916035368798789/200000000000000000:ℚ) (24425668521538,24458825850300), powerIntervalFromScaled (1916588796233810241/1000000000000000000:ℚ) (26049375456622,26087287175547)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9835099382543,9835870797095), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756255069539/411159552000:ℚ) (36176637668542,36397770250526), powerIntervalFromScaled (296642737/160609200:ℚ) (36495352639545,36719959829271)⟩,⟨powerIntervalFromScaled (681141883426987231/500000000000000000:ℚ) (15761637914610,15772535241382), powerIntervalFromScaled (1435211660657108433/1000000000000000000:ℚ) (17018955932713,17032708152225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (36195203135063,36416537748588), powerIntervalFromScaled (296642737/160609200:ℚ) (36495352639545,36719959829271)⟩,⟨powerIntervalFromScaled (682070156753037231/500000000000000000:ℚ) (15793260538280,15804227845203), powerIntervalFromScaled (1435211660657108433/1000000000000000000:ℚ) (17018955932713,17032708152225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (41073471730237,41349407138920), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41434086485013,41714172660412)⟩,⟨powerIntervalFromScaled (925983586511737231/500000000000000000:ℚ) (24767113797031,24801257614975), powerIntervalFromScaled (1934632943771208433/1000000000000000000:ℚ) (26411105969965,26450098227738)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB1T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB1T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB1T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB1T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB1T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB1T2Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB1T2Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (101094864829,103309616917), powerIntervalFromScaled (4253796047/12848736000:ℚ) (959892207052,970562044029)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (504779312692743423/1000000000000000000:ℚ) (3650828070895,3656411854677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (447045188522,453646633006)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (514888799175643423/1000000000000000000:ℚ) (3759107495476,3764689996153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (101094864829,103309616917), powerIntervalFromScaled (739617643/2141456000:ℚ) (1050006497712,1061228746317)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (504779312692743423/1000000000000000000:ℚ) (3650828070895,3656411854677)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (959892207052,970562044029), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1748849542946,1763292540547)⟩,⟨powerIntervalFromScaled (336794087691337463/1000000000000000000:ℚ) (2010789331087,2015687330462), powerIntervalFromScaled (153838462475647319/250000000000000000:ℚ) (4888595760840,4893905124664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (447045188522,453646633006), powerIntervalFromScaled (296642737/856582400:ℚ) (1056002373173,1067260038651)⟩,⟨powerIntervalFromScaled (406397337880937463/1000000000000000000:ℚ) (2652280826816,2657625059951), powerIntervalFromScaled (166659637938897319/250000000000000000:ℚ) (5500804014228,5505792897899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (1050006497712,1061228746317), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1934999949739,1950049656778)⟩,⟨powerIntervalFromScaled (318118376068237463/1000000000000000000:ℚ) (1848625038992,1853364379476), powerIntervalFromScaled (151585605209147319/250000000000000000:ℚ) (4783443846046,4788796939061)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1748849542946,1763292540547), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2237404585569,2253262384030)⟩,⟨powerIntervalFromScaled (484055380690092207/1000000000000000000:ℚ) (3432070609074,3437641967145), powerIntervalFromScaled (619801018240531363/1000000000000000000:ℚ) (4940758800294,4946045194130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1056002373173,1067260038651), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1464171969050,1477501650132)⟩,⟨powerIntervalFromScaled (561631454079892207/1000000000000000000:ℚ) (4272755291466,4278269426792), powerIntervalFromScaled (689085735217831363/1000000000000000000:ℚ) (5775977801066,5780788248873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1934999949739,1950049656778), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2485023479906,2501397498442)⟩,⟨powerIntervalFromScaled (459241869248892207/1000000000000000000:ℚ) (3175934663530,3181464472783), powerIntervalFromScaled (601185977561231363/1000000000000000000:ℚ) (4723606335603,4728982753357)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2237404585569,2253262384030), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2789894220582,2806744558899)⟩,⟨powerIntervalFromScaled (512090008335811731/1000000000000000000:ℚ) (3729028773852,3734612111390), powerIntervalFromScaled (644527938509942591/1000000000000000000:ℚ) (5234015360610,5239157323544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1464171969050,1477501650132), powerIntervalFromScaled (296642737/642436800:ℚ) (1943278365972,1958353022934)⟩,⟨powerIntervalFromScaled (596929161932311731/1000000000000000000:ℚ) (4674391344711,4679786085832), powerIntervalFromScaled (721851200161842591/1000000000000000000:ℚ) (6185307234868,6189815753456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2485023479906,2501397498442), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3108145177935,3125324797490)⟩,⟨powerIntervalFromScaled (480231984476711731/1000000000000000000:ℚ) (3392188912130,3397755763808), powerIntervalFromScaled (619766049076242591/1000000000000000000:ℚ) (4940347935671,4945634513705)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2789894220582,2806744558899), powerIntervalFromScaled (59073026407/102789888000:ℚ) (3090368836883,3107534275148)⟩,⟨powerIntervalFromScaled (555710549606790937/1000000000000000000:ℚ) (4206528416420,4212056878257), powerIntervalFromScaled (622452319740412659/1000000000000000000:ℚ) (4971941814706,4977214077796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1943278365972,1958353022934), powerIntervalFromScaled (296642737/604646400:ℚ) (2209796930052,2225589395979)⟩,⟨powerIntervalFromScaled (643905037523690937/1000000000000000000:ℚ) (5226561337943,5231707286629), powerIntervalFromScaled (707113905201412659/1000000000000000000:ℚ) (6000083980936,6004734378691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3108145177935,3125324797490), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3447412728280,3464774035787)⟩,⟨powerIntervalFromScaled (519986573542890937/1000000000000000000:ℚ) (3814092695530,3819672724899), powerIntervalFromScaled (590627224005112659/1000000000000000000:ℚ) (4601836827201,4607257146031)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2006298346189,2021557517172), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (3090368836883,3107534275148), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3407123404494,3424471699208)⟩,⟨powerIntervalFromScaled (139318452606307683/250000000000000000:ℚ) (4223981566660,4229506405372), powerIntervalFromScaled (623190723567629217/1000000000000000000:ℚ) (4980637701198,4985905970753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2209796930052,2225589395979), powerIntervalFromScaled (889928211/1713164800:ℚ) (2494470449019,2510861774850)⟩,⟨powerIntervalFromScaled (162158700715257683/250000000000000000:ℚ) (5283246066888,5288361302545), powerIntervalFromScaled (711247914250729217/1000000000000000000:ℚ) (6051858722649,6056470322767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3447412728280,3464774035787), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3805298243853,3822680483295)⟩,⟨powerIntervalFromScaled (129363233004132683/250000000000000000:ℚ) (3786732446267,3792313856707), powerIntervalFromScaled (587486334427929217/1000000000000000000:ℚ) (4565812140114,4571244516068)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971)⟩ ![
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3407123404494,3424471699208), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3740248119022,3757638820173)⟩,⟨powerIntervalFromScaled (13871029553780781/25000000000000000:ℚ) (4196832353536,4202362780774), powerIntervalFromScaled (309966675701547671/500000000000000000:ℚ) (4942313727149,4947599423415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2494470449019,2510861774850), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2797423936123,2814283972250)⟩,⟨powerIntervalFromScaled (16229416673588281/25000000000000000:ℚ) (5289752677864,5294864328922), powerIntervalFromScaled (355599323475297671/500000000000000000:ℚ) (6051240852315,6055852919406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3805298243853,3822680483295), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4181906138386,4199139004389)⟩,⟨powerIntervalFromScaled (12767279093240781/25000000000000000:ℚ) (3714024482434,3719608100050), powerIntervalFromScaled (290057933733597671/500000000000000000:ℚ) (4481634393839,4487093257251)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1481296350482,1494699946971), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3740248119022,3757638820173), powerIntervalFromScaled (16855144771/25697472000:ℚ) (4089829671483,4107114405915)⟩,⟨powerIntervalFromScaled (548422741088527301/1000000000000000000:ℚ) (4125470544981,4131014387132), powerIntervalFromScaled (306346081888110959/500000000000000000:ℚ) (4857460804200,4862783476724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2797423936123,2814283972250), powerIntervalFromScaled (296642737/513949440:ℚ) (3118776429869,3135964301109)⟩,⟨powerIntervalFromScaled (645537751569127301/1000000000000000000:ℚ) (5246106669808,5251242133164), powerIntervalFromScaled (353487291033060959/500000000000000000:ℚ) (5998341576989,6002993268678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4181906138386,4199139004389), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4577336720987,4594240692679)⟩,⟨powerIntervalFromScaled (499710112412127301/1000000000000000000:ℚ) (3596917906545,3602500521722), powerIntervalFromScaled (284263180919910959/500000000000000000:ℚ) (4350294592606,4355789977831)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180)⟩ ![
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (4089829671483,4107114405915), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4455951527043,4472974260598)⟩,⟨powerIntervalFromScaled (107606008349312283/200000000000000000:ℚ) (4010760048840,4016321517715), powerIntervalFromScaled (12029618921045429/20000000000000000:ℚ) (4727022737081,4732397853914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3118776429869,3135964301109), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3458641573032,3476006110267)⟩,⟨powerIntervalFromScaled (127545371355932283/200000000000000000:ℚ) (5152814647234,5157999157012), powerIntervalFromScaled (13971725404273429/20000000000000000:ℚ) (5893736072122,5898464031816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4577336720987,4594240692679), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4991686526282,5008073175837)⟩,⟨powerIntervalFromScaled (96904030044532283/200000000000000000:ℚ) (3436928810663,3442500669485), powerIntervalFromScaled (11054604822037429/20000000000000000:ℚ) (4173318977431,4178854029626)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1039524042950,1050683982180), powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161)⟩ ![
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4455951527043,4472974260598), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4838694171163,4855291451976)⟩,⟨powerIntervalFromScaled (26183813640797179/50000000000000000:ℚ) (3854050052058,3859627530282), powerIntervalFromScaled (36644720099701839/62500000000000000:ℚ) (4552406719073,4557843471854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3458641573032,3476006110267), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3817128109873,3834508244233)⟩,⟨powerIntervalFromScaled (31287729679512179/50000000000000000:ℚ) (5010869277693,5016123484722), powerIntervalFromScaled (42877907312270589/62500000000000000:ℚ) (5738468619844,5743304581708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4991686526282,5008073175837), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5425048605516,5440720884276)⟩,⟨powerIntervalFromScaled (23256666479297179/50000000000000000:ℚ) (3236169296374,3241711604836), powerIntervalFromScaled (33296376354458089/62500000000000000:ℚ) (3952793590415,3958362082971)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (849340915504,859277709161), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4838694171163,4855291451976), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5654350155667,5669577621930)⟩,⟨powerIntervalFromScaled (463832349822623191/1000000000000000000:ℚ) (3222836717500,3228376407024), powerIntervalFromScaled (23365657762109879/40000000000000000:ℚ) (4527547893609,4532992604177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3817128109873,3834508244233), powerIntervalFromScaled (296642737/428291200:ℚ) (4590378375353,4607268677615)⟩,⟨powerIntervalFromScaled (570063244254123191/1000000000000000000:ℚ) (4367639205743,4373130108643), powerIntervalFromScaled (27451922007269879/40000000000000000:ℚ) (5741569988548,5746403854894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5425048605516,5440720884276), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6349165894066,6362785114715)⟩,⟨powerIntervalFromScaled (394511600544123191/1000000000000000000:ℚ) (2538744026921,2544028296641), powerIntervalFromScaled (21020240024697879/40000000000000000:ℚ) (3873914572523,3879490548242)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5654350155667,5669577621930), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9596216634534,9598082473089)⟩,⟨powerIntervalFromScaled (4294780965096441/40000000000000000:ℚ) (372891889474,374756727459), powerIntervalFromScaled (281127492216762769/500000000000000000:ℚ) (4279748981022,4285261512149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4590378375353,4607268677615), powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572)⟩,⟨powerIntervalFromScaled (8870952787164441/40000000000000000:ℚ) (1086213376957,1089876750219), powerIntervalFromScaled (334326081232462769/500000000000000000:ℚ) (5525311557124,5530285380318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6349165894066,6362785114715), powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (246386705296812769/500000000000000000:ℚ) (3523566423624,3529145476928)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9596216634534,9598082473089), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14622200710803,14648555195966)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1685827597983/5000000000000:ℚ) (2014058766134,2018959754482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8447313391582,8454039517572), powerIntervalFromScaled (296642737/256974720:ℚ) (13537684889700,13557132299063)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13738835576219559/40000000000000000:ℚ) (2069819898369,2074770634601)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10818733326812,10822769010832), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16527698201322,16567102370499)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5290202370499/10000000000000:ℚ) (3912158997780,3917731646455)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (529215820225,536603397775), powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465)⟩ ![
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14622200710803,14648555195966), powerIntervalFromScaled (15788353/12092928:ℚ) (17552917483256,17599785094538)⟩,⟨powerIntervalFromScaled (38433507777332283/200000000000000000:ℚ) (879410992192,882659599734), powerIntervalFromScaled (22904374824913879/40000000000000000:ℚ) (4396422510338,4401905744568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13537684889700,13557132299063), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16553238281132,16592824766918)⟩,⟨powerIntervalFromScaled (16743191355272283/200000000000000000:ℚ) (258398998260,259835763546), powerIntervalFromScaled (18876533514433879/40000000000000000:ℚ) (3305937197922,3311491859918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16527698201322,16567102370499), powerIntervalFromScaled (5928876341/4282912000:ℚ) (19861046989279,19925740558320)⟩,⟨powerIntervalFromScaled (76543457587712283/200000000000000000:ℚ) (2427671762729,2432889914194), powerIntervalFromScaled (32208196680041879/40000000000000000:ℚ) (7266282922257,7269803183192)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1250104410978,1262426129465), powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040)⟩ ![
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17552917483256,17599785094538), powerIntervalFromScaled (69883017809/51394944000:ℚ) (19124150197316,19183005814841)⟩,⟨powerIntervalFromScaled (10762920312353281/25000000000000000:ℚ) (2887524755305,2892970096295), powerIntervalFromScaled (324818778581260959/500000000000000000:ℚ) (5295288994747,5300397586204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16553238281132,16592824766918), powerIntervalFromScaled (6822782951/5139494400:ℚ) (18180961374577,18232543388584)⟩,⟨powerIntervalFromScaled (8263722307043281/25000000000000000:ℚ) (1956074222320,1960920992216), powerIntervalFromScaled (277295657268410959/500000000000000000:ℚ) (4194046909195,4199577894767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (19861046989279,19925740558320), powerIntervalFromScaled (37056471731/25697472000:ℚ) (21648830132737,21728220976640)⟩,⟨powerIntervalFromScaled (16533244077410781/25000000000000000:ℚ) (5436359249895,5441386944686), powerIntervalFromScaled (452079536671210959/500000000000000000:ℚ) (8620010691761,8621952397055)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1733298980607,1747687182040), powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727)⟩ ![
    ⟨⟨powerIntervalFromScaled (69883017809/51394944000:ℚ) (19124150197316,19183005814841), powerIntervalFromScaled (9083191921/6424368000:ℚ) (20766392089498,20838436478810)⟩,⟨powerIntervalFromScaled (523498996853190937/1000000000000000000:ℚ) (3852127193241,3857704808675), powerIntervalFromScaled (760691255136929217/1000000000000000000:ℚ) (6682040419998,6686127610728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/5139494400:ℚ) (18180961374577,18232543388584), powerIntervalFromScaled (296642737/214145600:ℚ) (19889177800172,19954096850736)⟩,⟨powerIntervalFromScaled (429180114579290937/1000000000000000000:ℚ) (2874320102702,2879760561716), powerIntervalFromScaled (672257292329529217/1000000000000000000:ℚ) (5569276788204,5574223181253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (21648830132737,21728220976640), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23517842724562,23613352990830)⟩,⟨powerIntervalFromScaled (775966990395290937/1000000000000000000:ℚ) (6880757540418,6884660264875), powerIntervalFromScaled (1038182906338929217/1000000000000000000:ℚ) (10566964042260,10567849273520)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2300469126561,2316470154727), powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501)⟩ ![
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (20766392089498,20838436478810), powerIntervalFromScaled (75448052927/51394944000:ℚ) (22479948862234,22566416284798)⟩,⟨powerIntervalFromScaled (614023673175511731/1000000000000000000:ℚ) (4873028081413,4878344137372), powerIntervalFromScaled (869530025546642591/1000000000000000000:ℚ) (8137846693242,8140390439137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19889177800172,19954096850736), powerIntervalFromScaled (296642737/205579776:ℚ) (21678265377389,21757904277280)⟩,⟨powerIntervalFromScaled (526302244242911731/1000000000000000000:ℚ) (3882569274678,3888144547415), powerIntervalFromScaled (788678824794842591/1000000000000000000:ℚ) (7047542555824,7051283732611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23517842724562,23613352990830), powerIntervalFromScaled (13340966367/8565824000:ℚ) (25468436271130,25581526851593)⟩,⟨powerIntervalFromScaled (889168736681911731/1000000000000000000:ℚ) (8410195140525,8412403985848), powerIntervalFromScaled (1171041082226142591/1000000000000000000:ℚ) (12615877869352,12620331755857)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2952974908573,2970014239501), powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317)⟩ ![
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (22479948862234,22566416284798), powerIntervalFromScaled (153678623413/102789888000:ℚ) (23363563038050,23457715018197)⟩,⟨powerIntervalFromScaled (744905660081849227/1000000000000000000:ℚ) (6478668586676,6482935288798), powerIntervalFromScaled (885077474354831363/1000000000000000000:ℚ) (8353220318114,8355500343840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21678265377389,21757904277280), powerIntervalFromScaled (296642737/201548800:ℚ) (22603250123151,22690780042035)⟩,⟨powerIntervalFromScaled (664737311597349227/1000000000000000000:ℚ) (5477696304361,5482699236696), powerIntervalFromScaled (808383976738631363/1000000000000000000:ℚ) (7308607082850,7312083437211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (25468436271130,25581526851593), powerIntervalFromScaled (81529011887/51394944000:ℚ) (26474432486236,26596872846439)⟩,⟨powerIntervalFromScaled (1043754400971449227/1000000000000000000:ℚ) (10650527351017,10651547028862), powerIntervalFromScaled (1198993257179031363/1000000000000000000:ℚ) (13061541921626,13066842196527)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3311613771677,3328922187317), powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897)⟩ ![
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (23363563038050,23457715018197), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24265115966929,24367273182618)⟩,⟨powerIntervalFromScaled (790357922898092207/1000000000000000000:ℚ) (7069668942456,7073388235207), powerIntervalFromScaled (935589944843556387/1000000000000000000:ℚ) (9065296490623,9066645847130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (22603250123151,22690780042035), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23548588158437,23644369688312)⟩,⟨powerIntervalFromScaled (714326631408192207/1000000000000000000:ℚ) (6090509693545,6095091892430), powerIntervalFromScaled (863299595412956387/1000000000000000000:ℚ) (8052047752950,8054694165168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (26474432486236,26596872846439), powerIntervalFromScaled (20753056393/12848736000:ℚ) (27500950433294,27633119803774)⟩,⟨powerIntervalFromScaled (1101444867716692207/1000000000000000000:ℚ) (11528067747850,11530558123615), powerIntervalFromScaled (1262174606959156387/1000000000000000000:ℚ) (14086960179828,14094294541842)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3692033532196,3709427066897), powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118)⟩ ![
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24265115966929,24367273182618), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25184643093993,25295130140207)⟩,⟨powerIntervalFromScaled (417577405425849629/500000000000000000:ℚ) (7668134642481,7671223263394), powerIntervalFromScaled (246369021157122319/250000000000000000:ℚ) (9786665782706,9786985878774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23548588158437,23644369688312), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24514323006560,24618721541936)⟩,⟨powerIntervalFromScaled (381751015001249629/500000000000000000:ℚ) (6718464159000,6722518200617), powerIntervalFromScaled (229458806200347319/250000000000000000:ℚ) (8812876202334,8814565519810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (27500950433294,27633119803774), powerIntervalFromScaled (28165146419/17131648000:ℚ) (28548030853063,28690312993426)⟩,⟨powerIntervalFromScaled (579369128744099629/500000000000000000:ℚ) (12421301775955,12425393596061), powerIntervalFromScaled (331248592487597319/250000000000000000:ℚ) (15130809437086,15140331196936)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4094368721395,4111651126118), powerIntervalFromScaled (43/64:ℚ) (4303795042728,4320944580372)⟩ ![
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25184643093993,25295130140207), powerIntervalFromScaled (321269834621/205579776000:ℚ) (25651157905718,25765932799399)⟩,⟨powerIntervalFromScaled (225876427503832483/250000000000000000:ℚ) (8610831144451,8612784700481), powerIntervalFromScaled (197437082719381449/200000000000000000:ℚ) (9811696348639,9811979249498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24514323006560,24618721541936), powerIntervalFromScaled (31740772859/20557977600:ℚ) (25004852633750,25113698175747)⟩,⟨powerIntervalFromScaled (209118425318007483/250000000000000000:ℚ) (7685990135137,7689058823943), powerIntervalFromScaled (184392390246341449/200000000000000000:ℚ) (8871341567381,8872953106584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (28548030853063,28690312993426), powerIntervalFromScaled (170474092199/102789888000:ℚ) (29079294545335,29226778378411)⟩,⟨powerIntervalFromScaled (309961121480582483/250000000000000000:ℚ) (13721713710788,13728310073042), powerIntervalFromScaled (266653994299621449/200000000000000000:ℚ) (15270094646998,15279916741334)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4303795042728,4320944580372), powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840)⟩ ![
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (25651157905718,25765932799399), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26122179307667,26241324641785)⟩,⟨powerIntervalFromScaled (23148454117291951/25000000000000000:ℚ) (8927791991364,8929327878989), powerIntervalFromScaled (126388475125638271/125000000000000000:ℚ) (10163900725151,10164151725669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31740772859/20557977600:ℚ) (25004852633750,25113698175747), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25500497452102,25613883117629)⟩,⟨powerIntervalFromScaled (21532690937371951/25000000000000000:ℚ) (8024678352979,8027357224536), powerIntervalFromScaled (118545456073688271/125000000000000000:ℚ) (9248313191925,9249409385334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (29079294545335,29226778378411), powerIntervalFromScaled (42989326471/25697472000:ℚ) (29615713843450,29768496978877)⟩,⟨powerIntervalFromScaled (31718795716334451/25000000000000000:ℚ) (14195126486381,14202682187690), powerIntervalFromScaled (170478129339288271/125000000000000000:ℚ) (15787888951796,15798844364718)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4518748071637,4535711284840), powerIntervalFromScaled (45/64:ℚ) (4739243077121,4755965099137)⟩ ![
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26122179307667,26241324641785), powerIntervalFromScaled (326834869739/205579776000:ℚ) (26597711576901,26721310418967)⟩,⟨powerIntervalFromScaled (948202502502119647/1000000000000000000:ℚ) (9245997035744,9247096467545), powerIntervalFromScaled (1034866340606267147/1000000000000000000:ℚ) (10517321252984,10518127088576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25500497452102,25613883117629), powerIntervalFromScaled (32334058333/20557977600:ℚ) (26001262698549,26119282184871)⟩,⟨powerIntervalFromScaled (886034316945619647/1000000000000000000:ℚ) (8366534126522,8368797571456), powerIntervalFromScaled (974663517196667147/1000000000000000000:ℚ) (9628809229728,9629361655308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (29615713843450,29768496978877), powerIntervalFromScaled (57813506523/34263296000:ℚ) (30157293662674,30315474258691)⟩,⟨powerIntervalFromScaled (1297555956080419647/1000000000000000000:ℚ) (14671937264919,14680483485282), powerIntervalFromScaled (1394282724578667147/1000000000000000000:ℚ) (16309508307606,16321631554126)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4739243077121,4755965099137), powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275)⟩ ![
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (26597711576901,26721310418967), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27077758957922,27205894846778)⟩,⟨powerIntervalFromScaled (38811904780913741/40000000000000000:ℚ) (9565304252965,9565949041689), powerIntervalFromScaled (1058459782113941951/1000000000000000000:ℚ) (10872094295617,10873475265088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (26001262698549,26119282184871), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26507153567045,26629901147549)⟩,⟨powerIntervalFromScaled (36426109267505741/40000000000000000:ℚ) (8711415258840,8713238156199), powerIntervalFromScaled (1000860412191041951/1000000000000000000:ℚ) (10012665239193,10012684490121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (30157293662674,30315474258691), powerIntervalFromScaled (87461866627/51394944000:ℚ) (30704038880682,30867715640396)⟩,⟨powerIntervalFromScaled (53050233124005741/40000000000000000:ℚ) (15152014384400,15161581742019), powerIntervalFromScaled (1424641861475741951/1000000000000000000:ℚ) (16834816650289,16848141660767)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4965295025743,4981719605275), powerIntervalFromScaled (47/64:ℚ) (5196918594155,5212988119210)⟩ ![
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27077758957922,27205894846778), powerIntervalFromScaled (332399904857/205579776000:ℚ) (27562325663186,27695082605850)⟩,⟨powerIntervalFromScaled (99222243857700751/100000000000000000:ℚ) (9885575471175,9885748025267), powerIntervalFromScaled (1081886905826987633/1000000000000000000:ℚ) (11228077083767,11230052855260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26507153567045,26629901147549), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27018175209302,27145745729343)⟩,⟨powerIntervalFromScaled (93516189948930751/100000000000000000:ℚ) (9059184015593,9060541731402), powerIntervalFromScaled (1026953218176287633/1000000000000000000:ℚ) (10399179744291,10399798068397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (30704038880682,30867715640396), powerIntervalFromScaled (176406946939/102789888000:ℚ) (31255954338167,31425226505883)⟩,⟨powerIntervalFromScaled (135485043085300751/100000000000000000:ℚ) (15635229360827,15645847915009), powerIntervalFromScaled (1454901295830287633/1000000000000000000:ℚ) (17363681054455,17378241177160)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5196918594155,5212988119210), powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673)⟩ ![
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (27562325663186,27695082605850), powerIntervalFromScaled (20948901401/12848736000:ℚ) (28051415873624,28188878342172)⟩,⟨powerIntervalFromScaled (1013975908064637463/1000000000000000000:ℚ) (10206359489386,10206676170394), powerIntervalFromScaled (221029304254586961/200000000000000000:ℚ) (11585130426169,11587720041534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27018175209302,27145745729343), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27534332735517,27666821608322)⟩,⟨powerIntervalFromScaled (959560862676237463/1000000000000000000:ℚ) (9409706839523,9410575225100), powerIntervalFromScaled (210588169577586961/200000000000000000:ℚ) (10788768799367,10790013082930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (31255954338167,31425226505883), powerIntervalFromScaled (3706045013/2141456000:ℚ) (31813044839426,31988012197033)⟩,⟨powerIntervalFromScaled (1383338775562737463/1000000000000000000:ℚ) (16121456730085,16133155984215), powerIntervalFromScaled (297011981351806961/200000000000000000:ℚ) (17895971581434,17911799585170)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5434128180833,5449783701673), powerIntervalFromScaled (97/128:ℚ) (5554832157210,5570258157808)⟩ ![
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (28051415873624,28188878342172), powerIntervalFromScaled (673147362391/411159552000:ℚ) (28297658591323,28437505644335)⟩,⟨powerIntervalFromScaled (65581196572784353/62500000000000000:ℚ) (10733898602539,10735053412068), powerIntervalFromScaled (1103259363609143423/1000000000000000000:ℚ) (11556027745771,11558566694126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27534332735517,27666821608322), powerIntervalFromScaled (889928211/548212736:ℚ) (27794339040868,27929323046372)⟩,⟨powerIntervalFromScaled (62349426959615603/62500000000000000:ℚ) (9964510733380,9964564464975), powerIntervalFromScaled (1052441103812843423/1000000000000000000:ℚ) (10781233757350,10782465728705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (31813044839426,31988012197033), powerIntervalFromScaled (357263534933/205579776000:ℚ) (32093532223004,32271384760784)⟩,⟨powerIntervalFromScaled (89091377609046853/62500000000000000:ℚ) (16849082238992,16862440236937), powerIntervalFromScaled (1486647275254043423/1000000000000000000:ℚ) (17924130582725,17940026337131)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5554832157210,5570258157808), powerIntervalFromScaled (49/64:ℚ) (5676937917106,5692119168340)⟩ ![
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (28297658591323,28437505644335), powerIntervalFromScaled (13518597599/8223191040:ℚ) (28545033739127,28687286667633)⟩,⟨powerIntervalFromScaled (53009063631888327/50000000000000000:ℚ) (10898127566019,10899551439645), powerIntervalFromScaled (111462579922688551/100000000000000000:ℚ) (11731668815913,11734515235450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/548212736:ℚ) (27794339040868,27929323046372), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28055631215078,28193134417718)⟩,⟨powerIntervalFromScaled (50492465879613327/50000000000000000:ℚ) (10145288356419,10145510650018), powerIntervalFromScaled (106521057423538551/100000000000000000:ℚ) (10974297467639,10975847415741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (32093532223004,32271384760784), powerIntervalFromScaled (179373374309/102789888000:ℚ) (32375315152937,32556078016344)⟩,⟨powerIntervalFromScaled (71988431790293327/50000000000000000:ℚ) (17098542041471,17112479844095), powerIntervalFromScaled (150150493409798551/100000000000000000:ℚ) (18188383598378,18204918414426)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5676937917106,5692119168340), powerIntervalFromScaled (99/128:ℚ) (5800447186898,5815368298508)⟩ ![
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (28545033739127,28687286667633), powerIntervalFromScaled (39924258677/24185856000:ℚ) (28793541831005,28938221983313)⟩,⟨powerIntervalFromScaled (267755026564562837/250000000000000000:ℚ) (11062495496285,11064192432124), powerIntervalFromScaled (562974793178586743/500000000000000000:ℚ) (11907493008514,11910651227663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28055631215078,28193134417718), powerIntervalFromScaled (67337901299/41115955200:ℚ) (28318209885555,28458256419631)⟩,⟨powerIntervalFromScaled (255519963463337837/250000000000000000:ℚ) (10326634442773,10327138635111), powerIntervalFromScaled (538976514994486743/500000000000000000:ℚ) (11168044081514,11169918326549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (32375315152937,32556078016344), powerIntervalFromScaled (120076654101/68526592000:ℚ) (32658394219782,32842092620476)⟩,⟨powerIntervalFromScaled (363512061909812837/250000000000000000:ℚ) (17348700064874,17363224859801), powerIntervalFromScaled (758168325036736743/500000000000000000:ℚ) (18453408280115,18470589895788)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5800447186898,5815368298508), powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399)⟩ ![
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (28793541831005,28938221983313), powerIntervalFromScaled (170373728767/102789888000:ℚ) (29043183379042,29190312160552)⟩,⟨powerIntervalFromScaled (1081815522508374169/1000000000000000000:ℚ) (11226986818366,11228960741665), powerIntervalFromScaled (568615293617949719/500000000000000000:ℚ) (12083484220157,12086958491562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67337901299/41115955200:ℚ) (28318209885555,28458256419631), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28582075677243,28724689746671)⟩,⟨powerIntervalFromScaled (1034282327963374169/1000000000000000000:ℚ) (10508587436812,10509379340897), powerIntervalFromScaled (545334172923899719/500000000000000000:ℚ) (11362457939250,11364662738968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (32658394219782,32842092620476), powerIntervalFromScaled (90428293997/51394944000:ℚ) (32942770011924,33129429227553)⟩,⟨powerIntervalFromScaled (1468300761386074169/1000000000000000000:ℚ) (17599541591771,17614660497697), powerIntervalFromScaled (765571146967999719/500000000000000000:ℚ) (18719189473100,18737025555564)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5925361677528,5940007099399), powerIntervalFromScaled (101/128:ℚ) (6051683084797,6066037108217)⟩ ![
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (29043183379042,29190312160552), powerIntervalFromScaled (684277432627/411159552000:ℚ) (29293958893463,29443557766481)⟩,⟨powerIntervalFromScaled (1092567399247677127/1000000000000000000:ℚ) (11391586145714,11393840909163), powerIntervalFromScaled (143558583204368121/125000000000000000:ℚ) (12259626534879,12263421035691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28582075677243,28724689746671), powerIntervalFromScaled (67931186773/41115955200:ℚ) (28847229212640,28992435090713)⟩,⟨powerIntervalFromScaled (1046456629067777127/1000000000000000000:ℚ) (10691132257054,10692217625508), powerIntervalFromScaled (137919549757268121/125000000000000000:ℚ) (11557523584039,11560065133893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (32942770011924,33129429227553), powerIntervalFromScaled (363196389673/205579776000:ℚ) (33228443115599,33418088489584)⟩,⟨powerIntervalFromScaled (1482526062535877127/1000000000000000000:ℚ) (17851052062127,17866772129015), powerIntervalFromScaled (193240217243155621/125000000000000000:ℚ) (18985712179410,19004210325193)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6051683084797,6066037108217), powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547)⟩ ![
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (29293958893463,29443557766481), powerIntervalFromScaled (343529975093/205579776000:ℚ) (29545868882638,29697959366196)⟩,⟨powerIntervalFromScaled (1103275615685503357/1000000000000000000:ℚ) (11556278275951,11558817659996), powerIntervalFromScaled (1159663686830127107/1000000000000000000:ℚ) (12435904219992,12440023052170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67931186773/41115955200:ℚ) (28847229212640,28992435090713), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29113671111817,29261493140964)⟩,⟨powerIntervalFromScaled (1058602647603203357/1000000000000000000:ℚ) (10874254022032,10875638547238), powerIntervalFromScaled (1116017064306927107/1000000000000000000:ℚ) (11753225756452,11756110189733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (33228443115599,33418088489584), powerIntervalFromScaled (3575290229/2015488000:ℚ) (33515414114904,33708071056229)⟩,⟨powerIntervalFromScaled (1496724037899103357/1000000000000000000:ℚ) (18103217069808,18119545279093), powerIntervalFromScaled (1560674855833427107/1000000000000000000:ℚ) (19252961554588,19272129289762)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6179413089647,6193459848547), powerIntervalFromScaled (103/128:ℚ) (6308553358436,6322276830604)⟩ ![
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (29545868882638,29697959366196), powerIntervalFromScaled (137968493549/82231910400:ℚ) (29798913853102,29953517522772)⟩,⟨powerIntervalFromScaled (278485013088354381/250000000000000000:ℚ) (11721048186753,11723875899914), powerIntervalFromScaled (1170815517570797457/1000000000000000000:ℚ) (12612301722071,12616748912680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29113671111817,29261493140964), powerIntervalFromScaled (22841490749/13705318400:ℚ) (29381401992442,29531864583989)⟩,⟨powerIntervalFromScaled (267680068817829381/250000000000000000:ℚ) (11057938044808,11059627359070), powerIntervalFromScaled (1128650223692497457/1000000000000000000:ℚ) (11949549389138,11952782777117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (33515414114904,33708071056229), powerIntervalFromScaled (366162817043/205579776000:ℚ) (33803683591821,33999377574817)⟩,⟨powerIntervalFromScaled (377723643895004381/250000000000000000:ℚ) (18356022359214,18372965623996), powerIntervalFromScaled (1575401522775297457/1000000000000000000:ℚ) (19520922904332,19540767684686)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6308553358436,6322276830604), powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485)⟩ ![
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (29798913853102,29953517522772), powerIntervalFromScaled (86578123163/51394944000:ℚ) (30053094309570,30210232797285)⟩,⟨powerIntervalFromScaled (224912118215757607/200000000000000000:ℚ) (11885881031902,11889000711089), powerIntervalFromScaled (295481006512757679/250000000000000000:ℚ) (12788803663104,12793583164620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (29381401992442,29531864583989), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29650422469797,29803550103731)⟩,⟨powerIntervalFromScaled (216561881002557607/200000000000000000:ℚ) (11242169827725,11244169503429), powerIntervalFromScaled (285313939173907679/250000000000000000:ℚ) (12146479601741,12150067953816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (33803683591821,33999377574817), powerIntervalFromScaled (45955753841/25697472000:ℚ) (34093252126224,34292008690364)⟩,⟨powerIntervalFromScaled (305007512990137607/200000000000000000:ℚ) (18609453822013,18627018987262), powerIntervalFromScaled (397525403839732679/250000000000000000:ℚ) (19789581681287,19810110892515)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6439105543209,6452489551485), powerIntervalFromScaled (105/128:ℚ) (6571071281954,6584099495404)⟩ ![
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (30053094309570,30210232797285), powerIntervalFromScaled (695407502863/411159552000:ℚ) (30308410754945,30468105748819)⟩,⟨powerIntervalFromScaled (283784278739946581/250000000000000000:ℚ) (12050762137493,12054177348324), powerIntervalFromScaled (1192989081879764279/1000000000000000000:ℚ) (12965394836752,12970510527363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29650422469797,29803550103731), powerIntervalFromScaled (69117757721/41115955200:ℚ) (29920733156797,30076550381533)⟩,⟨powerIntervalFromScaled (273717482745621581/250000000000000000:ℚ) (11426935057370,11429250607145), powerIntervalFromScaled (1153833545151164279/1000000000000000000:ℚ) (12344001696016,12347950959860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (34093252126224,34292008690364), powerIntervalFromScaled (123043081471/68526592000:ℚ) (34384120295905,34585965045593)⟩,⟨powerIntervalFromScaled (384788224156296581/250000000000000000:ℚ) (18863497493993,18881691336750), powerIntervalFromScaled (1604775011557164279/1000000000000000000:ℚ) (20058923481950,20080144439829)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6571071281954,6584099495404), powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928)⟩ ![
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (30308410754945,30468105748819), powerIntervalFromScaled (349095010211/205579776000:ℚ) (30564863690336,30727136934487)⟩,⟨powerIntervalFromScaled (143208688542446671/125000000000000000:ℚ) (12215676998250,12219391235377), powerIntervalFromScaled (602005278027014687/500000000000000000:ℚ) (13142060204779,13147515888693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (29920733156797,30076550381533), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30192334664011,30350866096157)⟩,⟨powerIntervalFromScaled (138362718565596671/125000000000000000:ℚ) (11612219599748,11614856476633), powerIntervalFromScaled (583191736110514687/500000000000000000:ℚ) (12542101151158,12546417212867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (34384120295905,34585965045593), powerIntervalFromScaled (185306229049/102789888000:ℚ) (34676288676583,34881247280946)⟩,⟨powerIntervalFromScaled (194155057804446671/125000000000000000:ℚ) (19118139552030,19136968781607), powerIntervalFromScaled (809710795349964687/500000000000000000:ℚ) (20328934043670,20350853994244)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6704452198857,6717108133928), powerIntervalFromScaled (107/128:ℚ) (6839249904550,6851516926202)⟩ ![
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (30564863690336,30727136934487), powerIntervalFromScaled (700972537981/411159552000:ℚ) (30822453615070,30987326909443)⟩,⟨powerIntervalFromScaled (578078828391363331/500000000000000000:ℚ) (12380611274009,12384627961434), powerIntervalFromScaled (1214988320931394967/1000000000000000000:ℚ) (13318784893585,13324584301335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30192334664011,30350866096157), powerIntervalFromScaled (13942208639/8223191040:ℚ) (30465227599680,30626497923808)⟩,⟨powerIntervalFromScaled (559452377075113331/500000000000000000:ℚ) (11798009495647,11800973093261), powerIntervalFromScaled (1178905422367894967/1000000000000000000:ℚ) (12740763619306,12745452303557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (34676288676583,34881247280946), powerIntervalFromScaled (372095671783/205579776000:ℚ) (34969757841921,35177856034606)⟩,⟨powerIntervalFromScaled (783650077703713331/500000000000000000:ℚ) (19373366311137,19392837569321), powerIntervalFromScaled (1634041233447694967/1000000000000000000:ℚ) (20599599241760,20622225361524)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6839249904550,6851516926202), powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171)⟩ ![
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (30822453615070,30987326909443), powerIntervalFromScaled (35187752777/20557977600:ℚ) (31081181026709,31248676226899)⟩,⟨powerIntervalFromScaled (1166601447051405501/1000000000000000000:ℚ) (12545550786306,12549873277708), powerIntervalFromScaled (24518445004074021/20000000000000000:ℚ) (13495554190873,13501700979627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (30465227599680,30626497923808), powerIntervalFromScaled (17501921483/10278988800:ℚ) (30739412569736,30903446538151)⟩,⟨powerIntervalFromScaled (1130878845512405501/1000000000000000000:ℚ) (11984290956194,11987586608903), powerIntervalFromScaled (23827985626578021/20000000000000000:ℚ) (12939974921220,12945041991426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (34969757841921,35177856034606), powerIntervalFromScaled (31131573789/17131648000:ℚ) (35264528363544,35475791942514)⟩,⟨powerIntervalFromScaled (1581331869736505501/1000000000000000000:ℚ) (19629164221617,19649284082872), powerIntervalFromScaled (32972676435304021/20000000000000000:ℚ) (20870905086687,20894244482770)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6975465996345,6987327319171), powerIntervalFromScaled (109/128:ℚ) (7113102058473,7124540747794)⟩ ![
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (31081181026709,31248676226899), powerIntervalFromScaled (706537573099/411159552000:ℚ) (31341046421058,31511185438137)⟩,⟨powerIntervalFromScaled (588500383541459207/500000000000000000:ℚ) (12710481515098,12715113094157), powerIntervalFromScaled (247362443774374139/200000000000000000:ℚ) (13672353542431,13678851296305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (30739412569736,30903446538151), powerIntervalFromScaled (23434776223/13705318400:ℚ) (31014890177820,31181712610334)⟩,⟨powerIntervalFromScaled (571411960692809207/500000000000000000:ℚ) (12171050358582,12174683341674), powerIntervalFromScaled (240772987218314139/200000000000000000:ℚ) (13139721042149,13145172200614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (35264528363544,35475791942514), powerIntervalFromScaled (375062099153/205579776000:ℚ) (35560600811051,35775055638381)⟩,⟨powerIntervalFromScaled (797667750383209207/500000000000000000:ℚ) (19885519866317,19906294837990), powerIntervalFromScaled (332639847779254139/200000000000000000:ℚ) (21142837721364,21166897431718)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7113102058473,7124540747794), powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253)⟩ ![
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (31341046421058,31511185438137), powerIntervalFromScaled (354660045329/205579776000:ℚ) (31602050292179,31774855092522)⟩,⟨powerIntervalFromScaled (1187355505966954443/1000000000000000000:ℚ) (12875389595586,12880333476309), powerIntervalFromScaled (1247658103220258263/1000000000000000000:ℚ) (13849168549017,13856020779383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (31014890177820,31181712610334), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31291661025302,31461296809007)⟩,⟨powerIntervalFromScaled (1154739881643154443/1000000000000000000:ℚ) (12358274241966,12362249771824), powerIntervalFromScaled (1216302274868758263/1000000000000000000:ℚ) (13339988127825,13345829015909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (35560600811051,35775055638381), powerIntervalFromScaled (188272656419/102789888000:ℚ) (35857975752034,36075647753710)⟩,⟨powerIntervalFromScaled (1609310944966254443/1000000000000000000:ℚ) (20142419957960,20163856480481), powerIntervalFromScaled (1677737369339058263/1000000000000000000:ℚ) (21415383418522,21440170412104)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7252159662309,7263158635253), powerIntervalFromScaled (111/128:ℚ) (7392640366588,7403182393155)⟩ ![
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (31602050292179,31774855092522), powerIntervalFromScaled (712102608217/411159552000:ℚ) (31864193132408,32039685737522)⟩,⟨powerIntervalFromScaled (239533110784840761/200000000000000000:ℚ) (13040261315161,13045520642207), powerIntervalFromScaled (1258459780793276379/1000000000000000000:ℚ) (14025984963366,14033195109168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31291661025302,31461296809007), powerIntervalFromScaled (70897614143/41115955200:ℚ) (31569725711298,31742199800342)⟩,⟨powerIntervalFromScaled (233325325447300761/200000000000000000:ℚ) (12545949303519,12550272537800), powerIntervalFromScaled (1228711187075276379/1000000000000000000:ℚ) (13540762480632,13546998678911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (35857975752034,36075647753710), powerIntervalFromScaled (126009508841/68526592000:ℚ) (36156653752089,36377568917809)⟩,⟨powerIntervalFromScaled (324651619981940761/200000000000000000:ℚ) (20399851336571,20421955783660), powerIntervalFromScaled (1692248098821976379/1000000000000000000:ℚ) (21688528578163,21714049755124)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7392640366588,7403182393155), powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734)⟩ ![
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (31864193132408,32039685737522), powerIntervalFromScaled (44680320361/25697472000:ℚ) (32127475432363,32305677918716)⟩,⟨powerIntervalFromScaled (603965401142639277/500000000000000000:ℚ) (13205083110444,13210660959454), powerIntervalFromScaled (317304282592959457/250000000000000000:ℚ) (14202788687291,14210360115357)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (31569725711298,31742199800342), powerIntervalFromScaled (296642737/171316480:ℚ) (31849084832685,32024422248052)⟩,⟨powerIntervalFromScaled (589242030087139277/500000000000000000:ℚ) (12734062394630,12738738432443), powerIntervalFromScaled (310272890826359457/250000000000000000:ℚ) (13742030555922,13748667584351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (36156653752089,36377568917809), powerIntervalFromScaled (23719483763/12848736000:ℚ) (36456635374833,36680819757809)⟩,⟨powerIntervalFromScaled (818588432126689277/500000000000000000:ℚ) (20657800966967,20680579645836), powerIntervalFromScaled (426682828570284457/250000000000000000:ℚ) (21962259725110,21988521916983)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7534545717630,7544613421734), powerIntervalFromScaled (113/128:ℚ) (7677877249538,7687453110039)⟩ ![
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (32127475432363,32305677918716), powerIntervalFromScaled (143533528667/82231910400:ℚ) (32391897680962,32572832179811)⟩,⟨powerIntervalFromScaled (1218151143470312009/1000000000000000000:ℚ) (13369841564440,13375740942363), powerIntervalFromScaled (127993003194968253/100000000000000000:ℚ) (14379565768870,14387501774229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (31849084832685,32024422248052), powerIntervalFromScaled (71490899617/41115955200:ℚ) (32129738984124,32307964813411)⟩,⟨powerIntervalFromScaled (1190312083502512009/1000000000000000000:ℚ) (12922600517257,12927634399339), powerIntervalFromScaled (125344329530968253/100000000000000000:ℚ) (13943778958438,13950822276523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (36456635374833,36680819757809), powerIntervalFromScaled (380994953893/205579776000:ℚ) (36757921181918,36985400898680)⟩,⟨powerIntervalFromScaled (1651067137717312009/1000000000000000000:ℚ) (20916255936349,20939715087908), powerIntervalFromScaled (172118690383658253/100000000000000000:ℚ) (22236563506600,22263573476484)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7677877249538,7687453110039), powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125)⟩ ![
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (32391897680962,32572832179811), powerIntervalFromScaled (360225080447/205579776000:ℚ) (32657460365427,32841149062655)⟩,⟨powerIntervalFromScaled (9826611767753759/8000000000000000:ℚ) (13534523403777,13540747249201), powerIntervalFromScaled (645299183356174639/500000000000000000:ℚ) (14556302399752,14564606205950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (32129738984124,32307964813411), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32411688758076,32592828155272)⟩,⟨powerIntervalFromScaled (9616884810283359/8000000000000000:ℚ) (13111550820409,13116947529309), powerIntervalFromScaled (632883137987024639/500000000000000000:ℚ) (14145994438911,14153449445871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (36757921181918,36985400898680), powerIntervalFromScaled (63746361263/34263296000:ℚ) (37060511733047,37291312963243)⟩,⟨powerIntervalFromScaled (13319430568518559/8000000000000000:ℚ) (21175203451950,21199349251010), powerIntervalFromScaled (867807378385574639/500000000000000000:ℚ) (22511426689983,22539191132736)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7822636484413,7831702836125), powerIntervalFromScaled (115/128:ℚ) (7968824932546,7977363967235)⟩ ![
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (32657460365427,32841149062655), powerIntervalFromScaled (723232678453/411159552000:ℚ) (32924163971307,33110629107249)⟩,⟨powerIntervalFromScaled (247691335864315257/200000000000000000:ℚ) (13699115496029,13705666679509), powerIntervalFromScaled (1301222017014130403/1000000000000000000:ℚ) (14732984912519,14741659671934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32411688758076,32592828155272), powerIntervalFromScaled (24028061697/13705318400:ℚ) (32694934744814,32879012930087)⟩,⟨powerIntervalFromScaled (242775903717295257/200000000000000000:ℚ) (13300900596761,13306665057022), powerIntervalFromScaled (1278060399297930403/1000000000000000000:ℚ) (14348663890741,14356535925679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (37060511733047,37291312963243), powerIntervalFromScaled (383961381263/205579776000:ℚ) (37364407585987,37598556572194)⟩,⟨powerIntervalFromScaled (335752363216715257/200000000000000000:ℚ) (21434630838765,21459469394246), powerIntervalFromScaled (1750014763508630403/1000000000000000000:ℚ) (22786836160473,22815361702897)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7968824932546,7977363967235), powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980)⟩ ![
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (32924163971307,33110629107249), powerIntervalFromScaled (10676694059/6046464000:ℚ) (33192008982481,33381272851764)⟩,⟨powerIntervalFromScaled (62427083204930769/50000000000000000:ℚ) (13863604847152,13870486171543), powerIntervalFromScaled (655900433179060063/500000000000000000:ℚ) (14909599778167,14918648572332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (32694934744814,32879012930087), powerIntervalFromScaled (18095206957/10278988800:ℚ) (32979477532449,33166519791927)⟩,⟨powerIntervalFromScaled (61280937072465769/50000000000000000:ℚ) (13490637279379,13496774357723), powerIntervalFromScaled (645162780187210063/500000000000000000:ℚ) (14551774346827,14560068688899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (37364407585987,37598556572194), powerIntervalFromScaled (96361148737/51394944000:ℚ) (37669609296581,37907132344111)⟩,⟨powerIntervalFromScaled (84628301278330769/50000000000000000:ℚ) (21694525537344,21720062892478), powerIntervalFromScaled (882193407796410063/500000000000000000:ℚ) (23062778918967,23092072120001)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8116444092612,8124437859980), powerIntervalFromScaled (117/128:ℚ) (8265495451865,8272925860511)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (33192008982481,33381272851764), powerIntervalFromScaled (728797713571/411159552000:ℚ) (33460995881177,33653080832551)⟩,⟨powerIntervalFromScaled (1258581321884135041/1000000000000000000:ℚ) (14027978598982,14035192799766), powerIntervalFromScaled (330583699843834343/250000000000000000:ℚ) (15086133603646,15095559443564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (32979477532449,33166519791927), powerIntervalFromScaled (14535494113/8223191040:ℚ) (33265317706937,33455349392495)⟩,⟨powerIntervalFromScaled (1237328176880935041/1000000000000000000:ℚ) (13680748438591,13687262944101), powerIntervalFromScaled (325640413842434343/250000000000000000:ℚ) (14755312976486,14764034845077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (37669609296581,37907132344111), powerIntervalFromScaled (128975936211/68526592000:ℚ) (37976117418767,38217040895473)⟩,⟨powerIntervalFromScaled (1706341353294135041/1000000000000000000:ℚ) (21954875101650,21981117234184), powerIntervalFromScaled (444682701416884343/250000000000000000:ℚ) (23339242079943,23369309430848)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8265495451865,8272925860511), powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692)⟩ ![
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (33460995881177,33653080832551), powerIntervalFromScaled (73158023113/41115955200:ℚ) (33731125147978,33926053584155)⟩,⟨powerIntervalFromScaled (317143887564221963/250000000000000000:ℚ) (14192224026817,14199773772437), powerIntervalFromScaled (266564740360827163/200000000000000000:ℚ) (15262573129481,15272378955944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (33265317706937,33455349392495), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33552455852104,33745502381150)⟩,⟨powerIntervalFromScaled (312251933208221963/250000000000000000:ℚ) (13871221778930,13878118463238), powerIntervalFromScaled (262953716300727163/200000000000000000:ℚ) (14959267082494,14968421637386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (37976117418767,38217040895473), powerIntervalFromScaled (194205511159/102789888000:ℚ) (38283932504587,38528282840677)⟩,⟨powerIntervalFromScaled (430021926003971963/250000000000000000:ℚ) (22215667196988,22242620019393), powerIntervalFromScaled (358609325491267163/200000000000000000:ℚ) (23616212869398,23647060793948)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8415980486316,8422829304692), powerIntervalFromScaled (119/128:ℚ) (8567900660916,8574149518260)⟩ ![
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (33731125147978,33926053584155), powerIntervalFromScaled (734362748689/411159552000:ℚ) (34002397261838,34200191639327)⟩,⟨powerIntervalFromScaled (63926212388656903/50000000000000000:ℚ) (14356328537088,14364216429281), powerIntervalFromScaled (335816865117832749/250000000000000000:ℚ) (15438905227473,15449093911388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33552455852104,33745502381150), powerIntervalFromScaled (73270756039/41115955200:ℚ) (33840892549659,34036979404924)⟩,⟨powerIntervalFromScaled (63032865909286903/50000000000000000:ℚ) (14062045136233,14069328693703), powerIntervalFromScaled (331736559257757749/250000000000000000:ℚ) (15163624098235,15173216439785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (38283932504587,38528282840677), powerIntervalFromScaled (22934955059/12092928000:ℚ) (38593055104205,38840858792048)⟩,⟨powerIntervalFromScaled (86690249171701903/50000000000000000:ℚ) (22476889597995,22504558957667), powerIntervalFromScaled (451833543935857749/250000000000000000:ℚ) (23893678622860,23925313477536)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8567900660916,8574149518260), powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993)⟩ ![
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (34002397261838,34200191639327), powerIntervalFromScaled (92143158281/51394944000:ℚ) (34274812700093,34475495529039)⟩,⟨powerIntervalFromScaled (1288427313949316383/1000000000000000000:ℚ) (14520279665087,14528508239214), powerIntervalFromScaled (338416490818265899/250000000000000000:ℚ) (15615116898478,15625691241183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (33840892549659,34036979404924), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34130628379207,34329781108536)⟩,⟨powerIntervalFromScaled (1272276842731416383/1000000000000000000:ℚ) (14253206474791,14260881542712), powerIntervalFromScaled (334773630305690899/250000000000000000:ℚ) (15368371584925,15378406754238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (38593055104205,38840858792048), powerIntervalFromScaled (16307393737/8565824000:ℚ) (38903485765917,39154769359858)⟩,⟨powerIntervalFromScaled (1747493098186016383/1000000000000000000:ℚ) (22738530186677,22766921866146), powerIntervalFromScaled (455398336588740899/250000000000000000:ℚ) (24171626783464,24204054857637)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8721257429731,8726887816993), powerIntervalFromScaled (121/128:ℚ) (8876052236115,8881045506863)⟩ ![
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (34274812700093,34475495529039), powerIntervalFromScaled (739927783807/411159552000:ℚ) (34548371938472,34751965782497)⟩,⟨powerIntervalFromScaled (1298284649245866353/1000000000000000000:ℚ) (14684065072784,14692636798162), powerIntervalFromScaled (1364019099156364861/1000000000000000000:ℚ) (15791195270243,15802158003831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34130628379207,34329781108536), powerIntervalFromScaled (24621347171/13705318400:ℚ) (34421663918273,34623908134412)⟩,⟨powerIntervalFromScaled (1283866217157266353/1000000000000000000:ℚ) (14444693884631,14452765043400), powerIntervalFromScaled (1351213334347864861/1000000000000000000:ℚ) (15573497228954,15583980208059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (38903485765917,39154769359858), powerIntervalFromScaled (392860663373/205579776000:ℚ) (39215225036165,39470015152341)⟩,⟨powerIntervalFromScaled (1761151955828266353/1000000000000000000:ℚ) (23000576950516,23029696667646), powerIntervalFromScaled (1835824036140764861/1000000000000000000:ℚ) (24450044900065,24483272416194)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8876052236115,8881045506863), powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193)⟩ ![
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (34548371938472,34751965782497), powerIntervalFromScaled (371355150683/205579776000:ℚ) (34823075451108,35029602927149)⟩,⟨powerIntervalFromScaled (1308096155050639583/1000000000000000000:ℚ) (14847672546691,14856589826930), powerIntervalFromScaled (274865351620089513/200000000000000000:ℚ) (15967127595305,15978481382943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (34421663918273,34623908134412), powerIntervalFromScaled (1483213685/822319104:ℚ) (34713999742309,34919361122706)⟩,⟨powerIntervalFromScaled (1295425353030739583/1000000000000000000:ℚ) (14636495578883,14644967352198), powerIntervalFromScaled (272660515531229513/200000000000000000:ℚ) (15778988839305,15789924551335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (39215225036165,39470015152341), powerIntervalFromScaled (197171938529/102789888000:ℚ) (39528273459553,39786596775704)⟩,⟨powerIntervalFromScaled (1774781464819939583/1000000000000000000:ℚ) (23263017980616,23292871388816), powerIntervalFromScaled (370005228591189513/200000000000000000:ℚ) (24728920625413,24762953739230)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9032286512874,9036623884193), powerIntervalFromScaled (123/128:ℚ) (9189961682432,9193624235803)⟩ ![
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (34823075451108,35029602927149), powerIntervalFromScaled (29819712757/16446382080:ℚ) (35098923710548,35308407488702)⟩,⟨powerIntervalFromScaled (1317861733663531493/1000000000000000000:ℚ) (15011089995817,15020355169148), powerIntervalFromScaled (692294415549955947/500000000000000000:ℚ) (16142901248973,16154648685230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (34713999742309,34919361122706), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35007636424716,35216140711310)⟩,⟨powerIntervalFromScaled (1306954162783631493/1000000000000000000:ℚ) (14828599891228,14837476746274), powerIntervalFromScaled (687681076680355947/500000000000000000:ℚ) (15984834345063,15996227654428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (39528273459553,39786596775704), powerIntervalFromScaled (131942363581/68526592000:ℚ) (39842631578857,40104514834144)⟩,⟨powerIntervalFromScaled (1788381534508031493/1000000000000000000:ℚ) (23525841469931,23556434158353), powerIntervalFromScaled (932099782822055947/500000000000000000:ℚ) (25008241714389,25043086515092)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9189961682432,9193624235803), powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162)⟩ ![
    ⟨⟨powerIntervalFromScaled (29819712757/16446382080:ℚ) (35098923710548,35308407488702), powerIntervalFromScaled (187068834121/102789888000:ℚ) (35375917187770,35588379991132)⟩,⟨powerIntervalFromScaled (663790644140170211/500000000000000000:ℚ) (15174305449652,15183920789264), powerIntervalFromScaled (10896915704273639/7812500000000000:ℚ) (16318503727352,16330647338520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35007636424716,35216140711310), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35302574536857,35514247535875)⟩,⟨powerIntervalFromScaled (659226279848570211/500000000000000000:ℚ) (15020995273434,15030281621076), powerIntervalFromScaled (43355998894416431/31250000000000000:ℚ) (16191021793000,16202877505567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (39842631578857,40104514834144), powerIntervalFromScaled (99327576107/51394944000:ℚ) (40158299935038,40423769929861)⟩,⟨powerIntervalFromScaled (900976037555620211/500000000000000000:ℚ) (23789035711500,23820373205250), powerIntervalFromScaled (58698256375622681/31250000000000000:ℚ) (25287996022271,25323658532715)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9349079156989,9352047839162), powerIntervalFromScaled (125/128:ℚ) (9509640338676,9511895962529)⟩ ![
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (35375917187770,35588379991132), powerIntervalFromScaled (751057854043/411159552000:ℚ) (35654056352187,35869520956698)⟩,⟨powerIntervalFromScaled (1337254722978567199/1000000000000000000:ℚ) (15337307056250,15347274770622), powerIntervalFromScaled (1404975788215307459/1000000000000000000:ℚ) (16493922645440,16506464889856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35302574536857,35514247535875), powerIntervalFromScaled (75050612461/41115955200:ℚ) (35598814648071,35813682229829)⟩,⟨powerIntervalFromScaled (1329920457887267199/1000000000000000000:ℚ) (15213670292981,15223370487952), powerIntervalFromScaled (1399391915528407459/1000000000000000000:ℚ) (16397539345250,16409862208527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (40158299935038,40423769929861), powerIntervalFromScaled (398793518113/205579776000:ℚ) (40475279067259,40744362663073)⟩,⟨powerIntervalFromScaled (1815492997705367199/1000000000000000000:ℚ) (24052589096766,24084676857101), powerIntervalFromScaled (1892459958852807459/1000000000000000000:ℚ) (25568171503066,25604657679953)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9509640338676,9511895962529), powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088)⟩ ![
    ⟨⟨powerIntervalFromScaled (751057854043/411159552000:ℚ) (35654056352187,35869520956698), powerIntervalFromScaled (376920185801/205579776000:ℚ) (35933341671661,36151830905952)⟩,⟨powerIntervalFromScaled (42090060709455979/31250000000000000:ℚ) (15500083080345,15510405313581), powerIntervalFromScaled (353775114810761539/250000000000000000:ℚ) (16669145735271,16682089003642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (35598814648071,35813682229829), powerIntervalFromScaled (37673627599/20557977600:ℚ) (35896357325693,36114445424391)⟩,⟨powerIntervalFromScaled (41917430384093479/31250000000000000:ℚ) (15406613630759,15416731971852), powerIntervalFromScaled (352840477771736539/250000000000000000:ℚ) (16604375277052,16617169980361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (40475279067259,40744362663073), powerIntervalFromScaled (66712788633/34263296000:ℚ) (40793569512891,41066293632030)⟩,⟨powerIntervalFromScaled (57156381694055979/31250000000000000:ℚ) (24316490113939,24349333538480), powerIntervalFromScaled (476636682962711539/250000000000000000:ℚ) (25848756207880,25886071941951)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9671646619711,9673169865088), powerIntervalFromScaled (127/128:ℚ) (9835099382543,9835870797095)⟩ ![
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (35933341671661,36151830905952), powerIntervalFromScaled (756622889161/411159552000:ℚ) (36213773612516,36435310357751)⟩,⟨powerIntervalFromScaled (271292570649698789/200000000000000000:ℚ) (15662621901514,15673300733676), powerIntervalFromScaled (1425179118116910241/1000000000000000000:ℚ) (16844160844108,16857507459839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (35896357325693,36114445424391), powerIntervalFromScaled (296642737/161239040:ℚ) (36195203135063,36416537748588)⟩,⟨powerIntervalFromScaled (270552883730338789/200000000000000000:ℚ) (15599814078829,15610354809093), powerIntervalFromScaled (1423301857200610241/1000000000000000000:ℚ) (16811517974555,16824789149216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (40793569512891,41066293632030), powerIntervalFromScaled (401759945483/205579776000:ℚ) (41113171807531,41389563433025)⟩,⟨powerIntervalFromScaled (368497127474298789/200000000000000000:ℚ) (24580727346370,24614331769299), powerIntervalFromScaled (1920604425644310241/1000000000000000000:ℚ) (26129738283319,26167889399545)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9835099382543,9835870797095), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756622889161/411159552000:ℚ) (36213773612516,36435310357751), powerIntervalFromScaled (296642737/160609200:ℚ) (36495352639545,36719959829271)⟩,⟨powerIntervalFromScaled (682998680625687231/500000000000000000:ℚ) (15824912012430,15835949459875), powerIntervalFromScaled (1435211660657108433/1000000000000000000:ℚ) (17018955932713,17032708152225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (36195203135063,36416537748588), powerIntervalFromScaled (296642737/160609200:ℚ) (36495352639545,36719959829271)⟩,⟨powerIntervalFromScaled (682070156753037231/500000000000000000:ℚ) (15793260538280,15804227845203), powerIntervalFromScaled (1435211660657108433/1000000000000000000:ℚ) (17018955932713,17032708152225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (41113171807531,41389563433025), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41434086485013,41714172660412)⟩,⟨powerIntervalFromScaled (927968590376437231/500000000000000000:ℚ) (24845289471017,24879660163283), powerIntervalFromScaled (1934632943771208433/1000000000000000000:ℚ) (26411105969965,26450098227738)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB1T2Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB1T2Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB1T2Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB1T2Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB1T2Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB1T2Pack4Fast.wy smallRowParametersB1T2Pack4Fast.wz smallRowParametersB1T2Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((311/100:ℚ)):ℝ)≤p → p≤(((78/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(296642737/321218400:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((4962723273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3934819273129/8000000000000:ℚ)):ℝ)*|v|^p+(((279321/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((311/100:ℚ)):ℝ)≤p → p≤(((78/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5071247273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4499479273129/8000000000000:ℚ)):ℝ)*|v|^p+(((9473/50000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((311/100:ℚ)):ℝ)≤p → p≤(((78/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5320470273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4363102273129/8000000000000:ℚ)):ℝ)*|v|^p+(((37039/200000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB1T0Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB1T1Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB1T2Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
