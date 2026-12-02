-- Prove2me | solution 1 for Hlawka310.small_row_band_8_packet_22_23_24_25
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:53:20.500914+00:00
-- url     : https://prove2.me/submissions/dfa196b5-6e8a-47d5-92f8-6e8be8fa53c1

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

def smallRowParametersB8T22Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(409375663/642436800:ℚ),(371798021/535364000:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(8170125273129/8000000000000:ℚ),(2467901273129/8000000000000:ℚ),(69161/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1808668148311,1822845858078), powerIntervalFromScaled (31885837/160609200:ℚ) (289895859243,294621026341)⟩,⟨powerIntervalFromScaled (14494792962037231/500000000000000000:ℚ) (57127923653,57553191940), powerIntervalFromScaled (709390394969301391/1000000000000000000:ℚ) (6060159673747,6064519566155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (963258959775,973606579121), powerIntervalFromScaled (1263498283/12848736000:ℚ) (62236363398,63696719436)⟩,⟨powerIntervalFromScaled (3111818169787231/500000000000000000:ℚ) (6055330909,6120099153), powerIntervalFromScaled (624466467073601391/1000000000000000000:ℚ) (5031598366817,5036563251513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (963258959775,973606579121), powerIntervalFromScaled (44982853/535364000:ℚ) (44099255068,45205083425)⟩,⟨powerIntervalFromScaled (2204962753287231/500000000000000000:ℚ) (3663491016,3705348714), powerIntervalFromScaled (624466467073601391/1000000000000000000:ℚ) (5031598366817,5036563251513)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (289895859243,294621026341), powerIntervalFromScaled (12240313/200761500:ℚ) (21847184706,22466962455)⟩,⟨powerIntervalFromScaled (261564426118510057/500000000000000000:ℚ) (3886244167425,3891521939172), powerIntervalFromScaled (910017226166502759/1000000000000000000:ℚ) (8714952660140,8716674057005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1263498283/12848736000:ℚ) (62236363398,63696719436), powerIntervalFromScaled (943419449/6424368000:ℚ) (149780394041,152681432036)⟩,⟨powerIntervalFromScaled (255053702639460057/500000000000000000:ℚ) (3745945528013,3751230814861), powerIntervalFromScaled (886924795476002759/1000000000000000000:ℚ) (8394245321121,8396355401933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44982853/535364000:ℚ) (44099255068,45205083425), powerIntervalFromScaled (18788821/107072800:ℚ) (221229281265,225112911368)⟩,⟨powerIntervalFromScaled (251432128672860057/500000000000000000:ℚ) (3668610281198,3673896502308), powerIntervalFromScaled (885075631874902759/1000000000000000000:ℚ) (8368728121011,8370868381567)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB8T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (21847184706,22466962455), powerIntervalFromScaled (306312941/1606092000:ℚ) (265500221950,269936081508)⟩,⟨powerIntervalFromScaled (106480319547161771/125000000000000000:ℚ) (7914328500359,7916987173898), powerIntervalFromScaled (7764737477143101/7812500000000000:ℚ) (9910945107417,9911072412410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (943419449/6424368000:ℚ) (149780394041,152681432036), powerIntervalFromScaled (6924014977/25697472000:ℚ) (565879599658,573349399045)⟩,⟨powerIntervalFromScaled (102687653077949271/125000000000000000:ℚ) (7506503158719,7509595292511), powerIntervalFromScaled (30659158629400529/31250000000000000:ℚ) (9725401848231,9725790691700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (221229281265,225112911368), powerIntervalFromScaled (5106487/16730125:ℚ) (743574466377,752451024180)⟩,⟨powerIntervalFromScaled (100448882763761771/125000000000000000:ℚ) (7268975681137,7272305732119), powerIntervalFromScaled (30435880856825529/31250000000000000:ℚ) (9622259630113,9622791672068)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (265500221950,269936081508), powerIntervalFromScaled (821016319/3212184000:ℚ) (504124159768,511048358220)⟩,⟨powerIntervalFromScaled (188733794282398207/200000000000000000:ℚ) (9189017268775,9190133288437), powerIntervalFromScaled (1012850026611516351/1000000000000000000:ℚ) (10187724051660,10187996516760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6924014977/25697472000:ℚ) (565879599658,573349399045), powerIntervalFromScaled (3399673427/10278988800:ℚ) (886494629888,896357467770)⟩,⟨powerIntervalFromScaled (181027612091398207/200000000000000000:ℚ) (8646876241250,8648681580458), powerIntervalFromScaled (982812088840716351/1000000000000000000:ℚ) (9750268739446,9750622823430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (743574466377,752451024180), powerIntervalFromScaled (396278647/1070728000:ℚ) (1134028869292,1145357055701)⟩,⟨powerIntervalFromScaled (176047620332778207/200000000000000000:ℚ) (8302089180642,8304307729415), powerIntervalFromScaled (965042602168816351/1000000000000000000:ℚ) (9494185610975,9494893257271)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/3212184000:ℚ) (504124159768,511048358220), powerIntervalFromScaled (74016923/256974720:ℚ) (654899968316,663102344098)⟩,⟨powerIntervalFromScaled (486028436714570491/500000000000000000:ℚ) (9595014935967,9595584539356), powerIntervalFromScaled (1007180109345327123/1000000000000000000:ℚ) (10104758207367,10104909635003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3399673427/10278988800:ℚ) (886494629888,896357467770), powerIntervalFromScaled (37147071451/102789888000:ℚ) (1076374678098,1087385983171)⟩,⟨powerIntervalFromScaled (464814254760920491/500000000000000000:ℚ) (8990264665713,8991638868242), powerIntervalFromScaled (968943062333327123/1000000000000000000:ℚ) (9550212927203,9550844056423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1134028869292,1145357055701), powerIntervalFromScaled (862020773/2141456000:ℚ) (1363109616535,1375570000846)⟩,⟨powerIntervalFromScaled (450405053877170491/500000000000000000:ℚ) (8586631299119,8588510283074), powerIntervalFromScaled (944189638392927123/1000000000000000000:ℚ) (9196413917698,9197520209176)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/256974720:ℚ) (654899968316,663102344098), powerIntervalFromScaled (257351689/803046000:ℚ) (827318342655,836786735516)⟩,⟨powerIntervalFromScaled (60813687104770377/62500000000000000:ℚ) (9608871403291,9609421917031), powerIntervalFromScaled (1008040041506485881/1000000000000000000:ℚ) (10117327596799,10117497298851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37147071451/102789888000:ℚ) (1076374678098,1087385983171), powerIntervalFromScaled (1679058693/4282912000:ℚ) (1286428138097,1298530825172)⟩,⟨powerIntervalFromScaled (57927786544420377/62500000000000000:ℚ) (8951018917595,8952443360388), powerIntervalFromScaled (965892570528285881/1000000000000000000:ℚ) (9506385961993,9507076986429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1363109616535,1375570000846), powerIntervalFromScaled (232871063/535364000:ℚ) (1615255883624,1628758398196)⟩,⟨powerIntervalFromScaled (55863864213020377/62500000000000000:ℚ) (8489634815055,8491631094103), powerIntervalFromScaled (937219076684585881/1000000000000000000:ℚ) (9097544789556,9098780407349)⟩⟩])))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (827318342655,836786735516), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1238823636239,1250693786140)⟩,⟨powerIntervalFromScaled (947704614833531759/1000000000000000000:ℚ) (9246396965700,9247437295457), powerIntervalFromScaled (1016113698948029659/1000000000000000000:ℚ) (10235576520009,10235919239215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1679058693/4282912000:ℚ) (1286428138097,1298530825172), powerIntervalFromScaled (23299041497/51394944000:ℚ) (1768294802225,1782339753585)⟩,⟨powerIntervalFromScaled (894540018089031759/1000000000000000000:ℚ) (8499587229715,8501571546458), powerIntervalFromScaled (970202719403829659/1000000000000000000:ℚ) (9568329130980,9568935417743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1615255883624,1628758398196), powerIntervalFromScaled (107041121/214145600:ℚ) (2190094578157,2205334416376)⟩,⟨powerIntervalFromScaled (852240551809931759/1000000000000000000:ℚ) (7919722985322,7922375719779), powerIntervalFromScaled (937319944851129659/1000000000000000000:ℚ) (9098973086661,9100206847090)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1238823636239,1250693786140), powerIntervalFromScaled (144618763/321218400:ℚ) (1741803100066,1755758650758)⟩,⟨powerIntervalFromScaled (92278275452155459/100000000000000000:ℚ) (8893855148870,8895352327819), powerIntervalFromScaled (991938403311474121/1000000000000000000:ℚ) (9882621982449,9882789535675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23299041497/51394944000:ℚ) (1768294802225,1782339753585), powerIntervalFromScaled (13224689339/25697472000:ℚ) (2334394327776,2349953498963)⟩,⟨powerIntervalFromScaled (86336326970105459/100000000000000000:ℚ) (8070948257704,8073432368298), powerIntervalFromScaled (938991286712874121/1000000000000000000:ℚ) (9122649611549,9123852536133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2190094578157,2205334416376), powerIntervalFromScaled (151167271/267682000:ℚ) (2861057220312,2877452463131)⟩,⟨powerIntervalFromScaled (81061337328425459/100000000000000000:ℚ) (7361820361704,7365058721407), powerIntervalFromScaled (896811309119674121/1000000000000000000:ℚ) (8531086043370,8533032390052)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1741803100066,1755758650758), powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215)⟩,⟨powerIntervalFromScaled (25332038993633677/31250000000000000:ℚ) (7361977672783,7365215875697), powerIntervalFromScaled (476754844996812769/500000000000000000:ℚ) (9329131543895,9330061839866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13224689339/25697472000:ℚ) (2334394327776,2349953498963), powerIntervalFromScaled (409375663/642436800:ℚ) (3727336713008,3744171307835)⟩,⟨powerIntervalFromScaled (23161069947946177/31250000000000000:ℚ) (6460016700702,6464071165852), powerIntervalFromScaled (447125283611312769/500000000000000000:ℚ) (8495575688046,8497564828474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2861057220312,2877452463131), powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030)⟩,⟨powerIntervalFromScaled (10373572684605901/15625000000000000:ℚ) (5501823372939,5506545782609), powerIntervalFromScaled (420792138984512769/500000000000000000:ℚ) (7775686113286,7778495605955)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T22Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215), powerIntervalFromScaled (674132563/803046000:ℚ) (6816645239409,6828583803731)⟩,⟨powerIntervalFromScaled (4448316196269/10000000000000:ℚ) (3067732647566,3072942222495), powerIntervalFromScaled (879316653420968241/1000000000000000000:ℚ) (8289414865571,8291648217636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (409375663/642436800:ℚ) (3727336713008,3744171307835), powerIntervalFromScaled (11337850441/12848736000:ℚ) (7603577842130,7613095772538)⟩,⟨powerIntervalFromScaled (1831902113731/5000000000000:ℚ) (2311538790136,2316405405220), powerIntervalFromScaled (809872335251668241/1000000000000000000:ℚ) (7352005334854,7355253467422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030), powerIntervalFromScaled (510724979/535364000:ℚ) (9019616613098,9023867264983)⟩,⟨powerIntervalFromScaled (2253032735017/10000000000000:ℚ) (1137291675699,1140847377050), powerIntervalFromScaled (732587035729768241/1000000000000000000:ℚ) (6351379302684,6355520358295)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6816645239409,6828583803731), powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (86859913941375729/125000000000000000:ℚ) (5880181745184,5884666900700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11337850441/12848736000:ℚ) (7603577842130,7613095772538), powerIntervalFromScaled (2414697937/2141456000:ℚ) (12992567123536,13008179039579)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (77023256407363229/125000000000000000:ℚ) (4934571142495,4939578395333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9019616613098,9023867264983), powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (59322771770263229/125000000000000000:ℚ) (3371556348027,3376823937486)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB8T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974), powerIntervalFromScaled (1090913437/803046000:ℚ) (19500633133216,19560466613866)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (581221784919002759/1000000000000000000:ℚ) (4531498395366,4536651703840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/2141456000:ℚ) (12992567123536,13008179039579), powerIntervalFromScaled (17638524803/12848736000:ℚ) (19951338740735,20014652807263)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (626640404258702759/1000000000000000000:ℚ) (5057170141688,5062123410867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948), powerIntervalFromScaled (157715779/107072800:ℚ) (23263081840577,23353351086527)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (960510232185102759/1000000000000000000:ℚ) (9429211739402,9430007527272)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19500633133216,19560466613866), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23791070911742,23885847826117)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (660310591773201391/1000000000000000000:ℚ) (5458382689245,5463129996149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17638524803/12848736000:ℚ) (19951338740735,20014652807263), powerIntervalFromScaled (12809128929/8565824000:ℚ) (24041191147863,24138122443708)⟩,⟨powerIntervalFromScaled (24560893175793181/1000000000000000000:ℚ) (44856361630,45205973460), powerIntervalFromScaled (685538053532301391/1000000000000000000:ℚ) (5765230686067,5769791724702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23263081840577,23353351086527), powerIntervalFromScaled (429021187/267682000:ℚ) (27963650543560,28095868522916)⟩,⟨powerIntervalFromScaled (355735203159993181/1000000000000000000:ℚ) (2214224885499,2219023663168), powerIntervalFromScaled (1081312661453101391/1000000000000000000:ℚ) (11206091382619,11207926488204)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23791070911742,23885847826117), powerIntervalFromScaled (4988825059/3212184000:ℚ) (26110268377406,26225472068147)⟩,⟨powerIntervalFromScaled (27173061764002663/100000000000000000:ℚ) (1494751904204,1498836857009), powerIntervalFromScaled (163274747044357311/250000000000000000:ℚ) (5371641217572,5376436750336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12809128929/8565824000:ℚ) (24041191147863,24138122443708), powerIntervalFromScaled (16001022151/10278988800:ℚ) (26241592503247,26357982210336)⟩,⟨powerIntervalFromScaled (29674264125212663/100000000000000000:ℚ) (1699622280722,1703952814914), powerIntervalFromScaled (166587500599082311/250000000000000000:ℚ) (5531360277512,5536065477283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (27963650543560,28095868522916), powerIntervalFromScaled (1785548227/1070728000:ℚ) (30490285188197,30646607819512)⟩,⟨powerIntervalFromScaled (68898858082182663/100000000000000000:ℚ) (5807608820534,5812142263218), powerIntervalFromScaled (273803140828482311/250000000000000000:ℚ) (11416532671412,11418707727009)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (4988825059/3212184000:ℚ) (26110268377406,26225472068147), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (177823418870187231/500000000000000000:ℚ) (2213422610777,2218220804003), powerIntervalFromScaled (380845187124748209/500000000000000000:ℚ) (6722772368921,6726606649514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16001022151/10278988800:ℚ) (26241592503247,26357982210336), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (184389625162237231/500000000000000000:ℚ) (2333648828949,2338530027130), powerIntervalFromScaled (380845187124748209/500000000000000000:ℚ) (6722772368921,6726606649514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (30490285188197,30646607819512), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (396824259409737231/500000000000000000:ℚ) (7138157144497,7141613496594), powerIntervalFromScaled (612538883190498209/500000000000000000:ℚ) (13440673647631,13446389987666)⟩⟩])))

private theorem firstRRChecked : firstRR.check smallRowParametersB8T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T22Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T22Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1808668148311,1822845858078), powerIntervalFromScaled (322836769/535364000:ℚ) (3303171200440,3319920966580)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (346238994330401391/1000000000000000000:ℚ) (2128533817805,2133267779259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (963258959775,973606579121), powerIntervalFromScaled (380041987/755808000:ℚ) (2218758373212,2234065018836)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (430779913184001391/1000000000000000000:ℚ) (2927404340802,2932572772271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (963258959775,973606579121), powerIntervalFromScaled (221487453/428291200:ℚ) (2359423232668,2375033565409)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (430779913184001391/1000000000000000000:ℚ) (2927404340802,2932572772271)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3303171200440,3319920966580), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4235517012213,4252164467553)⟩,⟨powerIntervalFromScaled (50079550863610057/500000000000000000:ℚ) (348571224004,350255268864), powerIntervalFromScaled (394500988765997333/1000000000000000000:ℚ) (2574832946472,2579854255190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380041987/755808000:ℚ) (2218758373212,2234065018836), powerIntervalFromScaled (4989435291/8565824000:ℚ) (3061738692182,3078330888064)⟩,⟨powerIntervalFromScaled (108771229838060057/500000000000000000:ℚ) (1080600468381,1084058517991), powerIntervalFromScaled (502942271488797333/1000000000000000000:ℚ) (3669440533775,3674726757199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2359423232668,2375033565409), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3314324630844,3331079680869)⟩,⟨powerIntervalFromScaled (96133790197810057/500000000000000000:ℚ) (902448864111,905571043549), powerIntervalFromScaled (488875785543197333/1000000000000000000:ℚ) (3520700189777,3525981634451)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4235517012213,4252164467553), powerIntervalFromScaled (1524218139/2141456000:ℚ) (4749196670819,4765371630133)⟩,⟨powerIntervalFromScaled (123191488259058537/500000000000000000:ℚ) (1295785261530,1299592999064), powerIntervalFromScaled (38427967603203311/100000000000000000:ℚ) (2478099314691,2483068506659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4989435291/8565824000:ℚ) (3061738692182,3078330888064), powerIntervalFromScaled (31983490061/51394944000:ℚ) (3538929794549,3555755517551)⟩,⟨powerIntervalFromScaled (183672293888158537/500000000000000000:ℚ) (2320417561144,2325290068741), powerIntervalFromScaled (50165750803513311/100000000000000000:ℚ) (3655775180189,3661061331175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3314324630844,3331079680869), powerIntervalFromScaled (5545143123/8565824000:ℚ) (3858375692398,3875190678098)⟩,⟨powerIntervalFromScaled (167700535860808537/500000000000000000:ℚ) (2032045639462,2036700672151), powerIntervalFromScaled (47639891416893311/100000000000000000:ℚ) (3390399922479,3395669776882)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (1524218139/2141456000:ℚ) (4749196670819,4765371630133), powerIntervalFromScaled (120138137/160609200:ℚ) (5294975297381,5310370635765)⟩,⟨powerIntervalFromScaled (274948657315995661/1000000000000000000:ℚ) (1520644053448,1524762164851), powerIntervalFromScaled (405635456450502759/1000000000000000000:ℚ) (2681524316440,2686597058152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31983490061/51394944000:ℚ) (3538929794549,3555755517551), powerIntervalFromScaled (4253796047/6424368000:ℚ) (4053893119428,4070641274482)⟩,⟨powerIntervalFromScaled (398921593444295661/1000000000000000000:ℚ) (2617028410423,2622070805320), powerIntervalFromScaled (526662144077502759/1000000000000000000:ℚ) (3924592190746,3929866631544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5545143123/8565824000:ℚ) (3858375692398,3875190678098), powerIntervalFromScaled (739617643/1070728000:ℚ) (4447628910713,4464113865602)⟩,⟨powerIntervalFromScaled (359574334332295661/1000000000000000000:ℚ) (2249168678282,2253992508656), powerIntervalFromScaled (494717554292602759/1000000000000000000:ℚ) (3582236520091,3587521014869)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5294975297381,5310370635765), powerIntervalFromScaled (3281307341/4282912000:ℚ) (5579997343668,5594881783821)⟩,⟨powerIntervalFromScaled (39918498268249271/125000000000000000:ℚ) (1891744283577,1896272707701), powerIntervalFromScaled (95907824403814257/250000000000000000:ℚ) (2472002509502,2476968237157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4253796047/6424368000:ℚ) (4053893119428,4070641274482), powerIntervalFromScaled (70107615067/102789888000:ℚ) (4325680246577,4342264412553)⟩,⟨powerIntervalFromScaled (55576215409099271/125000000000000000:ℚ) (3065500653912,3070709647734), powerIntervalFromScaled (126934878852639257/250000000000000000:ℚ) (3720607725789,3725893573580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4447628910713,4464113865602), powerIntervalFromScaled (12205680309/17131648000:ℚ) (4759382810256,4775545741585)⟩,⟨powerIntervalFromScaled (50160198796199271/125000000000000000:ℚ) (2639643130146,2644696422904), powerIntervalFromScaled (117091484070514257/250000000000000000:ℚ) (3307330851526,3312589579863)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (3281307341/4282912000:ℚ) (5579997343668,5594881783821), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5873157370976,5887447108467)⟩,⟨powerIntervalFromScaled (161376121374849461/500000000000000000:ℚ) (1921232579139,1925788819151), powerIntervalFromScaled (192608874013865701/500000000000000000:ℚ) (2486928508928,2491902679611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70107615067/102789888000:ℚ) (4325680246577,4342264412553), powerIntervalFromScaled (12025748897/17131648000:ℚ) (4607076732405,4623409017815)⟩,⟨powerIntervalFromScaled (224578025907449461/500000000000000000:ℚ) (3111332714577,3116553175225), powerIntervalFromScaled (255324728868415701/500000000000000000:ℚ) (3751753407383,3757038530923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12205680309/17131648000:ℚ) (4759382810256,4775545741585), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5082645421504,5098376091723)⟩,⟨powerIntervalFromScaled (200829672212049461/500000000000000000:ℚ) (2643268643284,2648323657199), powerIntervalFromScaled (233639600684465701/500000000000000000:ℚ) (3296142778080,3301399780597)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5873157370976,5887447108467), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6174491614265,6188100580110)⟩,⟨powerIntervalFromScaled (64575221759727449/200000000000000000:ℚ) (1922308231187,1926865473488), powerIntervalFromScaled (23971108457561151/62500000000000000:ℚ) (2471123118392,2476088344580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12025748897/17131648000:ℚ) (4607076732405,4623409017815), powerIntervalFromScaled (74201371697/102789888000:ℚ) (4898135269234,4914124545670)⟩,⟨powerIntervalFromScaled (90054742448527449/200000000000000000:ℚ) (3122632686935,3127855825182), powerIntervalFromScaled (31884112448629901/62500000000000000:ℚ) (3746356810458,3751642086166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5082645421504,5098376091723), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5417482553393,5432666654962)⟩,⟨powerIntervalFromScaled (79683900262687449/200000000000000000:ℚ) (2612225001983,2617265046086), powerIntervalFromScaled (28911808141761151/62500000000000000:ℚ) (3247992882660,3253241833017)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6174491614265,6188100580110), powerIntervalFromScaled (878544601/1070728000:ℚ) (6484035636338,6496875531301)⟩,⟨powerIntervalFromScaled (79936693703546751/250000000000000000:ℚ) (1895191241846,1899722951340), powerIntervalFromScaled (11831936066200529/31250000000000000:ℚ) (2425058453249,2429996778851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74201371697/102789888000:ℚ) (4898135269234,4914124545670), powerIntervalFromScaled (19062062503/25697472000:ℚ) (5198907351910,5214459313895)⟩,⟨powerIntervalFromScaled (111997099138696751/250000000000000000:ℚ) (3099541044543,3104758648229), powerIntervalFromScaled (3955137411105601/7812500000000000:ℚ) (3704777783991,3710063856589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5417482553393,5432666654962), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5763958457116,5778477691017)⟩,⟨powerIntervalFromScaled (97896639710646751/250000000000000000:ℚ) (2547132439224,2552139366123), powerIntervalFromScaled (14197589381425529/31250000000000000:ℚ) (3163678792721,3168911164537)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6484035636338,6496875531301), powerIntervalFromScaled (431016251/513949440:ℚ) (6801824355083,6813804682723)⟩,⟨powerIntervalFromScaled (62678667792338207/200000000000000000:ℚ) (1840510400508,1844988919177), powerIntervalFromScaled (370503379834457037/1000000000000000000:ℚ) (2349580986456,2354472506238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19062062503/25697472000:ℚ) (5198907351910,5214459313895), powerIntervalFromScaled (26098376109/34263296000:ℚ) (5509443336971,5524460559143)⟩,⟨powerIntervalFromScaled (88465550263938207/200000000000000000:ℚ) (3042576602991,3047779493060), powerIntervalFromScaled (499016208277257037/1000000000000000000:ℚ) (3627731486828,3633017259141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5763958457116,5778477691017), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6122135906197,6135868056819)⟩,⟨powerIntervalFromScaled (76237400310418207/200000000000000000:ℚ) (2449060922371,2454013420175), powerIntervalFromScaled (442511097756657037/1000000000000000000:ℚ) (3044416450028,3049619839107)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6801824355083,6813804682723), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7127892069038,7138920167585)⟩,⟨powerIntervalFromScaled (303847072720933409/1000000000000000000:ℚ) (1759303888140,1763699082425), powerIntervalFromScaled (359217613298216351/1000000000000000000:ℚ) (2245914556221,2250736086705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26098376109/34263296000:ℚ) (5509443336971,5524460559143), powerIntervalFromScaled (40171003321/51394944000:ℚ) (5829792497385,5844174489221)⟩,⟨powerIntervalFromScaled (433321640557333409/1000000000000000000:ℚ) (2952634126465,2957810654464), powerIntervalFromScaled (488455715109416351/1000000000000000000:ℚ) (3516288168003,3521569334970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6122135906197,6135868056819), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6492076270349,6504895277008)⟩,⟨powerIntervalFromScaled (367249561778633409/1000000000000000000:ℚ) (2319542013481,2324413942181), powerIntervalFromScaled (427186458186816351/1000000000000000000:ℚ) (2891851268119,2897007759388)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7127892069038,7138920167585), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7462272481413,7472253554523)⟩,⟨powerIntervalFromScaled (145570876193320491/500000000000000000:ℚ) (1653030489512,1657308456448), powerIntervalFromScaled (344803318418327123/1000000000000000000:ℚ) (2115671534120,2120395343503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40171003321/51394944000:ℚ) (5829792497385,5844174489221), powerIntervalFromScaled (82388884957/102789888000:ℚ) (6160003073314,6173646331550)⟩,⟨powerIntervalFromScaled (210501237341970491/500000000000000000:ℚ) (2830988839183,2836123428615), powerIntervalFromScaled (474613275583627123/1000000000000000000:ℚ) (3371878659967,3377146289435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6492076270349,6504895277008), powerIntervalFromScaled (2887293687/3426329600:ℚ) (6873839583752,6885615609083)⟩,⟨powerIntervalFromScaled (174902773465320491/500000000000000000:ℚ) (2160592582673,2165351363107), powerIntervalFromScaled (408384898287227123/1000000000000000000:ℚ) (2708078613314,2713163198695)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7462272481413,7472253554523), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7804998722702,7813835869167)⟩,⟨powerIntervalFromScaled (17207130019451627/62500000000000000:ℚ) (1523593053623,1527714901230), powerIntervalFromScaled (327302790196785881/1000000000000000000:ℚ) (1960873482579,1965466092027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82388884957/102789888000:ℚ) (6160003073314,6173646331550), powerIntervalFromScaled (3518156803/4282912000:ℚ) (6500122319282,6512920378170)⟩,⟨powerIntervalFromScaled (25337851838182877/62500000000000000:ℚ) (2679308360439,2684380096770), powerIntervalFromScaled (457529731006685881/1000000000000000000:ℚ) (3196306121498,3201545286908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2887293687/3426329600:ℚ) (6873839583752,6885615609083), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7267484608312,7278084103744)⟩,⟨powerIntervalFromScaled (20555578553345377/62500000000000000:ℚ) (1974753293982,1979358364330), powerIntervalFromScaled (386146079962885881/1000000000000000000:ℚ) (2495675744156,2500654802928)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7804998722702,7813835869167), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (173595063865012769/500000000000000000:ℚ) (2137068552862,2141809189010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/4282912000:ℚ) (6500122319282,6512920378170), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (238838884036012769/500000000000000000:ℚ) (3403684229563,3408955590263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7267484608312,7278084103744), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (200470769584512769/500000000000000000:ℚ) (2636380810678,2641432548586)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14424495273099,14448755601159)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3171855601159/10000000000000:ℚ) (1873087606498,1877598091466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (14648227039/12848736000:ℚ) (13307477845322,13324931907384)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (224289414881968241/1000000000000000000:ℚ) (1129833999047,1133377091066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15196313775478,15225512285644)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (987153071411/2500000000000:ℚ) (2578263421106,2583286481004)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14424495273099,14448755601159), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15405464816950,15436033061298)⟩,⟨powerIntervalFromScaled (112718317574420491/500000000000000000:ℚ) (1138273796447,1141831153103), powerIntervalFromScaled (361753344467885881/1000000000000000000:ℚ) (2269078426528,2273916181404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14648227039/12848736000:ℚ) (13307477845322,13324931907384), powerIntervalFromScaled (1189015421/1007744000:ℚ) (14341852123630,14365594815777)⟩,⟨powerIntervalFromScaled (56867446185570491/500000000000000000:ℚ) (419582577191,421497461528), powerIntervalFromScaled (254709519915785881/1000000000000000000:ℚ) (1360156359945,1364058290404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15196313775478,15225512285644), powerIntervalFromScaled (10750315417/8565824000:ℚ) (16408220766907,16445535186540)⟩,⟨powerIntervalFromScaled (151309242693370491/500000000000000000:ℚ) (1748936741960,1753320915983), powerIntervalFromScaled (462703556992085881/1000000000000000000:ℚ) (3249166971663,3254416130497)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15405464816950,15436033061298), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16421461131112,16458866559451)⟩,⟨powerIntervalFromScaled (55988057785798207/200000000000000000:ℚ) (1561081887063,1565250520827), powerIntervalFromScaled (429906704751616351/1000000000000000000:ℚ) (2918752395137,2923917978314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1189015421/1007744000:ℚ) (14341852123630,14365594815777), powerIntervalFromScaled (31343332393/25697472000:ℚ) (15418260949467,15448913423358)⟩,⟨powerIntervalFromScaled (34715803919398207/200000000000000000:ℚ) (777396802325,780253441221), powerIntervalFromScaled (328911391142316351/1000000000000000000:ℚ) (1974947161952,1979552405353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/8565824000:ℚ) (16408220766907,16445535186540), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17670613104088,17716821103936)⟩,⟨powerIntervalFromScaled (76043176784938207/200000000000000000:ℚ) (2439964931544,2444912098594), powerIntervalFromScaled (555702159200116351/1000000000000000000:ℚ) (4244212975607,4249439205967)⟩⟩])

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16421461131112,16458866559451), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16942652380311,16983679033950)⟩,⟨powerIntervalFromScaled (89050110263871751/250000000000000000:ℚ) (2218450314531,2223252163463), powerIntervalFromScaled (3430148585468101/7812500000000000:ℚ) (3009834269978,3015028011405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31343332393/25697472000:ℚ) (15418260949467,15448913423358), powerIntervalFromScaled (42473402629/34263296000:ℚ) (15972307323050,16006653251674)⟩,⟨powerIntervalFromScaled (63970105722746751/250000000000000000:ℚ) (1369286816163,1373201747358), powerIntervalFromScaled (166677949566561/488281250000000:ℚ) (2084891109798,2089590166969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17670613104088,17716821103936), powerIntervalFromScaled (22616024897/17131648000:ℚ) (18320838476166,18371791886203)⟩,⟨powerIntervalFromScaled (120278909588271751/250000000000000000:ℚ) (3439476538662,3444751588072), powerIntervalFromScaled (18058447005163029/31250000000000000:ℚ) (4493432859163,4498597369653)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16942652380311,16983679033950), powerIntervalFromScaled (331943657/256974720:ℚ) (17472669435567,17517454588648)⟩,⟨powerIntervalFromScaled (76114280968147449/200000000000000000:ℚ) (2443293689556,2448242813085), powerIntervalFromScaled (29201183205211151/62500000000000000:ℚ) (3295522638929,3300779544192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42473402629/34263296000:ℚ) (15972307323050,16006653251674), powerIntervalFromScaled (64733543101/51394944000:ℚ) (16536956292590,16575157672820)⟩,⟨powerIntervalFromScaled (56707379822927449/200000000000000000:ℚ) (1590424528131,1594628876940), powerIntervalFromScaled (23311827481286151/62500000000000000:ℚ) (2372611971399,2377518137629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22616024897/17131648000:ℚ) (18320838476166,18371791886203), powerIntervalFromScaled (11493911459/8565824000:ℚ) (18983800755995,19039702323206)⟩,⟨powerIntervalFromScaled (103678002885247449/200000000000000000:ℚ) (3834998265789,3840279639700), powerIntervalFromScaled (38715231546198651/62500000000000000:ℚ) (4972672360272,4977663299309)⟩⟩])

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17472669435567,17517454588648), powerIntervalFromScaled (5610017971/4282912000:ℚ) (18011534773811,18060217319910)⟩,⟨powerIntervalFromScaled (201691948576549461/500000000000000000:ℚ) (2659839984873,2664902774977), powerIntervalFromScaled (246929607192765701/500000000000000000:ℚ) (3573173896204,3578458037731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64733543101/51394944000:ℚ) (16536956292590,16575157672820), powerIntervalFromScaled (131513964517/102789888000:ℚ) (17112238316794,17154459331474)⟩,⟨powerIntervalFromScaled (154906291427699461/500000000000000000:ℚ) (1809915297544,1814363040389), powerIntervalFromScaled (201641707770965701/500000000000000000:ℚ) (2658873557204,2663935897888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (18983800755995,19039702323206), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19659537383505,19720592567210)⟩,⟨powerIntervalFromScaled (277248514597949461/500000000000000000:ℚ) (4230793255623,4236022224052), powerIntervalFromScaled (329948369557765701/500000000000000000:ℚ) (5453393044216,5458143179152)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (31/64:ℚ) (2044315711833,2059188713944)⟩ ![
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (18011534773811,18060217319910), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18284292502603,18334976332215)⟩,⟨powerIntervalFromScaled (55156353162293633/125000000000000000:ℚ) (3031776916683,3036976845380), powerIntervalFromScaled (122811615143714257/250000000000000000:ℚ) (3545632097226,3550914962278)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131513964517/102789888000:ℚ) (17112238316794,17154459331474), powerIntervalFromScaled (265074807349/205579776000:ℚ) (17403876135145,17448169212409)⟩,⟨powerIntervalFromScaled (43915147449581133/125000000000000000:ℚ) (2174261741986,2179030896232), powerIntervalFromScaled (100641437148564257/250000000000000000:ℚ) (2651974280856,2657033398486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19659537383505,19720592567210), powerIntervalFromScaled (47091039899/34263296000:ℚ) (20002207642329,20065917521090)⟩,⟨powerIntervalFromScaled (75756385783468633/125000000000000000:ℚ) (4816624912044,4821679974527), powerIntervalFromScaled (166085144865589257/250000000000000000:ℚ) (5507045467570,5511764851072)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2044315711833,2059188713944), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18284292502603,18334976332215), powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773)⟩,⟨powerIntervalFromScaled (56485676848549271/125000000000000000:ℚ) (3138950275898,3144177177117), powerIntervalFromScaled (502973666669604423/1000000000000000000:ℚ) (3669774668450,3675060892729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265074807349/205579776000:ℚ) (17403876135145,17448169212409), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17698183461991,17744590456872)⟩,⟨powerIntervalFromScaled (45480472255324271/125000000000000000:ℚ) (2288230622292,2293081534947), powerIntervalFromScaled (416233607179504423/1000000000000000000:ℚ) (2784332861889,2789449391177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47091039899/34263296000:ℚ) (20002207642329,20065917521090), powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814)⟩,⟨powerIntervalFromScaled (77959616095124271/125000000000000000:ℚ) (5022321214350,5027290266964), powerIntervalFromScaled (683224786273704423/1000000000000000000:ℚ) (5736874677007,5741453931196)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (33/64:ℚ) (2344290271583,2359869817094)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18836471848834,18891264415150)⟩,⟨powerIntervalFromScaled (231058451039413357/500000000000000000:ℚ) (3243159438310,3248407523997), powerIntervalFromScaled (514301565047402759/1000000000000000000:ℚ) (3790957956109,3796241640589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17698183461991,17744590456872), powerIntervalFromScaled (269168563979/205579776000:ℚ) (17995163996126,18043727030511)⟩,⟨powerIntervalFromScaled (188004093397613357/500000000000000000:ℚ) (2400676700237,2405600280199), powerIntervalFromScaled (429547826583502759/1000000000000000000:ℚ) (2915198885238,2920363287903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814), powerIntervalFromScaled (47834635941/34263296000:ℚ) (20697174915956,20766351621870)⟩,⟨powerIntervalFromScaled (320499185562513357/500000000000000000:ℚ) (5227080463574,5231951884968), powerIntervalFromScaled (701810285719402759/1000000000000000000:ℚ) (5965932291928,5970358737069)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2344290271583,2359869817094), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18836471848834,18891264415150), powerIntervalFromScaled (1017399767/755808000:ℚ) (19115898927692,19172799342724)⟩,⟨powerIntervalFromScaled (471942088356804321/1000000000000000000:ℚ) (3344231822054,3349495858286), powerIntervalFromScaled (525226664636256673/1000000000000000000:ℚ) (3908998162316,3914274022832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (269168563979/205579776000:ℚ) (17995163996126,18043727030511), powerIntervalFromScaled (135607721147/102789888000:ℚ) (18294821413177,18345582874439)⟩,⟨powerIntervalFromScaled (387811303086004321/1000000000000000000:ℚ) (2511390534673,2516378264562), powerIntervalFromScaled (442505017807756673/1000000000000000000:ℚ) (3044355433277,3049558805832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47834635941/34263296000:ℚ) (20697174915956,20766351621870), powerIntervalFromScaled (1417836293/1007744000:ℚ) (21049480988807,21121470486914)⟩,⟨powerIntervalFromScaled (658012395069004321/1000000000000000000:ℚ) (5430692463384,5435455381759), powerIntervalFromScaled (720093779055256673/1000000000000000000:ℚ) (6193999931326,6198261686397)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (35/64:ℚ) (2666704379162,2682847539836)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (19115898927692,19172799342724), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19397554559381,19456598738885)⟩,⟨powerIntervalFromScaled (120339464637358529/250000000000000000:ℚ) (3442002775113,3447278064599), powerIntervalFromScaled (535745567372133969/1000000000000000000:ℚ) (4023719176825,4028982527284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (135607721147/102789888000:ℚ) (18294821413177,18345582874439), powerIntervalFromScaled (91087440203/68526592000:ℚ) (18597159365918,18650161905564)⟩,⟨powerIntervalFromScaled (99812526774483529/250000000000000000:ℚ) (2620172731967,2625216658837), powerIntervalFromScaled (455101884040033969/1000000000000000000:ℚ) (3171595049578,3176829113914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (21049480988807,21121470486914), powerIntervalFromScaled (48578231983/34263296000:ℚ) (21405008009637,21479863656203)⟩,⟨powerIntervalFromScaled (168679016165233529/250000000000000000:ℚ) (5632954087570,5637598372223), powerIntervalFromScaled (738072059103933969/1000000000000000000:ℚ) (6420866065237,6424952040201)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2666704379162,2682847539836), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19397554559381,19456598738885), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19681441436970,19742665492227)⟩,⟨powerIntervalFromScaled (490361176830595661/1000000000000000000:ℚ) (3536315276269,3541597640094), powerIntervalFromScaled (272927481544490211/500000000000000000:ℚ) (4134952295407,4140199030230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91087440203/68526592000:ℚ) (18597159365918,18650161905564), powerIntervalFromScaled (68827299731/51394944000:ℚ) (18902181484590,18957468016926)⟩,⟨powerIntervalFromScaled (410321657484295661/1000000000000000000:ℚ) (2726833289946,2731926014631), powerIntervalFromScaled (233667607779440211/500000000000000000:ℚ) (3296719159790,3301976252547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (21405008009637,21479863656203), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21763760435961,21841535913017)⟩,⟨powerIntervalFromScaled (691106521856195661/1000000000000000000:ℚ) (5833668900376,5838185152615), powerIntervalFromScaled (377871002583990211/500000000000000000:ℚ) (6646325661340,6650225548781)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (73/128:ℚ) (2923393184544,2939856290440)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19681441436970,19742665492227), powerIntervalFromScaled (70347539471/51394944000:ℚ) (19824222430529,19886550026255)⟩,⟨powerIntervalFromScaled (12723237242009291/25000000000000000:ℚ) (3733334384730,3738619981636), powerIntervalFromScaled (54110637987883311/100000000000000000:ℚ) (4082585119450,4087840219041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68827299731/51394944000:ℚ) (18902181484590,18957468016926), powerIntervalFromScaled (184221758721/137053184000:ℚ) (19055700234513,19112144937821)⟩,⟨powerIntervalFromScaled (10775087361059291/25000000000000000:ℚ) (2929620928820,2934790084093), powerIntervalFromScaled (46366587103543311/100000000000000000:ℚ) (3259028941675,3264279827612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21763760435961,21841535913017), powerIntervalFromScaled (98271858029/68526592000:ℚ) (21944347561519,22023603185926)⟩,⟨powerIntervalFromScaled (17929034739486791/25000000000000000:ℚ) (6157240541229,6161529667020), powerIntervalFromScaled (75481169584593311/100000000000000000:ℚ) (6634394481468,6638304494850)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (2923393184544,2939856290440), powerIntervalFromScaled (37/64:ℚ) (3011810428243,3028359400294)⟩ ![
    ⟨⟨powerIntervalFromScaled (70347539471/51394944000:ℚ) (19824222430529,19886550026255), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19967562238801,20031002475741)⟩,⟨powerIntervalFromScaled (256613590920572957/500000000000000000:ℚ) (3779411392645,3784695561709), powerIntervalFromScaled (2131805162290069/3906250000000000:ℚ) (4133705450922,4138952396021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (184221758721/137053184000:ℚ) (19055700234513,19112144937821), powerIntervalFromScaled (16315063367/12092928000:ℚ) (19209891377202,19267505078010)⟩,⟨powerIntervalFromScaled (218187481119772957/500000000000000000:ℚ) (2983031976264,2988217848219), powerIntervalFromScaled (14668511930411177/31250000000000000:ℚ) (3317909179167,3323169489275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98271858029/68526592000:ℚ) (21944347561519,22023603185926), powerIntervalFromScaled (1972873121/1370531840:ℚ) (22125742697403,22206492011072)⟩,⟨powerIntervalFromScaled (362619847470072957/500000000000000000:ℚ) (6258673343070,6262886184204), powerIntervalFromScaled (23852846096229927/31250000000000000:ℚ) (6743391005077,6747207376534)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3011810428243,3028359400294), powerIntervalFromScaled (75/128:ℚ) (3101661028549,3118285105878)⟩ ![
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19967562238801,20031002475741), powerIntervalFromScaled (23604427199/17131648000:ℚ) (20111461194306,20176023197401)⟩,⟨powerIntervalFromScaled (258710165387671909/500000000000000000:ℚ) (3824538479377,3829820468127), powerIntervalFromScaled (550273469557565133/1000000000000000000:ℚ) (4183867484998,4189105546120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16315063367/12092928000:ℚ) (19209891377202,19267505078010), powerIntervalFromScaled (556759032793/411159552000:ℚ) (19364755360234,19423548917552)⟩,⟨powerIntervalFromScaled (220826622307721909/500000000000000000:ℚ) (3035811066066,3041012107418), powerIntervalFromScaled (475026041572665133/1000000000000000000:ℚ) (3376157176297,3381425332686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (22125742697403,22206492011072), powerIntervalFromScaled (99015454071/68526592000:ℚ) (22307946393020,22390202978118)⟩,⟨powerIntervalFromScaled (366619188317771909/500000000000000000:ℚ) (6359618337525,6363752918998), powerIntervalFromScaled (771691447629265133/1000000000000000000:ℚ) (6851921061651,6855641680438)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3101661028549,3118285105878), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (23604427199/17131648000:ℚ) (20111461194306,20176023197401), powerIntervalFromScaled (3552307633/2569747200:ℚ) (20255919628668,20321612547001)⟩,⟨powerIntervalFromScaled (521508581647556299/1000000000000000000:ℚ) (3868698463868,3873977578813), powerIntervalFromScaled (554700042171657819/1000000000000000000:ℚ) (4233052969581,4238281481226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (556759032793/411159552000:ℚ) (19364755360234,19423548917552), powerIntervalFromScaled (46567159259/34263296000:ℚ) (19520292629834,19580276935073)⟩,⟨powerIntervalFromScaled (446837998240356299/1000000000000000000:ℚ) (3087937424277,3093152153668), powerIntervalFromScaled (480566480978857819/1000000000000000000:ℚ) (3433751260527,3439025755979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99015454071/68526592000:ℚ) (22307946393020,22390202978118), powerIntervalFromScaled (24846813023/17131648000:ℚ) (22490959196085,22574736674928)⟩,⟨powerIntervalFromScaled (741157101518956299/1000000000000000000:ℚ) (6460053104393,6464107540085), powerIntervalFromScaled (780012454964357819/1000000000000000000:ℚ) (6959961380435,6963584228939)⟩⟩]))

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (77/128:ℚ) (3285676901055,3302418032559)⟩ ![
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (20255919628668,20321612547001), powerIntervalFromScaled (71279023723/51394944000:ℚ) (20400937872615,20467770879356)⟩,⟨powerIntervalFromScaled (525491583753154129/1000000000000000000:ℚ) (3911874586022,3917150191369), powerIntervalFromScaled (55902146209625211/100000000000000000:ℚ) (4281244068546,4286462427944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46567159259/34263296000:ℚ) (19520292629834,19580276935073), powerIntervalFromScaled (560852789423/411159552000:ℚ) (19676503630882,19737689607773)⟩,⟨powerIntervalFromScaled (451928883869754129/1000000000000000000:ℚ) (3139390746352,3144617747456), powerIntervalFromScaled (48601333493795211/100000000000000000:ℚ) (3490670219141,3495949616232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (22490959196085,22574736674928), powerIntervalFromScaled (99759050113/68526592000:ℚ) (22674781652626,22760093687581)⟩,⟨powerIntervalFromScaled (748995540494854129/1000000000000000000:ℚ) (6559955569996,6563928061990), powerIntervalFromScaled (78825374291875211/100000000000000000:ℚ) (7067489033468,7071012186565)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3285676901055,3302418032559), powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145)⟩ ![
    ⟨⟨powerIntervalFromScaled (71279023723/51394944000:ℚ) (20400937872615,20467770879356), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20546516255990,20614498548346)⟩,⟨powerIntervalFromScaled (105873798083584699/200000000000000000:ℚ) (3954050501491,3959322017851), powerIntervalFromScaled (112647471275905741/200000000000000000:ℚ) (4328423356650,4333631022486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (560852789423/411159552000:ℚ) (19676503630882,19737689607773), powerIntervalFromScaled (281449833869/205579776000:ℚ) (19833388806927,19895787411443)⟩,⟨powerIntervalFromScaled (91385113248924699/200000000000000000:ℚ) (3190151186371,3195389106968), powerIntervalFromScaled (98273248537845741/200000000000000000:ℚ) (3546893288983,3552176219180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99759050113/68526592000:ℚ) (22674781652626,22760093687581), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22859414307001,22946274600383)⟩,⟨powerIntervalFromScaled (151350673683804699/200000000000000000:ℚ) (6659303999892,6663192837783), powerIntervalFromScaled (159282992316645741/200000000000000000:ℚ) (7174481428525,7177903052924)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145), powerIntervalFromScaled (79/128:ℚ) (3475469618542,3492282158191)⟩ ![
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20546516255990,20614498548346), powerIntervalFromScaled (71744765849/51394944000:ℚ) (20692655107751,20761795906912)⟩,⟨powerIntervalFromScaled (533140458901959121/1000000000000000000:ℚ) (3995210276815,4000477179886), powerIntervalFromScaled (283673678152767029/500000000000000000:ℚ) (4374573814751,4379770305874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (281449833869/205579776000:ℚ) (19833388806927,19895787411443), powerIntervalFromScaled (188315515351/137053184000:ℚ) (19990948600190,20054570820466)⟩,⟨powerIntervalFromScaled (461827713995659121/1000000000000000000:ℚ) (3240199346920,3245446897959), powerIntervalFromScaled (248312423830467029/500000000000000000:ℚ) (3602400146805,3607685309545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22859414307001,22946274600383), powerIntervalFromScaled (20100529231/13705318400:ℚ) (23044857701905,23133279995879)⟩,⟨powerIntervalFromScaled (764430264003059121/1000000000000000000:ℚ) (6758076991952,6761880552142), powerIntervalFromScaled (402247882601117029/500000000000000000:ℚ) (7280916302419,7284234655985)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3475469618542,3492282158191), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (71744765849/51394944000:ℚ) (20692655107751,20761795906912), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20839354755980,20909663307066)⟩,⟨powerIntervalFromScaled (268402825153258537/500000000000000000:ℚ) (4035338384857,4040600204097), powerIntervalFromScaled (285675548646618601/500000000000000000:ℚ) (4419678825320,4424863719442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188315515351/137053184000:ℚ) (19990948600190,20054570820466), powerIntervalFromScaled (35437089023/25697472000:ℚ) (20149183451577,20214040307831)⟩,⟨powerIntervalFromScaled (233317499775208537/500000000000000000:ℚ) (3289516269593,3294772224229), powerIntervalFromScaled (250894398684868601/500000000000000000:ℚ) (3657170900195,3662457061939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20100529231/13705318400:ℚ) (23044857701905,23133279995879), powerIntervalFromScaled (6304652761/4282912000:ℚ) (23231112378385,23321110454863)⟩,⟨powerIntervalFromScaled (386012954860958537/500000000000000000:ℚ) (6856253469753,6859970214740), powerIntervalFromScaled (406247906036468601/500000000000000000:ℚ) (7386771714581,7389985145655)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (81/128:ℚ) (3671067397343,3687903999442)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20839354755980,20909663307066), powerIntervalFromScaled (962806773/685265920:ℚ) (20986615527888,21058101099895)⟩,⟨powerIntervalFromScaled (270182114742462551/500000000000000000:ℚ) (4074419700555,4079676017837), powerIntervalFromScaled (575248218799497333/1000000000000000000:ℚ) (4463722168252,4468895100619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35437089023/25697472000:ℚ) (20149183451577,20214040307831), powerIntervalFromScaled (569040302683/411159552000:ℚ) (20308093800684,20374196345140)⟩,⟨powerIntervalFromScaled (235673549522312551/500000000000000000:ℚ) (3338083426074,3343346618684), powerIntervalFromScaled (506857743323997333/1000000000000000000:ℚ) (3711186079044,3716472072313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (23231112378385,23321110454863), powerIntervalFromScaled (101246242197/68526592000:ℚ) (23418178875847,23509766556394)⟩,⟨powerIntervalFromScaled (389769995862712551/500000000000000000:ℚ) (6953812676293,6957441153945), powerIntervalFromScaled (820414764449397333/1000000000000000000:ℚ) (7492026040961,7495132987670)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3671067397343,3687903999442), powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191)⟩ ![
    ⟨⟨powerIntervalFromScaled (962806773/685265920:ℚ) (20986615527888,21058101099895), powerIntervalFromScaled (36221689519/25697472000:ℚ) (21134437749818,21207109635570)⟩,⟨powerIntervalFromScaled (543815864955461121/1000000000000000000:ℚ) (4112439496942,4117689945192), powerIntervalFromScaled (579038364226027233/1000000000000000000:ℚ) (4506688016940,4511848679003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (569040302683/411159552000:ℚ) (20308093800684,20374196345140), powerIntervalFromScaled (95181196833/68526592000:ℚ) (20467680085809,20535039402620)⟩,⟨powerIntervalFromScaled (475963692235061121/1000000000000000000:ℚ) (3385882709748,3391152034932), powerIntervalFromScaled (511831340931027233/1000000000000000000:ℚ) (3764426627516,3769711349914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101246242197/68526592000:ℚ) (23418178875847,23509766556394), powerIntervalFromScaled (50809020109/34263296000:ℚ) (23606057732071,23699248877802)⟩,⟨powerIntervalFromScaled (786972199751361121/1000000000000000000:ℚ) (7050734167973,7054273010791), powerIntervalFromScaled (828252288449227233/1000000000000000000:ℚ) (7596657968200,7599656957745)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (21134437749818,21207109635570), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21431767844809,21506840331568)⟩,⟨powerIntervalFromScaled (535558596933959881/1000000000000000000:ℚ) (4021670950788,4026934566179), powerIntervalFromScaled (298868143825237959/500000000000000000:ℚ) (4720533673257,4725624626310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (95181196833/68526592000:ℚ) (20467680085809,20535039402620), powerIntervalFromScaled (143795234407/102789888000:ℚ) (20788882210860,20858788452164)⟩,⟨powerIntervalFromScaled (468882830533059881/1000000000000000000:ℚ) (3312656525327,3317916056073), powerIntervalFromScaled (266465549855037959/500000000000000000:ℚ) (3992921931608,3998189107204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (23606057732071,23699248877802), powerIntervalFromScaled (5118081813/3426329600:ℚ) (23984254663850,24080694481014)⟩,⟨powerIntervalFromScaled (782720595159259881/1000000000000000000:ℚ) (6995238453282,6998828855168), powerIntervalFromScaled (427560851297537959/500000000000000000:ℚ) (7958808948625,7961418494001)⟩⟩])

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707)⟩ ![
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21431767844809,21506840331568), powerIntervalFromScaled (7337486329/5139494400:ℚ) (21731347634551,21808858178238)⟩,⟨powerIntervalFromScaled (541595611683273317/1000000000000000000:ℚ) (4087970643107,4093224926733), powerIntervalFromScaled (604892934387760869/1000000000000000000:ℚ) (4803204085035,4808264326850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (143795234407/102789888000:ℚ) (20788882210860,20858788452164), powerIntervalFromScaled (289637347129/205579776000:ℚ) (21112793307444,21185291191066)⟩,⟨powerIntervalFromScaled (477307048288373317/1000000000000000000:ℚ) (3399831635066,3405102566602), powerIntervalFromScaled (542536235670560869/1000000000000000000:ℚ) (4098331417479,4103584102698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (23984254663850,24080694481014), powerIntervalFromScaled (51552616151/34263296000:ℚ) (24365707443811,24465451849057)⟩,⟨powerIntervalFromScaled (796844293587373317/1000000000000000000:ℚ) (7180123891064,7183540097299), powerIntervalFromScaled (870552301469660869/1000000000000000000:ℚ) (8169168140907,8171540549469)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (7337486329/5139494400:ℚ) (21731347634551,21808858178238), powerIntervalFromScaled (9230075677/6424368000:ℚ) (22033179699091,22113165944392)⟩,⟨powerIntervalFromScaled (547198304646074001/1000000000000000000:ℚ) (4149804648818,4155048837382), powerIntervalFromScaled (305808131874123523/500000000000000000:ℚ) (4881278919195,4886308281085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289637347129/205579776000:ℚ) (21112793307444,21185291191066), powerIntervalFromScaled (24307018787/17131648000:ℚ) (21439416836022,21514551332460)⟩,⟨powerIntervalFromScaled (485342871935374001/1000000000000000000:ℚ) (3483648093242,3488926958131), powerIntervalFromScaled (275877401277523523/500000000000000000:ℚ) (4200307060655,4205542021876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (24365707443811,24465451849057), powerIntervalFromScaled (12981103543/8565824000:ℚ) (24750420316680,24853525539591)⟩,⟨powerIntervalFromScaled (810634285572074001/1000000000000000000:ℚ) (7362097404075,7365335487653), powerIntervalFromScaled (442826111634073523/500000000000000000:ℚ) (8376682068795,8378812934000)⟩⟩])

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939)⟩ ![
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (22033179699091,22113165944392), powerIntervalFromScaled (12384391257/8565824000:ℚ) (22337266605082,22419766384646)⟩,⟨powerIntervalFromScaled (552364199754384909/1000000000000000000:ℚ) (4207075927610,4212309585602), powerIntervalFromScaled (154475895823330251/250000000000000000:ℚ) (4954647755223,4959646464280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24307018787/17131648000:ℚ) (21439416836022,21514551332460), powerIntervalFromScaled (293731103759/205579776000:ℚ) (21768756237055,21846572568287)⟩,⟨powerIntervalFromScaled (492987913447484909/1000000000000000000:ℚ) (3563981812489,3569265562001), powerIntervalFromScaled (140146050414355251/250000000000000000:ℚ) (4298713427333,4303927913744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (24750420316680,24853525539591), powerIntervalFromScaled (52296212193/34263296000:ℚ) (25138397502158,25244920083731)⟩,⟨powerIntervalFromScaled (824088261513284909/1000000000000000000:ℚ) (7541010865351,7544067529661), powerIntervalFromScaled (225104738300455251/250000000000000000:ℚ) (8581192972066,8583078574184)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (12384391257/8565824000:ℚ) (22337266605082,22419766384646), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22643610905936,22728662239575)⟩,⟨powerIntervalFromScaled (139272717524104767/250000000000000000:ℚ) (4259693522352,4264916518512), powerIntervalFromScaled (155938063644961213/250000000000000000:ℚ) (5023206067752,5028174723890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (293731103759/205579776000:ℚ) (21768756237055,21846572568287), powerIntervalFromScaled (147888991037/102789888000:ℚ) (22100814931268,22181358569560)⟩,⟨powerIntervalFromScaled (125059958323429767/250000000000000000:ℚ) (3640714740064,3646000726243), powerIntervalFromScaled (142255471894586213/250000000000000000:ℚ) (4393420906435,4398612632567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (25138397502158,25244920083731), powerIntervalFromScaled (26334005107/17131648000:ℚ) (25529643195239,25639639986383)⟩,⟨powerIntervalFromScaled (209300989951004767/250000000000000000:ℚ) (7716720591861,7719593157814), powerIntervalFromScaled (228712507315161213/250000000000000000:ℚ) (8782547463475,8784184757272)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22643610905936,22728662239575), powerIntervalFromScaled (37618915897/25697472000:ℚ) (22952215141975,23039856235877)⟩,⟨powerIntervalFromScaled (280687967953386927/500000000000000000:ℚ) (4307572501163,4312784984529), powerIntervalFromScaled (629159690917342107/1000000000000000000:ℚ) (5086855163225,5091794715817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147888991037/102789888000:ℚ) (22100814931268,22181358569560), powerIntervalFromScaled (99274953463/68526592000:ℚ) (22435596319890,22518912986630)⟩,⟨powerIntervalFromScaled (253548169219986927/500000000000000000:ℚ) (3713734702662,3719020659963), powerIntervalFromScaled (577065365992642107/1000000000000000000:ℚ) (4484305561310,4489472689146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (25529643195239,25639639986383), powerIntervalFromScaled (10607961647/6852659200:ℚ) (25924161566531,26037689726589)⟩,⟨powerIntervalFromScaled (424989582418536927/500000000000000000:ℚ) (7889087215841,7891773608755), powerIntervalFromScaled (928943039988542107/1000000000000000000:ℚ) (8980596404782,8981983006939)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (37618915897/25697472000:ℚ) (22952215141975,23039856235877), powerIntervalFromScaled (157715779/107072800:ℚ) (23263081840577,23353351086527)⟩,⟨powerIntervalFromScaled (282608531340010057/500000000000000000:ℚ) (4350633912198,4355836287760), powerIntervalFromScaled (634123355264806491/1000000000000000000:ℚ) (5145502127971,5150413852060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99274953463/68526592000:ℚ) (22435596319890,22518912986630), powerIntervalFromScaled (18741983669/12848736000:ℚ) (22773103784907,22859239449440)⟩,⟨powerIntervalFromScaled (256777590235760057/500000000000000000:ℚ) (3782935270300,3788219296838), powerIntervalFromScaled (584712191556106491/1000000000000000000:ℚ) (4571248998417,4576390119108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (25924161566531,26037689726589), powerIntervalFromScaled (3338225391/2141456000:ℚ) (26321956762572,26439073757848)⟩,⟨powerIntervalFromScaled (431205852567810057/500000000000000000:ℚ) (8057975567058,8060474303316), powerIntervalFromScaled (942695622396906491/1000000000000000000:ℚ) (9175194792936,9176328969234)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23263081840577,23353351086527), powerIntervalFromScaled (19158764543/12848736000:ℚ) (23891612671150,23987254135072)⟩,⟨powerIntervalFromScaled (270122604641517077/500000000000000000:ℚ) (4073110673753,4078367184063), powerIntervalFromScaled (670451222668701391/1000000000000000000:ℚ) (5581091051908,5585766764919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18741983669/12848736000:ℚ) (22773103784907,22859239449440), powerIntervalFromScaled (50660915889/34263296000:ℚ) (23456310377263,23548222931554)⟩,⟨powerIntervalFromScaled (245623701858017077/500000000000000000:ℚ) (3545642027055,3550924892622), powerIntervalFromScaled (626548102316901391/1000000000000000000:ℚ) (5056083576060,5061037342573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (26321956762572,26439073757848), powerIntervalFromScaled (27077601149/17131648000:ℚ) (27127394096512,27251862381772)⟩,⟨powerIntervalFromScaled (423066350741267077/500000000000000000:ℚ) (7837063743798,7839806901823), powerIntervalFromScaled (996912047338701391/1000000000000000000:ℚ) (9954987473267,9955051961960)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (19158764543/12848736000:ℚ) (23891612671150,23987254135072), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24529223363309,24630392820315)⟩,⟨powerIntervalFromScaled (34020629037585683/62500000000000000:ℚ) (4118112907411,4123362436486), powerIntervalFromScaled (678599562886435531/1000000000000000000:ℚ) (5680310767846,5684925756254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50660915889/34263296000:ℚ) (23456310377263,23548222931554), powerIntervalFromScaled (77014812991/51394944000:ℚ) (24150461388284,24248337656856)⟩,⟨powerIntervalFromScaled (31299989700791933/62500000000000000:ℚ) (3646661494356,3651947556278), powerIntervalFromScaled (640394046540535531/1000000000000000000:ℚ) (5219893437638,5224768483505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (27127394096512,27251862381772), powerIntervalFromScaled (2744939917/1713164800:ℚ) (27945987899380,28078040987509)⟩,⟨powerIntervalFromScaled (54244262946098183/62500000000000000:ℚ) (8132999871493,8135413611068), powerIntervalFromScaled (1023364379605835531/1000000000000000000:ℚ) (10342138282711,10342638604818)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24529223363309,24630392820315), powerIntervalFromScaled (6541502223/4282912000:ℚ) (25175933684686,25282788367344)⟩,⟨powerIntervalFromScaled (13664850002003559/25000000000000000:ℚ) (4143121219311,4148366563130), powerIntervalFromScaled (342467578391439859/500000000000000000:ℚ) (5757836147687,5762401955813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77014812991/51394944000:ℚ) (24150461388284,24248337656856), powerIntervalFromScaled (9180970841/6046464000:ℚ) (24855583204871,24959611955529)⟩,⟨powerIntervalFromScaled (12717945064441059/25000000000000000:ℚ) (3731069412602,3736355058721), powerIntervalFromScaled (326308757800689859/500000000000000000:ℚ) (5365865622734,5370664295545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (27945987899380,28078040987509), powerIntervalFromScaled (27821197191/17131648000:ℚ) (28777770507320,28917644315832)⟩,⟨powerIntervalFromScaled (22206761342181059/25000000000000000:ℚ) (8412829839624,8414917870086), powerIntervalFromScaled (524210375815839859/500000000000000000:ℚ) (10713036845969,10714097947063)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (6541502223/4282912000:ℚ) (25175933684686,25282788367344), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25831763209197,25944461795771)⟩,⟨powerIntervalFromScaled (547020387570893181/1000000000000000000:ℚ) (4147836586816,4153081117173), powerIntervalFromScaled (344719809599967129/500000000000000000:ℚ) (5813155520193,5817685318047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9180970841/6046464000:ℚ) (24855583204871,24959611955529), powerIntervalFromScaled (13176948551/8565824000:ℚ) (25571701927921,25682073854416)⟩,⟨powerIntervalFromScaled (514985339589393181/1000000000000000000:ℚ) (3798312352868,3803595702365), powerIntervalFromScaled (331600412532217129/500000000000000000:ℚ) (5493268970411,5497996321924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (28777770507320,28917644315832), powerIntervalFromScaled (7048248803/4282912000:ℚ) (29622773899280,29770706728409)⟩,⟨powerIntervalFromScaled (907204069834293181/1000000000000000000:ℚ) (8675681682913,8677451596730), powerIntervalFromScaled (536032056231867129/500000000000000000:ℚ) (11066752340880,11068365481690)⟩⟩]))

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25831763209197,25944461795771), powerIntervalFromScaled (3387186643/2141456000:ℚ) (27170857219537,27295725374104)⟩,⟨powerIntervalFromScaled (47579984738552663/100000000000000000:ℚ) (3384182638148,3389451761918), powerIntervalFromScaled (190031079693282311/250000000000000000:ℚ) (6702619225977,6706470923708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13176948551/8565824000:ℚ) (25571701927921,25682073854416), powerIntervalFromScaled (81108569621/51394944000:ℚ) (27037033107497,27160671086226)⟩,⟨powerIntervalFromScaled (44979371925792663/100000000000000000:ℚ) (3117778196962,3123000192115), powerIntervalFromScaled (186654722496332311/250000000000000000:ℚ) (6529613776500,6533611388301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (29622773899280,29770706728409), powerIntervalFromScaled (14468295627/8565824000:ℚ) (31352569216585,31517344411850)⟩,⟨powerIntervalFromScaled (85490091639382663/100000000000000000:ℚ) (7955811601898,7958424469036), powerIntervalFromScaled (295571555636932311/250000000000000000:ℚ) (12762310555362,12766787586574)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3387186643/2141456000:ℚ) (27170857219537,27295725374104), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (230852860976737231/500000000000000000:ℚ) (3238950907270,3244198231654), powerIntervalFromScaled (380845187124748209/500000000000000000:ℚ) (6722772368921,6726606649514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81108569621/51394944000:ℚ) (27037033107497,27160671086226), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (224161655374737231/500000000000000000:ℚ) (3102921764973,3108140194339), powerIntervalFromScaled (380845187124748209/500000000000000000:ℚ) (6722772368921,6726606649514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (31352569216585,31517344411850), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (439938460829137231/500000000000000000:ℚ) (8297120504606,8299344859980), powerIntervalFromScaled (612538883190498209/500000000000000000:ℚ) (13440673647631,13446389987666)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T22Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T22Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T22Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T22Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T22Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T22Pack4Fast.wy smallRowParametersB8T22Pack4Fast.wz smallRowParametersB8T22Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB8T23Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)],![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)]⟩,(6745951273129/8000000000000:ℚ),(6469063273129/8000000000000:ℚ),(-60313/250000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (232871063/803046000:ℚ) (664662955422,672942137495)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (889431979325002759/1000000000000000000:ℚ) (8428881742221,8430950679861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (880555123532402759/1000000000000000000:ℚ) (8306451153405,8308664601078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (880555123532402759/1000000000000000000:ℚ) (8306451153405,8308664601078)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (664662955422,672942137495), powerIntervalFromScaled (51477517/151161600:ℚ) (945073709881,955309113790)⟩,⟨powerIntervalFromScaled (97913156643636771/125000000000000000:ℚ) (7002861747201,7006445103869), powerIntervalFromScaled (438375593426165701/500000000000000000:ℚ) (8254159542637,8256433925747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692), powerIntervalFromScaled (3346182189/8565824000:ℚ) (1276436327512,1288490887298)⟩,⟨powerIntervalFromScaled (93748384474786771/125000000000000000:ℚ) (6572627194261,6576589135828), powerIntervalFromScaled (422297590631815701/500000000000000000:ℚ) (7816299062812,7819064739971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1783025779414,1797119654479)⟩,⟨powerIntervalFromScaled (87390524885024271/125000000000000000:ℚ) (5932653499163,5937102940526), powerIntervalFromScaled (402727081551815701/500000000000000000:ℚ) (7293572329030,7296878253680)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/151161600:ℚ) (945073709881,955309113790), powerIntervalFromScaled (837540147/2141456000:ℚ) (1279762227353,1291832846621)⟩,⟨powerIntervalFromScaled (162500576429507449/200000000000000000:ℚ) (7386865477050,7390078814219), powerIntervalFromScaled (28173867017400529/31250000000000000:ℚ) (8597112368683,8598978583786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/8565824000:ℚ) (1276436327512,1288490887298), powerIntervalFromScaled (371798021/856582400:ℚ) (1607711284544,1621185388375)⟩,⟨powerIntervalFromScaled (155913525594427449/200000000000000000:ℚ) (6954172291299,6957800439937), powerIntervalFromScaled (13569179418651827/15625000000000000:ℚ) (8140099001769,8142504647031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1783025779414,1797119654479), powerIntervalFromScaled (649651937/1284873600:ℚ) (2245776467192,2261144532508)⟩,⟨powerIntervalFromScaled (143114342711767449/200000000000000000:ℚ) (6137341711765,6141645522806), powerIntervalFromScaled (1597204175006869/1953125000000000:ℚ) (7456801777871,7459944598123)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/2141456000:ℚ) (1279762227353,1291832846621), powerIntervalFromScaled (10700133701/25697472000:ℚ) (1467919967936,1480837453639)⟩,⟨powerIntervalFromScaled (169338012374018207/200000000000000000:ℚ) (7844595343439,7847330313990), powerIntervalFromScaled (890930720732957037/1000000000000000000:ℚ) (8449608067801,8451652287820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1607711284544,1621185388375), powerIntervalFromScaled (7807758441/17131648000:ℚ) (1789009410572,1803122998642)⟩,⟨powerIntervalFromScaled (162892301473958207/200000000000000000:ℚ) (7412854933475,7416042175843), powerIntervalFromScaled (858135815013857037/1000000000000000000:ℚ) (7999763385402,8002327381722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2245776467192,2261144532508), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2499027824506,2514901589328)⟩,⟨powerIntervalFromScaled (148656729660238207/200000000000000000:ℚ) (6487108690094,6491141151236), powerIntervalFromScaled (794329296749057037/1000000000000000000:ℚ) (7147090598585,7150538434422)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709)⟩ ![
    ⟨⟨powerIntervalFromScaled (10700133701/25697472000:ℚ) (1467919967936,1480837453639), powerIntervalFromScaled (7349973113/17131648000:ℚ) (1567276678961,1580595733345)⟩,⟨powerIntervalFromScaled (859679516144933409/1000000000000000000:ℚ) (8020764099080,8023304621908), powerIntervalFromScaled (882651785080951489/1000000000000000000:ℚ) (8335317706791,8337497313809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7807758441/17131648000:ℚ) (1789009410572,1803122998642), powerIntervalFromScaled (15987314903/34263296000:ℚ) (1883616980156,1898030263740)⟩,⟨powerIntervalFromScaled (827936063105433409/1000000000000000000:ℚ) (7592427492609,7595430887369), powerIntervalFromScaled (850542840817351489/1000000000000000000:ℚ) (7896720029788,7899398052730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2499027824506,2514901589328), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2631183053765,2647273275572)⟩,⟨powerIntervalFromScaled (753011761922233409/1000000000000000000:ℚ) (6611329550296,6615259051460), powerIntervalFromScaled (779540999423951489/1000000000000000000:ℚ) (6953825788807,6957454254462)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (7349973113/17131648000:ℚ) (1567276678961,1580595733345), powerIntervalFromScaled (5674892819/12848736000:ℚ) (1670178905394,1683883423227)⟩,⟨powerIntervalFromScaled (859954499532576779/1000000000000000000:ℚ) (8024506825712,8027043156832), powerIntervalFromScaled (882672380910416351/1000000000000000000:ℚ) (8335601423551,8337780697252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15987314903/34263296000:ℚ) (1883616980156,1898030263740), powerIntervalFromScaled (4089778231/8565824000:ℚ) (1980879422732,1995578124062)⟩,⟨powerIntervalFromScaled (828785029449076779/1000000000000000000:ℚ) (7603786674690,7606778233433), powerIntervalFromScaled (851038350790916351/1000000000000000000:ℚ) (7903431715234,7906102369547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2631183053765,2647273275572), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2767046816604,2783327925833)⟩,⟨powerIntervalFromScaled (750010049271976779/1000000000000000000:ℚ) (6572920881830,6576882578457), powerIntervalFromScaled (776281743430016351/1000000000000000000:ℚ) (6911455935015,6915122978031)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (19/64:ℚ) (699739262695,708289015824)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/12848736000:ℚ) (1670178905394,1683883423227), powerIntervalFromScaled (23349223213/51394944000:ℚ) (1776646264311,1790719020803)⟩,⟨powerIntervalFromScaled (429647602879320491/500000000000000000:ℚ) (8015534271419,8018080647255), powerIntervalFromScaled (176352642509149509/200000000000000000:ℚ) (8323080115089,8325274085939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (1980879422732,1995578124062), powerIntervalFromScaled (3346182189/6852659200:ℚ) (2080808361000,2095777530122)⟩,⟨powerIntervalFromScaled (414394677413370491/500000000000000000:ℚ) (7603844561978,7606836060341), powerIntervalFromScaled (170138632162389509/200000000000000000:ℚ) (7898755925505,7901431714140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2767046816604,2783327925833), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2906635348521,2923080813318)⟩,⟨powerIntervalFromScaled (373029513253570491/500000000000000000:ℚ) (6522472652496,6526476147023), powerIntervalFromScaled (154415284284949509/200000000000000000:ℚ) (6856907840900,6860624000443)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (699739262695,708289015824), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (23349223213/51394944000:ℚ) (1776646264311,1790719020803), powerIntervalFromScaled (159992501/342632960:ℚ) (1886697923064,1901120594356)⟩,⟨powerIntervalFromScaled (53606556033683959/62500000000000000:ℚ) (7993904205571,7996474736874), powerIntervalFromScaled (879927898891027123/1000000000000000000:ℚ) (8297821730790,8300045266941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/6852659200:ℚ) (2080808361000,2095777530122), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2183415205601,2198639230191)⟩,⟨powerIntervalFromScaled (51747064559715209/62500000000000000:ℚ) (7592654497139,7595657655604), powerIntervalFromScaled (849511689222127123/1000000000000000000:ℚ) (7882758825298,7885452149752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2906635348521,2923080813318), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3049964588785,3066546929152)⟩,⟨powerIntervalFromScaled (46322641441208959/62500000000000000:ℚ) (6460118730473,6464173113060), powerIntervalFromScaled (766928990470027123/1000000000000000000:ℚ) (6790324776832,6794100045273)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (17/64:ℚ) (548465096317,555784339438)⟩ ![
    ⟨⟨powerIntervalFromScaled (159992501/342632960:ℚ) (1886697923064,1901120594356), powerIntervalFromScaled (24648527087/51394944000:ℚ) (2000352621689,2015105804441)⟩,⟨powerIntervalFromScaled (53449192923989127/62500000000000000:ℚ) (7959696658667,7962305219942), powerIntervalFromScaled (877170347247028227/1000000000000000000:ℚ) (8259916526051,8262184223765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2183415205601,2198639230191), powerIntervalFromScaled (17474506987/34263296000:ℚ) (2288711163565,2304173778407)⟩,⟨powerIntervalFromScaled (51642518086701627/62500000000000000:ℚ) (7570288587393,7573314980315), powerIntervalFromScaled (847498618993328227/1000000000000000000:ℚ) (7855525402618,7858248472842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3049964588785,3066546929152), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3197050192251,3213740993692)⟩,⟨powerIntervalFromScaled (45957722991170377/62500000000000000:ℚ) (6386017212036,6390130946530), powerIntervalFromScaled (760843680674928227/1000000000000000000:ℚ) (6711874136437,6715717846490)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (548465096317,555784339438), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (24648527087/51394944000:ℚ) (2000352621689,2015105804441), powerIntervalFromScaled (1581136189/3212184000:ℚ) (2117628693627,2132691923756)⟩,⟨powerIntervalFromScaled (425872781725158089/500000000000000000:ℚ) (7913014020036,7915674139959), powerIntervalFromScaled (873494776169185881/1000000000000000000:ℚ) (8209477201228,8211803276348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17474506987/34263296000:ℚ) (2288711163565,2304173778407), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2396707246261,2412391542385)⟩,⟨powerIntervalFromScaled (411887800793708089/500000000000000000:ℚ) (7536837745194,7539898710995), powerIntervalFromScaled (844658921981585881/1000000000000000000:ℚ) (7817159556449,7819924301979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3197050192251,3213740993692), powerIntervalFromScaled (649651937/1070728000:ℚ) (3347907540456,3364677467149)⟩,⟨powerIntervalFromScaled (364273504555508089/500000000000000000:ℚ) (6300350725322,6304531536224), powerIntervalFromScaled (753825019112985881/1000000000000000000:ℚ) (6621747760794,6625668473783)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRRL : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (15/64:ℚ) (416970868576,423064516486)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/3212184000:ℚ) (2117628693627,2132691923756), powerIntervalFromScaled (8649276987/17131648000:ℚ) (2238544084927,2253895855566)⟩,⟨powerIntervalFromScaled (847384407890931759/1000000000000000000:ℚ) (7853981208962,7856705961783), powerIntervalFromScaled (13576652230607079/15625000000000000:ℚ) (8146639120457,8149037300924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2396707246261,2412391542385), powerIntervalFromScaled (18218103029/34263296000:ℚ) (2507414276866,2523302710389)⟩,⟨powerIntervalFromScaled (820443722408631759/1000000000000000000:ℚ) (7492411792711,7495518345241), powerIntervalFromScaled (6570295996058227/7812500000000000:ℚ) (7767784255284,7770602237608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3347907540456,3364677467149), powerIntervalFromScaled (31832944913/51394944000:ℚ) (3502551752061,3519370559575)⟩,⟨powerIntervalFromScaled (720836937490031759/1000000000000000000:ℚ) (6203326823219,6207581583708), powerIntervalFromScaled (23308683064873533/31250000000000000:ℚ) (6520162354308,6524167749614)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (416970868576,423064516486), powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676)⟩ ![
    ⟨⟨powerIntervalFromScaled (8649276987/17131648000:ℚ) (2238544084927,2253895855566), powerIntervalFromScaled (13298741449/25697472000:ℚ) (2363116372075,2378734150794)⟩,⟨powerIntervalFromScaled (421054011230495133/500000000000000000:ℚ) (7782745926008,7785547823962), powerIntervalFromScaled (172681635083555327/200000000000000000:ℚ) (8071560619988,8074044039453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18218103029/34263296000:ℚ) (2507414276866,2523302710389), powerIntervalFromScaled (371798021/685265920:ℚ) (2620842897408,2636917298066)⟩,⟨powerIntervalFromScaled (408144853866895133/500000000000000000:ℚ) (7437139636467,7440302377558), powerIntervalFromScaled (167304231244775327/200000000000000000:ℚ) (7707541775954,7710424102147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/51394944000:ℚ) (3502551752061,3519370559575), powerIntervalFromScaled (649651937/1027898880:ℚ) (3660997692678,3677834240276)⟩,⟨powerIntervalFromScaled (356099006756395133/500000000000000000:ℚ) (6095178473995,6099513095061), powerIntervalFromScaled (147401481740875327/200000000000000000:ℚ) (6407360002909,6411456768676)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (13298741449/25697472000:ℚ) (2363116372075,2378734150794), powerIntervalFromScaled (2324732231/4282912000:ℚ) (2623300190438,2639378367796)⟩,⟨powerIntervalFromScaled (205676407000143289/250000000000000000:ℚ) (7522562141071,7525637796540), powerIntervalFromScaled (862533896006029659/1000000000000000000:ℚ) (8059641029338,8062137889597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2620842897408,2636917298066), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2855906610126,2872295969790)⟩,⟨powerIntervalFromScaled (199853466950293289/250000000000000000:ℚ) (7213923460267,7217307077535), powerIntervalFromScaled (836761243472729659/1000000000000000000:ℚ) (7710768837630,7713647734133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3660997692678,3677834240276), powerIntervalFromScaled (8445475181/12848736000:ℚ) (3989353013305,4006128092697)⟩,⟨powerIntervalFromScaled (171507663877618289/250000000000000000:ℚ) (5771274672217,5775831802360), powerIntervalFromScaled (732745763945729659/1000000000000000000:ℚ) (6353386800875,6357526280430)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/4282912000:ℚ) (2623300190438,2639378367796), powerIntervalFromScaled (762384863/1284873600:ℚ) (3188286580807,3204971800641)⟩,⟨powerIntervalFromScaled (77786143953325459/100000000000000000:ℚ) (6931981585137,6935629986131), powerIntervalFromScaled (853490747891574121/1000000000000000000:ℚ) (7936675831206,7939309867060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2855906610126,2872295969790), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3359142736326,3375917295717)⟩,⟨powerIntervalFromScaled (76076689002565459/100000000000000000:ℚ) (6710885999171,6714730562933), powerIntervalFromScaled (830230105922774121/1000000000000000000:ℚ) (7623134095287,7626105438427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (3989353013305,4006128092697), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4692312469102,4708552760314)⟩,⟨powerIntervalFromScaled (62750334356595459/100000000000000000:ℚ) (5067332094269,5072280695983), powerIntervalFromScaled (716885465604874121/1000000000000000000:ℚ) (6153785199893,6158076882340)⟩⟩])

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/1284873600:ℚ) (3188286580807,3204971800641), powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030)⟩,⟨powerIntervalFromScaled (10373572684605901/15625000000000000:ℚ) (5501823372939,5506545782609), powerIntervalFromScaled (404430670959762769/500000000000000000:ℚ) (7338621401172,7341882829885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3359142736326,3375917295717), powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030)⟩,⟨powerIntervalFromScaled (10373572684605901/15625000000000000:ℚ) (5501823372939,5506545782609), powerIntervalFromScaled (395887863183812769/500000000000000000:ℚ) (7113599712059,7117079392048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4692312469102,4708552760314), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (329229376545012769/500000000000000000:ℚ) (5436067020225,5440826924294)⟩⟩]

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7876294707318,7884885179758)⟩,⟨powerIntervalFromScaled (1696007410121/5000000000000:ℚ) (2065719664571,2070402975499), powerIntervalFromScaled (732587035729768241/1000000000000000000:ℚ) (6351379302684,6355520358295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030), powerIntervalFromScaled (371798021/428291200:ℚ) (7336074796005,7346459206261)⟩,⟨powerIntervalFromScaled (3930440793739/10000000000000:ℚ) (2560973819628,2565987986637), powerIntervalFromScaled (732587035729768241/1000000000000000000:ℚ) (6351379302684,6355520358295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (649651937/642436800:ℚ) (10246456812806,10247601230905)⟩,⟨powerIntervalFromScaled (205859753819/2000000000000:ℚ) (362726109147,364457708214), powerIntervalFromScaled (553984422453468241/1000000000000000000:ℚ) (4225089178203,4230319291957)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7876294707318,7884885179758), powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (73614295592513229/125000000000000000:ℚ) (4619250149428,4624375891698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7336074796005,7346459206261), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10931838013561,10936306656380)⟩,⟨powerIntervalFromScaled (88219296023914119/1000000000000000000:ℚ) (289652419300,291129204772), powerIntervalFromScaled (80367044483925729/125000000000000000:ℚ) (5250149217045,5255008908964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10246456812806,10247601230905), powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (43987269273913229/125000000000000000:ℚ) (2179472468950,2184245545174)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974), powerIntervalFromScaled (453519761/377904000:ℚ) (14882918492961,14910089507314)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (152017455325741463/500000000000000000:ℚ) (1760890611786,1765287484996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10931838013561,10936306656380), powerIntervalFromScaled (4833374273/4282912000:ℚ) (13015911271893,13031658546971)⟩,⟨powerIntervalFromScaled (71659021770497241/1000000000000000000:ℚ) (213877831493,215061916843), powerIntervalFromScaled (219638029556241463/500000000000000000:ℚ) (3012004869310,3017199233004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18153911834583,18203636669484)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (445538790480802759/1000000000000000000:ℚ) (3074849289512,3080060701715)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (453519761/377904000:ℚ) (14882918492961,14910089507314), powerIntervalFromScaled (16069323811/12848736000:ℚ) (16283924800981,16320387273764)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (137644609512925999/1000000000000000000:ℚ) (554235863403,556542804911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (13015911271893,13031658546971), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14132066965350,14154505568151)⟩,⟨powerIntervalFromScaled (115111334374902667/1000000000000000000:ℚ) (427010262089,428948236434), powerIntervalFromScaled (324345331619725999/1000000000000000000:ℚ) (1935081382639,1939650460924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18153911834583,18203636669484), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19710667380116,19772116931249)⟩,⟨powerIntervalFromScaled (189454724649274001/1000000000000000000:ℚ) (883254619314,886337753770), powerIntervalFromScaled (446649801934897333/1000000000000000000:ℚ) (3086040464355,3091254717907)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (16069323811/12848736000:ℚ) (16283924800981,16320387273764), powerIntervalFromScaled (32788299559/25697472000:ℚ) (17010070518447,17051571050374)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (20271012466530251/250000000000000000:ℚ) (256122126008,257473438527)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14132066965350,14154505568151), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14708824066800,14734881908437)⟩,⟨powerIntervalFromScaled (37646216081894749/250000000000000000:ℚ) (631854075130,634364692913), powerIntervalFromScaled (65857273469195233/250000000000000000:ℚ) (1428608267605,1432605559199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19710667380116,19772116931249), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20515097999760,20582831852305)⟩,⟨powerIntervalFromScaled (73607736899954767/250000000000000000:ℚ) (1680342788167,1684651795850), powerIntervalFromScaled (108552532514805251/250000000000000000:ℚ) (2961469528164,2966648818201)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (32788299559/25697472000:ℚ) (17010070518447,17051571050374), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17753393983020,17800200068062)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (105194074135842107/1000000000000000000:ℚ) (374423777317,376194073355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14708824066800,14734881908437), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15298089209628,15327952600104)⟩,⟨powerIntervalFromScaled (142030672659957893/1000000000000000000:ℚ) (580185156448,582561831462), powerIntervalFromScaled (129561022418739943/500000000000000000:ℚ) (1394664241582,1398614849339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20515097999760,20582831852305), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21336974180892,21411279233082)⟩,⟨powerIntervalFromScaled (160752674229260057/500000000000000000:ℚ) (1910415109705,1914961221832), powerIntervalFromScaled (466301990637842107/1000000000000000000:ℚ) (3286092455991,3291347861695)⟩⟩])))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17753393983020,17800200068062), powerIntervalFromScaled (34087603433/25697472000:ℚ) (18513955969449,18566339483279)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (128359757489401391/1000000000000000000:ℚ) (500554434888,502711466233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15298089209628,15327952600104), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15899903029219,15933761178856)⟩,⟨powerIntervalFromScaled (134898072952898609/1000000000000000000:ℚ) (538177841587,540440759175), powerIntervalFromScaled (128127026905932923/500000000000000000:ℚ) (1372204351921,1376123418871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21336974180892,21411279233082), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22176352599618,22257519887647)⟩,⟨powerIntervalFromScaled (173817221657267077/500000000000000000:ℚ) (2141059175712,2145802915958), powerIntervalFromScaled (497477797926201391/1000000000000000000:ℚ) (3611428921853,3616714331104)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (34087603433/25697472000:ℚ) (18513955969449,18566339483279), powerIntervalFromScaled (22941619601/17131648000:ℚ) (18900720136849,18955995672148)⟩,⟨powerIntervalFromScaled (9072108983201909/250000000000000000:ℚ) (79270479290,79823024947), powerIntervalFromScaled (111159848069735531/1000000000000000000:ℚ) (405797518520,407669045522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15899903029219,15933761178856), powerIntervalFromScaled (8551354483/6852659200:ℚ) (16205528229296,16241455609274)⟩,⟨powerIntervalFromScaled (160294158217664469/1000000000000000000:ℚ) (692151304190,694810566405), powerIntervalFromScaled (56279214522548091/250000000000000000:ℚ) (1135919295755,1139472682001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22176352599618,22257519887647), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22602622633327,22687331457399)⟩,⟨powerIntervalFromScaled (100632024737426909/250000000000000000:ℚ) (2651612492423,2656671440329), powerIntervalFromScaled (484293426594835531/1000000000000000000:ℚ) (3472665609917,3477943601681)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (22941619601/17131648000:ℚ) (18900720136849,18955995672148), powerIntervalFromScaled (3473725537/2569747200:ℚ) (19291816291737,19350053434918)⟩,⟨powerIntervalFromScaled (2827550698204433/62500000000000000:ℚ) (109345572123,110056910261), powerIntervalFromScaled (121457243708990491/1000000000000000000:ℚ) (461778985105,463822619262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/6852659200:ℚ) (16205528229296,16241455609274), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16514305570170,16552350555111)⟩,⟨powerIntervalFromScaled (158313044271709509/1000000000000000000:ℚ) (679708226173,682337455665), powerIntervalFromScaled (14017398724001817/62500000000000000:ℚ) (1129752911222,1133295865750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22602622633327,22687331457399), powerIntervalFromScaled (18839906173/12848736000:ℚ) (23033289108049,23121613756616)⟩,⟨powerIntervalFromScaled (25964441301191933/62500000000000000:ℚ) (2776505190243,2781618579997), powerIntervalFromScaled (498613275878790491/1000000000000000000:ℚ) (3623459372671,3628745060034)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (3473725537/2569747200:ℚ) (19291816291737,19350053434918), powerIntervalFromScaled (70124162677/51394944000:ℚ) (19687251766173,19748520635676)⟩,⟨powerIntervalFromScaled (26972074672897933/500000000000000000:ℚ) (141340767383,142207828172), powerIntervalFromScaled (65754191808039859/500000000000000000:ℚ) (518565525885,520773737173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16514305570170,16552350555111), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16826239968180,16866451285702)⟩,⟨powerIntervalFromScaled (78349275690660141/500000000000000000:ℚ) (669620490427,672225131681), powerIntervalFromScaled (111903461405452067/500000000000000000:ℚ) (1126290337355,1129827413015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (23033289108049,23121613756616), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23468358880833,23560374145918)⟩,⟨powerIntervalFromScaled (214045715488497933/500000000000000000:ℚ) (2900792050165,2905951602912), powerIntervalFromScaled (256346867320139859/500000000000000000:ℚ) (3773682469182,3778966859886)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (70124162677/51394944000:ℚ) (19687251766173,19748520635676), powerIntervalFromScaled (11795635769/8565824000:ℚ) (20087033836207,20151405079162)⟩,⟨powerIntervalFromScaled (1559921009163559/25000000000000000:ℚ) (174777245868,175795815786), powerIntervalFromScaled (35327877018453127/250000000000000000:ℚ) (575904816424,578270106014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16826239968180,16866451285702), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17141336305032,17183763033718)⟩,⟨powerIntervalFromScaled (38863174117646873/250000000000000000:ℚ) (661868592803,664454190813), powerIntervalFromScaled (5592608485818941/25000000000000000:ℚ) (1125537365397,1129073160612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23468358880833,23560374145918), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23907838760429,24003619934703)⟩,⟨powerIntervalFromScaled (11012688795813559/25000000000000000:ℚ) (3024330229761,3029528084334), powerIntervalFromScaled (131633248406978127/250000000000000000:ℚ) (3923188392961,3928462965213)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (11795635769/8565824000:ℚ) (20087033836207,20151405079162), powerIntervalFromScaled (71423466551/51394944000:ℚ) (20491169722822,20558714511768)⟩,⟨powerIntervalFromScaled (70597304524890071/1000000000000000000:ℚ) (209271108782,210436269506), powerIntervalFromScaled (75432445399817129/500000000000000000:ℚ) (633568783684,636083739408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17141336305032,17183763033718), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17459599428336,17504290995724)⟩,⟨powerIntervalFromScaled (77288730402382871/500000000000000000:ℚ) (656439748439,659011932275), powerIntervalFromScaled (223972448592609929/1000000000000000000:ℚ) (1127505646512,1131044787303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23907838760429,24003619934703), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24351735508030,24451358381941)⟩,⟨powerIntervalFromScaled (452677796947090071/1000000000000000000:ℚ) (3146982503399,3152211212132), powerIntervalFromScaled (270064638908467129/500000000000000000:ℚ) (4071835745151,4077092442880)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (71423466551/51394944000:ℚ) (20491169722822,20558714511768), powerIntervalFromScaled (9009139811/6424368000:ℚ) (20899666592851,20970456622500)⟩,⟨powerIntervalFromScaled (78543991384493181/1000000000000000000:ℚ) (244502921607,245809317085), powerIntervalFromScaled (160166837710362883/1000000000000000000:ℚ) (691349491000,694006827720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17459599428336,17504290995724), powerIntervalFromScaled (1115394063/856582400:ℚ) (17781034152131,17828040332734)⟩,⟨powerIntervalFromScaled (154074791266237117/1000000000000000000:ℚ) (653328192113,655892658478), powerIntervalFromScaled (224613038064106819/1000000000000000000:ℚ) (1132212809150,1135759930895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24351735508030,24451358381941), powerIntervalFromScaled (649651937/428291200:ℚ) (24800055838006,24903596696941)⟩,⟨powerIntervalFromScaled (464600569905293181/1000000000000000000:ℚ) (3268616899436,3273869423399), powerIntervalFromScaled (553480845154462883/1000000000000000000:ℚ) (4219487933737,4224719161411)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343)⟩ ![
    ⟨⟨powerIntervalFromScaled (9009139811/6424368000:ℚ) (20899666592851,20970456622500), powerIntervalFromScaled (144795888913/102789888000:ℚ) (21105552621695,21177992319519)⟩,⟨powerIntervalFromScaled (102901091937818233/1000000000000000000:ℚ) (362578148597,364309254752), powerIntervalFromScaled (37087753328657311/250000000000000000:ℚ) (618227831750,620703737650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17781034152131,17828040332734), powerIntervalFromScaled (89603323061/68526592000:ℚ) (17942942359546,17991124620096)⟩,⟨powerIntervalFromScaled (42583939156917689/250000000000000000:ℚ) (756299505843,759108609641), powerIntervalFromScaled (208962152134181767/1000000000000000000:ℚ) (1018994995398,1022342067997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24800055838006,24903596696941), powerIntervalFromScaled (156566116817/102789888000:ℚ) (25025876931997,25131405544367)⟩,⟨powerIntervalFromScaled (492940016453318233/1000000000000000000:ℚ) (3563476722901,3568760449888), powerIntervalFromScaled (135923083949857311/250000000000000000:ℚ) (4111076907181,4116327574518)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (144795888913/102789888000:ℚ) (21105552621695,21177992319519), powerIntervalFromScaled (57037467/40309760:ℚ) (21312531559870,21386639043922)⟩,⟨powerIntervalFromScaled (106823981614128271/1000000000000000000:ℚ) (382916404935,384714464515), powerIntervalFromScaled (6106752659658771/40000000000000000:ℚ) (644649854312,647192683096)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89603323061/68526592000:ℚ) (17942942359546,17991124620096), powerIntervalFromScaled (44987560541/34263296000:ℚ) (18105645257397,18155016170754)⟩,⟨powerIntervalFromScaled (6819738833013229/40000000000000000:ℚ) (757321201654,760132626800), powerIntervalFromScaled (209437044600771729/1000000000000000000:ℚ) (1022374838554,1025728135693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (25025876931997,25131405544367), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25252806418616,25360342040103)⟩,⟨powerIntervalFromScaled (498856412644328271/1000000000000000000:ℚ) (3626037054943,3631322794428), powerIntervalFromScaled (22001564644382771/40000000000000000:ℚ) (4181268529203,4186507071913)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650)⟩ ![
    ⟨⟨powerIntervalFromScaled (57037467/40309760:ℚ) (21312531559870,21386639043922), powerIntervalFromScaled (146095192787/102789888000:ℚ) (21520604288394,21596397741109)⟩,⟨powerIntervalFromScaled (2213655213604743/20000000000000000:ℚ) (403259458125,405122929453), powerIntervalFromScaled (78461320305020263/500000000000000000:ℚ) (671017816454,673625876582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (18105645257397,18155016170754), powerIntervalFromScaled (90346919103/68526592000:ℚ) (18269143438221,18319715620075)⟩,⟨powerIntervalFromScaled (85372785746679737/500000000000000000:ℚ) (758955247393,761770381057), powerIntervalFromScaled (4200117391341257/20000000000000000:ℚ) (1026427835215,1029788575429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25252806418616,25360342040103), powerIntervalFromScaled (52621806897/34263296000:ℚ) (25480845124305,25590407071680)⟩,⟨powerIntervalFromScaled (10094204931096743/20000000000000000:ℚ) (3688271745485,3693557949053), powerIntervalFromScaled (278161786833570263/500000000000000000:ℚ) (4251137953982,4256362747576)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (146095192787/102789888000:ℚ) (21520604288394,21596397741109), powerIntervalFromScaled (36686211181/25697472000:ℚ) (21729771685065,21807269353069)⟩,⟨powerIntervalFromScaled (114477244422556541/1000000000000000000:ℚ) (423583435458,425510780350), powerIntervalFromScaled (40278071593005017/250000000000000000:ℚ) (697310511061,699982130822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90346919103/68526592000:ℚ) (18269143438221,18319715620075), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18433437492554,18485223601301)⟩,⟨powerIntervalFromScaled (42773072201194983/250000000000000000:ℚ) (761204379770,764024609633), powerIntervalFromScaled (210668840594743459/1000000000000000000:ℚ) (1031158000628,1034527398386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (25480845124305,25590407071680), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25709993872710,25821601523659)⟩,⟨powerIntervalFromScaled (510501328013656541/1000000000000000000:ℚ) (3750165974578,3755451144036), powerIntervalFromScaled (140636375857755017/250000000000000000:ℚ) (4320669811789,4325879285936)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973)⟩ ![
    ⟨⟨powerIntervalFromScaled (36686211181/25697472000:ℚ) (21729771685065,21807269353069), powerIntervalFromScaled (49131498887/34263296000:ℚ) (21940034624484,22019254818401)⟩,⟨powerIntervalFromScaled (118207249744222763/1000000000000000000:ℚ) (443865616519,445855302759), powerIntervalFromScaled (165237556217853797/1000000000000000000:ℚ) (723507535012,726241063559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18433437492554,18485223601301), powerIntervalFromScaled (18218103029/13705318400:ℚ) (18598528008940,18651540745570)⟩,⟨powerIntervalFromScaled (171533851065246203/1000000000000000000:ℚ) (764071793073,766898506200), powerIntervalFromScaled (211426169506877237/1000000000000000000:ℚ) (1036569751257,1039949015778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25709993872710,25821601523659), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25940253484702,26053926277661)⟩,⟨powerIntervalFromScaled (516229468508722763/1000000000000000000:ℚ) (3811705180843,3816987867824), powerIntervalFromScaled (568704702143853797/1000000000000000000:ℚ) (4389848982769,4395041620897)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (49131498887/34263296000:ℚ) (21940034624484,22019254818401), powerIntervalFromScaled (74022074299/51394944000:ℚ) (22151393978086,22232355072346)⟩,⟨powerIntervalFromScaled (121872595136498077/1000000000000000000:ℚ) (464084337761,466134841197), powerIntervalFromScaled (21162281787269447/125000000000000000:ℚ) (749589237371,752383045587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18218103029/13705318400:ℚ) (18598528008940,18651540745570), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18764415573949,18818667681924)⟩,⟨powerIntervalFromScaled (21508810593005553/125000000000000000:ℚ) (767561140506,770395722217), powerIntervalFromScaled (212278066417901923/1000000000000000000:ℚ) (1042667904529,1046058238577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25940253484702,26053926277661), powerIntervalFromScaled (26635729417/17131648000:ℚ) (26171624778401,26287382212384)⟩,⟨powerIntervalFromScaled (521894481158298077/1000000000000000000:ℚ) (3872875055051,3878153860602), powerIntervalFromScaled (71850121037744447/125000000000000000:ℚ) (4458660591010,4463834929898)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563)⟩ ![
    ⟨⟨powerIntervalFromScaled (74022074299/51394944000:ℚ) (22151393978086,22232355072346), powerIntervalFromScaled (29738760107/20557977600:ℚ) (22363850614158,22446571046812)⟩,⟨powerIntervalFromScaled (125473100652889053/1000000000000000000:ℚ) (484218909246,486328715579), powerIntervalFromScaled (86647093221808497/500000000000000000:ℚ) (775536672948,778389154170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18764415573949,18818667681924), powerIntervalFromScaled (91834111187/68526592000:ℚ) (18931100772194,18986605037332)⟩,⟨powerIntervalFromScaled (86351207252191503/500000000000000000:ℚ) (771676534794,774520367511), powerIntervalFromScaled (213224739760810947/1000000000000000000:ℚ) (1049457678043,1052860276714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (26171624778401,26287382212384), powerIntervalFromScaled (160464028439/102789888000:ℚ) (26404108569189,26521970203626)⟩,⟨powerIntervalFromScaled (527496180684389053/1000000000000000000:ℚ) (3933661534042,3938935108206), powerIntervalFromScaled (290417051062508497/500000000000000000:ℚ) (4527089998893,4532244628255)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (29738760107/20557977600:ℚ) (22363850614158,22446571046812), powerIntervalFromScaled (6222643853/4282912000:ℚ) (22577405397872,22661903670400)⟩,⟨powerIntervalFromScaled (12900858788162663/100000000000000000:ℚ) (504249541626,506417147920), powerIntervalFromScaled (8861258006835433/50000000000000000:ℚ) (801331560560,804241131171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91834111187/68526592000:ℚ) (18931100772194,18986605037332), powerIntervalFromScaled (11525738651/8565824000:ℚ) (19098584186337,19155353436700)⟩,⟨powerIntervalFromScaled (8671493161664567/50000000000000000:ℚ) (776422548058,779277010146), powerIntervalFromScaled (21426639631477337/100000000000000000:ℚ) (1056944688290,1060360737787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (26404108569189,26521970203626), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26637705669738,26757691124304)⟩,⟨powerIntervalFromScaled (53303438338472663/100000000000000000:ℚ) (3994050794936,3999317836329), powerIntervalFromScaled (29340195276355433/50000000000000000:ℚ) (4595122801728,4600256363790)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (6222643853/4282912000:ℚ) (22577405397872,22661903670400), powerIntervalFromScaled (149993104409/102789888000:ℚ) (22792059191302,22878353868430)⟩,⟨powerIntervalFromScaled (33119719980249851/250000000000000000:ℚ) (524157281787,526381197754), powerIntervalFromScaled (90545492242198209/500000000000000000:ℚ) (826956245391,829921345306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (19098584186337,19155353436700), powerIntervalFromScaled (92577707229/68526592000:ℚ) (19266866397114,19324913502890)⟩,⟨powerIntervalFromScaled (87126526034801791/500000000000000000:ℚ) (781804210959,784670675546), powerIntervalFromScaled (53850810308125149/250000000000000000:ℚ) (1065134948891,1068565625283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26637705669738,26757691124304), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26872416890025,26994545844480)⟩,⟨powerIntervalFromScaled (134627226776899851/250000000000000000:ℚ) (4054029249669,4059288505042), powerIntervalFromScaled (296355091044698209/500000000000000000:ℚ) (4662744822666,4667856011737)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (149993104409/102789888000:ℚ) (22792059191302,22878353868430), powerIntervalFromScaled (75321378173/51394944000:ℚ) (23007812853457,23095922562968)⟩,⟨powerIntervalFromScaled (67941900676656227/500000000000000000:ℚ) (543923955887,546202704963), powerIntervalFromScaled (23111433773841503/125000000000000000:ℚ) (852393664954,855412757995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92577707229/68526592000:ℚ) (19266866397114,19324913502890), powerIntervalFromScaled (371798021/274106368:ℚ) (19435947983341,19495285856730)⟩,⟨powerIntervalFromScaled (21896525054133497/125000000000000000:ℚ) (787827011159,790706844945), powerIntervalFromScaled (108317739032743773/500000000000000000:ℚ) (1074034868354,1077481336329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26872416890025,26994545844480), powerIntervalFromScaled (649651937/411159552:ℚ) (27108243037353,27232535231377)⟩,⟨powerIntervalFromScaled (271959785612806227/500000000000000000:ℚ) (4113583539773,4118833803575), powerIntervalFromScaled (74819092128954003/125000000000000000:ℚ) (4729942107842,4735029669875)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (75321378173/51394944000:ℚ) (23007812853457,23095922562968), powerIntervalFromScaled (50430802761/34263296000:ℚ) (23224667240297,23314610672851)⟩,⟨powerIntervalFromScaled (139223178221686627/1000000000000000000:ℚ) (563532118729,565864238979), powerIntervalFromScaled (188626429531048127/1000000000000000000:ℚ) (877627318221,880698892411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19435947983341,19495285856730), powerIntervalFromScaled (93321303271/68526592000:ℚ) (19605829521932,19666471117036)⟩,⟨powerIntervalFromScaled (176187526050451873/1000000000000000000:ℚ) (794496891075,797391453125), powerIntervalFromScaled (217963308789913373/1000000000000000000:ℚ) (1083651247390,1087114658987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (27108243037353,27232535231377), powerIntervalFromScaled (163062636187/102789888000:ℚ) (27345184916373,27471660149402)⟩,⟨powerIntervalFromScaled (549266196611286627/1000000000000000000:ℚ) (4172700531436,4177940645367), powerIntervalFromScaled (604331377186148127/1000000000000000000:ℚ) (4796700921762,4801763653911)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (50430802761/34263296000:ℚ) (23224667240297,23314610672851), powerIntervalFromScaled (7597103011/5139494400:ℚ) (23442623204761,23534419113711)⟩,⟨powerIntervalFromScaled (35624209501204879/250000000000000000:ℚ) (582965008579,585349053446), powerIntervalFromScaled (192295676325263867/1000000000000000000:ℚ) (902641237559,905763805330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (93321303271/68526592000:ℚ) (19605829521932,19666471117036), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19776511587912,19838469900618)⟩,⟨powerIntervalFromScaled (177299244984036133/1000000000000000000:ℚ) (801820245011,804730885525), powerIntervalFromScaled (54846733457920121/250000000000000000:ℚ) (1093991275794,1097472769125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (27345184916373,27471660149402), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27583243329097,27711921460166)⟩,⟨powerIntervalFromScaled (138637151403104879/250000000000000000:ℚ) (4231367310797,4236596163349), powerIntervalFromScaled (610045910970763867/1000000000000000000:ℚ) (4863007742903,4868044493073)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (7597103011/5139494400:ℚ) (23442623204761,23534419113711), powerIntervalFromScaled (152591712157/102789888000:ℚ) (23661681596791,23755348798001)⟩,⟨powerIntervalFromScaled (145704609594863511/1000000000000000000:ℚ) (602206506733,604641045652), powerIntervalFromScaled (195899025913871391/1000000000000000000:ℚ) (927419963163,930592061498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19776511587912,19838469900618), powerIntervalFromScaled (94064899313/68526592000:ℚ) (19947994754430,20011282822301)⟩,⟨powerIntervalFromScaled (178507571656128609/1000000000000000000:ℚ) (809803915624,812731974696), powerIntervalFromScaled (220906552090036489/1000000000000000000:ℚ) (1105062528906,1108563226863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27583243329097,27711921460166), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27822419074924,27953320022503)⟩,⟨powerIntervalFromScaled (559766622028463511/1000000000000000000:ℚ) (4289571179470,4294787705471), powerIntervalFromScaled (615696148364071391/1000000000000000000:ℚ) (4928849259529,4933858925918)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (152591712157/102789888000:ℚ) (23661681596791,23755348798001), powerIntervalFromScaled (25540227349/17131648000:ℚ) (23881843263354,23977400635021)⟩,⟨powerIntervalFromScaled (74423161637000849/500000000000000000:ℚ) (621241101183,623724720075), powerIntervalFromScaled (199436295132569141/1000000000000000000:ℚ) (951948519702,955168710205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (94064899313/68526592000:ℚ) (19947994754430,20011282822301), powerIntervalFromScaled (47218348667/34263296000:ℚ) (20120279592773,20184910494937)⟩,⟨powerIntervalFromScaled (179812718875830859/1000000000000000000:ℚ) (818455189816,821401996169), powerIntervalFromScaled (111261180481049151/500000000000000000:ℚ) (1116872963696,1120393972648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27822419074924,27953320022503), powerIntervalFromScaled (82505795999/51394944000:ℚ) (28062712950656,28195856692493)⟩,⟨powerIntervalFromScaled (282460035543650849/500000000000000000:ℚ) (4347299650285,4352502830431), powerIntervalFromScaled (621281900879769141/1000000000000000000:ℚ) (4994212365689,4999193896332)⟩⟩])

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (25540227349/17131648000:ℚ) (23881843263354,23977400635021), powerIntervalFromScaled (153891016031/102789888000:ℚ) (24103109048464,24200575530938)⟩,⟨powerIntervalFromScaled (30384362138457951/200000000000000000:ℚ) (640053853886,642585155552), powerIntervalFromScaled (202907302288888829/1000000000000000000:ℚ) (976212394949,979479263866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (20120279592773,20184910494937), powerIntervalFromScaled (1115394063/806195200:ℚ) (20293366672379,20359353529417)⟩,⟨powerIntervalFromScaled (181214897863211171/1000000000000000000:ℚ) (827781794042,830748663749), powerIntervalFromScaled (44846911273162049/200000000000000000:ℚ) (1129430914472,1132973322948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (28062712950656,28195856692493), powerIntervalFromScaled (649651937/403097600:ℚ) (28304125750516,28439532323477)⟩,⟨powerIntervalFromScaled (114001755884497951/200000000000000000:ℚ) (4404540443232,4409729303611), powerIntervalFromScaled (626802981542788829/1000000000000000000:ℚ) (5059084157419,5064036549714)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (255/256:ℚ) (9914651905421,9915039962511)⟩ ![
    ⟨⟨powerIntervalFromScaled (153891016031/102789888000:ℚ) (24103109048464,24200575530938), powerIntervalFromScaled (102810561333/68526592000:ℚ) (24214156248428,24312584408310)⟩,⟨powerIntervalFromScaled (164511763313997041/1000000000000000000:ℚ) (718876484189,721599169419), powerIntervalFromScaled (195082869088207491/1000000000000000000:ℚ) (921789126829,924950054161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/806195200:ℚ) (20293366672379,20359353529417), powerIntervalFromScaled (189988788731/137053184000:ℚ) (20380211230103,20446880997721)⟩,⟨powerIntervalFromScaled (191487471970692509/1000000000000000000:ℚ) (897112597771,900223981654), powerIntervalFromScaled (216462474294502959/1000000000000000000:ℚ) (1072783931380,1076228186181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (28304125750516,28439532323477), powerIntervalFromScaled (331972139807/205579776000:ℚ) (28425251994488,28561797515268)⟩,⟨powerIntervalFromScaled (584613433519197041/1000000000000000000:ℚ) (4570122789455,4575264262298), powerIntervalFromScaled (620004179784007491/1000000000000000000:ℚ) (4979236911032,4984224996920)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9914651905421,9915039962511), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (102810561333/68526592000:ℚ) (24214156248428,24312584408310), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24325479793209,24424874388814)⟩,⟨powerIntervalFromScaled (83017812421287231/500000000000000000:ℚ) (728610535006,731355962513), powerIntervalFromScaled (196732058158979251/1000000000000000000:ℚ) (933178334187,936361805669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (189988788731/137053184000:ℚ) (20380211230103,20446880997721), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (192294127253420749/1000000000000000000:ℚ) (902630630694,905753177055), powerIntervalFromScaled (108679438494962769/500000000000000000:ℚ) (1079270505919,1082726214138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331972139807/205579776000:ℚ) (28425251994488,28561797515268), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (293572599724287231/500000000000000000:ℚ) (4599021873507,4604154184155), powerIntervalFromScaled (622679395885679251/1000000000000000000:ℚ) (5010607806718,5015582086641)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T23Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T23Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (871868569819002759/1000000000000000000:ℚ) (8187192032743,8189543758833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (880555123532402759/1000000000000000000:ℚ) (8306451153405,8308664601078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (880555123532402759/1000000000000000000:ℚ) (8306451153405,8308664601078)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451), powerIntervalFromScaled (12981103543/25697472000:ℚ) (2241261110305,2256619014969)⟩,⟨powerIntervalFromScaled (81646782878899271/125000000000000000:ℚ) (5372544367838,5377339408775), powerIntervalFromScaled (379560975375515701/500000000000000000:ℚ) (6689730014598,6693592806129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692), powerIntervalFromScaled (3346182189/8565824000:ℚ) (1276436327512,1288490887298)⟩,⟨powerIntervalFromScaled (93748384474786771/125000000000000000:ℚ) (6572627194261,6576589135828), powerIntervalFromScaled (422297590631815701/500000000000000000:ℚ) (7816299062812,7819064739971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1377633192909,1390159061793), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1783025779414,1797119654479)⟩,⟨powerIntervalFromScaled (87390524885024271/125000000000000000:ℚ) (5932653499163,5937102940526), powerIntervalFromScaled (402727081551815701/500000000000000000:ℚ) (7293572329030,7296878253680)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (12981103543/25697472000:ℚ) (2241261110305,2256619014969), powerIntervalFromScaled (7048248803/12848736000:ℚ) (2684686609568,2700855743133)⟩,⟨powerIntervalFromScaled (134320118499267449/200000000000000000:ℚ) (5595053224900,5599720544774), powerIntervalFromScaled (24123281391075529/31250000000000000:ℚ) (6855205396465,6858923078941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/8565824000:ℚ) (1276436327512,1288490887298), powerIntervalFromScaled (371798021/856582400:ℚ) (1607711284544,1621185388375)⟩,⟨powerIntervalFromScaled (155913525594427449/200000000000000000:ℚ) (6954172291299,6957800439937), powerIntervalFromScaled (13569179418651827/15625000000000000:ℚ) (8140099001769,8142504647031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1783025779414,1797119654479), powerIntervalFromScaled (649651937/1284873600:ℚ) (2245776467192,2261144532508)⟩,⟨powerIntervalFromScaled (143114342711767449/200000000000000000:ℚ) (6137341711765,6141645522806), powerIntervalFromScaled (1597204175006869/1953125000000000:ℚ) (7456801777871,7459944598123)⟩⟩])

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/12848736000:ℚ) (2684686609568,2700855743133), powerIntervalFromScaled (1172335571/2055797760:ℚ) (2922783879382,2939246351566)⟩,⟨powerIntervalFromScaled (140169834415478207/200000000000000000:ℚ) (5954018020440,5958452729238), powerIntervalFromScaled (750438282511457037/1000000000000000000:ℚ) (6578396071732,6582353198503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1607711284544,1621185388375), powerIntervalFromScaled (7807758441/17131648000:ℚ) (1789009410572,1803122998642)⟩,⟨powerIntervalFromScaled (162892301473958207/200000000000000000:ℚ) (7412854933475,7416042175843), powerIntervalFromScaled (858135815013857037/1000000000000000000:ℚ) (7999763385402,8002327381722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2245776467192,2261144532508), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2499027824506,2514901589328)⟩,⟨powerIntervalFromScaled (148656729660238207/200000000000000000:ℚ) (6487108690094,6491141151236), powerIntervalFromScaled (794329296749057037/1000000000000000000:ℚ) (7147090598585,7150538434422)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172335571/2055797760:ℚ) (2922783879382,2939246351566), powerIntervalFromScaled (894817157/1511616000:ℚ) (3171913103774,3188587600066)⟩,⟨powerIntervalFromScaled (698880329472833409/1000000000000000000:ℚ) (5929635019840,5934086533797), powerIntervalFromScaled (747121660868316351/1000000000000000000:ℚ) (6536028771583,6540021089275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7807758441/17131648000:ℚ) (1789009410572,1803122998642), powerIntervalFromScaled (4089778231/8565824000:ℚ) (1980879422732,1995578124062)⟩,⟨powerIntervalFromScaled (818181277073233409/1000000000000000000:ℚ) (7462292368893,7465429613021), powerIntervalFromScaled (860499107749316351/1000000000000000000:ℚ) (8031920965393,8034448985572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2499027824506,2514901589328), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2767046816604,2783327925833)⟩,⟨powerIntervalFromScaled (739406296896133409/1000000000000000000:ℚ) (6437804710803,6441877094861), powerIntervalFromScaled (789497266355916351/1000000000000000000:ℚ) (7083758779344,7087266642468)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (19/64:ℚ) (699739262695,708289015824)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/1511616000:ℚ) (3171913103774,3188587600066), powerIntervalFromScaled (61962960739/102789888000:ℚ) (3300639347896,3317387890643)⟩,⟨powerIntervalFromScaled (353314159387320491/500000000000000000:ℚ) (6025770894278,6030155320811), powerIntervalFromScaled (146317958541549509/200000000000000000:ℚ) (6338771343190,6342922276295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (1980879422732,1995578124062), powerIntervalFromScaled (3346182189/6852659200:ℚ) (2080808361000,2095777530122)⟩,⟨powerIntervalFromScaled (414394677413370491/500000000000000000:ℚ) (7603844561978,7606836060341), powerIntervalFromScaled (170138632162389509/200000000000000000:ℚ) (7898755925505,7901431714140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2767046816604,2783327925833), powerIntervalFromScaled (1948955811/3426329600:ℚ) (2906635348521,2923080813318)⟩,⟨powerIntervalFromScaled (373029513253570491/500000000000000000:ℚ) (6522472652496,6526476147023), powerIntervalFromScaled (154415284284949509/200000000000000000:ℚ) (6856907840900,6860624000443)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (699739262695,708289015824), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (61962960739/102789888000:ℚ) (3300639347896,3317387890643), powerIntervalFromScaled (31539177401/51394944000:ℚ) (3432152866113,3448953373650)⟩,⟨powerIntervalFromScaled (43932601163096459/62500000000000000:ℚ) (5979718062434,5984134903257), powerIntervalFromScaled (727528590532527123/1000000000000000000:ℚ) (6287507775433,6291698498790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/6852659200:ℚ) (2080808361000,2095777530122), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2183415205601,2198639230191)⟩,⟨powerIntervalFromScaled (51747064559715209/62500000000000000:ℚ) (7592654497139,7595657655604), powerIntervalFromScaled (849511689222127123/1000000000000000000:ℚ) (7882758825298,7885452149752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/3426329600:ℚ) (2906635348521,2923080813318), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3049964588785,3066546929152)⟩,⟨powerIntervalFromScaled (46322641441208959/62500000000000000:ℚ) (6460118730473,6464173113060), powerIntervalFromScaled (766928990470027123/1000000000000000000:ℚ) (6790324776832,6794100045273)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (17/64:ℚ) (548465096317,555784339438)⟩ ![
    ⟨⟨powerIntervalFromScaled (31539177401/51394944000:ℚ) (3432152866113,3448953373650), powerIntervalFromScaled (12838749773/20557977600:ℚ) (3566463123076,3583292943775)⟩,⟨powerIntervalFromScaled (43648023303151627/62500000000000000:ℚ) (5923299883674,5927755740387), powerIntervalFromScaled (722624852942128227/1000000000000000000:ℚ) (6225783842730,6230021679377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2183415205601,2198639230191), powerIntervalFromScaled (17474506987/34263296000:ℚ) (2288711163565,2304173778407)⟩,⟨powerIntervalFromScaled (51642518086701627/62500000000000000:ℚ) (7570288587393,7573314980315), powerIntervalFromScaled (847498618993328227/1000000000000000000:ℚ) (7855525402618,7858248472842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3049964588785,3066546929152), powerIntervalFromScaled (30533641039/51394944000:ℚ) (3197050192251,3213740993692)⟩,⟨powerIntervalFromScaled (45957722991170377/62500000000000000:ℚ) (6386017212036,6390130946530), powerIntervalFromScaled (760843680674928227/1000000000000000000:ℚ) (6711874136437,6715717846490)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (548465096317,555784339438), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (12838749773/20557977600:ℚ) (3566463123076,3583292943775), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3703579448818,3720415367641)⟩,⟨powerIntervalFromScaled (346486609530908089/500000000000000000:ℚ) (5856667962199,5861168904387), powerIntervalFromScaled (716883726030485881/1000000000000000000:ℚ) (6153763417482,6158055116038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17474506987/34263296000:ℚ) (2288711163565,2304173778407), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2396707246261,2412391542385)⟩,⟨powerIntervalFromScaled (411887800793708089/500000000000000000:ℚ) (7536837745194,7539898710995), powerIntervalFromScaled (844658921981585881/1000000000000000000:ℚ) (7817159556449,7819924301979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/51394944000:ℚ) (3197050192251,3213740993692), powerIntervalFromScaled (649651937/1070728000:ℚ) (3347907540456,3364677467149)⟩,⟨powerIntervalFromScaled (364273504555508089/500000000000000000:ℚ) (6300350725322,6304531536224), powerIntervalFromScaled (753825019112985881/1000000000000000000:ℚ) (6621747760794,6625668473783)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (15/64:ℚ) (416970868576,423064516486)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3703579448818,3720415367641), powerIntervalFromScaled (66424536991/102789888000:ℚ) (3843511042957,3860329287833)⟩,⟨powerIntervalFromScaled (686741064664231759/1000000000000000000:ℚ) (5779994552321,5784546027538), powerIntervalFromScaled (22197208351242283/31250000000000000:ℚ) (6071631033398,6075982679389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2396707246261,2412391542385), powerIntervalFromScaled (18218103029/34263296000:ℚ) (2507414276866,2523302710389)⟩,⟨powerIntervalFromScaled (820443722408631759/1000000000000000000:ℚ) (7492411792711,7495518345241), powerIntervalFromScaled (6570295996058227/7812500000000000:ℚ) (7767784255284,7770602237608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3347907540456,3364677467149), powerIntervalFromScaled (31832944913/51394944000:ℚ) (3502551752061,3519370559575)⟩,⟨powerIntervalFromScaled (720836937490031759/1000000000000000000:ℚ) (6203326823219,6207581583708), powerIntervalFromScaled (23308683064873533/31250000000000000:ℚ) (6520162354308,6524167749614)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (416970868576,423064516486), powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676)⟩ ![
    ⟨⟨powerIntervalFromScaled (66424536991/102789888000:ℚ) (3843511042957,3860329287833), powerIntervalFromScaled (33769965527/51394944000:ℚ) (3986266978705,4003043226724)⟩,⟨powerIntervalFromScaled (339838557433995133/500000000000000000:ℚ) (5693472876527,5698079621644), powerIntervalFromScaled (140582295922955327/200000000000000000:ℚ) (5979592245848,5984009174532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18218103029/34263296000:ℚ) (2507414276866,2523302710389), powerIntervalFromScaled (371798021/685265920:ℚ) (2620842897408,2636917298066)⟩,⟨powerIntervalFromScaled (408144853866895133/500000000000000000:ℚ) (7437139636467,7440302377558), powerIntervalFromScaled (167304231244775327/200000000000000000:ℚ) (7707541775954,7710424102147)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/51394944000:ℚ) (3502551752061,3519370559575), powerIntervalFromScaled (649651937/1027898880:ℚ) (3660997692678,3677834240276)⟩,⟨powerIntervalFromScaled (356099006756395133/500000000000000000:ℚ) (6095178473995,6099513095061), powerIntervalFromScaled (147401481740875327/200000000000000000:ℚ) (6407360002909,6411456768676)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/51394944000:ℚ) (3986266978705,4003043226724), powerIntervalFromScaled (3488535959/5139494400:ℚ) (4280287558551,4296904670774)⟩,⟨powerIntervalFromScaled (164238249425693289/250000000000000000:ℚ) (5417943049955,5422713088260), powerIntervalFromScaled (700218835343029659/1000000000000000000:ℚ) (5946208233016,5950648340071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2620842897408,2636917298066), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2855906610126,2872295969790)⟩,⟨powerIntervalFromScaled (199853466950293289/250000000000000000:ℚ) (7213923460267,7217307077535), powerIntervalFromScaled (836761243472729659/1000000000000000000:ℚ) (7710768837630,7713647734133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1027898880:ℚ) (3660997692678,3677834240276), powerIntervalFromScaled (8445475181/12848736000:ℚ) (3989353013305,4006128092697)⟩,⟨powerIntervalFromScaled (171507663877618289/250000000000000000:ℚ) (5771274672217,5775831802360), powerIntervalFromScaled (732745763945729659/1000000000000000000:ℚ) (6353386800875,6357526280430)⟩⟩])

private theorem secondLRRLLChecked : secondLRRLL.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def secondLRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (5/32:ℚ) (171579681363,174794457139)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/5139494400:ℚ) (4280287558551,4296904670774), powerIntervalFromScaled (36000753653/51394944000:ℚ) (4585711386598,4602065609111)⟩,⟨powerIntervalFromScaled (63815205868625459/100000000000000000:ℚ) (5193257429017,5198145783626), powerIntervalFromScaled (680312375057275853/1000000000000000000:ℚ) (5701236955578,5705838817653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2855906610126,2872295969790), powerIntervalFromScaled (10038546567/17131648000:ℚ) (3101980140858,3118604463526)⟩,⟨powerIntervalFromScaled (78649817324475459/100000000000000000:ℚ) (7044539925607,7048084554431), powerIntervalFromScaled (822750469899775853/1000000000000000000:ℚ) (7523160251492,7526235292282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (3989353013305,4006128092697), powerIntervalFromScaled (5846867433/8565824000:ℚ) (4333087706114,4349666288831)⟩,⟨powerIntervalFromScaled (66339199071425459/100000000000000000:ℚ) (5495578880095,5500304899066), powerIntervalFromScaled (709405829581875853/1000000000000000000:ℚ) (6060352012718,6064711767116)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (171579681363,174794457139), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/51394944000:ℚ) (4585711386598,4602065609111), powerIntervalFromScaled (9279036929/12848736000:ℚ) (4902606865446,4918590244577)⟩,⟨powerIntervalFromScaled (616119579405192109/1000000000000000000:ℚ) (4933794653647,4938802234576), powerIntervalFromScaled (657249628275574121/1000000000000000000:ℚ) (5421511927475,5426279977069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/17131648000:ℚ) (3101980140858,3118604463526), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3359142736326,3375917295717)⟩,⟨powerIntervalFromScaled (770386874291192109/1000000000000000000:ℚ) (6835030685863,6838766369536), powerIntervalFromScaled (805622752849574121/1000000000000000000:ℚ) (7295799338655,7299103072997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/8565824000:ℚ) (4333087706114,4349666288831), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4692312469102,4708552760314)⟩,⟨powerIntervalFromScaled (637123327831492109/1000000000000000000:ℚ) (5181049909757,5185944298419), powerIntervalFromScaled (682511996323974121/1000000000000000000:ℚ) (5728146169455,5732730990292)⟩⟩])

private theorem secondLRRLRChecked : secondLRRLR.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split secondLRRLL secondLRRLR

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split secondLRRLLChecked secondLRRLRChecked

private def secondLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/12848736000:ℚ) (4902606865446,4918590244577), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (318714656727812769/500000000000000000:ℚ) (5184679969310,5189572567979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3359142736326,3375917295717), powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030)⟩,⟨powerIntervalFromScaled (10373572684605901/15625000000000000:ℚ) (5501823372939,5506545782609), powerIntervalFromScaled (395887863183812769/500000000000000000:ℚ) (7113599712059,7117079392048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4692312469102,4708552760314), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (329229376545012769/500000000000000000:ℚ) (5436067020225,5440826924294)⟩⟩]

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9622966089024,9624654982105)⟩,⟨powerIntervalFromScaled (330449003579/2000000000000:ℚ) (723424156352,726157490051), powerIntervalFromScaled (553984422453468241/1000000000000000000:ℚ) (4225089178203,4230319291957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030), powerIntervalFromScaled (371798021/428291200:ℚ) (7336074796005,7346459206261)⟩,⟨powerIntervalFromScaled (3930440793739/10000000000000:ℚ) (2560973819628,2565987986637), powerIntervalFromScaled (732587035729768241/1000000000000000000:ℚ) (6351379302684,6355520358295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (649651937/642436800:ℚ) (10246456812806,10247601230905)⟩,⟨powerIntervalFromScaled (205859753819/2000000000000:ℚ) (362726109147,364457708214), powerIntervalFromScaled (553984422453468241/1000000000000000000:ℚ) (4225089178203,4230319291957)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9622966089024,9624654982105), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (51780903321188229/125000000000000000:ℚ) (2764971269513,2770079975430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7336074796005,7346459206261), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10931838013561,10936306656380)⟩,⟨powerIntervalFromScaled (88219296023914119/1000000000000000000:ℚ) (289652419300,291129204772), powerIntervalFromScaled (80367044483925729/125000000000000000:ℚ) (5250149217045,5255008908964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10246456812806,10247601230905), powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (43987269273913229/125000000000000000:ℚ) (2179472468950,2184245545174)⟩⟩])

private theorem secondRLChecked : secondRL.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131), powerIntervalFromScaled (15971401307/12848736000:ℚ) (16068380361035,16103375860943)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (235512709626702759/1000000000000000000:ℚ) (1213242280793,1216922470367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10931838013561,10936306656380), powerIntervalFromScaled (4833374273/4282912000:ℚ) (13015911271893,13031658546971)⟩,⟨powerIntervalFromScaled (71659021770497241/1000000000000000000:ℚ) (213877831493,215061916843), powerIntervalFromScaled (219638029556241463/500000000000000000:ℚ) (3012004869310,3017199233004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948), powerIntervalFromScaled (8445475181/6424368000:ℚ) (18153911834583,18203636669484)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (445538790480802759/1000000000000000000:ℚ) (3074849289512,3080060701715)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (15971401307/12848736000:ℚ) (16068380361035,16103375860943), powerIntervalFromScaled (33058196677/25697472000:ℚ) (17316794038855,17360466023517)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (205484711161697333/1000000000000000000:ℚ) (994353391478,997654591650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (13015911271893,13031658546971), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14132066965350,14154505568151)⟩,⟨powerIntervalFromScaled (115111334374902667/1000000000000000000:ℚ) (427010262089,428948236434), powerIntervalFromScaled (324345331619725999/1000000000000000000:ℚ) (1935081382639,1939650460924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (18153911834583,18203636669484), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19710667380116,19772116931249)⟩,⟨powerIntervalFromScaled (189454724649274001/1000000000000000000:ℚ) (883254619314,886337753770), powerIntervalFromScaled (446649801934897333/1000000000000000000:ℚ) (3086040464355,3091254717907)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (33058196677/25697472000:ℚ) (17316794038855,17360466023517), powerIntervalFromScaled (67231787417/51394944000:ℚ) (17959998146497,18008304692115)⟩,⟨powerIntervalFromScaled (13760903368429767/250000000000000000:ℚ) (145562520791,146449290768), powerIntervalFromScaled (44189353510055251/250000000000000000:ℚ) (798248340177,801151150633)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14132066965350,14154505568151), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14708824066800,14734881908437)⟩,⟨powerIntervalFromScaled (37646216081894749/250000000000000000:ℚ) (631854075130,634364692913), powerIntervalFromScaled (65857273469195233/250000000000000000:ℚ) (1428608267605,1432605559199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19710667380116,19772116931249), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20515097999760,20582831852305)⟩,⟨powerIntervalFromScaled (73607736899954767/250000000000000000:ℚ) (1680342788167,1684651795850), powerIntervalFromScaled (108552532514805251/250000000000000000:ℚ) (2961469528164,2966648818201)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (67231787417/51394944000:ℚ) (17959998146497,18008304692115), powerIntervalFromScaled (100510561/75580800:ℚ) (18615918258263,18669060600311)⟩,⟨powerIntervalFromScaled (32997681566110057/500000000000000000:ℚ) (189673133340,190756109406), powerIntervalFromScaled (192080127360742107/1000000000000000000:ℚ) (901165699121,904285286804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14708824066800,14734881908437), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15298089209628,15327952600104)⟩,⟨powerIntervalFromScaled (142030672659957893/1000000000000000000:ℚ) (580185156448,582561831462), powerIntervalFromScaled (129561022418739943/500000000000000000:ℚ) (1394664241582,1398614849339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20515097999760,20582831852305), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21336974180892,21411279233082)⟩,⟨powerIntervalFromScaled (160752674229260057/500000000000000000:ℚ) (1910415109705,1914961221832), powerIntervalFromScaled (466301990637842107/1000000000000000000:ℚ) (3286092455991,3291347861695)⟩⟩])))

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (100510561/75580800:ℚ) (18615918258263,18669060600311), powerIntervalFromScaled (69462575543/51394944000:ℚ) (19284592092994,19342774195826)⟩,⟨powerIntervalFromScaled (37764425525817077/500000000000000000:ℚ) (230932872777,232185798945), powerIntervalFromScaled (206003228744101391/1000000000000000000:ℚ) (998015629132,1001323701927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15298089209628,15327952600104), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15899903029219,15933761178856)⟩,⟨powerIntervalFromScaled (134898072952898609/1000000000000000000:ℚ) (538177841587,540440759175), powerIntervalFromScaled (128127026905932923/500000000000000000:ℚ) (1372204351921,1376123418871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21336974180892,21411279233082), powerIntervalFromScaled (12343386803/8565824000:ℚ) (22176352599618,22257519887647)⟩,⟨powerIntervalFromScaled (173817221657267077/500000000000000000:ℚ) (2141059175712,2145802915958), powerIntervalFromScaled (497477797926201391/1000000000000000000:ℚ) (3611428921853,3616714331104)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (69462575543/51394944000:ℚ) (19284592092994,19342774195826), powerIntervalFromScaled (140040545149/102789888000:ℚ) (19623723306088,19684502620558)⟩,⟨powerIntervalFromScaled (28338012071826909/250000000000000000:ℚ) (417523935972,419432387354), powerIntervalFromScaled (184010542910735531/1000000000000000000:ℚ) (846475885690,849482516448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15899903029219,15933761178856), powerIntervalFromScaled (8551354483/6852659200:ℚ) (16205528229296,16241455609274)⟩,⟨powerIntervalFromScaled (160294158217664469/1000000000000000000:ℚ) (692151304190,694810566405), powerIntervalFromScaled (56279214522548091/250000000000000000:ℚ) (1135919295755,1139472682001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (22176352599618,22257519887647), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22602622633327,22687331457399)⟩,⟨powerIntervalFromScaled (100632024737426909/250000000000000000:ℚ) (2651612492423,2656671440329), powerIntervalFromScaled (484293426594835531/1000000000000000000:ℚ) (3472665609917,3477943601681)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (140040545149/102789888000:ℚ) (19623723306088,19684502620558), powerIntervalFromScaled (35288984803/25697472000:ℚ) (19966056868069,20029485395151)⟩,⟨powerIntervalFromScaled (7346320505948183/62500000000000000:ℚ) (440221692484,442200278572), powerIntervalFromScaled (189400439732290491/1000000000000000000:ℚ) (882885470279,885967847969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/6852659200:ℚ) (16205528229296,16241455609274), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16514305570170,16552350555111)⟩,⟨powerIntervalFromScaled (158313044271709509/1000000000000000000:ℚ) (679708226173,682337455665), powerIntervalFromScaled (14017398724001817/62500000000000000:ℚ) (1129752911222,1133295865750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22602622633327,22687331457399), powerIntervalFromScaled (18839906173/12848736000:ℚ) (23033289108049,23121613756616)⟩,⟨powerIntervalFromScaled (25964441301191933/62500000000000000:ℚ) (2776505190243,2781618579997), powerIntervalFromScaled (498613275878790491/1000000000000000000:ℚ) (3623459372671,3628745060034)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (35288984803/25697472000:ℚ) (19966056868069,20029485395151), powerIntervalFromScaled (5690853331/4111595520:ℚ) (20311597355145,20377727428679)⟩,⟨powerIntervalFromScaled (60684103489497933/500000000000000000:ℚ) (461285268726,463327429599), powerIntervalFromScaled (97214531458189859/500000000000000000:ℚ) (917286168513,920438126840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16514305570170,16552350555111), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16826239968180,16866451285702)⟩,⟨powerIntervalFromScaled (78349275690660141/500000000000000000:ℚ) (669620490427,672225131681), powerIntervalFromScaled (111903461405452067/500000000000000000:ℚ) (1126290337355,1129827413015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (23033289108049,23121613756616), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23468358880833,23560374145918)⟩,⟨powerIntervalFromScaled (214045715488497933/500000000000000000:ℚ) (2900792050165,2905951602912), powerIntervalFromScaled (256346867320139859/500000000000000000:ℚ) (3773682469182,3778966859886)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (5690853331/4111595520:ℚ) (20311597355145,20377727428679), powerIntervalFromScaled (71693363669/51394944000:ℚ) (20660349313966,20729233598894)⟩,⟨powerIntervalFromScaled (3120784981593559/25000000000000000:ℚ) (480610759735,482710029043), powerIntervalFromScaled (49773590011753127/250000000000000000:ℚ) (949568652683,952784217288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16826239968180,16866451285702), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17141336305032,17183763033718)⟩,⟨powerIntervalFromScaled (38863174117646873/250000000000000000:ℚ) (661868592803,664454190813), powerIntervalFromScaled (5592608485818941/25000000000000000:ℚ) (1125537365397,1129073160612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23468358880833,23560374145918), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23907838760429,24003619934703)⟩,⟨powerIntervalFromScaled (11012688795813559/25000000000000000:ℚ) (3024330229761,3029528084334), powerIntervalFromScaled (131633248406978127/250000000000000000:ℚ) (3923188392961,3928462965213)⟩⟩])

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (71693363669/51394944000:ℚ) (20660349313966,20729233598894), powerIntervalFromScaled (144502121401/102789888000:ℚ) (21012317262046,21084008752673)⟩,⟨powerIntervalFromScaled (127928852300790071/1000000000000000000:ℚ) (498105145754,500255145899), powerIntervalFromScaled (101697157445067129/500000000000000000:ℚ) (979632160829,982905538368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17141336305032,17183763033718), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17459599428336,17504290995724)⟩,⟨powerIntervalFromScaled (77288730402382871/500000000000000000:ℚ) (656439748439,659011932275), powerIntervalFromScaled (223972448592609929/1000000000000000000:ℚ) (1127505646512,1131044787303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23907838760429,24003619934703), powerIntervalFromScaled (4547563559/3023232000:ℚ) (24351735508030,24451358381941)⟩,⟨powerIntervalFromScaled (452677796947090071/1000000000000000000:ℚ) (3146982503399,3152211212132), powerIntervalFromScaled (270064638908467129/500000000000000000:ℚ) (4071835745151,4077092442880)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714)⟩ ![
    ⟨⟨powerIntervalFromScaled (144502121401/102789888000:ℚ) (21012317262046,21084008752673), powerIntervalFromScaled (58023927373/41115955200:ℚ) (21189508635917,21262623704710)⟩,⟨powerIntervalFromScaled (73489240891968967/500000000000000000:ℚ) (609902014139,612356498414), powerIntervalFromScaled (189383545931362883/1000000000000000000:ℚ) (882770598724,885852740879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17459599428336,17504290995724), powerIntervalFromScaled (88859727019/68526592000:ℚ) (17619920040592,17665762671164)⟩,⟨powerIntervalFromScaled (170302557423237117/1000000000000000000:ℚ) (756084491772,758893106794), powerIntervalFromScaled (104146650793531033/500000000000000000:ℚ) (1014240712723,1017579002215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (24351735508030,24451358381941), powerIntervalFromScaled (155266812943/102789888000:ℚ) (24575342307382,24676914607308)⟩,⟨powerIntervalFromScaled (240460153191168967/500000000000000000:ℚ) (3437439748024,3442714601931), powerIntervalFromScaled (530812636191162883/1000000000000000000:ℚ) (3969789837611,3975059662161)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7319265313178,7329702705714), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (58023927373/41115955200:ℚ) (21189508635917,21262623704710), powerIntervalFromScaled (18202189433/12848736000:ℚ) (21367505688176,21442057706444)⟩,⟨powerIntervalFromScaled (148377882693993181/1000000000000000000:ℚ) (618391176182,620867500733), powerIntervalFromScaled (95564770271315059/500000000000000000:ℚ) (894667530817,897773952957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88859727019/68526592000:ℚ) (17619920040592,17665762671164), powerIntervalFromScaled (1115394063/856582400:ℚ) (17781034152131,17828040332734)⟩,⟨powerIntervalFromScaled (85136098414184941/500000000000000000:ℚ) (755887878738,758696046737), powerIntervalFromScaled (208580976838506819/1000000000000000000:ℚ) (1016284691480,1019626760958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (24575342307382,24676914607308), powerIntervalFromScaled (649651937/428291200:ℚ) (24800055838006,24903596696941)⟩,⟨powerIntervalFromScaled (486961249840493181/1000000000000000000:ℚ) (3500605834658,3505885950116), powerIntervalFromScaled (268641719796165059/500000000000000000:ℚ) (4040578713782,4045839826709)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343)⟩ ![
    ⟨⟨powerIntervalFromScaled (18202189433/12848736000:ℚ) (21367505688176,21442057706444), powerIntervalFromScaled (17197083823/12092928000:ℚ) (21546308975501,21622311355241)⟩,⟨powerIntervalFromScaled (149685001470318233/1000000000000000000:ℚ) (626353778292,628850435896), powerIntervalFromScaled (48195729221707311/250000000000000000:ℚ) (905979434185,909108731185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17781034152131,17828040332734), powerIntervalFromScaled (89603323061/68526592000:ℚ) (17942942359546,17991124620096)⟩,⟨powerIntervalFromScaled (42583939156917689/250000000000000000:ℚ) (756299505843,759108609641), powerIntervalFromScaled (208962152134181767/1000000000000000000:ℚ) (1018994995398,1022342067997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24800055838006,24903596696941), powerIntervalFromScaled (156566116817/102789888000:ℚ) (25025876931997,25131405544367)⟩,⟨powerIntervalFromScaled (492940016453318233/1000000000000000000:ℚ) (3563476722901,3568760449888), powerIntervalFromScaled (135923083949857311/250000000000000000:ℚ) (4111076907181,4116327574518)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7611179383525,7620672058343), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (17197083823/12092928000:ℚ) (21546308975501,21622311355241), powerIntervalFromScaled (146732909527/102789888000:ℚ) (21725919052822,21803385246617)⟩,⟨powerIntervalFromScaled (150899616994728271/1000000000000000000:ℚ) (633781527205,636297020670), powerIntervalFromScaled (7773737470438771/40000000000000000:ℚ) (916696949354,919847731723)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89603323061/68526592000:ℚ) (17942942359546,17991124620096), powerIntervalFromScaled (44987560541/34263296000:ℚ) (18105645257397,18155016170754)⟩,⟨powerIntervalFromScaled (6819738833013229/40000000000000000:ℚ) (757321201654,760132626800), powerIntervalFromScaled (209437044600771729/1000000000000000000:ℚ) (1022374838554,1025728135693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (25025876931997,25131405544367), powerIntervalFromScaled (78607884377/51394944000:ℚ) (25252806418616,25360342040103)⟩,⟨powerIntervalFromScaled (498856412644328271/1000000000000000000:ℚ) (3626037054943,3631322794428), powerIntervalFromScaled (22001564644382771/40000000000000000:ℚ) (4181268529203,4186507071913)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650)⟩ ![
    ⟨⟨powerIntervalFromScaled (146732909527/102789888000:ℚ) (21725919052822,21803385246617), powerIntervalFromScaled (294581213117/205579776000:ℚ) (21906336473337,21985279974250)⟩,⟨powerIntervalFromScaled (3040430199508743/20000000000000000:ℚ) (640666661859,643199503231), powerIntervalFromScaled (97905431962070263/500000000000000000:ℚ) (926811195831,929982088810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (18105645257397,18155016170754), powerIntervalFromScaled (90346919103/68526592000:ℚ) (18269143438221,18319715620075)⟩,⟨powerIntervalFromScaled (85372785746679737/500000000000000000:ℚ) (758955247393,761770381057), powerIntervalFromScaled (4200117391341257/20000000000000000:ℚ) (1026427835215,1029788575429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (25252806418616,25360342040103), powerIntervalFromScaled (52621806897/34263296000:ℚ) (25480845124305,25590407071680)⟩,⟨powerIntervalFromScaled (10094204931096743/20000000000000000:ℚ) (3688271745485,3693557949053), powerIntervalFromScaled (278161786833570263/500000000000000000:ℚ) (4251137953982,4256362747576)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7909307069628,7917782327650), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (294581213117/205579776000:ℚ) (21906336473337,21985279974250), powerIntervalFromScaled (14784830359/10278988800:ℚ) (22087561788521,22167996129995)⟩,⟨powerIntervalFromScaled (153050462916856541/1000000000000000000:ℚ) (647001945729,649550655470), powerIntervalFromScaled (49296241016155017/250000000000000000:ℚ) (936313765420,939503408060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90346919103/68526592000:ℚ) (18269143438221,18319715620075), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18433437492554,18485223601301)⟩,⟨powerIntervalFromScaled (42773072201194983/250000000000000000:ℚ) (761204379770,764024609633), powerIntervalFromScaled (210668840594743459/1000000000000000000:ℚ) (1031158000628,1034527398386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (25480845124305,25590407071680), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25709993872710,25821601523659)⟩,⟨powerIntervalFromScaled (510501328013656541/1000000000000000000:ℚ) (3750165974578,3755451144036), powerIntervalFromScaled (140636375857755017/250000000000000000:ℚ) (4320669811789,4325879285936)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973)⟩ ![
    ⟨⟨powerIntervalFromScaled (14784830359/10278988800:ℚ) (22087561788521,22167996129995), powerIntervalFromScaled (296812001243/205579776000:ℚ) (22269595548141,22351534303892)⟩,⟨powerIntervalFromScaled (153986260089822763/1000000000000000000:ℚ) (652780660211,655343766350), powerIntervalFromScaled (198465504766953797/1000000000000000000:ℚ) (945196716301,948403760517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18433437492554,18485223601301), powerIntervalFromScaled (18218103029/13705318400:ℚ) (18598528008940,18651540745570)⟩,⟨powerIntervalFromScaled (171533851065246203/1000000000000000000:ℚ) (764071793073,766898506200), powerIntervalFromScaled (211426169506877237/1000000000000000000:ℚ) (1036569751257,1039949015778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25709993872710,25821601523659), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25940253484702,26053926277661)⟩,⟨powerIntervalFromScaled (516229468508722763/1000000000000000000:ℚ) (3811705180843,3816987867824), powerIntervalFromScaled (568704702143853797/1000000000000000000:ℚ) (4389848982769,4395041620897)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8213669119496,8221052937973), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (296812001243/205579776000:ℚ) (22269595548141,22351534303892), powerIntervalFromScaled (148963697653/102789888000:ℚ) (22452438300266,22535895084183)⟩,⟨powerIntervalFromScaled (154828687502198077/1000000000000000000:ℚ) (657996599004,660572636260), powerIntervalFromScaled (24956531935231947/125000000000000000:ℚ) (953452567853,956675677454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18218103029/13705318400:ℚ) (18598528008940,18651540745570), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18764415573949,18818667681924)⟩,⟨powerIntervalFromScaled (21508810593005553/125000000000000000:ℚ) (767561140506,770395722217), powerIntervalFromScaled (212278066417901923/1000000000000000000:ℚ) (1042667904529,1046058238577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25940253484702,26053926277661), powerIntervalFromScaled (26635729417/17131648000:ℚ) (26171624778401,26287382212384)⟩,⟨powerIntervalFromScaled (521894481158298077/1000000000000000000:ℚ) (3872875055051,3878153860602), powerIntervalFromScaled (71850121037744447/125000000000000000:ℚ) (4458660591010,4463834929898)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563)⟩ ![
    ⟨⟨powerIntervalFromScaled (148963697653/102789888000:ℚ) (22452438300266,22535895084183), powerIntervalFromScaled (299042789369/205579776000:ℚ) (22636090591277,22721079057320)⟩,⟨powerIntervalFromScaled (155577532870889053/1000000000000000000:ℚ) (662644063424,665231572306), powerIntervalFromScaled (100372493747208497/500000000000000000:ℚ) (961074296151,964312145848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18764415573949,18818667681924), powerIntervalFromScaled (91834111187/68526592000:ℚ) (18931100772194,18986605037332)⟩,⟨powerIntervalFromScaled (86351207252191503/500000000000000000:ℚ) (771676534794,774520367511), powerIntervalFromScaled (213224739760810947/1000000000000000000:ℚ) (1049457678043,1052860276714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (26171624778401,26287382212384), powerIntervalFromScaled (160464028439/102789888000:ℚ) (26404108569189,26521970203626)⟩,⟨powerIntervalFromScaled (527496180684389053/1000000000000000000:ℚ) (3933661534042,3938935108206), powerIntervalFromScaled (290417051062508497/500000000000000000:ℚ) (4527089998893,4532244628255)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8524285990860,8530503038563), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (299042789369/205579776000:ℚ) (22636090591277,22721079057320), powerIntervalFromScaled (37519772929/25697472000:ℚ) (22820552965883,22907086807982)⟩,⟨powerIntervalFromScaled (15623258559352663/100000000000000000:ℚ) (666717858627,669315384510), powerIntervalFromScaled (10087173694745433/50000000000000000:ℚ) (968055330130,971306604528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91834111187/68526592000:ℚ) (18931100772194,18986605037332), powerIntervalFromScaled (11525738651/8565824000:ℚ) (19098584186337,19155353436700)⟩,⟨powerIntervalFromScaled (8671493161664567/50000000000000000:ℚ) (776422548058,779277010146), powerIntervalFromScaled (21426639631477337/100000000000000000:ℚ) (1056944688290,1060360737787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (26404108569189,26521970203626), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26637705669738,26757691124304)⟩,⟨powerIntervalFromScaled (53303438338472663/100000000000000000:ℚ) (3994050794936,3999317836329), powerIntervalFromScaled (29340195276355433/50000000000000000:ℚ) (4595122801728,4600256363790)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084)⟩ ![
    ⟨⟨powerIntervalFromScaled (37519772929/25697472000:ℚ) (22820552965883,22907086807982), powerIntervalFromScaled (60254715499/41115955200:ℚ) (23005825967127,23093918919081)⟩,⟨powerIntervalFromScaled (39198409180524851/250000000000000000:ℚ) (670213290678,672819382864), powerIntervalFromScaled (101323744774748209/500000000000000000:ℚ) (974389548374,977652940944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (19098584186337,19155353436700), powerIntervalFromScaled (92577707229/68526592000:ℚ) (19266866397114,19324913502890)⟩,⟨powerIntervalFromScaled (87126526034801791/500000000000000000:ℚ) (781804210959,784670675546), powerIntervalFromScaled (53850810308125149/250000000000000000:ℚ) (1065134948891,1068565625283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26637705669738,26757691124304), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26872416890025,26994545844480)⟩,⟨powerIntervalFromScaled (134627226776899851/250000000000000000:ℚ) (4054029249669,4059288505042), powerIntervalFromScaled (296355091044698209/500000000000000000:ℚ) (4662744822666,4667856011737)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8841177860104,8846151512084), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (60254715499/41115955200:ℚ) (23005825967127,23093918919081), powerIntervalFromScaled (151194485779/102789888000:ℚ) (23191910136401,23281575971780)⟩,⟨powerIntervalFromScaled (78630239467906227/500000000000000000:ℚ) (673126164461,675739375215), powerIntervalFromScaled (25432101383991503/125000000000000000:ℚ) (980071276504,983345488538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92577707229/68526592000:ℚ) (19266866397114,19324913502890), powerIntervalFromScaled (371798021/274106368:ℚ) (19435947983341,19495285856730)⟩,⟨powerIntervalFromScaled (21896525054133497/125000000000000000:ℚ) (787827011159,790706844945), powerIntervalFromScaled (108317739032743773/500000000000000000:ℚ) (1074034868354,1077481336329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26872416890025,26994545844480), powerIntervalFromScaled (649651937/411159552:ℚ) (27108243037353,27232535231377)⟩,⟨powerIntervalFromScaled (271959785612806227/500000000000000000:ℚ) (4113583539773,4118833803575), powerIntervalFromScaled (74819092128954003/125000000000000000:ℚ) (4729942107842,4735029669875)⟩⟩])

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717)⟩ ![
    ⟨⟨powerIntervalFromScaled (151194485779/102789888000:ℚ) (23191910136401,23281575971780), powerIntervalFromScaled (303504365621/205579776000:ℚ) (23378806013455,23470058545501)⟩,⟨powerIntervalFromScaled (157632906516086627/1000000000000000000:ℚ) (675452782392,678071665966), powerIntervalFromScaled (204171216796048127/1000000000000000000:ℚ) (985095285154,988379024700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19435947983341,19495285856730), powerIntervalFromScaled (93321303271/68526592000:ℚ) (19605829521932,19666471117036)⟩,⟨powerIntervalFromScaled (176187526050451873/1000000000000000000:ℚ) (794496891075,797391453125), powerIntervalFromScaled (217963308789913373/1000000000000000000:ℚ) (1083651247390,1087114658987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (27108243037353,27232535231377), powerIntervalFromScaled (163062636187/102789888000:ℚ) (27345184916373,27471660149402)⟩,⟨powerIntervalFromScaled (549266196611286627/1000000000000000000:ℚ) (4172700531436,4177940645367), powerIntervalFromScaled (604331377186148127/1000000000000000000:ℚ) (4796700921762,4801763653911)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9164364630757,9168016982717), powerIntervalFromScaled (247/256:ℚ) (9246147208891,9249456914713)⟩ ![
    ⟨⟨powerIntervalFromScaled (303504365621/205579776000:ℚ) (23378806013455,23470058545501), powerIntervalFromScaled (121624825061/82231910400:ℚ) (23472558510626,23564609583340)⟩,⟨powerIntervalFromScaled (167138594530229703/1000000000000000000:ℚ) (735681664231,738443494950), powerIntervalFromScaled (195314723288163867/1000000000000000000:ℚ) (923387640604,926551744242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (93321303271/68526592000:ℚ) (19605829521932,19666471117036), powerIntervalFromScaled (187014404563/137053184000:ℚ) (19691070453133,19752368779945)⟩,⟨powerIntervalFromScaled (185909357051336133/1000000000000000000:ℚ) (859247615428,862281068382), powerIntervalFromScaled (210159054622070297/1000000000000000000:ℚ) (1027520172237,1030882914517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (27345184916373,27471660149402), powerIntervalFromScaled (326774924311/205579776000:ℚ) (27464074505998,27591648701949)⟩,⟨powerIntervalFromScaled (563776484822029703/1000000000000000000:ℚ) (4334468358935,4339674601098), powerIntervalFromScaled (598018635149063867/1000000000000000000:ℚ) (4723786665995,4728876449635)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9246147208891,9249456914713), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (121624825061/82231910400:ℚ) (23472558510626,23564609583340), powerIntervalFromScaled (76154939921/51394944000:ℚ) (23566514136411,23659367217935)⟩,⟨powerIntervalFromScaled (41821491259429879/250000000000000000:ℚ) (736628080498,739392099218), powerIntervalFromScaled (195567947194070821/1000000000000000000:ℚ) (925134482088,928302052210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (187014404563/137053184000:ℚ) (19691070453133,19752368779945), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19776511587912,19838469900618)⟩,⟨powerIntervalFromScaled (186521784537629179/1000000000000000000:ℚ) (863379709522,866421781697), powerIntervalFromScaled (52715710177895121/250000000000000000:ℚ) (1032543445441,1035915373040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326774924311/205579776000:ℚ) (27464074505998,27591648701949), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27583243329097,27711921460166)⟩,⟨powerIntervalFromScaled (141609391143729879/250000000000000000:ℚ) (4364344665443,4369543693968), powerIntervalFromScaled (600823371417170821/1000000000000000000:ℚ) (4756138934639,4761216913360)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (249/256:ℚ) (9410897561490,9413507052024)⟩ ![
    ⟨⟨powerIntervalFromScaled (76154939921/51394944000:ℚ) (23566514136411,23659367217935), powerIntervalFromScaled (610354913431/411159552000:ℚ) (23660672957821,23754331521230)⟩,⟨powerIntervalFromScaled (20926204611425693/125000000000000000:ℚ) (737422598761,740188452960), powerIntervalFromScaled (195797298236771391/1000000000000000000:ℚ) (926717534566,929888242046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19776511587912,19838469900618), powerIntervalFromScaled (37551600121/27410636800:ℚ) (19862152997855,19924774555848)⟩,⟨powerIntervalFromScaled (187158398301428609/1000000000000000000:ℚ) (867681592154,870732607484), powerIntervalFromScaled (26448827244811807/125000000000000000:ℚ) (1037746050082,1041127453860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27583243329097,27711921460166), powerIntervalFromScaled (65614845637/41115955200:ℚ) (27702691485512,27832478531318)⟩,⟨powerIntervalFromScaled (71135319520000693/125000000000000000:ℚ) (4394104218248,4399295769439), powerIntervalFromScaled (603611999245571391/1000000000000000000:ℚ) (4788374150654,4793440052995)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9410897561490,9413507052024), powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881)⟩ ![
    ⟨⟨powerIntervalFromScaled (610354913431/411159552000:ℚ) (23660672957821,23754331521230), powerIntervalFromScaled (305735153747/205579776000:ℚ) (23755035041769,23849502565060)⟩,⟨powerIntervalFromScaled (167509584900863511/1000000000000000000:ℚ) (738064902163,740832239298), powerIntervalFromScaled (19600274939433419/100000000000000000:ℚ) (928136345061,931309861090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37551600121/27410636800:ℚ) (19862152997855,19924774555848), powerIntervalFromScaled (94064899313/68526592000:ℚ) (19947994754430,20011282822301)⟩,⟨powerIntervalFromScaled (18781922488156581/100000000000000000:ℚ) (872154197007,875214477866), powerIntervalFromScaled (212342411095736489/1000000000000000000:ℚ) (1043128961221,1046520130101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65614845637/41115955200:ℚ) (27702691485512,27832478531318), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27822419074924,27953320022503)⟩,⟨powerIntervalFromScaled (571711437669963511/1000000000000000000:ℚ) (4423745449225,4428929265196), powerIntervalFromScaled (60638449513863419/100000000000000000:ℚ) (4820490683366,4825544244017)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9493865941611,9496117823881), powerIntervalFromScaled (251/256:ℚ) (9577230193075,9579119440676)⟩ ![
    ⟨⟨powerIntervalFromScaled (305735153747/205579776000:ℚ) (23755035041769,23849502565060), powerIntervalFromScaled (612585701557/411159552000:ℚ) (23849600455066,23944880421157)⟩,⟨powerIntervalFromScaled (41896445992827039/250000000000000000:ℚ) (738554704097,741323171535), powerIntervalFromScaled (196184273746169141/1000000000000000000:ℚ) (929390488941,932566484962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (94064899313/68526592000:ℚ) (19947994754430,20011282822301), powerIntervalFromScaled (188501596647/137053184000:ℚ) (20034036928990,20097994776524)⟩,⟨powerIntervalFromScaled (188504290717130859/1000000000000000000:ℚ) (876798484517,879868351641), powerIntervalFromScaled (53279561190647961/250000000000000000:ℚ) (1048693178173,1052094399063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27822419074924,27953320022503), powerIntervalFromScaled (109791177353/68526592000:ℚ) (27942426196853,28074446040644)⟩,⟨powerIntervalFromScaled (143581046821702039/250000000000000000:ℚ) (4453266803169,4458442631814), powerIntervalFromScaled (609140835694869141/1000000000000000000:ℚ) (4852486914867,4857527874643)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9577230193075,9579119440676), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (612585701557/411159552000:ℚ) (23849600455066,23944880421157), powerIntervalFromScaled (30685054781/20557977600:ℚ) (23944369264422,24040465161145)⟩,⟨powerIntervalFromScaled (83819104550750849/500000000000000000:ℚ) (738891748248,741660993202), powerIntervalFromScaled (7853673778865013/40000000000000000:ℚ) (930479569932,933657717568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188501596647/137053184000:ℚ) (20034036928990,20097994776524), powerIntervalFromScaled (47218348667/34263296000:ℚ) (20120279592773,20184910494937)⟩,⟨powerIntervalFromScaled (7568544885966987/40000000000000000:ℚ) (881615441731,884695214134), powerIntervalFromScaled (106959071753049151/500000000000000000:ℚ) (1054439724372,1057851282082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (109791177353/68526592000:ℚ) (27942426196853,28074446040644), powerIntervalFromScaled (82505795999/51394944000:ℚ) (28062712950656,28195856692493)⟩,⟨powerIntervalFromScaled (288460391640100849/500000000000000000:ℚ) (4482666737655,4487834332619), powerIntervalFromScaled (24475239904257013/40000000000000000:ℚ) (4884361239900,4889389345712)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (253/256:ℚ) (9745147510571,9746296331961)⟩ ![
    ⟨⟨powerIntervalFromScaled (30685054781/20557977600:ℚ) (23944369264422,24040465161145), powerIntervalFromScaled (614816489683/411159552000:ℚ) (24039341536452,24136256856543)⟩,⟨powerIntervalFromScaled (167666835383289991/1000000000000000000:ℚ) (739075808657,741845478120), powerIntervalFromScaled (196475434849388829/1000000000000000000:ℚ) (931403220156,934583191141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (20120279592773,20184910494937), powerIntervalFromScaled (189245192689/137053184000:ℚ) (20206722816900,20272030053842)⟩,⟨powerIntervalFromScaled (189947245420711171/1000000000000000000:ℚ) (886606082141,889696077035), powerIntervalFromScaled (214742131781610009/1000000000000000000:ℚ) (1060369647220,1063791824379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (28062712950656,28195856692493), powerIntervalFromScaled (330672835933/205579776000:ℚ) (28183279435531,28317552084633)⟩,⟨powerIntervalFromScaled (579501204006689991/1000000000000000000:ℚ) (4511943722926,4517102843573), powerIntervalFromScaled (614604957658388829/1000000000000000000:ℚ) (4916112065749,4921127070572)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9745147510571,9746296331961), powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605)⟩ ![
    ⟨⟨powerIntervalFromScaled (614816489683/411159552000:ℚ) (24039341536452,24136256856543), powerIntervalFromScaled (307965941873/205579776000:ℚ) (24134517337666,24232255578766)⟩,⟨powerIntervalFromScaled (33534327600417951/200000000000000000:ℚ) (739106689803,741876430483), powerIntervalFromScaled (196585018257018901/1000000000000000000:ℚ) (932161100164,935342566272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (189245192689/137053184000:ℚ) (20206722816900,20272030053842), powerIntervalFromScaled (1115394063/806195200:ℚ) (20293366672379,20359353529417)⟩,⟨powerIntervalFromScaled (190705186677881099/1000000000000000000:ℚ) (891771445526,894871978236), powerIntervalFromScaled (43118046790622049/200000000000000000:ℚ) (1066484017933,1069917094905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (330672835933/205579776000:ℚ) (28183279435531,28317552084633), powerIntervalFromScaled (649651937/403097600:ℚ) (28304125750516,28439532323477)⟩,⟨powerIntervalFromScaled (116413085581997951/200000000000000000:ℚ) (4541096241782,4546246653168), powerIntervalFromScaled (617312692728118901/1000000000000000000:ℚ) (4947737812120,4952739474966)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9829701174461,9830472165605), powerIntervalFromScaled (255/256:ℚ) (9914651905421,9915039962511)⟩ ![
    ⟨⟨powerIntervalFromScaled (307965941873/205579776000:ℚ) (24134517337666,24232255578766), powerIntervalFromScaled (617047277809/411159552000:ℚ) (24229896734480,24328461399121)⟩,⟨powerIntervalFromScaled (167652592234197041/1000000000000000000:ℚ) (738984226682,741753684933), powerIntervalFromScaled (196670568169307491/1000000000000000000:ℚ) (932752898985,935935531959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/806195200:ℚ) (20293366672379,20359353529417), powerIntervalFromScaled (189988788731/137053184000:ℚ) (20380211230103,20446880997721)⟩,⟨powerIntervalFromScaled (191487471970692509/1000000000000000000:ℚ) (897112597771,900223981654), powerIntervalFromScaled (216462474294502959/1000000000000000000:ℚ) (1072783931380,1076228186181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (28304125750516,28439532323477), powerIntervalFromScaled (331972139807/205579776000:ℚ) (28425251994488,28561797515268)⟩,⟨powerIntervalFromScaled (584613433519197041/1000000000000000000:ℚ) (4570122789455,4575264262298), powerIntervalFromScaled (620004179784007491/1000000000000000000:ℚ) (4979236911032,4984224996920)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9914651905421,9915039962511), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (617047277809/411159552000:ℚ) (24229896734480,24328461399121), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24325479793209,24424874388814)⟩,⟨powerIntervalFromScaled (83804836723887231/500000000000000000:ℚ) (738708284906,741477106662), powerIntervalFromScaled (196732058158979251/1000000000000000000:ℚ) (933178334187,936361805669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (189988788731/137053184000:ℚ) (20380211230103,20446880997721), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (192294127253420749/1000000000000000000:ℚ) (902630630694,905753177055), powerIntervalFromScaled (108679438494962769/500000000000000000:ℚ) (1079270505919,1082726214138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331972139807/205579776000:ℚ) (28425251994488,28561797515268), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (293572599724287231/500000000000000000:ℚ) (4599021873507,4604154184155), powerIntervalFromScaled (622679395885679251/1000000000000000000:ℚ) (5010607806718,5015582086641)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T23Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T23Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T23Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T23Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T23Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T23Pack4Fast.wy smallRowParametersB8T23Pack4Fast.wz smallRowParametersB8T23Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB8T24Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)],![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)]⟩,(7907511273129/8000000000000:ℚ),(6828535273129/8000000000000:ℚ),(-445097/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (18788821/107072800:ℚ) (221229281265,225112911368)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (920780911050002759/1000000000000000000:ℚ) (8865724801221,8867257580472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (880555123532402759/1000000000000000000:ℚ) (8306451153405,8308664601078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (232871063/803046000:ℚ) (664662955422,672942137495)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (889431979325002759/1000000000000000000:ℚ) (8428881742221,8430950679861)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB8T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (221229281265,225112911368), powerIntervalFromScaled (1776981197/6424368000:ℚ) (599317286571,607069313354)⟩,⟨powerIntervalFromScaled (102266154149086771/125000000000000000:ℚ) (7461599969489,7464737917122), powerIntervalFromScaled (30435880856825529/31250000000000000:ℚ) (9622259630113,9622791672068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692), powerIntervalFromScaled (371798021/856582400:ℚ) (1607711284544,1621185388375)⟩,⟨powerIntervalFromScaled (89589703211324271/125000000000000000:ℚ) (6151683672233,6155976908268), powerIntervalFromScaled (28045275450438029/31250000000000000:ℚ) (8539933704103,8541869355391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (664662955422,672942137495), powerIntervalFromScaled (837540147/2141456000:ℚ) (1279762227353,1291832846621)⟩,⟨powerIntervalFromScaled (93706609983249271/125000000000000000:ℚ) (6568355377513,6572320879726), powerIntervalFromScaled (3631268828135613/3906250000000000:ℚ) (8989930480387,8991305111760)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (599317286571,607069313354), powerIntervalFromScaled (1401204777/4282912000:ℚ) (865624985076,875350851773)⟩,⟨powerIntervalFromScaled (181447744411338207/200000000000000000:ℚ) (8676165080127,8677934398283), powerIntervalFromScaled (979468320149416351/1000000000000000000:ℚ) (9701916820446,9702338408092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1607711284544,1621185388375), powerIntervalFromScaled (4089778231/8565824000:ℚ) (1980879422732,1995578124062)⟩,⟨powerIntervalFromScaled (159043198965558207/200000000000000000:ℚ) (7158731490472,7162168205016), powerIntervalFromScaled (878628920352116351/1000000000000000000:ℚ) (8279959219963,8282203597892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (837540147/2141456000:ℚ) (1279762227353,1291832846621), powerIntervalFromScaled (5674892819/12848736000:ℚ) (1670178905394,1683883423227)⟩,⟨powerIntervalFromScaled (165277092982258207/200000000000000000:ℚ) (7571694256279,7574719191734), powerIntervalFromScaled (911423826071216351/1000000000000000000:ℚ) (8734609356210,8736306373020)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (865624985076,875350851773), powerIntervalFromScaled (9056880599/25697472000:ℚ) (1018880492355,1029561668068)⟩,⟨powerIntervalFromScaled (467705470516070491/500000000000000000:ℚ) (9071953484247,9073222326526), powerIntervalFromScaled (971030026814527123/1000000000000000000:ℚ) (9580233217530,9580823153628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (1980879422732,1995578124062), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2183415205601,2198639230191)⟩,⟨powerIntervalFromScaled (409251592409920491/500000000000000000:ℚ) (7466575525595,7469708415819), powerIntervalFromScaled (859504583048927123/1000000000000000000:ℚ) (8018383416451,8020926604248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5674892819/12848736000:ℚ) (1670178905394,1683883423227), powerIntervalFromScaled (159992501/342632960:ℚ) (1886697923064,1901120594356)⟩,⟨powerIntervalFromScaled (424127524201670491/500000000000000000:ℚ) (7865755132170,7868467044804), powerIntervalFromScaled (890574634782727123/1000000000000000000:ℚ) (8444682250735,8446732351754)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (9056880599/25697472000:ℚ) (1018880492355,1029561668068), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1185797230487,1197398458071)⟩,⟨powerIntervalFromScaled (58559863838801627/62500000000000000:ℚ) (9093845732847,9095086159412), powerIntervalFromScaled (971641989102585881/1000000000000000000:ℚ) (9589041707654,9589619531338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2183415205601,2198639230191), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2396707246261,2412391542385)⟩,⟨powerIntervalFromScaled (50966157061839127/62500000000000000:ℚ) (7426095454037,7429269351929), powerIntervalFromScaled (855188517777985881/1000000000000000000:ℚ) (7959716087380,7962324627115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159992501/342632960:ℚ) (1886697923064,1901120594356), powerIntervalFromScaled (1581136189/3212184000:ℚ) (2117628693627,2132691923756)⟩,⟨powerIntervalFromScaled (52714279678270377/62500000000000000:ℚ) (7800553901096,7803336601025), powerIntervalFromScaled (884860246031685881/1000000000000000000:ℚ) (8365757531697,8367901298388)⟩⟩])))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1185797230487,1197398458071), powerIntervalFromScaled (3452061491/8565824000:ℚ) (1366556317281,1379032306190)⟩,⟨powerIntervalFromScaled (934870762828531759/1000000000000000000:ℚ) (9064312513792,9065591256075), powerIntervalFromScaled (193736572172355327/200000000000000000:ℚ) (9546472093343,9547108346173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2396707246261,2412391542385), powerIntervalFromScaled (371798021/685265920:ℚ) (2620842897408,2636917298066)⟩,⟨powerIntervalFromScaled (809082263640931759/1000000000000000000:ℚ) (7341545396350,7344803923234), powerIntervalFromScaled (169518371856875327/200000000000000000:ℚ) (7856786130749,7859507826926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/3212184000:ℚ) (2117628693627,2132691923756), powerIntervalFromScaled (13298741449/25697472000:ℚ) (2363116372075,2378734150794)⟩,⟨powerIntervalFromScaled (834900578368131759/1000000000000000000:ℚ) (7685770373599,7688675787548), powerIntervalFromScaled (175099942909555327/200000000000000000:ℚ) (8236978634150,8239272934626)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (3452061491/8565824000:ℚ) (1366556317281,1379032306190), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1561329290605,1574625138821)⟩,⟨powerIntervalFromScaled (232295237724518289/250000000000000000:ℚ) (8983951667928,8985333968622), powerIntervalFromScaled (962189901485429659/1000000000000000000:ℚ) (9453274303417,9454037523366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2620842897408,2636917298066), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2855906610126,2872295969790)⟩,⟨powerIntervalFromScaled (199853466950293289/250000000000000000:ℚ) (7213923460267,7217307077535), powerIntervalFromScaled (836761243472729659/1000000000000000000:ℚ) (7710768837630,7713647734133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13298741449/25697472000:ℚ) (2363116372075,2378734150794), powerIntervalFromScaled (2324732231/4282912000:ℚ) (2623300190438,2639378367796)⟩,⟨powerIntervalFromScaled (205676407000143289/250000000000000000:ℚ) (7522562141071,7525637796540), powerIntervalFromScaled (862533896006029659/1000000000000000000:ℚ) (8059641029338,8062137889597)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1561329290605,1574625138821), powerIntervalFromScaled (1025428357/2141456000:ℚ) (1993561359315,2008295640723)⟩,⟨powerIntervalFromScaled (89752905552505459/100000000000000000:ℚ) (8541047540170,8542981844078), powerIntervalFromScaled (959687837874874121/1000000000000000000:ℚ) (9417437338776,9418249030853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2855906610126,2872295969790), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3359142736326,3375917295717)⟩,⟨powerIntervalFromScaled (76076689002565459/100000000000000000:ℚ) (6710885999171,6714730562933), powerIntervalFromScaled (830230105922774121/1000000000000000000:ℚ) (7623134095287,7626105438427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2324732231/4282912000:ℚ) (2623300190438,2639378367796), powerIntervalFromScaled (762384863/1284873600:ℚ) (3188286580807,3204971800641)⟩,⟨powerIntervalFromScaled (77786143953325459/100000000000000000:ℚ) (6931981585137,6935629986131), powerIntervalFromScaled (853490747891574121/1000000000000000000:ℚ) (7936675831206,7939309867060)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (1993561359315,2008295640723), powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215)⟩,⟨powerIntervalFromScaled (25332038993633677/31250000000000000:ℚ) (7361977672783,7365215875697), powerIntervalFromScaled (464166932034362769/500000000000000000:ℚ) (8972006979330,8973404584979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3359142736326,3375917295717), powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030)⟩,⟨powerIntervalFromScaled (10373572684605901/15625000000000000:ℚ) (5501823372939,5506545782609), powerIntervalFromScaled (395887863183812769/500000000000000000:ℚ) (7113599712059,7117079392048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (762384863/1284873600:ℚ) (3188286580807,3204971800641), powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030)⟩,⟨powerIntervalFromScaled (10373572684605901/15625000000000000:ℚ) (5501823372939,5506545782609), powerIntervalFromScaled (404430670959762769/500000000000000000:ℚ) (7338621401172,7341882829885)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T24Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215), powerIntervalFromScaled (51477517/75580800:ℚ) (4312423188221,4329017201952)⟩,⟨powerIntervalFromScaled (217121337439/312500000000:ℚ) (5879058093460,5883544006447), powerIntervalFromScaled (26141227429710073/31250000000000000:ℚ) (7707516528689,7710398881706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5824448992173,5838842250278)⟩,⟨powerIntervalFromScaled (2719028874861/5000000000000:ℚ) (4112328193941,4117578660112), powerIntervalFromScaled (21555926876860073/31250000000000000:ℚ) (5817461337893,5821988301084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030), powerIntervalFromScaled (5111228189/6424368000:ℚ) (6060685435726,6074559566389)⟩,⟨powerIntervalFromScaled (5202340433611/10000000000000:ℚ) (3854914208198,3860194298272), powerIntervalFromScaled (21555926876860073/31250000000000000:ℚ) (5817461337893,5821988301084)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4312423188221,4329017201952), powerIntervalFromScaled (837540147/1070728000:ℚ) (5839625255619,5853986457725)⟩,⟨powerIntervalFromScaled (554160587292125879/1000000000000000000:ℚ) (4227049195284,4232278916731), powerIntervalFromScaled (751363687730368241/1000000000000000000:ℚ) (6590232765069,6594179990029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5824448992173,5838842250278), powerIntervalFromScaled (371798021/428291200:ℚ) (7336074796005,7346459206261)⟩,⟨powerIntervalFromScaled (404913312438525879/1000000000000000000:ℚ) (2674563457289,2679633031998), powerIntervalFromScaled (600161107335168241/1000000000000000000:ℚ) (4748493543444,4753574340452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5111228189/6424368000:ℚ) (6060685435726,6074559566389), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7876294707318,7884885179758)⟩,⟨powerIntervalFromScaled (351070715088825879/1000000000000000000:ℚ) (2172000988117,2176768435174), powerIntervalFromScaled (576537462979868241/1000000000000000000:ℚ) (4478322770642,4483491599639)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5839625255619,5853986457725), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7621117977133,7630577579556)⟩,⟨powerIntervalFromScaled (418792203706314119/1000000000000000000:ℚ) (2809334452099,2814460797765), powerIntervalFromScaled (135328733440821793/200000000000000000:ℚ) (5656444336094,5661074160097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7336074796005,7346459206261), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9038861483855,9043033194388)⟩,⟨powerIntervalFromScaled (277546642223114119/1000000000000000000:ℚ) (1541649010752,1545793555805), powerIntervalFromScaled (105399742633101793/200000000000000000:ℚ) (3928251262524,3933525357292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7876294707318,7884885179758), powerIntervalFromScaled (2136844021/2141456000:ℚ) (9952895165596,9953109751093)⟩,⟨powerIntervalFromScaled (186538986552614119/1000000000000000000:ℚ) (863495862784,866538176833), powerIntervalFromScaled (94595344406841793/200000000000000000:ℚ) (3354931806155,3360197271841)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7621117977133,7630577579556), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9662855909493,9664369250888)⟩,⟨powerIntervalFromScaled (4576124365098173/15625000000000000:ℚ) (1667379963507,1671674318996), powerIntervalFromScaled (76804004719825729/125000000000000000:ℚ) (4914094566929,4919110412987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9038861483855,9043033194388), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10931838013561,10936306656380)⟩,⟨powerIntervalFromScaled (2588722169016923/15625000000000000:ℚ) (726323819646,729063921468), powerIntervalFromScaled (59082210885800729/125000000000000000:ℚ) (3351631261497,3356896291484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2136844021/2141456000:ℚ) (9952895165596,9953109751093), powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974)⟩,⟨powerIntervalFromScaled (232219435606899/7812500000000000:ℚ) (59251534999,59689483400), powerIntervalFromScaled (47656789864038229/125000000000000000:ℚ) (2449691846010,2454644711768)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB8T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9662855909493,9664369250888), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11960436880288,11970262692339)⟩,⟨powerIntervalFromScaled (177798607233697241/1000000000000000000:ℚ) (805116621290,808034467550), powerIntervalFromScaled (283087134759641463/500000000000000000:ℚ) (4361385740037,4366585496127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10931838013561,10936306656380), powerIntervalFromScaled (4833374273/4282912000:ℚ) (13015911271893,13031658546971)⟩,⟨powerIntervalFromScaled (71659021770497241/1000000000000000000:ℚ) (213877831493,215061916843), powerIntervalFromScaled (219638029556241463/500000000000000000:ℚ) (3012004869310,3017199233004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974), powerIntervalFromScaled (453519761/377904000:ℚ) (14882918492961,14910089507314)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (152017455325741463/500000000000000000:ℚ) (1760890611786,1765287484996)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11960436880288,11970262692339), powerIntervalFromScaled (762384863/642436800:ℚ) (14523443623086,14548326588709)⟩,⟨powerIntervalFromScaled (75729232319102667/1000000000000000000:ℚ) (231827134589,233083619030), powerIntervalFromScaled (266980381744339943/500000000000000000:ℚ) (4004180370074,4009446186739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (13015911271893,13031658546971), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15298089209628,15327952600104)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (214206662164089943/500000000000000000:ℚ) (2903974324208,2909134957062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (453519761/377904000:ℚ) (14882918492961,14910089507314), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17753393983020,17800200068062)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (249458115616197333/1000000000000000000:ℚ) (1319444262741,1323287142698)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14523443623086,14548326588709), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15906410698539,15940312627386)⟩,⟨powerIntervalFromScaled (134242928099898609/1000000000000000000:ℚ) (534369432678,536621808854), powerIntervalFromScaled (24530427512814317/62500000000000000:ℚ) (2555679198815,2560690609053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15298089209628,15327952600104), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16514305570170,16552350555111)⟩,⟨powerIntervalFromScaled (73039135327398609/1000000000000000000:ℚ) (219912979757,221121641750), powerIntervalFromScaled (19688892596926817/62500000000000000:ℚ) (1854481863000,1858974191786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17753393983020,17800200068062), powerIntervalFromScaled (3473725537/2569747200:ℚ) (19291816291737,19350053434918)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (206731152653301391/1000000000000000000:ℚ) (1003164020256,1006481721939)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15906410698539,15940312627386), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16623486839782,16662287000752)⟩,⟨powerIntervalFromScaled (88557489938160141/500000000000000000:ℚ) (800604953935,803512932956), powerIntervalFromScaled (7892181659921441/25000000000000000:ℚ) (1860194989330,1864692921618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16514305570170,16552350555111), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17141336305032,17183763033718)⟩,⟨powerIntervalFromScaled (62483688289860141/500000000000000000:ℚ) (481374622269,483476125561), powerIntervalFromScaled (6372444480843941/25000000000000000:ℚ) (1361623070349,1365527095165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3473725537/2569747200:ℚ) (19291816291737,19350053434918), powerIntervalFromScaled (11795635769/8565824000:ℚ) (20087033836207,20151405079162)⟩,⟨powerIntervalFromScaled (571332323073559/25000000000000000:ℚ) (40380621613,40701492281), powerIntervalFromScaled (85898413982339859/500000000000000000:ℚ) (765781120246,768611690817)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16623486839782,16662287000752), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17357708150952,17401671694561)⟩,⟨powerIntervalFromScaled (82419695460532871/500000000000000000:ℚ) (720965812515,723693395076), powerIntervalFromScaled (308224296919506819/1000000000000000000:ℚ) (1796396219167,1800830127002)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17141336305032,17183763033718), powerIntervalFromScaled (1115394063/856582400:ℚ) (17781034152131,17828040332734)⟩,⟨powerIntervalFromScaled (61101263551882871/500000000000000000:ℚ) (465918151914,467974107801), powerIntervalFromScaled (256439350394506819/1000000000000000000:ℚ) (1373651983657,1377573099388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11795635769/8565824000:ℚ) (20087033836207,20151405079162), powerIntervalFromScaled (9009139811/6424368000:ℚ) (20899666592851,20970456622500)⟩,⟨powerIntervalFromScaled (38130402722993181/1000000000000000000:ℚ) (85207623526,85792655412), powerIntervalFromScaled (96019550936417129/500000000000000000:ℚ) (900884945528,904003965790)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17357708150952,17401671694561), powerIntervalFromScaled (2249576947/1713164800:ℚ) (18109135929480,18158532418761)⟩,⟨powerIntervalFromScaled (38398744190292689/250000000000000000:ℚ) (650362450394,652919541093), powerIntervalFromScaled (301812369321643459/1000000000000000000:ℚ) (1742144998022,1746521904569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17781034152131,17828040332734), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18433437492554,18485223601301)⟩,⟨powerIntervalFromScaled (30231464626792689/250000000000000000:ℚ) (458834872169,460869709614), powerIntervalFromScaled (259479769203743459/1000000000000000000:ℚ) (1397473695478,1401428211828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9009139811/6424368000:ℚ) (20899666592851,20970456622500), powerIntervalFromScaled (36686211181/25697472000:ℚ) (21729771685065,21807269353069)⟩,⟨powerIntervalFromScaled (52383474868256541/1000000000000000000:ℚ) (135415617805,136254708994), powerIntervalFromScaled (52819679167407311/250000000000000000:ℚ) (1035515378767,1038892724139)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (18109135929480,18158532418761), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18877830493787,18932933846516)⟩,⟨powerIntervalFromScaled (143394540970646203/1000000000000000000:ℚ) (588329973664,590728188071), powerIntervalFromScaled (29646288058617337/100000000000000000:ℚ) (1697285403999,1701613345767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18433437492554,18485223601301), powerIntervalFromScaled (11525738651/8565824000:ℚ) (19098584186337,19155353436700)⟩,⟨powerIntervalFromScaled (121152581952246203/1000000000000000000:ℚ) (460090297680,462128889527), powerIntervalFromScaled (26403272427877337/100000000000000000:ℚ) (1433385971667,1437389740382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36686211181/25697472000:ℚ) (21729771685065,21807269353069), powerIntervalFromScaled (6222643853/4282912000:ℚ) (22577405397872,22661903670400)⟩,⟨powerIntervalFromScaled (6560069497232663/100000000000000000:ℚ) (188020797306,189096714786), powerIntervalFromScaled (229502441417753797/1000000000000000000:ℚ) (1168343319209,1171950771243)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB8T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18877830493787,18932933846516), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19663851217331,19724939650064)⟩,⟨powerIntervalFromScaled (67125218676101791/500000000000000000:ℚ) (534413036352,536665533441), powerIntervalFromScaled (73046709161545121/250000000000000000:ℚ) (1661693233578,1665981115567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (19098584186337,19155353436700), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19776511587912,19838469900618)⟩,⟨powerIntervalFromScaled (61448706148401791/500000000000000000:ℚ) (469787863424,471855291000), powerIntervalFromScaled (67527866847795121/250000000000000000:ℚ) (1481777311447,1485845406592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6222643853/4282912000:ℚ) (22577405397872,22661903670400), powerIntervalFromScaled (7597103011/5139494400:ℚ) (23442623204761,23534419113711)⟩,⟨powerIntervalFromScaled (19442663440579879/250000000000000000:ℚ) (240999218899,242291915398), powerIntervalFromScaled (123348754506248209/500000000000000000:ℚ) (1298198974347,1302010325409)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19663851217331,19724939650064), powerIntervalFromScaled (14147113619/10278988800:ℚ) (20063377192604,20127563825042)⟩,⟨powerIntervalFromScaled (166879471382028609/1000000000000000000:ℚ) (734018498511,736776479944), powerIntervalFromScaled (125468357335999151/500000000000000000:ℚ) (1330867885112,1334727514321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19776511587912,19838469900618), powerIntervalFromScaled (47218348667/34263296000:ℚ) (20120279592773,20184910494937)⟩,⟨powerIntervalFromScaled (161144804392528609/1000000000000000000:ℚ) (697515822138,700187932529), powerIntervalFromScaled (119835338806949151/500000000000000000:ℚ) (1244613720704,1248343309142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7597103011/5139494400:ℚ) (23442623204761,23534419113711), powerIntervalFromScaled (25540227349/17131648000:ℚ) (23881843263354,23977400635021)⟩,⟨powerIntervalFromScaled (63470242035500849/500000000000000000:ℚ) (492501500970,494635349305), powerIntervalFromScaled (218104209615871391/1000000000000000000:ℚ) (1084673256313,1088138461408)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (14147113619/10278988800:ℚ) (20063377192604,20127563825042), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (163688997335911171/1000000000000000000:ℚ) (713638003288,716348371169), powerIntervalFromScaled (124521140369912769/500000000000000000:ℚ) (1316237116052,1320075268191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (20120279592773,20184910494937), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (163688997335911171/1000000000000000000:ℚ) (713638003288,716348371169), powerIntervalFromScaled (121676020361462769/500000000000000000:ℚ) (1272598512113,1276371205999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25540227349/17131648000:ℚ) (23881843263354,23977400635021), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24325479793209,24424874388814)⟩,⟨powerIntervalFromScaled (66402163167587231/500000000000000000:ℚ) (526036640207,528265815098), powerIntervalFromScaled (225337188076488829/1000000000000000000:ℚ) (1137541408941,1141097531318)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB8T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T24Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T24Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T24Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (840917902363202759/1000000000000000000:ℚ) (7766706617848,7769525757079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (880555123532402759/1000000000000000000:ℚ) (8306451153405,8308664601078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (86865537134,88768557926), powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (871868569819002759/1000000000000000000:ℚ) (8187192032743,8189543758833)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB8T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3166465456466,3183136299388)⟩,⟨powerIntervalFromScaled (70065316823661771/125000000000000000:ℚ) (4298023647315,4303238288587), powerIntervalFromScaled (23695892564425529/31250000000000000:ℚ) (6678762643600,6682634846742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692), powerIntervalFromScaled (371798021/856582400:ℚ) (1607711284544,1621185388375)⟩,⟨powerIntervalFromScaled (89589703211324271/125000000000000000:ℚ) (6151683672233,6155976908268), powerIntervalFromScaled (28045275450438029/31250000000000000:ℚ) (8539933704103,8541869355391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1840955316435,1855236219451), powerIntervalFromScaled (7048248803/12848736000:ℚ) (2684686609568,2700855743133)⟩,⟨powerIntervalFromScaled (76093823776849271/125000000000000000:ℚ) (4847952812304,4852995576179), powerIntervalFromScaled (25374236996919279/31250000000000000:ℚ) (7379873538922,7383093873999)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3166465456466,3183136299388), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3606984148096,3623818235978)⟩,⟨powerIntervalFromScaled (126478396727238207/200000000000000000:ℚ) (5125021524415,5129943076309), powerIntervalFromScaled (722753503159916351/1000000000000000000:ℚ) (6227400731069,6231637344721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1607711284544,1621185388375), powerIntervalFromScaled (4089778231/8565824000:ℚ) (1980879422732,1995578124062)⟩,⟨powerIntervalFromScaled (159043198965558207/200000000000000000:ℚ) (7158731490472,7162168205016), powerIntervalFromScaled (878628920352116351/1000000000000000000:ℚ) (8279959219963,8282203597892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/12848736000:ℚ) (2684686609568,2700855743133), powerIntervalFromScaled (894817157/1511616000:ℚ) (3171913103774,3188587600066)⟩,⟨powerIntervalFromScaled (135183009445478207/200000000000000000:ℚ) (5647561576623,5652196885364), powerIntervalFromScaled (770931387849716351/1000000000000000000:ℚ) (6842078935991,6845808340452)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3606984148096,3623818235978), powerIntervalFromScaled (331943657/513949440:ℚ) (3838975228824,3855794415995)⟩,⟨powerIntervalFromScaled (326393833119720491/500000000000000000:ℚ) (5367906473474,5372704037744), powerIntervalFromScaled (696894110512527123/1000000000000000000:ℚ) (5905068730140,5909537030081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (1980879422732,1995578124062), powerIntervalFromScaled (8551354483/17131648000:ℚ) (2183415205601,2198639230191)⟩,⟨powerIntervalFromScaled (409251592409920491/500000000000000000:ℚ) (7466575525595,7469708415819), powerIntervalFromScaled (859504583048927123/1000000000000000000:ℚ) (8018383416451,8020926604248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/1511616000:ℚ) (3171913103774,3188587600066), powerIntervalFromScaled (31539177401/51394944000:ℚ) (3432152866113,3448953373650)⟩,⟨powerIntervalFromScaled (346735885236970491/500000000000000000:ℚ) (5862815290057,5867312118111), powerIntervalFromScaled (740401214944727123/1000000000000000000:ℚ) (6450444696023,6454506896581)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (331943657/513949440:ℚ) (3838975228824,3855794415995), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4078844460265,4095580945171)⟩,⟨powerIntervalFromScaled (40446223294426627/62500000000000000:ℚ) (5300291722149,5305125417853), powerIntervalFromScaled (689632515455685881/1000000000000000000:ℚ) (5815528193783,5820056430193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/17131648000:ℚ) (2183415205601,2198639230191), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2396707246261,2412391542385)⟩,⟨powerIntervalFromScaled (50966157061839127/62500000000000000:ℚ) (7426095454037,7429269351929), powerIntervalFromScaled (855188517777985881/1000000000000000000:ℚ) (7959716087380,7962324627115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/51394944000:ℚ) (3432152866113,3448953373650), powerIntervalFromScaled (4081821433/6424368000:ℚ) (3703579448818,3720415367641)⟩,⟨powerIntervalFromScaled (42791008153989127/62500000000000000:ℚ) (5754414895749,5758982905979), powerIntervalFromScaled (730314751726785881/1000000000000000000:ℚ) (6322662716125,6326826216900)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4078844460265,4095580945171), powerIntervalFromScaled (2921444517/4282912000:ℚ) (4326633381127,4343216831935)⟩,⟨powerIntervalFromScaled (638452310254031759/1000000000000000000:ℚ) (5196822091753,5201708676613), powerIntervalFromScaled (135875627576795327/200000000000000000:ℚ) (5689819964864,5694429002143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2396707246261,2412391542385), powerIntervalFromScaled (371798021/685265920:ℚ) (2620842897408,2636917298066)⟩,⟨powerIntervalFromScaled (809082263640931759/1000000000000000000:ℚ) (7341545396350,7344803923234), powerIntervalFromScaled (169518371856875327/200000000000000000:ℚ) (7856786130749,7859507826926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/6424368000:ℚ) (3703579448818,3720415367641), powerIntervalFromScaled (33769965527/51394944000:ℚ) (3986266978705,4003043226724)⟩,⟨powerIntervalFromScaled (672469670775131759/1000000000000000000:ℚ) (5605617787534,5610278723453), powerIntervalFromScaled (143380927805735327/200000000000000000:ℚ) (6154025285166,6158316790060)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (2921444517/4282912000:ℚ) (4326633381127,4343216831935), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4582382621440,4598740220969)⟩,⟨powerIntervalFromScaled (156692360670818289/250000000000000000:ℚ) (5058689287149,5063641860434), powerIntervalFromScaled (666182195100829659/1000000000000000000:ℚ) (5529328454284,5534034845175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/685265920:ℚ) (2620842897408,2636917298066), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2855906610126,2872295969790)⟩,⟨powerIntervalFromScaled (199853466950293289/250000000000000000:ℚ) (7213923460267,7217307077535), powerIntervalFromScaled (836761243472729659/1000000000000000000:ℚ) (7710768837630,7713647734133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/51394944000:ℚ) (3986266978705,4003043226724), powerIntervalFromScaled (3488535959/5139494400:ℚ) (4280287558551,4296904670774)⟩,⟨powerIntervalFromScaled (164238249425693289/250000000000000000:ℚ) (5417943049955,5422713088260), powerIntervalFromScaled (700218835343029659/1000000000000000000:ℚ) (5946208233016,5950648340071)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4582382621440,4598740220969), powerIntervalFromScaled (157715779/214145600:ℚ) (5117920293586,5133598010910)⟩,⟨powerIntervalFromScaled (58499881850635459/100000000000000000:ℚ) (4574518105898,4579658202120), powerIntervalFromScaled (657582504791374121/1000000000000000000:ℚ) (5425517773879,5430283587251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2855906610126,2872295969790), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3359142736326,3375917295717)⟩,⟨powerIntervalFromScaled (76076689002565459/100000000000000000:ℚ) (6710885999171,6714730562933), powerIntervalFromScaled (830230105922774121/1000000000000000000:ℚ) (7623134095287,7626105438427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/5139494400:ℚ) (4280287558551,4296904670774), powerIntervalFromScaled (9279036929/12848736000:ℚ) (4902606865446,4918590244577)⟩,⟨powerIntervalFromScaled (60649959513965459/100000000000000000:ℚ) (4821825458230,4826878499294), powerIntervalFromScaled (687792011080274121/1000000000000000000:ℚ) (5792901928810,5797444998825)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5117920293586,5133598010910), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (307948985320812769/500000000000000000:ℚ) (4931206215538,4936214888893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3359142736326,3375917295717), powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030)⟩,⟨powerIntervalFromScaled (10373572684605901/15625000000000000:ℚ) (5501823372939,5506545782609), powerIntervalFromScaled (395887863183812769/500000000000000000:ℚ) (7113599712059,7117079392048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/12848736000:ℚ) (4902606865446,4918590244577), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (318714656727812769/500000000000000000:ℚ) (5184679969310,5189572567979)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T24Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7586059665837,7595635667408)⟩,⟨powerIntervalFromScaled (230079020787/625000000000:ℚ) (2327625248284,2332502503449), powerIntervalFromScaled (7987297605987849/15625000000000000:ℚ) (3757516256902,3762801205640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5824448992173,5838842250278)⟩,⟨powerIntervalFromScaled (2719028874861/5000000000000:ℚ) (4112328193941,4117578660112), powerIntervalFromScaled (21555926876860073/31250000000000000:ℚ) (5817461337893,5821988301084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (2301965011/2569747200:ℚ) (7858437683094,7867090215012)⟩,⟨powerIntervalFromScaled (852452446247/2500000000000:ℚ) (2081546830489,2086243159183), powerIntervalFromScaled (7987297605987849/15625000000000000:ℚ) (3757516256902,3762801205640)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7586059665837,7595635667408), powerIntervalFromScaled (510724979/535364000:ℚ) (9019616613098,9023867264983)⟩,⟨powerIntervalFromScaled (237172506566325879/1000000000000000000:ℚ) (1225735067353,1229435066750), powerIntervalFromScaled (424000039968768241/1000000000000000000:ℚ) (2860439871429,2865585291284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5824448992173,5838842250278), powerIntervalFromScaled (371798021/428291200:ℚ) (7336074796005,7346459206261)⟩,⟨powerIntervalFromScaled (404913312438525879/1000000000000000000:ℚ) (2674563457289,2679633031998), powerIntervalFromScaled (600161107335168241/1000000000000000000:ℚ) (4748493543444,4753574340452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2301965011/2569747200:ℚ) (7858437683094,7867090215012), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9622966089024,9624654982105)⟩,⟨powerIntervalFromScaled (177093734854125879/1000000000000000000:ℚ) (800464873060,803372545132), powerIntervalFromScaled (396762238243068241/1000000000000000000:ℚ) (2596390032461,2601422236922)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9019616613098,9023867264983), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10586145113075,10588911517086)⟩,⟨powerIntervalFromScaled (122958809953314119/1000000000000000000:ℚ) (470130261433,472198701826), powerIntervalFromScaled (71728906291241793/200000000000000000:ℚ) (2240689825712,2245507649378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7336074796005,7346459206261), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9038861483855,9043033194388)⟩,⟨powerIntervalFromScaled (277546642223114119/1000000000000000000:ℚ) (1541649010752,1545793555805), powerIntervalFromScaled (105399742633101793/200000000000000000:ℚ) (3928251262524,3933525357292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9622966089024,9624654982105), powerIntervalFromScaled (13740613181/12848736000:ℚ) (11575443597860,11583214540021)⟩,⟨powerIntervalFromScaled (23528507659814119/1000000000000000000:ℚ) (42132703588,42464906582), powerIntervalFromScaled (59661916772721793/200000000000000000:ℚ) (1712729825180,1717074814851)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10586145113075,10588911517086), powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974)⟩,⟨powerIntervalFromScaled (232219435606899/7812500000000000:ℚ) (59251534999,59689483400), powerIntervalFromScaled (39741165520550729/125000000000000000:ℚ) (1879497988357,1884014667154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9038861483855,9043033194388), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10931838013561,10936306656380)⟩,⟨powerIntervalFromScaled (2588722169016923/15625000000000000:ℚ) (726323819646,729063921468), powerIntervalFromScaled (59082210885800729/125000000000000000:ℚ) (3351631261497,3356896291484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13740613181/12848736000:ℚ) (11575443597860,11583214540021), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (27374934460738229/125000000000000000:ℚ) (1091174044448,1094650625241)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB8T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974), powerIntervalFromScaled (429003239/377904000:ℚ) (13184765181242,13201497271885)⟩,⟨powerIntervalFromScaled (54675149279097241/1000000000000000000:ℚ) (144143331116,145023495596), powerIntervalFromScaled (220969329290404339/1000000000000000000:ℚ) (1105520648778,1109022137958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10931838013561,10936306656380), powerIntervalFromScaled (371798021/342632960:ℚ) (11949284455338,11959049929427)⟩,⟨powerIntervalFromScaled (178919883524897241/1000000000000000000:ℚ) (812533833675,815467822765), powerIntervalFromScaled (356210477751404339/1000000000000000000:ℚ) (2218541498702,2223343413783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131), powerIntervalFromScaled (30827408551/25697472000:ℚ) (14870364846715,14897455276277)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (114920651160102759/1000000000000000000:ℚ) (425978835716,427913614928)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13184765181242,13201497271885), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14119860269561,14142223432239)⟩,⟨powerIntervalFromScaled (3332627952276689/100000000000000000:ℚ) (70010973031,70511551730), powerIntervalFromScaled (106991671172191463/500000000000000000:ℚ) (1054908553923,1058320952968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11949284455338,11959049929427), powerIntervalFromScaled (4833374273/4282912000:ℚ) (13015911271893,13031658546971)⟩,⟨powerIntervalFromScaled (14438276804956689/100000000000000000:ℚ) (594253779455,596667557573), powerIntervalFromScaled (168765707467391463/500000000000000000:ℚ) (2050900386536,2055571350726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30827408551/25697472000:ℚ) (14870364846715,14897455276277), powerIntervalFromScaled (15971401307/12848736000:ℚ) (16068380361035,16103375860943)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (16278896334763311/100000000000000000:ℚ) (707921381851,710618244953)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14119860269561,14142223432239), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14600436604458,14625806206207)⟩,⟨powerIntervalFromScaled (67981270569302667/1000000000000000000:ℚ) (198056011250,199174481900), powerIntervalFromScaled (165899151091740119/1000000000000000000:ℚ) (727737097120,730480491639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (13015911271893,13031658546971), powerIntervalFromScaled (19705295113/17131648000:ℚ) (13567776659412,13586779397519)⟩,⟨powerIntervalFromScaled (171883951438102667/1000000000000000000:ℚ) (766347680141,769179528057), powerIntervalFromScaled (276294050858540119/1000000000000000000:ℚ) (1531510377166,1535642214994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15971401307/12848736000:ℚ) (16068380361035,16103375860943), powerIntervalFromScaled (65000999291/51394944000:ℚ) (16686267699782,16725503599504)⟩,⟨powerIntervalFromScaled (28952858055659881/1000000000000000000:ℚ) (57022376498,57447011621), powerIntervalFromScaled (141988468760397333/1000000000000000000:ℚ) (579933691142,582309698535)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14600436604458,14625806206207), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15089730982060,15118236580302)⟩,⟨powerIntervalFromScaled (64169225405839131/1000000000000000000:ℚ) (182066061405,183116365892), powerIntervalFromScaled (165892798363225999/1000000000000000000:ℚ) (727696447409,730439747277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19705295113/17131648000:ℚ) (13567776659412,13586779397519), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14132066965350,14154505568151)⟩,⟨powerIntervalFromScaled (160542326620939131/1000000000000000000:ℚ) (693715008394,696378021885), powerIntervalFromScaled (269158792867825999/1000000000000000000:ℚ) (1474159970183,1478218092243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65000999291/51394944000:ℚ) (16686267699782,16725503599504), powerIntervalFromScaled (33058196677/25697472000:ℚ) (17316794038855,17360466023517)⟩,⟨powerIntervalFromScaled (42690311169174001/1000000000000000000:ℚ) (100470836425,101136732568), powerIntervalFromScaled (160053718915660869/1000000000000000000:ℚ) (690637359695,693292985161)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15089730982060,15118236580302), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15587767163473,15619540010335)⟩,⟨powerIntervalFromScaled (15529763534444749/250000000000000000:ℚ) (173643385446,174656979733), powerIntervalFromScaled (41915673051445233/250000000000000000:ℚ) (739049168086,741818776111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14132066965350,14154505568151), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14708824066800,14734881908437)⟩,⟨powerIntervalFromScaled (37646216081894749/250000000000000000:ℚ) (631854075130,634364692913), powerIntervalFromScaled (65857273469195233/250000000000000000:ℚ) (1428608267605,1432605559199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33058196677/25697472000:ℚ) (17316794038855,17360466023517), powerIntervalFromScaled (67231787417/51394944000:ℚ) (17959998146497,18008304692115)⟩,⟨powerIntervalFromScaled (13760903368429767/250000000000000000:ℚ) (145562520791,146449290768), powerIntervalFromScaled (44189353510055251/250000000000000000:ℚ) (798248340177,801151150633)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15587767163473,15619540010335), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16094568619161,16129741644519)⟩,⟨powerIntervalFromScaled (61851768218457893/1000000000000000000:ℚ) (172554578269,173563384578), powerIntervalFromScaled (85613867585089943/500000000000000000:ℚ) (762083579735,764905799131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14708824066800,14734881908437), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15298089209628,15327952600104)⟩,⟨powerIntervalFromScaled (142030672659957893/1000000000000000000:ℚ) (580185156448,582561831462), powerIntervalFromScaled (129561022418739943/500000000000000000:ℚ) (1394664241582,1398614849339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67231787417/51394944000:ℚ) (17959998146497,18008304692115), powerIntervalFromScaled (100510561/75580800:ℚ) (18615918258263,18669060600311)⟩,⟨powerIntervalFromScaled (32997681566110057/500000000000000000:ℚ) (189673133340,190756109406), powerIntervalFromScaled (192080127360742107/1000000000000000000:ℚ) (901165699121,904285286804)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16094568619161,16129741644519), powerIntervalFromScaled (10733181357/8565824000:ℚ) (16351263581827,16388187064899)⟩,⟨powerIntervalFromScaled (89455484348598609/1000000000000000000:ℚ) (295592042371,297090451410), powerIntervalFromScaled (148239362744024791/1000000000000000000:ℚ) (617549230546,620023396535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15298089209628,15327952600104), powerIntervalFromScaled (42013176373/34263296000:ℚ) (15597425018418,15629261957274)⟩,⟨powerIntervalFromScaled (165347995111098609/1000000000000000000:ℚ) (724213029344,726948206011), powerIntervalFromScaled (227887303697324791/1000000000000000000:ℚ) (1156368722596,1159956360126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100510561/75580800:ℚ) (18615918258263,18669060600311), powerIntervalFromScaled (137809757023/102789888000:ℚ) (18948658622593,19004295180105)⟩,⟨powerIntervalFromScaled (103895601166175209/1000000000000000000:ℚ) (367701109527,369449231775), powerIntervalFromScaled (172155327172001391/1000000000000000000:ℚ) (768113268057,770949092737)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (10733181357/8565824000:ℚ) (16351263581827,16388187064899), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16610158536726,16648866331660)⟩,⟨powerIntervalFromScaled (9112932400621831/100000000000000000:ℚ) (303694632315,305222262631), powerIntervalFromScaled (75468308295982923/500000000000000000:ℚ) (634008223010,636524289370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42013176373/34263296000:ℚ) (15597425018418,15629261957274), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15899903029219,15933761178856)⟩,⟨powerIntervalFromScaled (16263983928661831/100000000000000000:ℚ) (706975608334,709670230778), powerIntervalFromScaled (113160236466432923/500000000000000000:ℚ) (1144789412822,1148357720334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137809757023/102789888000:ℚ) (18948658622593,19004295180105), powerIntervalFromScaled (69462575543/51394944000:ℚ) (19284592092994,19342774195826)⟩,⟨powerIntervalFromScaled (54401443742317077/500000000000000000:ℚ) (393307617128,395139278437), powerIntervalFromScaled (17826146241038169/100000000000000000:ℚ) (808175803167,811100319298)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16610158536726,16648866331660), powerIntervalFromScaled (32665286197/25697472000:ℚ) (16871256339333,16911782505410)⟩,⟨powerIntervalFromScaled (93261468604064469/1000000000000000000:ℚ) (314114947546,315679700965), powerIntervalFromScaled (38522826834873091/250000000000000000:ℚ) (653430353767,655995073857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15899903029219,15933761178856), powerIntervalFromScaled (8551354483/6852659200:ℚ) (16205528229296,16241455609274)⟩,⟨powerIntervalFromScaled (160294158217664469/1000000000000000000:ℚ) (692151304190,694810566405), powerIntervalFromScaled (56279214522548091/250000000000000000:ℚ) (1135919295755,1139472682001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69462575543/51394944000:ℚ) (19284592092994,19342774195826), powerIntervalFromScaled (140040545149/102789888000:ℚ) (19623723306088,19684502620558)⟩,⟨powerIntervalFromScaled (28338012071826909/250000000000000000:ℚ) (417523935972,419432387354), powerIntervalFromScaled (184010542910735531/1000000000000000000:ℚ) (846475885690,849482516448)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (32665286197/25697472000:ℚ) (16871256339333,16911782505410), powerIntervalFromScaled (548302621/428291200:ℚ) (17134559828361,17176938629003)⟩,⟨powerIntervalFromScaled (95854236882509509/1000000000000000000:ℚ) (326934340706,328544082346), powerIntervalFromScaled (9856598036270567/62500000000000000:ℚ) (675907008799,678526998533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/6852659200:ℚ) (16205528229296,16241455609274), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16514305570170,16552350555111)⟩,⟨powerIntervalFromScaled (158313044271709509/1000000000000000000:ℚ) (679708226173,682337455665), powerIntervalFromScaled (14017398724001817/62500000000000000:ℚ) (1129752911222,1133295865750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (140040545149/102789888000:ℚ) (19623723306088,19684502620558), powerIntervalFromScaled (35288984803/25697472000:ℚ) (19966056868069,20029485395151)⟩,⟨powerIntervalFromScaled (7346320505948183/62500000000000000:ℚ) (440221692484,442200278572), powerIntervalFromScaled (189400439732290491/1000000000000000000:ℚ) (882885470279,885967847969)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17134559828361,17176938629003), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17400071825976,17444337727776)⟩,⟨powerIntervalFromScaled (49454953586960141/500000000000000000:ℚ) (342247762342,343910297471), powerIntervalFromScaled (80890748495902067/500000000000000000:ℚ) (701539574885,704221283279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16514305570170,16552350555111), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16826239968180,16866451285702)⟩,⟨powerIntervalFromScaled (78349275690660141/500000000000000000:ℚ) (669620490427,672225131681), powerIntervalFromScaled (111903461405452067/500000000000000000:ℚ) (1126290337355,1129827413015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35288984803/25697472000:ℚ) (19966056868069,20029485395151), powerIntervalFromScaled (5690853331/4111595520:ℚ) (20311597355145,20377727428679)⟩,⟨powerIntervalFromScaled (60684103489497933/500000000000000000:ℚ) (461285268726,463327429599), powerIntervalFromScaled (97214531458189859/500000000000000000:ℚ) (917286168513,920438126840)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17400071825976,17444337727776), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17667795138011,17713982809768)⟩,⟨powerIntervalFromScaled (25607679716396873/250000000000000000:ℚ) (360163028219,361886076388), powerIntervalFromScaled (4158028841328941/25000000000000000:ℚ) (730438996997,733188675498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16826239968180,16866451285702), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17141336305032,17183763033718)⟩,⟨powerIntervalFromScaled (38863174117646873/250000000000000000:ℚ) (661868592803,664454190813), powerIntervalFromScaled (5592608485818941/25000000000000000:ℚ) (1125537365397,1129073160612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5690853331/4111595520:ℚ) (20311597355145,20377727428679), powerIntervalFromScaled (71693363669/51394944000:ℚ) (20660349313966,20729233598894)⟩,⟨powerIntervalFromScaled (3120784981593559/25000000000000000:ℚ) (480610759735,482710029043), powerIntervalFromScaled (49773590011753127/250000000000000000:ℚ) (949568652683,952784217288)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17667795138011,17713982809768), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17937732554171,17985876865939)⟩,⟨powerIntervalFromScaled (53209436891632871/500000000000000000:ℚ) (380800002235,382591168632), powerIntervalFromScaled (171326565294709929/1000000000000000000:ℚ) (762725300280,765548970899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17141336305032,17183763033718), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17459599428336,17504290995724)⟩,⟨powerIntervalFromScaled (77288730402382871/500000000000000000:ℚ) (656439748439,659011932275), powerIntervalFromScaled (223972448592609929/1000000000000000000:ℚ) (1127505646512,1131044787303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71693363669/51394944000:ℚ) (20660349313966,20729233598894), powerIntervalFromScaled (144502121401/102789888000:ℚ) (21012317262046,21084008752673)⟩,⟨powerIntervalFromScaled (127928852300790071/1000000000000000000:ℚ) (498105145754,500255145899), powerIntervalFromScaled (101697157445067129/500000000000000000:ℚ) (979632160829,982905538368)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17937732554171,17985876865939), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18209886848241,18260022870389)⟩,⟨powerIntervalFromScaled (110876537500737117/1000000000000000000:ℚ) (404289728782,406156472902), powerIntervalFromScaled (176799725480606819/1000000000000000000:ℚ) (798527088756,801430511091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17459599428336,17504290995724), powerIntervalFromScaled (1115394063/856582400:ℚ) (17781034152131,17828040332734)⟩,⟨powerIntervalFromScaled (154074791266237117/1000000000000000000:ℚ) (653328192113,655892658478), powerIntervalFromScaled (224613038064106819/1000000000000000000:ℚ) (1132212809150,1135759930895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144502121401/102789888000:ℚ) (21012317262046,21084008752673), powerIntervalFromScaled (18202189433/12848736000:ℚ) (21367505688176,21442057706444)⟩,⟨powerIntervalFromScaled (130658745306893181/1000000000000000000:ℚ) (513685634684,515880069678), powerIntervalFromScaled (207326946104762883/1000000000000000000:ℚ) (1007384085826,1010709651821)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18209886848241,18260022870389), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18484260778285,18536423780564)⟩,⟨powerIntervalFromScaled (28951460145217689/250000000000000000:ℚ) (430773545172,432723146979), powerIntervalFromScaled (182742595731271729/1000000000000000000:ℚ) (837981031958,840969669186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17781034152131,17828040332734), powerIntervalFromScaled (44987560541/34263296000:ℚ) (18105645257397,18155016170754)⟩,⟨powerIntervalFromScaled (38486650390467689/250000000000000000:ℚ) (652535434011,655097930724), powerIntervalFromScaled (225627865342271729/1000000000000000000:ℚ) (1139682546058,1143242274947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18202189433/12848736000:ℚ) (21367505688176,21442057706444), powerIntervalFromScaled (146732909527/102789888000:ℚ) (21725919052822,21803385246617)⟩,⟨powerIntervalFromScaled (133019288262228271/1000000000000000000:ℚ) (527279142213,529511788631), powerIntervalFromScaled (52722576506107311/250000000000000000:ℚ) (1032739635244,1036111920872)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18484260778285,18536423780564), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18760857086844,18815082537468)⟩,⟨powerIntervalFromScaled (60604439877029737/500000000000000000:ℚ) (460402200101,462441723939), powerIntervalFromScaled (189157106588343459/1000000000000000000:ℚ) (881231349341,884310333313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (18105645257397,18155016170754), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18433437492554,18485223601301)⟩,⟨powerIntervalFromScaled (77097386685379737/500000000000000000:ℚ) (654070466479,656636775812), powerIntervalFromScaled (227018658677143459/1000000000000000000:ℚ) (1149944670456,1153521604644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (146732909527/102789888000:ℚ) (21725919052822,21803385246617), powerIntervalFromScaled (14784830359/10278988800:ℚ) (22087561788521,22167996129995)⟩,⟨powerIntervalFromScaled (135008720865356541/1000000000000000000:ℚ) (538821885679,541086582092), powerIntervalFromScaled (107041239749320263/500000000000000000:ℚ) (1055621551516,1059035229490)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18760857086844,18815082537468), powerIntervalFromScaled (34528254701/25697472000:ℚ) (19039678501123,19096002065863)⟩,⟨powerIntervalFromScaled (127087719035946203/1000000000000000000:ℚ) (493334998824,495471255401), powerIntervalFromScaled (196045158627501923/1000000000000000000:ℚ) (928429300937,931603396487)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18433437492554,18485223601301), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18764415573949,18818667681924)⟩,⟨powerIntervalFromScaled (154821157429846203/1000000000000000000:ℚ) (657949918326,660525840118), powerIntervalFromScaled (228787118056501923/1000000000000000000:ℚ) (1163035141505,1166633831925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14784830359/10278988800:ℚ) (22087561788521,22167996129995), powerIntervalFromScaled (148963697653/102789888000:ℚ) (22452438300266,22535895084183)⟩,⟨powerIntervalFromScaled (136625311540198077/1000000000000000000:ℚ) (548259073990,550549709132), powerIntervalFromScaled (216901582796053797/1000000000000000000:ℚ) (1075959884298,1079409753943)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (19039678501123,19096002065863), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19320727733187,19379185274466)⟩,⟨powerIntervalFromScaled (66722195395491503/500000000000000000:ℚ) (529738990469,531978497229), powerIntervalFromScaled (20340862342187337/100000000000000000:ℚ) (979732691118,983006259729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18764415573949,18818667681924), powerIntervalFromScaled (11525738651/8565824000:ℚ) (19098584186337,19155353436700)⟩,⟨powerIntervalFromScaled (77913787283791503/500000000000000000:ℚ) (664198154651,666789489108), powerIntervalFromScaled (23093491613927337/100000000000000000:ℚ) (1178996059630,1182620990452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148963697653/102789888000:ℚ) (22452438300266,22535895084183), powerIntervalFromScaled (37519772929/25697472000:ℚ) (22820552965883,22907086807982)⟩,⟨powerIntervalFromScaled (13786735649242663/100000000000000000:ℚ) (555544680574,557855180483), powerIntervalFromScaled (109672881280308497/500000000000000000:ℚ) (1093691808563,1097172780194)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19320727733187,19379185274466), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19604007480142,19664635056149)⟩,⟨powerIntervalFromScaled (70140448371851791/500000000000000000:ℚ) (569788207922,572137148156), powerIntervalFromScaled (105624672229093773/500000000000000000:ℚ) (1035305390888,1038682353860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (19098584186337,19155353436700), powerIntervalFromScaled (371798021/274106368:ℚ) (19435947983341,19495285856730)⟩,⟨powerIntervalFromScaled (78607908342801791/500000000000000000:ℚ) (672847321419,675459851514), powerIntervalFromScaled (116731849571593773/500000000000000000:ℚ) (1197875632794,1201531201511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37519772929/25697472000:ℚ) (22820552965883,22907086807982), powerIntervalFromScaled (151194485779/102789888000:ℚ) (23191910136401,23281575971780)⟩,⟨powerIntervalFromScaled (69366589405706227/500000000000000000:ℚ) (560641289924,562965604243), powerIntervalFromScaled (110706597409698209/500000000000000000:ℚ) (1108761483431,1112268562101)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19604007480142,19664635056149), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19889520424320,19952354288129)⟩,⟨powerIntervalFromScaled (147599208941151873/1000000000000000000:ℚ) (613662966508,616127147525), powerIntervalFromScaled (54892284502670121/250000000000000000:ℚ) (1095316882727,1098800683967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19435947983341,19495285856730), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19776511587912,19838469900618)⟩,⟨powerIntervalFromScaled (158987647692251873/1000000000000000000:ℚ) (683937335491,686576808882), powerIntervalFromScaled (59093771922695121/250000000000000000:ℚ) (1219728115251,1223418612391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151194485779/102789888000:ℚ) (23191910136401,23281575971780), powerIntervalFromScaled (76154939921/51394944000:ℚ) (23566514136411,23659367217935)⟩,⟨powerIntervalFromScaled (34805281903804879/250000000000000000:ℚ) (563520011114,565852098715), powerIntervalFromScaled (223102084039448127/1000000000000000000:ℚ) (1121119947837,1124648216528)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19889520424320,19952354288129), powerIntervalFromScaled (35459738953/25697472000:ℚ) (20177269233453,20242345832154)⟩,⟨powerIntervalFromScaled (155401270670828609/1000000000000000000:ℚ) (661549224185,664134034844), powerIntervalFromScaled (114184896986549151/500000000000000000:ℚ) (1159941830742,1163535399322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19776511587912,19838469900618), powerIntervalFromScaled (47218348667/34263296000:ℚ) (20120279592773,20184910494937)⟩,⟨powerIntervalFromScaled (161144804392528609/1000000000000000000:ℚ) (697515822138,700187932529), powerIntervalFromScaled (119835338806949151/500000000000000000:ℚ) (1244613720704,1248343309142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76154939921/51394944000:ℚ) (23566514136411,23659367217935), powerIntervalFromScaled (30685054781/20557977600:ℚ) (23944369264422,24040465161145)⟩,⟨powerIntervalFromScaled (69664788618000849/500000000000000000:ℚ) (564160454042,566494268120), powerIntervalFromScaled (224410662228271391/1000000000000000000:ℚ) (1130725050060,1134269652370)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (35459738953/25697472000:ℚ) (20177269233453,20242345832154), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (163688997335911171/1000000000000000000:ℚ) (713638003288,716348371169), powerIntervalFromScaled (118826538327462769/500000000000000000:ℚ) (1229359677833,1233065390422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (20120279592773,20184910494937), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (163688997335911171/1000000000000000000:ℚ) (713638003288,716348371169), powerIntervalFromScaled (121676020361462769/500000000000000000:ℚ) (1272598512113,1276371205999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30685054781/20557977600:ℚ) (23944369264422,24040465161145), powerIntervalFromScaled (2414697937/1606092000:ℚ) (24325479793209,24424874388814)⟩,⟨powerIntervalFromScaled (69528463220987231/500000000000000000:ℚ) (562550766143,564880238905), powerIntervalFromScaled (225337188076488829/1000000000000000000:ℚ) (1137541408941,1141097531318)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T24Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T24Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T24Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T24Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T24Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T24Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T24Pack4Fast.wy smallRowParametersB8T24Pack4Fast.wz smallRowParametersB8T24Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB8T25Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)],![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)]⟩,(8149157273129/8000000000000:ℚ),(7847989273129/8000000000000:ℚ),(-617047/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (18788821/107072800:ℚ) (221229281265,225112911368)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (920780911050002759/1000000000000000000:ℚ) (8865724801221,8867257580472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (664662955422,672942137495)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (880555123532402759/1000000000000000000:ℚ) (8306451153405,8308664601078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (880555123532402759/1000000000000000000:ℚ) (8306451153405,8308664601078)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB8T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (221229281265,225112911368), powerIntervalFromScaled (1776981197/6424368000:ℚ) (599317286571,607069313354)⟩,⟨powerIntervalFromScaled (102266154149086771/125000000000000000:ℚ) (7461599969489,7464737917122), powerIntervalFromScaled (30435880856825529/31250000000000000:ℚ) (9622259630113,9622791672068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (664662955422,672942137495), powerIntervalFromScaled (232871063/642436800:ℚ) (1083513689701,1094564986634)⟩,⟨powerIntervalFromScaled (96172458233086771/125000000000000000:ℚ) (6821999279392,6825746545142), powerIntervalFromScaled (3631268828135613/3906250000000000:ℚ) (8989930480387,8991305111760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692), powerIntervalFromScaled (371798021/856582400:ℚ) (1607711284544,1621185388375)⟩,⟨powerIntervalFromScaled (89589703211324271/125000000000000000:ℚ) (6151683672233,6155976908268), powerIntervalFromScaled (28045275450438029/31250000000000000:ℚ) (8539933704103,8541869355391)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (1776981197/6424368000:ℚ) (599317286571,607069313354), powerIntervalFromScaled (1401204777/4282912000:ℚ) (865624985076,875350851773)⟩,⟨powerIntervalFromScaled (181447744411338207/200000000000000000:ℚ) (8676165080127,8677934398283), powerIntervalFromScaled (979468320149416351/1000000000000000000:ℚ) (9701916820446,9702338408092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1083513689701,1094564986634), powerIntervalFromScaled (2561581693/6424368000:ℚ) (1335009583381,1347341246939)⟩,⟨powerIntervalFromScaled (172007936508018207/200000000000000000:ℚ) (8025666340629,8028201372628), powerIntervalFromScaled (931048679836416351/1000000000000000000:ℚ) (9010305980123,9011654432022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1607711284544,1621185388375), powerIntervalFromScaled (4089778231/8565824000:ℚ) (1980879422732,1995578124062)⟩,⟨powerIntervalFromScaled (159043198965558207/200000000000000000:ℚ) (7158731490472,7162168205016), powerIntervalFromScaled (878628920352116351/1000000000000000000:ℚ) (8279959219963,8282203597892)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (1401204777/4282912000:ℚ) (865624985076,875350851773), powerIntervalFromScaled (1213316567/3212184000:ℚ) (1185797230487,1197398458071)⟩,⟨powerIntervalFromScaled (459313631015920491/500000000000000000:ℚ) (8835492559374,8837063456259), powerIntervalFromScaled (986967539830485881/1000000000000000000:ℚ) (9810463060599,9810732627600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/6424368000:ℚ) (1335009583381,1347341246939), powerIntervalFromScaled (232871063/535364000:ℚ) (1615255883624,1628758398196)⟩,⟨powerIntervalFromScaled (437745634009670491/500000000000000000:ℚ) (8236862713757,8239157148442), powerIntervalFromScaled (940029079999985881/1000000000000000000:ℚ) (9137360908765,9138544629238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (1980879422732,1995578124062), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2396707246261,2412391542385)⟩,⟨powerIntervalFromScaled (398563976800220491/500000000000000000:ℚ) (7183852635951,7187265258176), powerIntervalFromScaled (875442096064885881/1000000000000000000:ℚ) (8236187886663,8238483102594)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (1213316567/3212184000:ℚ) (1185797230487,1197398458071), powerIntervalFromScaled (1100583641/2569747200:ℚ) (1561329290605,1574625138821)⟩,⟨powerIntervalFromScaled (915311479565431759/1000000000000000000:ℚ) (8789010199214,8790639412752), powerIntervalFromScaled (980265810164829659/1000000000000000000:ℚ) (9713441904902,9713847433786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1615255883624,1628758398196), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1924732343629,1939269020266)⟩,⟨powerIntervalFromScaled (878847091420931759/1000000000000000000:ℚ) (8282958487599,8285199369874), powerIntervalFromScaled (937319944851129659/1000000000000000000:ℚ) (9098973086661,9100206847090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2396707246261,2412391542385), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2855906610126,2872295969790)⟩,⟨powerIntervalFromScaled (785544396468531759/1000000000000000000:ℚ) (7032081836042,7035638078228), powerIntervalFromScaled (859174808587429659/1000000000000000000:ℚ) (8013896086064,8016444294284)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (1100583641/2569747200:ℚ) (1561329290605,1574625138821), powerIntervalFromScaled (1025428357/2141456000:ℚ) (1993561359315,2008295640723)⟩,⟨powerIntervalFromScaled (89752905552505459/100000000000000000:ℚ) (8541047540170,8542981844078), powerIntervalFromScaled (959687837874874121/1000000000000000000:ℚ) (9417437338776,9418249030853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1924732343629,1939269020266), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2263887288383,2279295690772)⟩,⟨powerIntervalFromScaled (87042905052015459/100000000000000000:ℚ) (8167481083876,8169855425425), powerIntervalFromScaled (923347532572474121/1000000000000000000:ℚ) (8901796601915,8903283707462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2855906610126,2872295969790), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3359142736326,3375917295717)⟩,⟨powerIntervalFromScaled (76076689002565459/100000000000000000:ℚ) (6710885999171,6714730562933), powerIntervalFromScaled (830230105922774121/1000000000000000000:ℚ) (7623134095287,7626105438427)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1025428357/2141456000:ℚ) (1993561359315,2008295640723), powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215)⟩,⟨powerIntervalFromScaled (25332038993633677/31250000000000000:ℚ) (7361977672783,7365215875697), powerIntervalFromScaled (464166932034362769/500000000000000000:ℚ) (8972006979330,8973404584979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2263887288383,2279295690772), powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215)⟩,⟨powerIntervalFromScaled (25332038993633677/31250000000000000:ℚ) (7361977672783,7365215875697), powerIntervalFromScaled (450650635580962769/500000000000000000:ℚ) (8593461610413,8595332275233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3359142736326,3375917295717), powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030)⟩,⟨powerIntervalFromScaled (10373572684605901/15625000000000000:ℚ) (5501823372939,5506545782609), powerIntervalFromScaled (395887863183812769/500000000000000000:ℚ) (7113599712059,7117079392048)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T25Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215), powerIntervalFromScaled (51477517/75580800:ℚ) (4312423188221,4329017201952)⟩,⟨powerIntervalFromScaled (217121337439/312500000000:ℚ) (5879058093460,5883544006447), powerIntervalFromScaled (26141227429710073/31250000000000000:ℚ) (7707516528689,7710398881706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215), powerIntervalFromScaled (698613189/1070728000:ℚ) (3925375332409,3942172397718)⟩,⟨powerIntervalFromScaled (3667363801141/5000000000000:ℚ) (6362583957761,6366716205135), powerIntervalFromScaled (26141227429710073/31250000000000000:ℚ) (7707516528689,7710398881706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5824448992173,5838842250278)⟩,⟨powerIntervalFromScaled (2719028874861/5000000000000:ℚ) (4112328193941,4117578660112), powerIntervalFromScaled (21555926876860073/31250000000000000:ℚ) (5817461337893,5821988301084)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (51477517/75580800:ℚ) (4312423188221,4329017201952), powerIntervalFromScaled (837540147/1070728000:ℚ) (5839625255619,5853986457725)⟩,⟨powerIntervalFromScaled (554160587292125879/1000000000000000000:ℚ) (4227049195284,4232278916731), powerIntervalFromScaled (751363687730368241/1000000000000000000:ℚ) (6590232765069,6594179990029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (3925375332409,3942172397718), powerIntervalFromScaled (232871063/321218400:ℚ) (4944132411434,4960060139063)⟩,⟨powerIntervalFromScaled (643553219158325879/1000000000000000000:ℚ) (5257498733303,5262354657719), powerIntervalFromScaled (790068473311568241/1000000000000000000:ℚ) (7091236156714,7094736974765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5824448992173,5838842250278), powerIntervalFromScaled (371798021/428291200:ℚ) (7336074796005,7346459206261)⟩,⟨powerIntervalFromScaled (404913312438525879/1000000000000000000:ℚ) (2674563457289,2679633031998), powerIntervalFromScaled (600161107335168241/1000000000000000000:ℚ) (4748493543444,4753574340452)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB8T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (837540147/1070728000:ℚ) (5839625255619,5853986457725), powerIntervalFromScaled (5674892819/6424368000:ℚ) (7621117977133,7630577579556)⟩,⟨powerIntervalFromScaled (418792203706314119/1000000000000000000:ℚ) (2809334452099,2814460797765), powerIntervalFromScaled (135328733440821793/200000000000000000:ℚ) (5656444336094,5661074160097)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (4944132411434,4960060139063), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6091721972237,6105524746599)⟩,⟨powerIntervalFromScaled (571297487002014119/1000000000000000000:ℚ) (4419073906508,4424258960548), powerIntervalFromScaled (153238590324521793/200000000000000000:ℚ) (6780820673901,6784604303400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7336074796005,7346459206261), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9038861483855,9043033194388)⟩,⟨powerIntervalFromScaled (277546642223114119/1000000000000000000:ℚ) (1541649010752,1545793555805), powerIntervalFromScaled (105399742633101793/200000000000000000:ℚ) (3928251262524,3933525357292)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (5674892819/6424368000:ℚ) (7621117977133,7630577579556), powerIntervalFromScaled (159992501/171316480:ℚ) (8609106133749,8614995541396)⟩,⟨powerIntervalFromScaled (6215770786179423/15625000000000000:ℚ) (2606391362797,2611428534847), powerIntervalFromScaled (110316407095412551/200000000000000000:ℚ) (4198388677554,4203624005279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6091721972237,6105524746599), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6714572441838,6726795642284)⟩,⟨powerIntervalFromScaled (9166083128541923/15625000000000000:ℚ) (4593128674840,4598262875086), powerIntervalFromScaled (140904327193332551/200000000000000000:ℚ) (5999583389015,6003986309815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9038861483855,9043033194388), powerIntervalFromScaled (8551354483/8565824000:ℚ) (9963043372906,9963211813846)⟩,⟨powerIntervalFromScaled (2054591430238149/7812500000000000:ℚ) (1425117858382,1429110403519), powerIntervalFromScaled (81961536960972551/200000000000000000:ℚ) (2721852250390,2726942831487)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (159992501/171316480:ℚ) (8609106133749,8614995541396), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9662855909493,9664369250888)⟩,⟨powerIntervalFromScaled (172862796258334299/500000000000000000:ℚ) (2123931412754,2128661754444), powerIntervalFromScaled (64454152762125729/125000000000000000:ℚ) (3805284843802,3810567856831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6714572441838,6726795642284), powerIntervalFromScaled (232871063/267682000:ℚ) (7370501215531,7380776569419)⟩,⟨powerIntervalFromScaled (287042430331784299/500000000000000000:ℚ) (4450560093121,4455736665823), powerIntervalFromScaled (88135823911013229/125000000000000000:ℚ) (6006602649293,6011000628977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/8565824000:ℚ) (9963043372906,9963211813846), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10931838013561,10936306656380)⟩,⟨powerIntervalFromScaled (109265925983734299/500000000000000000:ℚ) (1087776968292,1091247611528), powerIntervalFromScaled (47529937272663229/125000000000000000:ℚ) (2440185988620,2445133285798)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB8T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB8T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9662855909493,9664369250888), powerIntervalFromScaled (13298741449/12848736000:ℚ) (10779318347342,10783029654561)⟩,⟨powerIntervalFromScaled (296521911011497241/1000000000000000000:ℚ) (1697778408545,1702106897614), powerIntervalFromScaled (483108688158204339/1000000000000000000:ℚ) (3460280392202,3465557339471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7370501215531,7380776569419), powerIntervalFromScaled (232871063/256974720:ℚ) (8059776925697,8067719135600)⟩,⟨powerIntervalFromScaled (568052962907597241/1000000000000000000:ℚ) (4382512412799,4387706911037), powerIntervalFromScaled (712344157554404339/1000000000000000000:ℚ) (6097003032725,6101336329170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10931838013561,10936306656380), powerIntervalFromScaled (371798021/342632960:ℚ) (11949284455338,11959049929427)⟩,⟨powerIntervalFromScaled (178919883524897241/1000000000000000000:ℚ) (812533833675,815467822765), powerIntervalFromScaled (356210477751404339/1000000000000000000:ℚ) (2218541498702,2223343413783)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (13298741449/12848736000:ℚ) (10779318347342,10783029654561), powerIntervalFromScaled (2324732231/2141456000:ℚ) (11960436880288,11970262692339)⟩,⟨powerIntervalFromScaled (25052235351276689/100000000000000000:ℚ) (1327663417819,1331518362938), powerIntervalFromScaled (227264012867191463/500000000000000000:ℚ) (3165763033024,3170995853213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8059776925697,8067719135600), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8782659281486,8787866489245)⟩,⟨powerIntervalFromScaled (56876197382216689/100000000000000000:ℚ) (4390493869332,4395686343114), powerIntervalFromScaled (363241083949441463/500000000000000000:ℚ) (6274320262744,6278521125328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11949284455338,11959049929427), powerIntervalFromScaled (4833374273/4282912000:ℚ) (13015911271893,13031658546971)⟩,⟨powerIntervalFromScaled (14438276804956689/100000000000000000:ℚ) (594253779455,596667557573), powerIntervalFromScaled (168765707467391463/500000000000000000:ℚ) (2050900386536,2055571350726)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB8T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (2324732231/2141456000:ℚ) (11960436880288,11970262692339), powerIntervalFromScaled (14598045323/12848736000:ℚ) (13208295543947,13225165666979)⟩,⟨powerIntervalFromScaled (208045324492102667/1000000000000000000:ℚ) (1012479834582,1015814862883), powerIntervalFromScaled (429892770780225999/1000000000000000000:ℚ) (2918614399503,2923779936951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8782659281486,8787866489245), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9539399705333,9541453926222)⟩,⟨powerIntervalFromScaled (576416498567802667/1000000000000000000:ℚ) (4476952219632,4482121436720), powerIntervalFromScaled (747670530660425999/1000000000000000000:ℚ) (6543034216854,6547020742838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (13015911271893,13031658546971), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14132066965350,14154505568151)⟩,⟨powerIntervalFromScaled (115111334374902667/1000000000000000000:ℚ) (427010262089,428948236434), powerIntervalFromScaled (324345331619725999/1000000000000000000:ℚ) (1935081382639,1939650460924)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (14598045323/12848736000:ℚ) (13208295543947,13225165666979), powerIntervalFromScaled (9948580861/8565824000:ℚ) (13857424864493,13878177967381)⟩,⟨powerIntervalFromScaled (59063814608294749/250000000000000000:ℚ) (1218826244457,1222515311280), powerIntervalFromScaled (88951559004270233/250000000000000000:ℚ) (2214869863172,2219669110393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9539399705333,9541453926222), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9930543137568,9930859193236)⟩,⟨powerIntervalFromScaled (157746783961919749/250000000000000000:ℚ) (5108422299418,5113351730440), powerIntervalFromScaled (180673954969620233/250000000000000000:ℚ) (6226675745699,6230912907796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14132066965350,14154505568151), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14708824066800,14734881908437)⟩,⟨powerIntervalFromScaled (37646216081894749/250000000000000000:ℚ) (631854075130,634364692913), powerIntervalFromScaled (65857273469195233/250000000000000000:ℚ) (1428608267605,1432605559199)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (9948580861/8565824000:ℚ) (13857424864493,13878177967381), powerIntervalFromScaled (762384863/642436800:ℚ) (14523443623086,14548326588709)⟩,⟨powerIntervalFromScaled (219993273799457893/1000000000000000000:ℚ) (1098404591511,1101893759576), powerIntervalFromScaled (172130982534089943/500000000000000000:ℚ) (2110827894766,2115547852022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9930543137568,9930859193236), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10328709431589,10330241901621)⟩,⟨powerIntervalFromScaled (641801742508257893/1000000000000000000:ℚ) (5236639498283,5241506077009), powerIntervalFromScaled (368475068880339943/500000000000000000:ℚ) (6406633722219,6410731067098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14708824066800,14734881908437), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15298089209628,15327952600104)⟩,⟨powerIntervalFromScaled (142030672659957893/1000000000000000000:ℚ) (580185156448,582561831462), powerIntervalFromScaled (129561022418739943/500000000000000000:ℚ) (1394664241582,1398614849339)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB8T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (762384863/642436800:ℚ) (14523443623086,14548326588709), powerIntervalFromScaled (31145046457/25697472000:ℚ) (15206417414804,15235681789836)⟩,⟨powerIntervalFromScaled (204706011854898609/1000000000000000000:ℚ) (988861477049,992152334603), powerIntervalFromScaled (166859306233032923/500000000000000000:ℚ) (2017193678850,2021835985319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10328709431589,10330241901621), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10735032076809,10738525338284)⟩,⟨powerIntervalFromScaled (654421657010098609/1000000000000000000:ℚ) (5387517592349,5392304447630), powerIntervalFromScaled (376596015807882923/500000000000000000:ℚ) (6613638445582,6617566001131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15298089209628,15327952600104), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15899903029219,15933761178856)⟩,⟨powerIntervalFromScaled (134898072952898609/1000000000000000000:ℚ) (538177841587,540440759175), powerIntervalFromScaled (128127026905932923/500000000000000000:ℚ) (1372204351921,1376123418871)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (31145046457/25697472000:ℚ) (15206417414804,15235681789836), powerIntervalFromScaled (5299116399/4282912000:ℚ) (15906410698539,15940312627386)⟩,⟨powerIntervalFromScaled (190408456406464469/1000000000000000000:ℚ) (889748107337,892844517393), powerIntervalFromScaled (20261841314576817/62500000000000000:ℚ) (1933725011616,1938292838811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10735032076809,10738525338284), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11149854165539,11155422366948)⟩,⟨powerIntervalFromScaled (668897482450264469/1000000000000000000:ℚ) (5562234166683,5566921135623), powerIntervalFromScaled (48207999677045567/62500000000000000:ℚ) (6847214102986,6850938926019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15899903029219,15933761178856), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16514305570170,16552350555111)⟩,⟨powerIntervalFromScaled (129204663633964469/1000000000000000000:ℚ) (505367878722,507538677863), powerIntervalFromScaled (15927556224483067/62500000000000000:ℚ) (1361179874075,1365083266278)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (5299116399/4282912000:ℚ) (15906410698539,15940312627386), powerIntervalFromScaled (32444350331/25697472000:ℚ) (16623486839782,16662287000752)⟩,⟨powerIntervalFromScaled (88557489938160141/500000000000000000:ℚ) (800604953935,803512932956), powerIntervalFromScaled (7892181659921441/25000000000000000:ℚ) (1860194989330,1864692921618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11149854165539,11155422366948), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11573202348198,11580961498878)⟩,⟨powerIntervalFromScaled (342623765031860141/500000000000000000:ℚ) (5761667038469,5766230377363), powerIntervalFromScaled (19783572992421441/25000000000000000:ℚ) (7107928219658,7111413269907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16514305570170,16552350555111), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17141336305032,17183763033718)⟩,⟨powerIntervalFromScaled (62483688289860141/500000000000000000:ℚ) (481374622269,483476125561), powerIntervalFromScaled (6372444480843941/25000000000000000:ℚ) (1361623070349,1365527095165)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (32444350331/25697472000:ℚ) (16623486839782,16662287000752), powerIntervalFromScaled (8273500567/6424368000:ℚ) (17357708150952,17401671694561)⟩,⟨powerIntervalFromScaled (82419695460532871/500000000000000000:ℚ) (720965812515,723693395076), powerIntervalFromScaled (308224296919506819/1000000000000000000:ℚ) (1796396219167,1800830127002)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11573202348198,11580961498878), powerIntervalFromScaled (232871063/214145600:ℚ) (12005102901016,12015170849872)⟩,⟨powerIntervalFromScaled (351744737694982871/500000000000000000:ℚ) (5986766026801,5991177939800), powerIntervalFromScaled (813252746077906819/1000000000000000000:ℚ) (7396812205799,7400015571390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17141336305032,17183763033718), powerIntervalFromScaled (1115394063/856582400:ℚ) (17781034152131,17828040332734)⟩,⟨powerIntervalFromScaled (61101263551882871/500000000000000000:ℚ) (465918151914,467974107801), powerIntervalFromScaled (256439350394506819/1000000000000000000:ℚ) (1373651983657,1377573099388)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (8273500567/6424368000:ℚ) (17357708150952,17401671694561), powerIntervalFromScaled (2249576947/1713164800:ℚ) (18109135929480,18158532418761)⟩,⟨powerIntervalFromScaled (38398744190292689/250000000000000000:ℚ) (650362450394,652919541093), powerIntervalFromScaled (301812369321643459/1000000000000000000:ℚ) (1742144998022,1746521904569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (12005102901016,12015170849872), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12445581737496,12458078152309)⟩,⟨powerIntervalFromScaled (180910100851592689/250000000000000000:ℚ) (6238550970598,6242779133955), powerIntervalFromScaled (837072894315243459/1000000000000000000:ℚ) (7714958433702,7717832874651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17781034152131,17828040332734), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18433437492554,18485223601301)⟩,⟨powerIntervalFromScaled (30231464626792689/250000000000000000:ℚ) (458834872169,460869709614), powerIntervalFromScaled (259479769203743459/1000000000000000000:ℚ) (1397473695478,1401428211828)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (2249576947/1713164800:ℚ) (18109135929480,18158532418761), powerIntervalFromScaled (17196653071/12848736000:ℚ) (18877830493787,18932933846516)⟩,⟨powerIntervalFromScaled (143394540970646203/1000000000000000000:ℚ) (588329973664,590728188071), powerIntervalFromScaled (29646288058617337/100000000000000000:ℚ) (1697285403999,1701613345767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12445581737496,12458078152309), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12894664419349,12909710766643)⟩,⟨powerIntervalFromScaled (745716848957946203/1000000000000000000:ℚ) (6518109347976,6522116431392), powerIntervalFromScaled (86281829978457337/100000000000000000:ℚ) (8063517873619,8066010365036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18433437492554,18485223601301), powerIntervalFromScaled (11525738651/8565824000:ℚ) (19098584186337,19155353436700)⟩,⟨powerIntervalFromScaled (121152581952246203/1000000000000000000:ℚ) (460090297680,462128889527), powerIntervalFromScaled (26403272427877337/100000000000000000:ℚ) (1433385971667,1437389740382)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB8T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (17196653071/12848736000:ℚ) (18877830493787,18932933846516), powerIntervalFromScaled (23145421407/17131648000:ℚ) (19268671410832,19326732259958)⟩,⟨powerIntervalFromScaled (87035588181401791/500000000000000000:ℚ) (780614178153,783477993263), powerIntervalFromScaled (127769534199093773/500000000000000000:ℚ) (1366623021882,1370534169207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12894664419349,12909710766643), powerIntervalFromScaled (232871063/205579776:ℚ) (13122440096706,13138807516922)⟩,⟨powerIntervalFromScaled (396431825333201791/500000000000000000:ℚ) (7127862136395,7131328282828), powerIntervalFromScaled (426927837920993773/500000000000000000:ℚ) (7941626457719,7944255023342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (19098584186337,19155353436700), powerIntervalFromScaled (371798021/274106368:ℚ) (19435947983341,19495285856730)⟩,⟨powerIntervalFromScaled (78607908342801791/500000000000000000:ℚ) (672847321419,675459851514), powerIntervalFromScaled (116731849571593773/500000000000000000:ℚ) (1197875632794,1201531201511)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (23145421407/17131648000:ℚ) (19268671410832,19326732259958), powerIntervalFromScaled (35042958079/25697472000:ℚ) (19663851217331,19724939650064)⟩,⟨powerIntervalFromScaled (170340672747651873/1000000000000000000:ℚ) (756331346642,759140522815), powerIntervalFromScaled (63275686235420121/250000000000000000:ℚ) (1347658380307,1351542372052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13122440096706,13138807516922), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13352376166916,13370095692364)⟩,⟨powerIntervalFromScaled (805825068517651873/1000000000000000000:ℚ) (7298472137742,7301773242046), powerIntervalFromScaled (216931469088570121/250000000000000000:ℚ) (8130507649828,8132924228885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19435947983341,19495285856730), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19776511587912,19838469900618)⟩,⟨powerIntervalFromScaled (158987647692251873/1000000000000000000:ℚ) (683937335491,686576808882), powerIntervalFromScaled (59093771922695121/250000000000000000:ℚ) (1219728115251,1223418612391)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (35042958079/25697472000:ℚ) (19663851217331,19724939650064), powerIntervalFromScaled (14147113619/10278988800:ℚ) (20063377192604,20127563825042)⟩,⟨powerIntervalFromScaled (166879471382028609/1000000000000000000:ℚ) (734018498511,736776479944), powerIntervalFromScaled (125468357335999151/500000000000000000:ℚ) (1330867885112,1334727514321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13352376166916,13370095692364), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13584475730818,13603578613222)⟩,⟨powerIntervalFromScaled (819277992564028609/1000000000000000000:ℚ) (7476887929934,7480010322965), powerIntervalFromScaled (441042109856749151/500000000000000000:ℚ) (8327500435127,8329689220617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19776511587912,19838469900618), powerIntervalFromScaled (47218348667/34263296000:ℚ) (20120279592773,20184910494937)⟩,⟨powerIntervalFromScaled (161144804392528609/1000000000000000000:ℚ) (697515822138,700187932529), powerIntervalFromScaled (119835338806949151/500000000000000000:ℚ) (1244613720704,1248343309142)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (14147113619/10278988800:ℚ) (20063377192604,20127563825042), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (163688997335911171/1000000000000000000:ℚ) (713638003288,716348371169), powerIntervalFromScaled (124521140369912769/500000000000000000:ℚ) (1316237116052,1320075268191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13584475730818,13603578613222), powerIntervalFromScaled (232871063/200761500:ℚ) (13818741869133,13839259578475)⟩,⟨powerIntervalFromScaled (833224292957411171/1000000000000000000:ℚ) (7663270963857,7666200144636), powerIntervalFromScaled (448466213459212769/500000000000000000:ℚ) (8532766763082,8534711079057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (20120279592773,20184910494937), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (163688997335911171/1000000000000000000:ℚ) (713638003288,716348371169), powerIntervalFromScaled (121676020361462769/500000000000000000:ℚ) (1272598512113,1276371205999)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB8T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T25Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T25Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (840917902363202759/1000000000000000000:ℚ) (7766706617848,7769525757079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (232871063/803046000:ℚ) (664662955422,672942137495)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (880555123532402759/1000000000000000000:ℚ) (8306451153405,8308664601078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (880555123532402759/1000000000000000000:ℚ) (8306451153405,8308664601078)⟩⟩]

private theorem secondLLChecked : secondLL.check smallRowParametersB8T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2378025534833,2393673104813), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3166465456466,3183136299388)⟩,⟨powerIntervalFromScaled (70065316823661771/125000000000000000:ℚ) (4298023647315,4303238288587), powerIntervalFromScaled (23695892564425529/31250000000000000:ℚ) (6678762643600,6682634846742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (664662955422,672942137495), powerIntervalFromScaled (232871063/642436800:ℚ) (1083513689701,1094564986634)⟩,⟨powerIntervalFromScaled (96172458233086771/125000000000000000:ℚ) (6821999279392,6825746545142), powerIntervalFromScaled (3631268828135613/3906250000000000:ℚ) (8989930480387,8991305111760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (986223011309,996710084692), powerIntervalFromScaled (371798021/856582400:ℚ) (1607711284544,1621185388375)⟩,⟨powerIntervalFromScaled (89589703211324271/125000000000000000:ℚ) (6151683672233,6155976908268), powerIntervalFromScaled (28045275450438029/31250000000000000:ℚ) (8539933704103,8541869355391)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3166465456466,3183136299388), powerIntervalFromScaled (1344286727/2141456000:ℚ) (3606984148096,3623818235978)⟩,⟨powerIntervalFromScaled (126478396727238207/200000000000000000:ℚ) (5125021524415,5129943076309), powerIntervalFromScaled (722753503159916351/1000000000000000000:ℚ) (6227400731069,6231637344721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/642436800:ℚ) (1083513689701,1094564986634), powerIntervalFromScaled (2561581693/6424368000:ℚ) (1335009583381,1347341246939)⟩,⟨powerIntervalFromScaled (172007936508018207/200000000000000000:ℚ) (8025666340629,8028201372628), powerIntervalFromScaled (931048679836416351/1000000000000000000:ℚ) (9010305980123,9011654432022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/856582400:ℚ) (1607711284544,1621185388375), powerIntervalFromScaled (4089778231/8565824000:ℚ) (1980879422732,1995578124062)⟩,⟨powerIntervalFromScaled (159043198965558207/200000000000000000:ℚ) (7158731490472,7162168205016), powerIntervalFromScaled (878628920352116351/1000000000000000000:ℚ) (8279959219963,8282203597892)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (1344286727/2141456000:ℚ) (3606984148096,3623818235978), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4078844460265,4095580945171)⟩,⟨powerIntervalFromScaled (314404506660920491/500000000000000000:ℚ) (5082719819631,5087661297983), powerIntervalFromScaled (712831623528485881/1000000000000000000:ℚ) (6103090121382,6107418992964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/6424368000:ℚ) (1335009583381,1347341246939), powerIntervalFromScaled (232871063/535364000:ℚ) (1615255883624,1628758398196)⟩,⟨powerIntervalFromScaled (437745634009670491/500000000000000000:ℚ) (8236862713757,8239157148442), powerIntervalFromScaled (940029079999985881/1000000000000000000:ℚ) (9137360908765,9138544629238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/8565824000:ℚ) (1980879422732,1995578124062), powerIntervalFromScaled (1115394063/2141456000:ℚ) (2396707246261,2412391542385)⟩,⟨powerIntervalFromScaled (398563976800220491/500000000000000000:ℚ) (7183852635951,7187265258176), powerIntervalFromScaled (875442096064885881/1000000000000000000:ℚ) (8236187886663,8238483102594)⟩⟩]))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4078844460265,4095580945171), powerIntervalFromScaled (4498602307/6424368000:ℚ) (4582382621440,4598740220969)⟩,⟨powerIntervalFromScaled (612899971350631759/1000000000000000000:ℚ) (4896230953188,4901254195902), powerIntervalFromScaled (690961087187029659/1000000000000000000:ℚ) (5831878235166,5836395673965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1615255883624,1628758398196), powerIntervalFromScaled (3027323819/6424368000:ℚ) (1924732343629,1939269020266)⟩,⟨powerIntervalFromScaled (878847091420931759/1000000000000000000:ℚ) (8282958487599,8285199369874), powerIntervalFromScaled (937319944851129659/1000000000000000000:ℚ) (9098973086661,9100206847090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/2141456000:ℚ) (2396707246261,2412391542385), powerIntervalFromScaled (4833374273/8565824000:ℚ) (2855906610126,2872295969790)⟩,⟨powerIntervalFromScaled (785544396468531759/1000000000000000000:ℚ) (7032081836042,7035638078228), powerIntervalFromScaled (859174808587429659/1000000000000000000:ℚ) (8013896086064,8016444294284)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (4498602307/6424368000:ℚ) (4582382621440,4598740220969), powerIntervalFromScaled (157715779/214145600:ℚ) (5117920293586,5133598010910)⟩,⟨powerIntervalFromScaled (58499881850635459/100000000000000000:ℚ) (4574518105898,4579658202120), powerIntervalFromScaled (657582504791374121/1000000000000000000:ℚ) (5425517773879,5430283587251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/6424368000:ℚ) (1924732343629,1939269020266), powerIntervalFromScaled (1630097441/3212184000:ℚ) (2263887288383,2279295690772)⟩,⟨powerIntervalFromScaled (87042905052015459/100000000000000000:ℚ) (8167481083876,8169855425425), powerIntervalFromScaled (923347532572474121/1000000000000000000:ℚ) (8901796601915,8903283707462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/8565824000:ℚ) (2855906610126,2872295969790), powerIntervalFromScaled (2602586147/4282912000:ℚ) (3359142736326,3375917295717)⟩,⟨powerIntervalFromScaled (76076689002565459/100000000000000000:ℚ) (6710885999171,6714730562933), powerIntervalFromScaled (830230105922774121/1000000000000000000:ℚ) (7623134095287,7626105438427)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/214145600:ℚ) (5117920293586,5133598010910), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (307948985320812769/500000000000000000:ℚ) (4931206215538,4936214888893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/3212184000:ℚ) (2263887288383,2279295690772), powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215)⟩,⟨powerIntervalFromScaled (25332038993633677/31250000000000000:ℚ) (7361977672783,7365215875697), powerIntervalFromScaled (450650635580962769/500000000000000000:ℚ) (8593461610413,8595332275233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/4282912000:ℚ) (3359142736326,3375917295717), powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030)⟩,⟨powerIntervalFromScaled (10373572684605901/15625000000000000:ℚ) (5501823372939,5506545782609), powerIntervalFromScaled (395887863183812769/500000000000000000:ℚ) (7113599712059,7117079392048)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T25Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (2831478811/3212184000:ℚ) (7586059665837,7595635667408)⟩,⟨powerIntervalFromScaled (230079020787/625000000000:ℚ) (2327625248284,2332502503449), powerIntervalFromScaled (7987297605987849/15625000000000000:ℚ) (3757516256902,3762801205640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3032893531315,3049461213215), powerIntervalFromScaled (698613189/1070728000:ℚ) (3925375332409,3942172397718)⟩,⟨powerIntervalFromScaled (3667363801141/5000000000000:ℚ) (6362583957761,6366716205135), powerIntervalFromScaled (26141227429710073/31250000000000000:ℚ) (7707516528689,7710398881706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030), powerIntervalFromScaled (3346182189/4282912000:ℚ) (5824448992173,5838842250278)⟩,⟨powerIntervalFromScaled (2719028874861/5000000000000:ℚ) (4112328193941,4117578660112), powerIntervalFromScaled (21555926876860073/31250000000000000:ℚ) (5817461337893,5821988301084)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (2831478811/3212184000:ℚ) (7586059665837,7595635667408), powerIntervalFromScaled (510724979/535364000:ℚ) (9019616613098,9023867264983)⟩,⟨powerIntervalFromScaled (237172506566325879/1000000000000000000:ℚ) (1225735067353,1229435066750), powerIntervalFromScaled (424000039968768241/1000000000000000000:ℚ) (2860439871429,2865585291284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (698613189/1070728000:ℚ) (3925375332409,3942172397718), powerIntervalFromScaled (232871063/321218400:ℚ) (4944132411434,4960060139063)⟩,⟨powerIntervalFromScaled (643553219158325879/1000000000000000000:ℚ) (5257498733303,5262354657719), powerIntervalFromScaled (790068473311568241/1000000000000000000:ℚ) (7091236156714,7094736974765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3346182189/4282912000:ℚ) (5824448992173,5838842250278), powerIntervalFromScaled (371798021/428291200:ℚ) (7336074796005,7346459206261)⟩,⟨powerIntervalFromScaled (404913312438525879/1000000000000000000:ℚ) (2674563457289,2679633031998), powerIntervalFromScaled (600161107335168241/1000000000000000000:ℚ) (4748493543444,4753574340452)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB8T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9019616613098,9023867264983), powerIntervalFromScaled (3297220937/3212184000:ℚ) (10586145113075,10588911517086)⟩,⟨powerIntervalFromScaled (122958809953314119/1000000000000000000:ℚ) (470130261433,472198701826), powerIntervalFromScaled (71728906291241793/200000000000000000:ℚ) (2240689825712,2245507649378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/321218400:ℚ) (4944132411434,4960060139063), powerIntervalFromScaled (2561581693/3212184000:ℚ) (6091721972237,6105524746599)⟩,⟨powerIntervalFromScaled (571297487002014119/1000000000000000000:ℚ) (4419073906508,4424258960548), powerIntervalFromScaled (153238590324521793/200000000000000000:ℚ) (6780820673901,6784604303400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/428291200:ℚ) (7336074796005,7346459206261), powerIntervalFromScaled (4089778231/4282912000:ℚ) (9038861483855,9043033194388)⟩,⟨powerIntervalFromScaled (277546642223114119/1000000000000000000:ℚ) (1541649010752,1545793555805), powerIntervalFromScaled (105399742633101793/200000000000000000:ℚ) (3928251262524,3933525357292)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (3297220937/3212184000:ℚ) (10586145113075,10588911517086), powerIntervalFromScaled (2275770979/2141456000:ℚ) (11418111793063,11425059876494)⟩,⟨powerIntervalFromScaled (912522631294399/7812500000000000:ℚ) (436194356231,438160623657), powerIntervalFromScaled (51015864376572551/200000000000000000:ℚ) (1363037922543,1366943965512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/3212184000:ℚ) (6091721972237,6105524746599), powerIntervalFromScaled (5356034449/6424368000:ℚ) (6714572441838,6726795642284)⟩,⟨powerIntervalFromScaled (9166083128541923/15625000000000000:ℚ) (4593128674840,4598262875086), powerIntervalFromScaled (140904327193332551/200000000000000000:ℚ) (5999583389015,6003986309815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/4282912000:ℚ) (9038861483855,9043033194388), powerIntervalFromScaled (8551354483/8565824000:ℚ) (9963043372906,9963211813846)⟩,⟨powerIntervalFromScaled (2054591430238149/7812500000000000:ℚ) (1425117858382,1429110403519), powerIntervalFromScaled (81961536960972551/200000000000000000:ℚ) (2721852250390,2726942831487)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (2275770979/2141456000:ℚ) (11418111793063,11425059876494), powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974)⟩,⟨powerIntervalFromScaled (41288860454034299/500000000000000000:ℚ) (263033466333,264411133738), powerIntervalFromScaled (29341582020700729/125000000000000000:ℚ) (1207384974433,1211055812481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5356034449/6424368000:ℚ) (6714572441838,6726795642284), powerIntervalFromScaled (232871063/267682000:ℚ) (7370501215531,7380776569419)⟩,⟨powerIntervalFromScaled (287042430331784299/500000000000000000:ℚ) (4450560093121,4455736665823), powerIntervalFromScaled (88135823911013229/125000000000000000:ℚ) (6006602649293,6011000628977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8551354483/8565824000:ℚ) (9963043372906,9963211813846), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10931838013561,10936306656380)⟩,⟨powerIntervalFromScaled (109265925983734299/500000000000000000:ℚ) (1087776968292,1091247611528), powerIntervalFromScaled (47529937272663229/125000000000000000:ℚ) (2440185988620,2445133285798)⟩⟩]))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB8T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB8T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12284249498171,12295847966974), powerIntervalFromScaled (429003239/377904000:ℚ) (13184765181242,13201497271885)⟩,⟨powerIntervalFromScaled (54675149279097241/1000000000000000000:ℚ) (144143331116,145023495596), powerIntervalFromScaled (220969329290404339/1000000000000000000:ℚ) (1105520648778,1109022137958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7370501215531,7380776569419), powerIntervalFromScaled (232871063/256974720:ℚ) (8059776925697,8067719135600)⟩,⟨powerIntervalFromScaled (568052962907597241/1000000000000000000:ℚ) (4382512412799,4387706911037), powerIntervalFromScaled (712344157554404339/1000000000000000000:ℚ) (6097003032725,6101336329170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10931838013561,10936306656380), powerIntervalFromScaled (371798021/342632960:ℚ) (11949284455338,11959049929427)⟩,⟨powerIntervalFromScaled (178919883524897241/1000000000000000000:ℚ) (812533833675,815467822765), powerIntervalFromScaled (356210477751404339/1000000000000000000:ℚ) (2218541498702,2223343413783)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (429003239/377904000:ℚ) (13184765181242,13201497271885), powerIntervalFromScaled (1254321021/1070728000:ℚ) (14119860269561,14142223432239)⟩,⟨powerIntervalFromScaled (3332627952276689/100000000000000000:ℚ) (70010973031,70511551730), powerIntervalFromScaled (106991671172191463/500000000000000000:ℚ) (1054908553923,1058320952968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/256974720:ℚ) (8059776925697,8067719135600), powerIntervalFromScaled (3027323819/3212184000:ℚ) (8782659281486,8787866489245)⟩,⟨powerIntervalFromScaled (56876197382216689/100000000000000000:ℚ) (4390493869332,4395686343114), powerIntervalFromScaled (363241083949441463/500000000000000000:ℚ) (6274320262744,6278521125328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/342632960:ℚ) (11949284455338,11959049929427), powerIntervalFromScaled (4833374273/4282912000:ℚ) (13015911271893,13031658546971)⟩,⟨powerIntervalFromScaled (14438276804956689/100000000000000000:ℚ) (594253779455,596667557573), powerIntervalFromScaled (168765707467391463/500000000000000000:ℚ) (2050900386536,2055571350726)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (1254321021/1070728000:ℚ) (14119860269561,14142223432239), powerIntervalFromScaled (3056944663/2569747200:ℚ) (14600436604458,14625806206207)⟩,⟨powerIntervalFromScaled (67981270569302667/1000000000000000000:ℚ) (198056011250,199174481900), powerIntervalFromScaled (165899151091740119/1000000000000000000:ℚ) (727737097120,730480491639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3027323819/3212184000:ℚ) (8782659281486,8787866489245), powerIntervalFromScaled (12342166339/12848736000:ℚ) (9156781828731,9160465782851)⟩,⟨powerIntervalFromScaled (614515312904902667/1000000000000000000:ℚ) (4915066125947,4920081567044), powerIntervalFromScaled (699619249899240119/1000000000000000000:ℚ) (5938782442089,5943227668325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4833374273/4282912000:ℚ) (13015911271893,13031658546971), powerIntervalFromScaled (19705295113/17131648000:ℚ) (13567776659412,13586779397519)⟩,⟨powerIntervalFromScaled (171883951438102667/1000000000000000000:ℚ) (766347680141,769179528057), powerIntervalFromScaled (276294050858540119/1000000000000000000:ℚ) (1531510377166,1535642214994)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (3056944663/2569747200:ℚ) (14600436604458,14625806206207), powerIntervalFromScaled (7758797189/6424368000:ℚ) (15089730982060,15118236580302)⟩,⟨powerIntervalFromScaled (64169225405839131/1000000000000000000:ℚ) (182066061405,183116365892), powerIntervalFromScaled (165892798363225999/1000000000000000000:ℚ) (727696447409,730439747277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12342166339/12848736000:ℚ) (9156781828731,9160465782851), powerIntervalFromScaled (2095839567/2141456000:ℚ) (9539399705333,9541453926222)⟩,⟨powerIntervalFromScaled (621847490813839131/1000000000000000000:ℚ) (5000845843139,5005824449484), powerIntervalFromScaled (710258275935925999/1000000000000000000:ℚ) (6070977783244,6075329899672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19705295113/17131648000:ℚ) (13567776659412,13586779397519), powerIntervalFromScaled (10038546567/8565824000:ℚ) (14132066965350,14154505568151)⟩,⟨powerIntervalFromScaled (160542326620939131/1000000000000000000:ℚ) (693715008394,696378021885), powerIntervalFromScaled (269158792867825999/1000000000000000000:ℚ) (1474159970183,1478218092243)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (7758797189/6424368000:ℚ) (15089730982060,15118236580302), powerIntervalFromScaled (5250155147/4282912000:ℚ) (15587767163473,15619540010335)⟩,⟨powerIntervalFromScaled (15529763534444749/250000000000000000:ℚ) (173643385446,174656979733), powerIntervalFromScaled (41915673051445233/250000000000000000:ℚ) (739049168086,741818776111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2095839567/2141456000:ℚ) (9539399705333,9541453926222), powerIntervalFromScaled (2561581693/2569747200:ℚ) (9930543137568,9930859193236)⟩,⟨powerIntervalFromScaled (157746783961919749/250000000000000000:ℚ) (5108422299418,5113351730440), powerIntervalFromScaled (180673954969620233/250000000000000000:ℚ) (6226675745699,6230912907796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10038546567/8565824000:ℚ) (14132066965350,14154505568151), powerIntervalFromScaled (4089778231/3426329600:ℚ) (14708824066800,14734881908437)⟩,⟨powerIntervalFromScaled (37646216081894749/250000000000000000:ℚ) (631854075130,634364692913), powerIntervalFromScaled (65857273469195233/250000000000000000:ℚ) (1428608267605,1432605559199)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (5250155147/4282912000:ℚ) (15587767163473,15619540010335), powerIntervalFromScaled (1997917063/1606092000:ℚ) (16094568619161,16129741644519)⟩,⟨powerIntervalFromScaled (61851768218457893/1000000000000000000:ℚ) (172554578269,173563384578), powerIntervalFromScaled (85613867585089943/500000000000000000:ℚ) (762083579735,764905799131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2561581693/2569747200:ℚ) (9930543137568,9930859193236), powerIntervalFromScaled (1630097441/1606092000:ℚ) (10328709431589,10330241901621)⟩,⟨powerIntervalFromScaled (641801742508257893/1000000000000000000:ℚ) (5236639498283,5241506077009), powerIntervalFromScaled (368475068880339943/500000000000000000:ℚ) (6406633722219,6410731067098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4089778231/3426329600:ℚ) (14708824066800,14734881908437), powerIntervalFromScaled (2602586147/2141456000:ℚ) (15298089209628,15327952600104)⟩,⟨powerIntervalFromScaled (142030672659957893/1000000000000000000:ℚ) (580185156448,582561831462), powerIntervalFromScaled (129561022418739943/500000000000000000:ℚ) (1394664241582,1398614849339)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (1997917063/1606092000:ℚ) (16094568619161,16129741644519), powerIntervalFromScaled (16216207567/12848736000:ℚ) (16610158536726,16648866331660)⟩,⟨powerIntervalFromScaled (63387557672498609/1000000000000000000:ℚ) (178839965627,179876277039), powerIntervalFromScaled (88303056429282923/500000000000000000:ℚ) (797251815526,800152437378)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1606092000:ℚ) (10328709431589,10330241901621), powerIntervalFromScaled (4424550197/4282912000:ℚ) (10735032076809,10738525338284)⟩,⟨powerIntervalFromScaled (654421657010098609/1000000000000000000:ℚ) (5387517592349,5392304447630), powerIntervalFromScaled (376596015807882923/500000000000000000:ℚ) (6613638445582,6617566001131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2141456000:ℚ) (15298089209628,15327952600104), powerIntervalFromScaled (21192487197/17131648000:ℚ) (15899903029219,15933761178856)⟩,⟨powerIntervalFromScaled (134898072952898609/1000000000000000000:ℚ) (538177841587,540440759175), powerIntervalFromScaled (128127026905932923/500000000000000000:ℚ) (1372204351921,1376123418871)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (16216207567/12848736000:ℚ) (16610158536726,16648866331660), powerIntervalFromScaled (548302621/428291200:ℚ) (17134559828361,17176938629003)⟩,⟨powerIntervalFromScaled (66745856244764469/1000000000000000000:ℚ) (192827692618,193924087098), powerIntervalFromScaled (11488459302564317/62500000000000000:ℚ) (845166391929,848170256988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4424550197/4282912000:ℚ) (10735032076809,10738525338284), powerIntervalFromScaled (6753260827/6424368000:ℚ) (11149854165539,11155422366948)⟩,⟨powerIntervalFromScaled (668897482450264469/1000000000000000000:ℚ) (5562234166683,5566921135623), powerIntervalFromScaled (48207999677045567/62500000000000000:ℚ) (6847214102986,6850938926019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21192487197/17131648000:ℚ) (15899903029219,15933761178856), powerIntervalFromScaled (10782142609/8565824000:ℚ) (16514305570170,16552350555111)⟩,⟨powerIntervalFromScaled (129204663633964469/1000000000000000000:ℚ) (505367878722,507538677863), powerIntervalFromScaled (15927556224483067/62500000000000000:ℚ) (1361179874075,1365083266278)⟩⟩])

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (548302621/428291200:ℚ) (17134559828361,17176938629003), powerIntervalFromScaled (1948884019/1511616000:ℚ) (17400071825976,17444337727776)⟩,⟨powerIntervalFromScaled (49454953586960141/500000000000000000:ℚ) (342247762342,343910297471), powerIntervalFromScaled (80890748495902067/500000000000000000:ℚ) (701539574885,704221283279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6753260827/6424368000:ℚ) (11149854165539,11155422366948), powerIntervalFromScaled (9081971457/8565824000:ℚ) (11360460844230,11367109903643)⟩,⟨powerIntervalFromScaled (353316344793610141/500000000000000000:ℚ) (6025825263736,6030209651702), powerIntervalFromScaled (380126031637002067/500000000000000000:ℚ) (6704262422472,6708112703341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10782142609/8565824000:ℚ) (16514305570170,16552350555111), powerIntervalFromScaled (43500368457/34263296000:ℚ) (16826239968180,16866451285702)⟩,⟨powerIntervalFromScaled (78349275690660141/500000000000000000:ℚ) (669620490427,672225131681), powerIntervalFromScaled (111903461405452067/500000000000000000:ℚ) (1126290337355,1129827413015)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (1948884019/1511616000:ℚ) (17400071825976,17444337727776), powerIntervalFromScaled (16681949693/12848736000:ℚ) (17667795138011,17713982809768)⟩,⟨powerIntervalFromScaled (25607679716396873/250000000000000000:ℚ) (360163028219,361886076388), powerIntervalFromScaled (4158028841328941/25000000000000000:ℚ) (730438996997,733188675498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9081971457/8565824000:ℚ) (11360460844230,11367109903643), powerIntervalFromScaled (13739392717/12848736000:ℚ) (11573202348198,11580961498878)⟩,⟨powerIntervalFromScaled (178933212488646873/250000000000000000:ℚ) (6139357819985,6143660147356), powerIntervalFromScaled (19257056295693941/25000000000000000:ℚ) (6833676701545,6837413590276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43500368457/34263296000:ℚ) (16826239968180,16866451285702), powerIntervalFromScaled (21936083239/17131648000:ℚ) (17141336305032,17183763033718)⟩,⟨powerIntervalFromScaled (38863174117646873/250000000000000000:ℚ) (661868592803,664454190813), powerIntervalFromScaled (5592608485818941/25000000000000000:ℚ) (1125537365397,1129073160612)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (16681949693/12848736000:ℚ) (17667795138011,17713982809768), powerIntervalFromScaled (11198923483/8565824000:ℚ) (17937732554171,17985876865939)⟩,⟨powerIntervalFromScaled (53209436891632871/500000000000000000:ℚ) (380800002235,382591168632), powerIntervalFromScaled (171326565294709929/1000000000000000000:ℚ) (762725300280,765548970899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13739392717/12848736000:ℚ) (11573202348198,11580961498878), powerIntervalFromScaled (1630097441/1511616000:ℚ) (11788081950373,11796980654870)⟩,⟨powerIntervalFromScaled (362654247445082871/500000000000000000:ℚ) (6259539444822,6263751624375), powerIntervalFromScaled (780785844276009929/1000000000000000000:ℚ) (6970030066932,6973643680712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21936083239/17131648000:ℚ) (17141336305032,17183763033718), powerIntervalFromScaled (2602586147/2015488000:ℚ) (17459599428336,17504290995724)⟩,⟨powerIntervalFromScaled (77288730402382871/500000000000000000:ℚ) (656439748439,659011932275), powerIntervalFromScaled (223972448592609929/1000000000000000000:ℚ) (1127505646512,1131044787303)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (11198923483/8565824000:ℚ) (17937732554171,17985876865939), powerIntervalFromScaled (4228705189/3212184000:ℚ) (18209886848241,18260022870389)⟩,⟨powerIntervalFromScaled (110876537500737117/1000000000000000000:ℚ) (404289728782,406156472902), powerIntervalFromScaled (176799725480606819/1000000000000000000:ℚ) (798527088756,801430511091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1630097441/1511616000:ℚ) (11788081950373,11796980654870), powerIntervalFromScaled (232871063/214145600:ℚ) (12005102901016,12015170849872)⟩,⟨powerIntervalFromScaled (735361739552437117/1000000000000000000:ℚ) (6386500792588,6390614143739), powerIntervalFromScaled (791764785860406819/1000000000000000000:ℚ) (7113456330286,7116936146121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2602586147/2015488000:ℚ) (17459599428336,17504290995724), powerIntervalFromScaled (1115394063/856582400:ℚ) (17781034152131,17828040332734)⟩,⟨powerIntervalFromScaled (154074791266237117/1000000000000000000:ℚ) (653328192113,655892658478), powerIntervalFromScaled (224613038064106819/1000000000000000000:ℚ) (1132212809150,1135759930895)⟩⟩]))

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (4228705189/3212184000:ℚ) (18209886848241,18260022870389), powerIntervalFromScaled (1362500503/1027898880:ℚ) (18484260778285,18536423780564)⟩,⟨powerIntervalFromScaled (28951460145217689/250000000000000000:ℚ) (430773545172,432723146979), powerIntervalFromScaled (182742595731271729/1000000000000000000:ℚ) (837981031958,840969669186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/214145600:ℚ) (12005102901016,12015170849872), powerIntervalFromScaled (28177398623/25697472000:ℚ) (12224268428071,12235535538546)⟩,⟨powerIntervalFromScaled (186473666195667689/250000000000000000:ℚ) (6520376666159,6524381885191), powerIntervalFromScaled (803220990453771729/1000000000000000000:ℚ) (7264093108756,7267427934761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/856582400:ℚ) (17781034152131,17828040332734), powerIntervalFromScaled (44987560541/34263296000:ℚ) (18105645257397,18155016170754)⟩,⟨powerIntervalFromScaled (38486650390467689/250000000000000000:ℚ) (652535434011,655097930724), powerIntervalFromScaled (225627865342271729/1000000000000000000:ℚ) (1139682546058,1143242274947)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (1362500503/1027898880:ℚ) (18484260778285,18536423780564), powerIntervalFromScaled (5715897273/4282912000:ℚ) (18760857086844,18815082537468)⟩,⟨powerIntervalFromScaled (60604439877029737/500000000000000000:ℚ) (460402200101,462441723939), powerIntervalFromScaled (189157106588343459/1000000000000000000:ℚ) (881231349341,884310333313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28177398623/25697472000:ℚ) (12224268428071,12235535538546), powerIntervalFromScaled (14205134843/12848736000:ℚ) (12445581737496,12458078152309)⟩,⟨powerIntervalFromScaled (378454659134979737/500000000000000000:ℚ) (6661305937760,6665193068000), powerIntervalFromScaled (815156341609743459/1000000000000000000:ℚ) (7422081746761,7425259693452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44987560541/34263296000:ℚ) (18105645257397,18155016170754), powerIntervalFromScaled (22679679281/17131648000:ℚ) (18433437492554,18485223601301)⟩,⟨powerIntervalFromScaled (77097386685379737/500000000000000000:ℚ) (654070466479,656636775812), powerIntervalFromScaled (227018658677143459/1000000000000000000:ℚ) (1149944670456,1153521604644)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (5715897273/4282912000:ℚ) (18760857086844,18815082537468), powerIntervalFromScaled (34528254701/25697472000:ℚ) (19039678501123,19096002065863)⟩,⟨powerIntervalFromScaled (127087719035946203/1000000000000000000:ℚ) (493334998824,495471255401), powerIntervalFromScaled (196045158627501923/1000000000000000000:ℚ) (928429300937,931603396487)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14205134843/12848736000:ℚ) (12445581737496,12458078152309), powerIntervalFromScaled (9547713583/8565824000:ℚ) (12669046013598,12682802099686)⟩,⟨powerIntervalFromScaled (768407715653646203/1000000000000000000:ℚ) (6809431465871,6813189867836), powerIntervalFromScaled (827572693562301923/1000000000000000000:ℚ) (7587567235101,7590575686697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22679679281/17131648000:ℚ) (18433437492554,18485223601301), powerIntervalFromScaled (45731156583/34263296000:ℚ) (18764415573949,18818667681924)⟩,⟨powerIntervalFromScaled (154821157429846203/1000000000000000000:ℚ) (657949918326,660525840118), powerIntervalFromScaled (228787118056501923/1000000000000000000:ℚ) (1163035141505,1166633831925)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (34528254701/25697472000:ℚ) (19039678501123,19096002065863), powerIntervalFromScaled (8690281441/6424368000:ℚ) (19320727733187,19379185274466)⟩,⟨powerIntervalFromScaled (66722195395491503/500000000000000000:ℚ) (529738990469,531978497229), powerIntervalFromScaled (20340862342187337/100000000000000000:ℚ) (979732691118,983006259729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9547713583/8565824000:ℚ) (12669046013598,12682802099686), powerIntervalFromScaled (7219002953/6424368000:ℚ) (12894664419349,12909710766643)⟩,⟨powerIntervalFromScaled (390195920786641503/500000000000000000:ℚ) (6964900008929,6968518330467), powerIntervalFromScaled (84047187217437337/100000000000000000:ℚ) (7760698127873,7763523713637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45731156583/34263296000:ℚ) (18764415573949,18818667681924), powerIntervalFromScaled (11525738651/8565824000:ℚ) (19098584186337,19155353436700)⟩,⟨powerIntervalFromScaled (77913787283791503/500000000000000000:ℚ) (664198154651,666789489108), powerIntervalFromScaled (23093491613927337/100000000000000000:ℚ) (1178996059630,1182620990452)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634)⟩ ![
    ⟨⟨powerIntervalFromScaled (8690281441/6424368000:ℚ) (19320727733187,19379185274466), powerIntervalFromScaled (11664665609/8565824000:ℚ) (19604007480142,19664635056149)⟩,⟨powerIntervalFromScaled (70140448371851791/500000000000000000:ℚ) (569788207922,572137148156), powerIntervalFromScaled (105624672229093773/500000000000000000:ℚ) (1035305390888,1038682353860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7219002953/6424368000:ℚ) (12894664419349,12909710766643), powerIntervalFromScaled (232871063/205579776:ℚ) (13122440096706,13138807516922)⟩,⟨powerIntervalFromScaled (396431825333201791/500000000000000000:ℚ) (7127862136395,7131328282828), powerIntervalFromScaled (426927837920993773/500000000000000000:ℚ) (7941626457719,7944255023342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11525738651/8565824000:ℚ) (19098584186337,19155353436700), powerIntervalFromScaled (371798021/274106368:ℚ) (19435947983341,19495285856730)⟩,⟨powerIntervalFromScaled (78607908342801791/500000000000000000:ℚ) (672847321419,675459851514), powerIntervalFromScaled (116731849571593773/500000000000000000:ℚ) (1197875632794,1201531201511)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9001983149217,9006305968634), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (11664665609/8565824000:ℚ) (19604007480142,19664635056149), powerIntervalFromScaled (3522686789/2569747200:ℚ) (19889520424320,19952354288129)⟩,⟨powerIntervalFromScaled (147599208941151873/1000000000000000000:ℚ) (613662966508,616127147525), powerIntervalFromScaled (54892284502670121/250000000000000000:ℚ) (1095316882727,1098800683967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/205579776:ℚ) (13122440096706,13138807516922), powerIntervalFromScaled (4890292323/4282912000:ℚ) (13352376166916,13370095692364)⟩,⟨powerIntervalFromScaled (805825068517651873/1000000000000000000:ℚ) (7298472137742,7301773242046), powerIntervalFromScaled (216931469088570121/250000000000000000:ℚ) (8130507649828,8132924228885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/274106368:ℚ) (19435947983341,19495285856730), powerIntervalFromScaled (23423275323/17131648000:ℚ) (19776511587912,19838469900618)⟩,⟨powerIntervalFromScaled (158987647692251873/1000000000000000000:ℚ) (683937335491,686576808882), powerIntervalFromScaled (59093771922695121/250000000000000000:ℚ) (1219728115251,1223418612391)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358)⟩ ![
    ⟨⟨powerIntervalFromScaled (3522686789/2569747200:ℚ) (19889520424320,19952354288129), powerIntervalFromScaled (35459738953/25697472000:ℚ) (20177269233453,20242345832154)⟩,⟨powerIntervalFromScaled (155401270670828609/1000000000000000000:ℚ) (661549224185,664134034844), powerIntervalFromScaled (114184896986549151/500000000000000000:ℚ) (1159941830742,1163535399322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4890292323/4282912000:ℚ) (13352376166916,13370095692364), powerIntervalFromScaled (29574625001/25697472000:ℚ) (13584475730818,13603578613222)⟩,⟨powerIntervalFromScaled (819277992564028609/1000000000000000000:ℚ) (7476887929934,7480010322965), powerIntervalFromScaled (441042109856749151/500000000000000000:ℚ) (8327500435127,8329689220617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23423275323/17131648000:ℚ) (19776511587912,19838469900618), powerIntervalFromScaled (47218348667/34263296000:ℚ) (20120279592773,20184910494937)⟩,⟨powerIntervalFromScaled (161144804392528609/1000000000000000000:ℚ) (697515822138,700187932529), powerIntervalFromScaled (119835338806949151/500000000000000000:ℚ) (1244613720704,1248343309142)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9660990616259,9662512183358), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (35459738953/25697472000:ℚ) (20177269233453,20242345832154), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (163688997335911171/1000000000000000000:ℚ) (713638003288,716348371169), powerIntervalFromScaled (118826538327462769/500000000000000000:ℚ) (1229359677833,1233065390422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29574625001/25697472000:ℚ) (13584475730818,13603578613222), powerIntervalFromScaled (232871063/200761500:ℚ) (13818741869133,13839259578475)⟩,⟨powerIntervalFromScaled (833224292957411171/1000000000000000000:ℚ) (7663270963857,7666200144636), powerIntervalFromScaled (448466213459212769/500000000000000000:ℚ) (8532766763082,8534711079057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47218348667/34263296000:ℚ) (20120279592773,20184910494937), powerIntervalFromScaled (371798021/267682000:ℚ) (20467256560852,20534612534690)⟩,⟨powerIntervalFromScaled (163688997335911171/1000000000000000000:ℚ) (713638003288,716348371169), powerIntervalFromScaled (121676020361462769/500000000000000000:ℚ) (1272598512113,1276371205999)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T25Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T25Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T25Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T25Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T25Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T25Pack4Fast.wy smallRowParametersB8T25Pack4Fast.wz smallRowParametersB8T25Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(409375663/642436800:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8170125273129/8000000000000:ℚ)):ℝ)*|u|^p+(((2467901273129/8000000000000:ℚ)):ℝ)*|v|^p+(((69161/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6745951273129/8000000000000:ℚ)):ℝ)*|u|^p+(((6469063273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-60313/250000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7907511273129/8000000000000:ℚ)):ℝ)*|u|^p+(((6828535273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-445097/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(232871063/401523000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(649651937/803046000:ℚ),(232871063/401523000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((8149157273129/8000000000000:ℚ)):ℝ)*|u|^p+(((7847989273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-617047/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB8T22Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB8T23Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB8T24Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket3.smallRow310TriangleB8T25Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
