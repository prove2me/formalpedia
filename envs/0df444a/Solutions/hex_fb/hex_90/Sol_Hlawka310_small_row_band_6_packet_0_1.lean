-- Prove2me | solution 1 for Hlawka310.small_row_band_6_packet_0_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T14:10:49.327551+00:00
-- url     : https://prove2.me/submissions/32cc6c40-e200-429f-9584-a200989fee35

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

def smallRowParametersB6T0Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(4497934273129/8000000000000:ℚ),(4162838273129/8000000000000:ℚ),(307457/1000000:ℚ)⟩

private def firstLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (20157456407,20742336930), powerIntervalFromScaled (649651937/3212184000:ℚ) (311716866023,316738968460)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (105142907336139511/200000000000000000:ℚ) (3903620338555,3908979056510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (473377589277,480079020097)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104728060597539511/200000000000000000:ℚ) (3881108472854,3886469067272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (519/2000:ℚ) (535399641363,542671110643)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104728060597539511/200000000000000000:ℚ) (3881108472854,3886469067272)⟩⟩]

private theorem firstLLLChecked : firstLLL.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def firstLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (311716866023,316738968460), powerIntervalFromScaled (1066432811/3212184000:ℚ) (913816072648,923947854941)⟩,⟨powerIntervalFromScaled (85901054564112221/200000000000000000:ℚ) (2904333665529,2909575021256), powerIntervalFromScaled (13796830842611139/20000000000000000:ℚ) (5808931596623,5813534925248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (473377589277,480079020097), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1141105308621,1152576729316)⟩,⟨powerIntervalFromScaled (81328477076612221/200000000000000000:ℚ) (2680973814668,2686125534216), powerIntervalFromScaled (13473509396103139/20000000000000000:ℚ) (5610864455706,5615594920954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/2000:ℚ) (535399641363,542671110643), powerIntervalFromScaled (1557/4000:ℚ) (1290613216240,1302848213763)⟩,⟨powerIntervalFromScaled (78323047387672221/200000000000000000:ℚ) (2537281460849,2542361294056), powerIntervalFromScaled (13349465291931139/20000000000000000:ℚ) (5535454194867,5540230405657)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/3212184000:ℚ) (913816072648,923947854941), powerIntervalFromScaled (79676453/200761500:ℚ) (1346075890621,1358573221701)⟩,⟨powerIntervalFromScaled (58324001211834209/100000000000000000:ℚ) (4544051944720,4549281857485), powerIntervalFromScaled (712747807414259183/1000000000000000000:ℚ) (6093273244056,6097676931073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1141105308621,1152576729316), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1594410916818,1607958783879)⟩,⟨powerIntervalFromScaled (55830145590054209/100000000000000000:ℚ) (4262637209339,4267941122116), powerIntervalFromScaled (690018883816959183/1000000000000000000:ℚ) (5811116422979,5815718293683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/4000:ℚ) (1290613216240,1302848213763), powerIntervalFromScaled (3633/8000:ℚ) (1803311040460,1817602399994)⟩,⟨powerIntervalFromScaled (53733709428904209/100000000000000000:ℚ) (4030520108069,4035864738156), powerIntervalFromScaled (675068093055059183/1000000000000000000:ℚ) (5627841172666,5632561135046)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/200761500:ℚ) (1346075890621,1358573221701), powerIntervalFromScaled (2758036933/6424368000:ℚ) (1596284064384,1609839137313)⟩,⟨powerIntervalFromScaled (320639241714128563/500000000000000000:ℚ) (5220551956568,5225502772207), powerIntervalFromScaled (28290606454083971/40000000000000000:ℚ) (6024824854537,6029278402540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1594410916818,1607958783879), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1851912461310,1866360244608)⟩,⟨powerIntervalFromScaled (307813186349378563/500000000000000000:ℚ) (4917890904540,4922983449883), powerIntervalFromScaled (27297266349295971/40000000000000000:ℚ) (5717875644250,5722538663466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/8000:ℚ) (1803311040460,1817602399994), powerIntervalFromScaled (1557/3200:ℚ) (2094550502771,2109693913714)⟩,⟨powerIntervalFromScaled (295646502894078563/500000000000000000:ℚ) (4636132752038,4641332854939), powerIntervalFromScaled (26461665854727971/40000000000000000:ℚ) (5463636713167,5468455098328)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/6424368000:ℚ) (1596284064384,1609839137313), powerIntervalFromScaled (296642737/642436800:ℚ) (1869627904179,1884131230000)⟩,⟨powerIntervalFromScaled (651646039202647921/1000000000000000000:ℚ) (5344487838795,5349373149584), powerIntervalFromScaled (143495368556115673/200000000000000000:ℚ) (6152509332661,6156868964453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1851912461310,1866360244608), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2130309893116,2145544457648)⟩,⟨powerIntervalFromScaled (625504716437847921/1000000000000000000:ℚ) (5033764554248,5038805957987), powerIntervalFromScaled (138382800617595673/200000000000000000:ℚ) (5834480270454,5839066475849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/3200:ℚ) (2094550502771,2109693913714), powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494)⟩,⟨powerIntervalFromScaled (597531381353247921/1000000000000000000:ℚ) (4707865146733,4713040176973), powerIntervalFromScaled (133530039788375673/200000000000000000:ℚ) (5537600994480,5542375923583)⟩⟩])))

private theorem firstLLRChecked : firstLLR.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def firstLL : SmallRowFastTree := .split firstLLL firstLLR

private theorem firstLLChecked : firstLL.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split firstLLLChecked firstLLRChecked

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1869627904179,1884131230000), powerIntervalFromScaled (3174817807/6424368000:ℚ) (2166395885605,2181719625058)⟩,⟨powerIntervalFromScaled (657190331935388151/1000000000000000000:ℚ) (5411141960879,5415990303863), powerIntervalFromScaled (361444938993795103/500000000000000000:ℚ) (6220535398704,6224843413209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2130309893116,2145544457648), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2429833868654,2445727267712)⟩,⟨powerIntervalFromScaled (630789567669988151/1000000000000000000:ℚ) (5096105829422,5101118103995), powerIntervalFromScaled (348410839546945103/500000000000000000:ℚ) (5895121897038,5899666807740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494), powerIntervalFromScaled (8823/16000:ℚ) (2748191319820,2764598070605)⟩,⟨powerIntervalFromScaled (598902487380688151/1000000000000000000:ℚ) (4723677561290,4728846849428), powerIntervalFromScaled (334455152359545103/500000000000000000:ℚ) (5552897866941,5557663628386)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (3174817807/6424368000:ℚ) (2166395885605,2181719625058), powerIntervalFromScaled (845802061/1606092000:ℚ) (2486860102419,2502858928420)⟩,⟨powerIntervalFromScaled (164477496135150783/250000000000000000:ℚ) (5419812858249,5424656303890), powerIntervalFromScaled (90437818892221823/125000000000000000:ℚ) (6228249813452,6232551905699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2429833868654,2445727267712), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2750703359974,2767113457056)⟩,⟨powerIntervalFromScaled (157871132919250783/250000000000000000:ℚ) (5104321827010,5109330179430), powerIntervalFromScaled (87144844104109323/125000000000000000:ℚ) (5899294220874,5903836256846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8823/16000:ℚ) (2748191319820,2764598070605), powerIntervalFromScaled (4671/8000:ℚ) (3111101213462,3127886181552)⟩,⟨powerIntervalFromScaled (148851814806850783/250000000000000000:ℚ) (4683401659571,4688585420813), powerIntervalFromScaled (83165375964534323/125000000000000000:ℚ) (5509385523559,5514177200952)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (845802061/1606092000:ℚ) (2486860102419,2502858928420), powerIntervalFromScaled (3591598681/6424368000:ℚ) (2831278188385,2847790056684)⟩,⟨powerIntervalFromScaled (653806289871609201/1000000000000000000:ℚ) (5370427527228,5375298594492), powerIntervalFromScaled (719316332017164319/1000000000000000000:ℚ) (6175599789504,6179942022831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2750703359974,2767113457056), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3093126885791,3109897917017)⟩,⟨powerIntervalFromScaled (627595503838309201/1000000000000000000:ℚ) (5058398910411,5063428937386), powerIntervalFromScaled (692932006261664319/1000000000000000000:ℚ) (5847042894552,5851620620386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4671/8000:ℚ) (3111101213462,3127886181552), powerIntervalFromScaled (9861/16000:ℚ) (3498389156679,3515362442357)⟩,⟨powerIntervalFromScaled (587049051304309201/1000000000000000000:ℚ) (4587532996422,4592749168457), powerIntervalFromScaled (656892220912864319/1000000000000000000:ℚ) (5407551389877,5412401754897)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (3591598681/6424368000:ℚ) (2831278188385,2847790056684), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3199894911145,3216741753835)⟩,⟨powerIntervalFromScaled (322441611891849379/500000000000000000:ℚ) (5263539362973,5268467938780), powerIntervalFromScaled (142067178619811719/200000000000000000:ℚ) (6063131426502,6067557209038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3093126885791,3109897917017), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3457303552712,3474266638343)⟩,⟨powerIntervalFromScaled (309565367666449379/500000000000000000:ℚ) (4958899542726,4963974438853), powerIntervalFromScaled (136830204671691719/200000000000000000:ℚ) (5738963380239,5743612762468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9861/16000:ℚ) (3498389156679,3515362442357), powerIntervalFromScaled (519/800:ℚ) (3910280343079,3927237093005)⟩,⟨powerIntervalFromScaled (286916844933349379/500000000000000000:ℚ) (4437239940675,4442501020471), powerIntervalFromScaled (128724959253931719/200000000000000000:ℚ) (5248519635844,5253456040587)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3199894911145,3216741753835), powerIntervalFromScaled (527096249/803046000:ℚ) (4010646827826,4027568404603)⟩,⟨powerIntervalFromScaled (589383863158482913/1000000000000000000:ℚ) (4614250101349,4619457531969), powerIntervalFromScaled (89666573868789613/125000000000000000:ℚ) (6150699748264,6155060738232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3457303552712,3474266638343), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4251670886305,4268461277744)⟩,⟨powerIntervalFromScaled (565294575844382913/1000000000000000000:ℚ) (4340974494999,4346260455063), powerIntervalFromScaled (86448965849202113/125000000000000000:ℚ) (5830505016145,5835093896563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/800:ℚ) (3910280343079,3927237093005), powerIntervalFromScaled (5709/8000:ℚ) (4808725886657,4824977816903)⟩,⟨powerIntervalFromScaled (509642921928482913/1000000000000000000:ℚ) (3730276253371,3735644453252), powerIntervalFromScaled (80786755969614613/125000000000000000:ℚ) (5280394129864,5285313845856)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (527096249/803046000:ℚ) (4010646827826,4027568404603), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873)⟩,⟨powerIntervalFromScaled (271283957505171109/500000000000000000:ℚ) (4088049963381,4093386276246), powerIntervalFromScaled (670942711781630903/1000000000000000000:ℚ) (5577598097393,5582348926021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4251670886305,4268461277744), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5135240837553,5151036621218)⟩,⟨powerIntervalFromScaled (260580583987921109/500000000000000000:ℚ) (3854256289548,3859618873106), powerIntervalFromScaled (646840305933730903/1000000000000000000:ℚ) (5286924719806,5291840981861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/8000:ℚ) (4808725886657,4824977816903), powerIntervalFromScaled (1557/2000:ℚ) (5808061397533,5822622208387)⟩,⟨powerIntervalFromScaled (227001304629471109/500000000000000000:ℚ) (3149844149255,3155155162488), powerIntervalFromScaled (591134805898530903/1000000000000000000:ℚ) (4634318215449,4639518931709)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762)⟩,⟨powerIntervalFromScaled (22470880736488469/200000000000000000:ℚ) (408364967671,410274018982), powerIntervalFromScaled (317801864401062769/500000000000000000:ℚ) (5153105640891,5158090308913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5135240837553,5151036621218), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762)⟩,⟨powerIntervalFromScaled (22470880736488469/200000000000000000:ℚ) (408364967671,410274018982), powerIntervalFromScaled (307082958122462769/500000000000000000:ℚ) (4900832242706,4905931983156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5808061397533,5822622208387), powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (273441930123462769/500000000000000000:ℚ) (4135711623652,4141040151111)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15921246205307,15955563153723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4678663153723/10000000000000:ℚ) (3291549419543,3296887783360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15527013717008,15558674784502)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2140887392251/5000000000000:ℚ) (2891207705029,2896444505841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462), powerIntervalFromScaled (519/400:ℚ) (17551405968688,17597176309980)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (316013815499/500000000000:ℚ) (5110745365957,5115750638480)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15921246205307,15955563153723), powerIntervalFromScaled (4400679803/3212184000:ℚ) (19738484639916,19800720869685)⟩,⟨powerIntervalFromScaled (328885324149482913/1000000000000000000:ℚ) (1965413716023,1970082229267), powerIntervalFromScaled (796699481532730903/1000000000000000000:ℚ) (7171294532463,7174772666077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15527013717008,15558674784502), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19076387539924,19133513618974)⟩,⟨powerIntervalFromScaled (289462075319582913/1000000000000000000:ℚ) (1630529108959,1634847450572), powerIntervalFromScaled (729978756461630903/1000000000000000000:ℚ) (6309979043093,6314217541069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/400:ℚ) (17551405968688,17597176309980), powerIntervalFromScaled (5709/4000:ℚ) (21563542625229,21640391437314)⟩,⟨powerIntervalFromScaled (491901300487582913/1000000000000000000:ℚ) (3541839549539,3547204708111), powerIntervalFromScaled (980666538295630903/1000000000000000000:ℚ) (9718428840450,9718833634080)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (4400679803/3212184000:ℚ) (19738484639916,19800720869685), powerIntervalFromScaled (28806689/20076150:ℚ) (21813024647608,21891928407623)⟩,⟨powerIntervalFromScaled (657053759531609201/1000000000000000000:ℚ) (5409496933412,5414346203227), powerIntervalFromScaled (185455310539971719/200000000000000000:ℚ) (8954232948641,8955675451054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19076387539924,19133513618974), powerIntervalFromScaled (72457755163/51394944000:ℚ) (20998838422061,21071085852942)⟩,⟨powerIntervalFromScaled (590844049532409201/1000000000000000000:ℚ) (4630983855895,4636185696551), powerIntervalFromScaled (169038459446351719/200000000000000000:ℚ) (7818773751627,7821579870805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/4000:ℚ) (21563542625229,21640391437314), powerIntervalFromScaled (11937/8000:ℚ) (23736640202280,23831824877933)⟩,⟨powerIntervalFromScaled (839559558062909201/1000000000000000000:ℚ) (7742659709858,7745549009196), powerIntervalFromScaled (224253239946171719/200000000000000000:ℚ) (11819959264106,11822845978943)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (28806689/20076150:ℚ) (21813024647608,21891928407623), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23999288687434,24096754193927)⟩,⟨powerIntervalFromScaled (801284759201988151/1000000000000000000:ℚ) (7231756128720,7235175001197), powerIntervalFromScaled (136804694886371823/125000000000000000:ℚ) (11409099096950,11411295851755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (20998838422061,21071085852942), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23020747858497,23109785100847)⟩,⟨powerIntervalFromScaled (719866136647288151/1000000000000000000:ℚ) (6182506603653,6186843608290), powerIntervalFromScaled (124467581222871823/125000000000000000:ℚ) (9937748768671,9937839268222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/8000:ℚ) (23736640202280,23831824877933), powerIntervalFromScaled (1557/1000:ℚ) (26022163613130,26137635019561)⟩,⟨powerIntervalFromScaled (993646314669188151/1000000000000000000:ℚ) (9907184802921,9907319528108), powerIntervalFromScaled (162315705206796823/125000000000000000:ℚ) (14646433367593,14654598470078)⟩⟩])))

private theorem firstRLChecked : firstRL.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23999288687434,24096754193927), powerIntervalFromScaled (2512925557/1606092000:ℚ) (26298070264943,26416055809578)⟩,⟨powerIntervalFromScaled (473405632951478563/500000000000000000:ℚ) (9231542172166,9232618686920), powerIntervalFromScaled (252666166035355673/200000000000000000:ℚ) (14070164210762,14077182784171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23020747858497,23109785100847), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25142795600357,25250345868348)⟩,⟨powerIntervalFromScaled (424478591504628563/500000000000000000:ℚ) (7869779071841,7872528845920), powerIntervalFromScaled (229351967210755673/200000000000000000:ℚ) (12214597031813,12218166148896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/1000:ℚ) (26022163613130,26137635019561), powerIntervalFromScaled (519/320:ℚ) (28420881233989,28558652602978)⟩,⟨powerIntervalFromScaled (574549379236278563/500000000000000000:ℚ) (12251007477077,12254640503852), powerIntervalFromScaled (295518101903355673/200000000000000000:ℚ) (17688443540742,17703182980734)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836)⟩ ![
    ⟨⟨powerIntervalFromScaled (2512925557/1606092000:ℚ) (26298070264943,26416055809578), powerIntervalFromScaled (2052018533/1284873600:ℚ) (27489895290673,27618894705728)⟩,⟨powerIntervalFromScaled (284094026380970279/250000000000000000:ℚ) (12053365091878,12056653120396), powerIntervalFromScaled (1310638885251859183/1000000000000000000:ℚ) (14846452827649,14855023708237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25142795600357,25250345868348), powerIntervalFromScaled (3150337181/2015488000:ℚ) (26241577311518,26359046970962)⟩,⟨powerIntervalFromScaled (255212159766320279/250000000000000000:ℚ) (10306020700169,10306474408148), powerIntervalFromScaled (1184654111775259183/1000000000000000000:ℚ) (12808690454962,12813321867690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/320:ℚ) (28420881233989,28558652602978), powerIntervalFromScaled (26469/16000:ℚ) (29662920703718,29812616005902)⟩,⟨powerIntervalFromScaled (337164300607120279/250000000000000000:ℚ) (15479753956626,15489635374272), powerIntervalFromScaled (1530011015269259183/1000000000000000000:ℚ) (18612609117178,18629504210450)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (2052018533/1284873600:ℚ) (27489895290673,27618894705728), powerIntervalFromScaled (5234241551/3212184000:ℚ) (28710134541965,28850660561383)⟩,⟨powerIntervalFromScaled (121270686335574209/100000000000000000:ℚ) (13254183979823,13259638538552), powerIntervalFromScaled (348384192612032789/250000000000000000:ℚ) (16237997004497,16249497271842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (26241577311518,26359046970962), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27365637997291,27493477670576)⟩,⟨powerIntervalFromScaled (108787506544024209/100000000000000000:ℚ) (11309299751052,11311332150356), powerIntervalFromScaled (314454620341857789/250000000000000000:ℚ) (13980569762969,13987413149011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/16000:ℚ) (29662920703718,29812616005902), powerIntervalFromScaled (6747/4000:ℚ) (30933534988539,31095680104166)⟩,⟨powerIntervalFromScaled (143000940466024209/100000000000000000:ℚ) (16862565021261,16875437784003), powerIntervalFromScaled (404509681181607789/250000000000000000:ℚ) (20197479013302,20218225548060)⟩⟩]))

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (5234241551/3212184000:ℚ) (28710134541965,28850660561383), powerIntervalFromScaled (10676873539/6424368000:ℚ) (29958879584381,30111452430418)⟩,⟨powerIntervalFromScaled (644659845490534777/500000000000000000:ℚ) (14494994065670,14502854600388), powerIntervalFromScaled (29535569435493139/20000000000000000:ℚ) (17674244589529,17688951452001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27365637997291,27493477670576), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28515056323057,28653723047297)⟩,⟨powerIntervalFromScaled (577435018256834777/500000000000000000:ℚ) (12340996143808,12344787802015), powerIntervalFromScaled (26620110669251139/20000000000000000:ℚ) (15184678577110,15193944559070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6747/4000:ℚ) (30933534988539,31095680104166), powerIntervalFromScaled (27507/16000:ℚ) (32232813010125,32407941125095)⟩,⟨powerIntervalFromScaled (755829867819234777/500000000000000000:ℚ) (18287391489675,18303520163643), powerIntervalFromScaled (34128546824847139/20000000000000000:ℚ) (21829344998599,21854247491315)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676873539/6424368000:ℚ) (29958879584381,30111452430418), powerIntervalFromScaled (1360657997/803046000:ℚ) (31236220464783,31401367743203)⟩,⟨powerIntervalFromScaled (1366203680649582113/1000000000000000000:ℚ) (15774840167611,15785345276379), powerIntervalFromScaled (780175657125723427/500000000000000000:ℚ) (19154241890179,19172431808833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28515056323057,28653723047297), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29689909693405,29839866833739)⟩,⟨powerIntervalFromScaled (1221821354517182113/1000000000000000000:ℚ) (13399957803767,13405686505314), powerIntervalFromScaled (702100611652523427/500000000000000000:ℚ) (16419848219711,16431744537627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27507/16000:ℚ) (32232813010125,32407941125095), powerIntervalFromScaled (14013/8000:ℚ) (33560842264976,33749493771969)⟩,⟨powerIntervalFromScaled (1593597023223982113/1000000000000000000:ℚ) (19753338041375,19772986251572), powerIntervalFromScaled (897581958564023427/500000000000000000:ℚ) (23507301562023,23536663705905)⟩⟩])

private theorem firstRRLRLChecked : firstRRLRL.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (1360657997/803046000:ℚ) (31236220464783,31401367743203), powerIntervalFromScaled (11093654413/6424368000:ℚ) (32542245765444,32720502364146)⟩,⟨powerIntervalFromScaled (721674280213412461/500000000000000000:ℚ) (17092838272735,17106225674951), powerIntervalFromScaled (1644243378820037637/1000000000000000000:ℚ) (20677101081798,20699049733287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29689909693405,29839866833739), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30890274295572,31051991461193)⟩,⟨powerIntervalFromScaled (644358741644512461/500000000000000000:ℚ) (14485104971608,14492945698108), powerIntervalFromScaled (1477392288524737637/1000000000000000000:ℚ) (17684977199809,17699708685224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14013/8000:ℚ) (33560842264976,33749493771969), powerIntervalFromScaled (5709/3200:ℚ) (34917708873525,35120431276250)⟩,⟨powerIntervalFromScaled (837905370223062461/500000000000000000:ℚ) (21259568650095,21282999057309), powerIntervalFromScaled (1884236270030437637/1000000000000000000:ℚ) (25230499442312,25264624075259)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507)⟩ ![
    ⟨⟨powerIntervalFromScaled (11093654413/6424368000:ℚ) (32542245765444,32720502364146), powerIntervalFromScaled (22395699263/12848736000:ℚ) (33206042367514,33391056458069)⟩,⟨powerIntervalFromScaled (1547676151565763117/1000000000000000000:ℚ) (18927369934883,18945014728240), powerIntervalFromScaled (13285232086957821/8000000000000000:ℚ) (20979266111874,21001980492838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30890274295572,31051991461193), powerIntervalFromScaled (116562475697/68526592000:ℚ) (31500046794405,31667822005069)⟩,⟨powerIntervalFromScaled (1382479004578563117/1000000000000000000:ℚ) (16050115064449,16061209278150), powerIntervalFromScaled (11906644524557821/8000000000000000:ℚ) (17876577590739,17891750248101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/3200:ℚ) (34917708873525,35120431276250), powerIntervalFromScaled (57609/32000:ℚ) (35606982733303,35816948094536)⟩,⟨powerIntervalFromScaled (1785222462373863117/1000000000000000000:ℚ) (23317371782973,23346220089290), powerIntervalFromScaled (15225945396131421/8000000000000000:ℚ) (25603155200189,25638332848178)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (22395699263/12848736000:ℚ) (33206042367514,33391056458069), powerIntervalFromScaled (226040897/128487360:ℚ) (33877042655243,34068950646134)⟩,⟨powerIntervalFromScaled (317424859013212221/200000000000000000:ℚ) (19636242071515,19655603135028), powerIntervalFromScaled (1702131025048721829/1000000000000000000:ℚ) (21749103960664,21773797810380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (31500046794405,31667822005069), powerIntervalFromScaled (22052360267/12848736000:ℚ) (32116225140613,32290178103410)⟩,⟨powerIntervalFromScaled (283304947551032221/200000000000000000:ℚ) (16630783802260,16643143203685), powerIntervalFromScaled (1524253770776321829/1000000000000000000:ℚ) (18510385807247,18527039094113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57609/32000:ℚ) (35606982733303,35816948094536), powerIntervalFromScaled (3633/2000:ℚ) (36303497626670,36520845447092)⟩,⟨powerIntervalFromScaled (365443666328992221/200000000000000000:ℚ) (24122993572247,24154036772391), powerIntervalFromScaled (1947320505144521829/1000000000000000000:ℚ) (26473950001653,26511619032035)⟩⟩]))

private theorem firstRRLRRChecked : firstRRLRR.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split firstRRLRL firstRRLRR

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRLRLChecked firstRRLRRChecked

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567)⟩ ![
    ⟨⟨powerIntervalFromScaled (226040897/128487360:ℚ) (33877042655243,34068950646134), powerIntervalFromScaled (22812480137/12848736000:ℚ) (34555257311853,34754196494737)⟩,⟨powerIntervalFromScaled (1626634013773296977/1000000000000000000:ℚ) (20354406498269,20375544537063), powerIntervalFromScaled (348735990492279511/200000000000000000:ℚ) (22528993287364,22555733137969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (32116225140613,32290178103410), powerIntervalFromScaled (355988101453/205579776000:ℚ) (32738818533206,32919069713257)⟩,⟨powerIntervalFromScaled (1450552262310296977/1000000000000000000:ℚ) (17217604465206,17231272608956), powerIntervalFromScaled (312033454862679511/200000000000000000:ℚ) (19150941674068,19169123634691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/2000:ℚ) (36303497626670,36520845447092), powerIntervalFromScaled (58647/32000:ℚ) (37007263951991,37232134595534)⟩,⟨powerIntervalFromScaled (1869279510915996977/1000000000000000000:ℚ) (24938466847407,24971771910521), powerIntervalFromScaled (398294752508219511/200000000000000000:ℚ) (27355399598723,27395633222365)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (22812480137/12848736000:ℚ) (34555257311853,34754196494737), powerIntervalFromScaled (11510435287/6424368000:ℚ) (35240696938148,35446805482104)⟩,⟨powerIntervalFromScaled (416551049718751307/250000000000000000:ℚ) (21081772863341,21104748463246), powerIntervalFromScaled (892649781348267951/500000000000000000:ℚ) (23318842900265,23347695177872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (32738818533206,32919069713257), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33367836102458,33554506718133)⟩,⟨powerIntervalFromScaled (371140080252576307/250000000000000000:ℚ) (17810462538443,17825482620422), powerIntervalFromScaled (798034843149717951/500000000000000000:ℚ) (19798128102450,19817886417376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58647/32000:ℚ) (37007263951991,37232134595534), powerIntervalFromScaled (29583/16000:ℚ) (37718292029933,37950826718326)⟩,⟨powerIntervalFromScaled (477851215722201307/250000000000000000:ℚ) (25763704096599,25799337863610), powerIntervalFromScaled (1017850843159367951/500000000000000000:ℚ) (28247415319411,28290286633304)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650)⟩ ![
    ⟨⟨powerIntervalFromScaled (11510435287/6424368000:ℚ) (35240696938148,35446805482104), powerIntervalFromScaled (23229261011/12848736000:ℚ) (35933372053896,36146788999756)⟩,⟨powerIntervalFromScaled (34116675406583443/20000000000000000:ℚ) (21818253499929,21843127126736), powerIntervalFromScaled (91349432872591549/50000000000000000:ℚ) (24118564223189,24149595246753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33367836102458,33554506718133), powerIntervalFromScaled (72457755163/41115955200:ℚ) (34003286911022,34196498929230)⟩,⟨powerIntervalFromScaled (30370953735203443/20000000000000000:ℚ) (18409246293336,18425661150788), powerIntervalFromScaled (81597982519961549/50000000000000000:ℚ) (20451830723735,20473212709417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29583/16000:ℚ) (37718292029933,37950826718326), powerIntervalFromScaled (11937/6400:ℚ) (38436592104726,38676932912122)⟩,⟨powerIntervalFromScaled (39071865590153443/20000000000000000:ℚ) (26598620167651,26636649350677), powerIntervalFromScaled (104000152434421549/50000000000000000:ℚ) (29149910809391,29195492795623)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (23229261011/12848736000:ℚ) (35933372053896,36146788999756), powerIntervalFromScaled (2929706431/1606092000:ℚ) (36633293099175,36854158353946)⟩,⟨powerIntervalFromScaled (1745521675651801519/1000000000000000000:ℚ) (22563763276723,22590595275525), powerIntervalFromScaled (934373034583693731/500000000000000000:ℚ) (24928071153681,24961347133950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (34003286911022,34196498929230), powerIntervalFromScaled (91359778249/51394944000:ℚ) (34645179955013,34845056086559)⟩,⟨powerIntervalFromScaled (1552513161364401519/1000000000000000000:ℚ) (19013846639873,19031698751498), powerIntervalFromScaled (833917921214343731/500000000000000000:ℚ) (21111937749255,21134990357764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/6400:ℚ) (38436592104726,38676932912122), powerIntervalFromScaled (15051/8000:ℚ) (39162174345387,39410464193077)⟩,⟨powerIntervalFromScaled (1995843680734801519/1000000000000000000:ℚ) (27443132147751,27483623329571), powerIntervalFromScaled (1062188326540243731/500000000000000000:ℚ) (30062801916486,30111167441290)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883)⟩ ![
    ⟨⟨powerIntervalFromScaled (2929706431/1606092000:ℚ) (36633293099175,36854158353946), powerIntervalFromScaled (47083693333/25697472000:ℚ) (36985974086445,37210616229973)⟩,⟨powerIntervalFromScaled (1800473873191396973/1000000000000000000:ℚ) (23608946290337,23638584348988), powerIntervalFromScaled (58585618938463071/31250000000000000:ℚ) (25044955468334,25078558807502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (34645179955013,34845056086559), powerIntervalFromScaled (734028563173/411159552000:ℚ) (34968545108649,35171799544632)⟩,⟨powerIntervalFromScaled (1601662558775196973/1000000000000000000:ℚ) (19899555905194,19919564101853), powerIntervalFromScaled (26107158398386223/15625000000000000:ℚ) (21167848126348,21191043636507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15051/8000:ℚ) (39162174345387,39410464193077), powerIntervalFromScaled (120927/64000:ℚ) (39527699435468,39780017662088)⟩,⟨powerIntervalFromScaled (2053361997812596973/1000000000000000000:ℚ) (28606112837772,28650056526788), powerIntervalFromScaled (33307499206911223/15625000000000000:ℚ) (30213900379460,30262730576184)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883), powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567)⟩ ![
    ⟨⟨powerIntervalFromScaled (47083693333/25697472000:ℚ) (36985974086445,37210616229973), powerIntervalFromScaled (4729208377/2569747200:ℚ) (37340470435681,37568924767047)⟩,⟨powerIntervalFromScaled (1820534987501743977/1000000000000000000:ℚ) (23994207855067,24024897501578), powerIntervalFromScaled (947745870193944557/500000000000000000:ℚ) (25450969882520,25485716533517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (34968545108649,35171799544632), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35293524165075,35500187860089)⟩,⟨powerIntervalFromScaled (1618792089722143977/1000000000000000000:ℚ) (20211218161413,20231998901613), powerIntervalFromScaled (844309024846044557/500000000000000000:ℚ) (21497334758511,21521376778413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120927/64000:ℚ) (39527699435468,39780017662088), powerIntervalFromScaled (60723/32000:ℚ) (39895048846926,40151431498117)⟩,⟨powerIntervalFromScaled (2074707522404043977/1000000000000000000:ℚ) (29041561297636,29086815665480), powerIntervalFromScaled (1076871206747444557/500000000000000000:ℚ) (30671800623843,30722045735354)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567), powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012)⟩ ![
    ⟨⟨powerIntervalFromScaled (4729208377/2569747200:ℚ) (37340470435681,37568924767047), powerIntervalFromScaled (47500474207/25697472000:ℚ) (37696783430058,37929085355081)⟩,⟨powerIntervalFromScaled (460152576748862943/250000000000000000:ℚ) (24381705683496,24413462159994), powerIntervalFromScaled (11976624480750743/6250000000000000:ℚ) (25859358110390,25895264327386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35293524165075,35500187860089), powerIntervalFromScaled (148065847507/82231910400:ℚ) (35620118230560,35830222230911)⟩,⟨powerIntervalFromScaled (408978919983712943/250000000000000000:ℚ) (20524295044783,20545858919453), powerIntervalFromScaled (10664835028144493/6250000000000000:ℚ) (21828340797735,21853240676653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60723/32000:ℚ) (39895048846926,40151431498117), powerIntervalFromScaled (24393/12800:ℚ) (40264223830266,40524707056104)⟩,⟨powerIntervalFromScaled (524017037029987943/250000000000000000:ℚ) (29479389501846,29525971354322), powerIntervalFromScaled (6799444021945059/3125000000000000:ℚ) (31132227294308,31183905225025)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (47500474207/25697472000:ℚ) (37696783430058,37929085355081), powerIntervalFromScaled (11927216161/6424368000:ℚ) (38054914348008,38291099378916)⟩,⟨powerIntervalFromScaled (930349854203446059/500000000000000000:ℚ) (24771429955501,24804268488697), powerIntervalFromScaled (968522100812132131/500000000000000000:ℚ) (26270110259218,26307192282637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (35620118230560,35830222230911), powerIntervalFromScaled (185869893679/102789888000:ℚ) (35948328407410,36161903850839)⟩,⟨powerIntervalFromScaled (826516594228546059/500000000000000000:ℚ) (20838773766126,20861131321136), powerIntervalFromScaled (862062324408282131/500000000000000000:ℚ) (22160853195720,22186622237658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24393/12800:ℚ) (40264223830266,40524707056104), powerIntervalFromScaled (30621/16000:ℚ) (40635225631510,40899845686192)⟩,⟨powerIntervalFromScaled (1058721874213846059/500000000000000000:ℚ) (29919587807627,29967513934080), powerIntervalFromScaled (1098959416175932131/500000000000000000:ℚ) (31595170662757,31648299302422)⟩⟩]))

private theorem firstRRRLRLChecked : firstRRRLRL.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579)⟩ ![
    ⟨⟨powerIntervalFromScaled (11927216161/6424368000:ℚ) (38054914348008,38291099378916), powerIntervalFromScaled (47917255081/25697472000:ℚ) (38414864463265,38654968218358)⟩,⟨powerIntervalFromScaled (1880803069963504749/1000000000000000000:ℚ) (25163370979743,25197306780904), powerIntervalFromScaled (978922231059413263/500000000000000000:ℚ) (26683216563466,26721490619937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (35948328407410,36161903850839), powerIntervalFromScaled (248876637299/137053184000:ℚ) (36278155793998,36495233909404)⟩,⟨powerIntervalFromScaled (1670144475903704749/1000000000000000000:ℚ) (21154641671844,21177803408025), powerIntervalFromScaled (870935515611713263/500000000000000000:ℚ) (22494859038259,22521508501956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30621/16000:ℚ) (40635225631510,40899845686192), powerIntervalFromScaled (123003/64000:ℚ) (41008055492235,41276848733767)⟩,⟨powerIntervalFromScaled (2138834198313704749/1000000000000000000:ℚ) (30362146688119,30411433861416), powerIntervalFromScaled (1110016256829863263/500000000000000000:ℚ) (32060621115905,32115218339538)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (47917255081/25697472000:ℚ) (38414864463265,38654968218358), powerIntervalFromScaled (24062822759/12848736000:ℚ) (38776635044893,39020693248219)⟩,⟨powerIntervalFromScaled (95046013567840249/50000000000000000:ℚ) (25557519190425,25592567455349), powerIntervalFromScaled (197866056761229097/100000000000000000:ℚ) (27098667381609,27138149683919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (36278155793998,36495233909404), powerIntervalFromScaled (22052360267/12092928000:ℚ) (36609601484793,36830213591960)⟩,⟨powerIntervalFromScaled (84362470221505249/50000000000000000:ℚ) (21471886240679,21495862613854), powerIntervalFromScaled (175961260198639097/100000000000000000:ℚ) (22830345542102,22857886641032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123003/64000:ℚ) (41008055492235,41276848733767), powerIntervalFromScaled (61761/32000:ℚ) (41382714649607,41655717539488)⟩,⟨powerIntervalFromScaled (108011968712690249/50000000000000000:ℚ) (30807056729678,30857721706186), powerIntervalFromScaled (224216299673919097/100000000000000000:ℚ) (32528569152627,32584652820482)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684)⟩ ![
    ⟨⟨powerIntervalFromScaled (24062822759/12848736000:ℚ) (38776635044893,39020693248219), powerIntervalFromScaled (9666807191/5139494400:ℚ) (39140227357332,39388275838360)⟩,⟨powerIntervalFromScaled (480262798428204751/250000000000000000:ℚ) (25953865144133,25990041053130), powerIntervalFromScaled (999746194435783191/500000000000000000:ℚ) (27516453193069,27557159940121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (36609601484793,36830213591960), powerIntervalFromScaled (752930586259/411159552000:ℚ) (36942666570393,37166844079719)⟩,⟨powerIntervalFromScaled (426086959425704751/250000000000000000:ℚ) (21790495080604,21815296501611), powerIntervalFromScaled (888674606503733191/500000000000000000:ℚ) (23167300051901,23195743954283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61761/32000:ℚ) (41382714649607,41655717539488), powerIntervalFromScaled (124041/64000:ℚ) (41759204336414,42036453439328)⟩,⟨powerIntervalFromScaled (545414788546054751/250000000000000000:ℚ) (31254308629267,31306368148836), powerIntervalFromScaled (1132155074484183191/500000000000000000:ℚ) (32999005381384,33056593338915)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (9666807191/5139494400:ℚ) (39140227357332,39388275838360), powerIntervalFromScaled (6067803299/3212184000:ℚ) (39505642660429,39757717353724)⟩,⟨powerIntervalFromScaled (194119571956533411/100000000000000000:ℚ) (26352399516835,26389718234704), powerIntervalFromScaled (2020339798191792647/1000000000000000000:ℚ) (27936564595255,27978511972028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (36942666570393,37166844079719), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37277352137554,37505126549778)⟩,⟨powerIntervalFromScaled (172143964087143411/100000000000000000:ℚ) (22110455925830,22136092760555), powerIntervalFromScaled (1795080717797192647/1000000000000000000:ℚ) (23505710037289,23535067866086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124041/64000:ℚ) (41759204336414,42036453439328), powerIntervalFromScaled (1557/800:ℚ) (42137525781102,42419057764610)⟩,⟨powerIntervalFromScaled (220309341747353411/100000000000000000:ℚ) (31703893191929,31757363977877), powerIntervalFromScaled (2286473839280392647/1000000000000000000:ℚ) (33471920517769,33531030595586)⟩⟩]))

private theorem firstRRRLRRChecked : firstRRRLRR.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split firstRRRLRL firstRRRLRR

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRLRLChecked firstRRRLRRChecked

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575)⟩ ![
    ⟨⟨powerIntervalFromScaled (6067803299/3212184000:ℚ) (39505642660429,39757717353724), powerIntervalFromScaled (48750816829/25697472000:ℚ) (39872882209478,40129019154382)⟩,⟨powerIntervalFromScaled (78454149313087913/40000000000000000:ℚ) (26753113100929,26791589776938), powerIntervalFromScaled (102060133468338587/50000000000000000:ℚ) (28358992300715,28402196478222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37277352137554,37505126549778), powerIntervalFromScaled (759231260621/411159552000:ℚ) (37613659269218,37845062175156)⟩,⟨powerIntervalFromScaled (69540987221587913/40000000000000000:ℚ) (22431756633885,22458239203289), powerIntervalFromScaled (90640348572208587/50000000000000000:ℚ) (23845563090035,23875845922970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/800:ℚ) (42137525781102,42419057764610), powerIntervalFromScaled (125079/64000:ℚ) (42517680207804,42803531842041)⟩,⟨powerIntervalFromScaled (88981681795779913/40000000000000000:ℚ) (32155801328330,32210700087425), powerIntervalFromScaled (115432696906633587/50000000000000000:ℚ) (33947305382085,34007955395918)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (48750816829/25697472000:ℚ) (39872882209478,40129019154382), powerIntervalFromScaled (24479603633/12848736000:ℚ) (40241947255253,40502182595565)⟩,⟨powerIntervalFromScaled (247690639845652939/125000000000000000:ℚ) (27155996802447,27195646570317), powerIntervalFromScaled (2062080877659803023/1000000000000000000:ℚ) (28783727134369,28828204269619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (37613659269218,37845062175156), powerIntervalFromScaled (381190798901/205579776000:ℚ) (37951589044542,38186652124821)⟩,⟨powerIntervalFromScaled (219450353092402939/125000000000000000:ℚ) (22754385182834,22781723762986), powerIntervalFromScaled (1830527830585403023/1000000000000000000:ℚ) (24186846921306,24218065790870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125079/64000:ℚ) (42517680207804,42803531842041), powerIntervalFromScaled (62799/32000:ℚ) (42899668836380,43189876993748)⟩,⟨powerIntervalFromScaled (280750614824727939/125000000000000000:ℚ) (32610024052402,32666367474848), powerIntervalFromScaled (2330850317478103023/1000000000000000000:ℚ) (34425150897028,34487358647694)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536)⟩ ![
    ⟨⟨powerIntervalFromScaled (24479603633/12848736000:ℚ) (40241947255253,40502182595565), powerIntervalFromScaled (49167597703/25697472000:ℚ) (40612839044046,40877209027704)⟩,⟨powerIntervalFromScaled (250213720496686727/125000000000000000:ℚ) (27561041638318,27601879616204), powerIntervalFromScaled (2082974299775656849/1000000000000000000:ℚ) (29210760030842,29256526266805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (37951589044542,38186652124821), powerIntervalFromScaled (255177311661/137053184000:ℚ) (38291142538932,38529897563722)⟩,⟨powerIntervalFromScaled (221584242862799227/125000000000000000:ℚ) (23078329668553,23106534490664), powerIntervalFromScaled (1848243153377456849/1000000000000000000:ℚ) (24529549359017,24561715252480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62799/32000:ℚ) (42899668836380,43189876993748), powerIntervalFromScaled (126117/64000:ℚ) (43283492882442,43578094537311)⟩,⟨powerIntervalFromScaled (283435240260774227/125000000000000000:ℚ) (33066552479055,33124357238481), powerIntervalFromScaled (2353062850736356849/1000000000000000000:ℚ) (34905448085434,34969231358798)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (49167597703/25697472000:ℚ) (40612839044046,40877209027704), powerIntervalFromScaled (2468799407/1284873600:ℚ) (40985558817700,41254099796468)⟩,⟨powerIntervalFromScaled (404381511269771129/200000000000000000:ℚ) (27968238733744,28010280024222), powerIntervalFromScaled (2103882813834039701/1000000000000000000:ℚ) (29640082031911,29687153497479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (38291142538932,38529897563722), powerIntervalFromScaled (192170568041/102789888000:ℚ) (38632320824064,38874799652819)⟩,⟨powerIntervalFromScaled (357947581167491129/200000000000000000:ℚ) (23403578302137,23432659552593), powerIntervalFromScaled (1865952799469139701/1000000000000000000:ℚ) (24873658345286,24906782204711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126117/64000:ℚ) (43283492882442,43578094537311), powerIntervalFromScaled (31659/16000:ℚ) (43669153557391,43968185785800)⟩,⟨powerIntervalFromScaled (457794588037691129/200000000000000000:ℚ) (33525377821950,33584660575392), powerIntervalFromScaled (2375291412767239701/1000000000000000000:ℚ) (35388188068112,35453564635057)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319)⟩ ![
    ⟨⟨powerIntervalFromScaled (2468799407/1284873600:ℚ) (40985558817700,41254099796468), powerIntervalFromScaled (49584378577/25697472000:ℚ) (41360107813647,41632856242802)⟩,⟨powerIntervalFromScaled (2042118385066140689/1000000000000000000:ℚ) (28377579319656,28420839009703), powerIntervalFromScaled (2124806299342157179/1000000000000000000:ℚ) (30071684283996,30120077093952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (38632320824064,38874799652819), powerIntervalFromScaled (154366521869/82231910400:ℚ) (38975124967918,39221359549114)⟩,⟨powerIntervalFromScaled (1806794585702540689/1000000000000000000:ℚ) (23730119407350,23760087227749), powerIntervalFromScaled (1883656629973357179/1000000000000000000:ℚ) (25219161933938,25253254656195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31659/16000:ℚ) (43669153557391,43968185785800), powerIntervalFromScaled (25431/12800:ℚ) (44056652068450,44360152047808)⟩,⟨powerIntervalFromScaled (2310477859035240689/1000000000000000000:ℚ) (33986491391351,34047268779246), powerIntervalFromScaled (2397535879842757179/1000000000000000000:ℚ) (35873362061714,35940349678111)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (49584378577/25697472000:ℚ) (41360107813647,41632856242802), powerIntervalFromScaled (24896384507/12848736000:ℚ) (41736487264936,42013479702959)⟩,⟨powerIntervalFromScaled (2062342140554788091/1000000000000000000:ℚ) (28789054730260,28833547891245), powerIntervalFromScaled (1072872318584635337/500000000000000000:ℚ) (30505558035762,30555288290749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (38975124967918,39221359549114), powerIntervalFromScaled (129163824421/68526592000:ℚ) (39319556034802,39569578405681)⟩,⟨powerIntervalFromScaled (1823843855981888091/1000000000000000000:ℚ) (24057941418194,24088805905381), powerIntervalFromScaled (950677253720735337/500000000000000000:ℚ) (25566048288130,25601120724914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25431/12800:ℚ) (44056652068450,44360152047808), powerIntervalFromScaled (63837/32000:ℚ) (44445989618689,44753994627483)⟩,⟨powerIntervalFromScaled (2331996566035088091/1000000000000000000:ℚ) (34449884592055,34512173238228), powerIntervalFromScaled (1209898064810835337/500000000000000000:ℚ) (36360961376706,36429577783378)⟩⟩])

private theorem firstRRRRLRLChecked : firstRRRRLRL.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (237/256:ℚ) (8459081049574,8465606980758)⟩ ![
    ⟨⟨powerIntervalFromScaled (24896384507/12848736000:ℚ) (41736487264936,42013479702959), powerIntervalFromScaled (19958785693/10278988800:ℚ) (41925363795473,42204491979528)⟩,⟨powerIntervalFromScaled (1045650346440250549/500000000000000000:ℚ) (29381492028135,29427776225937), powerIntervalFromScaled (536887439155044357/250000000000000000:ℚ) (30543054522165,30592900788839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (39319556034802,39569578405681), powerIntervalFromScaled (91359778249/48371712000:ℚ) (39492381995980,39744310303333)⟩,⟨powerIntervalFromScaled (924803784933550549/500000000000000000:ℚ) (24556006981041,24588246280321), powerIntervalFromScaled (475382897250169357/250000000000000000:ℚ) (25569526713512,25604609009512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63837/32000:ℚ) (44445989618689,44753994627483), powerIntervalFromScaled (255867/128000:ℚ) (44641348408335,44951619942785)⟩,⟨powerIntervalFromScaled (1181125464127900549/500000000000000000:ℚ) (35104732877535,35169172716617), powerIntervalFromScaled (605565638236469357/250000000000000000:ℚ) (36415114772130,36483912667821)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8459081049574,8465606980758), powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173)⟩ ![
    ⟨⟨powerIntervalFromScaled (19958785693/10278988800:ℚ) (41925363795473,42204491979528), powerIntervalFromScaled (50001159451/25697472000:ℚ) (42114698400272,42395971508542)⟩,⟨powerIntervalFromScaled (2101466367528730963/1000000000000000000:ℚ) (29590363355378,29637283196744), powerIntervalFromScaled (1078992519987394797/500000000000000000:ℚ) (30760103906003,30810623031741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/48371712000:ℚ) (39492381995980,39744310303333), powerIntervalFromScaled (778133283707/411159552000:ℚ) (39665615085383,39919457371690)⟩,⟨powerIntervalFromScaled (1858168187579430963/1000000000000000000:ℚ) (24722212447347,24754913831391), powerIntervalFromScaled (955166813144794797/500000000000000000:ℚ) (25742613714178,25778187479666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255867/128000:ℚ) (44641348408335,44951619942785), powerIntervalFromScaled (128193/64000:ℚ) (44837167407063,45149714824563)⟩,⟨powerIntervalFromScaled (2373064828814930963/1000000000000000000:ℚ) (35339738913660,35404955135336), powerIntervalFromScaled (1216679685788444797/500000000000000000:ℚ) (36659073463288,36728690419863)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173), powerIntervalFromScaled (239/256:ℚ) (8614750824935,8620672389799)⟩ ![
    ⟨⟨powerIntervalFromScaled (50001159451/25697472000:ℚ) (42114698400272,42395971508542), powerIntervalFromScaled (100210709339/51394944000:ℚ) (42304491232249,42587918455730)⟩,⟨powerIntervalFromScaled (2111635235301956569/1000000000000000000:ℚ) (29799766652499,29847325924413), powerIntervalFromScaled (27105299335463367/12500000000000000:ℚ) (30977713126208,31028909098901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (39665615085383,39919457371690), powerIntervalFromScaled (103961126973/54821273600:ℚ) (39839255435028,40095019753794)⟩,⟨powerIntervalFromScaled (1866726903813056569/1000000000000000000:ℚ) (24888734117006,24921900106034), powerIntervalFromScaled (23989175958043367/12500000000000000:ℚ) (25916037318776,25952105218997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128193/64000:ℚ) (44837167407063,45149714824563), powerIntervalFromScaled (51381/25600:ℚ) (45033446764106,45348279434600)⟩,⟨powerIntervalFromScaled (2383882135981056569/1000000000000000000:ℚ) (35575313240403,35641310020335), powerIntervalFromScaled (30555750559050867/12500000000000000:ℚ) (36903630384895,36974070798607)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8614750824935,8620672389799), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (100210709339/51394944000:ℚ) (42304491232249,42587918455730), powerIntervalFromScaled (784524217/401523000:ℚ) (42494742444051,42780332986534)⟩,⟨powerIntervalFromScaled (1060903641446892527/500000000000000000:ℚ) (30009700870970,30057903358450), powerIntervalFromScaled (435773292575260997/200000000000000000:ℚ) (31195881127871,31247757933637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103961126973/54821273600:ℚ) (39839255435028,40095019753794), powerIntervalFromScaled (97660452611/51394944000:ℚ) (40013303176710,40270997592446)⟩,⟨powerIntervalFromScaled (937641851585842527/500000000000000000:ℚ) (25055570580715,25089203689346), powerIntervalFromScaled (385586584693500997/200000000000000000:ℚ) (26089796090261,26126360784842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51381/25600:ℚ) (45033446764106,45348279434600), powerIntervalFromScaled (16089/8000:ℚ) (45230186628440,45547313934408)⟩,⟨powerIntervalFromScaled (1197351418039742527/500000000000000000:ℚ) (35811454814781,35878236326541), powerIntervalFromScaled (491112911532740997/200000000000000000:ℚ) (37148784487091,37220052752312)⟩⟩]))

private theorem firstRRRRLRRChecked : firstRRRRLRR.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split firstRRRRLRL firstRRRRLRR

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRRLRLChecked firstRRRRLRRChecked

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (241/256:ℚ) (8771952224242,8777250373185)⟩ ![
    ⟨⟨powerIntervalFromScaled (784524217/401523000:ℚ) (42494742444051,42780332986534), powerIntervalFromScaled (100627490213/51394944000:ℚ) (42685452188058,42973215266111)⟩,⟨powerIntervalFromScaled (426396499414280147/200000000000000000:ℚ) (30220164968178,30269014454280), powerIntervalFromScaled (547328143460272973/250000000000000000:ℚ) (31414606861963,31467168485148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (40013303176710,40270997592446), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40187758441999,40447391030209)⟩,⟨powerIntervalFromScaled (376767714067460147/200000000000000000:ℚ) (25222720435530,25256823172785), powerIntervalFromScaled (484182537562722973/250000000000000000:ℚ) (26263888597915,26300952740863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16089/8000:ℚ) (45230186628440,45547313934408), powerIntervalFromScaled (257943/128000:ℚ) (45427387148790,45746818485228)⟩,⟨powerIntervalFromScaled (481105383102060147/200000000000000000:ℚ) (36048162599256,36115733014328), powerIntervalFromScaled (616668223938197973/250000000000000000:ℚ) (37394534725444,37466635234656)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8771952224242,8777250373185), powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478)⟩ ![
    ⟨⟨powerIntervalFromScaled (100627490213/51394944000:ℚ) (42685452188058,42973215266111), powerIntervalFromScaled (2016717613/1027898880:ℚ) (42876620616385,43166565459336)⟩,⟨powerIntervalFromScaled (1071080432337318709/500000000000000000:ℚ) (30431157907356,30480658173170), powerIntervalFromScaled (1099881132779026951/500000000000000000:ℚ) (31633889285258,31687139708432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40187758441999,40447391030209), powerIntervalFromScaled (261477986023/137053184000:ℚ) (40362621362245,40624200209407)⟩,⟨powerIntervalFromScaled (946195745034368709/500000000000000000:ℚ) (25390182284790,25424757154095), powerIntervalFromScaled (972762870282576951/500000000000000000:ℚ) (26438313417260,26475879656968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257943/128000:ℚ) (45427387148790,45746818485228), powerIntervalFromScaled (129231/64000:ℚ) (45625048473629,45946793248032)⟩,⟨powerIntervalFromScaled (1208177180373918709/500000000000000000:ℚ) (36285435561689,36353799049467), powerIntervalFromScaled (1238892522213826951/500000000000000000:ℚ) (37640880060869,37713817204671)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478), powerIntervalFromScaled (243/256:ℚ) (8930687418867,8935342949059)⟩ ![
    ⟨⟨powerIntervalFromScaled (2016717613/1027898880:ℚ) (42876620616385,43166565459336), powerIntervalFromScaled (101044271087/51394944000:ℚ) (43068247880885,43360383730796)⟩,⟨powerIntervalFromScaled (2152342372616065629/1000000000000000000:ℚ) (30642678657533,30692833482182), powerIntervalFromScaled (1105107761965621617/500000000000000000:ℚ) (31853727360270,31907670564226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (40362621362245,40624200209407), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (40537892068573,40801425272128)⟩,⟨powerIntervalFromScaled (1900942447202065629/1000000000000000000:ℚ) (25557954738072,25593004237257), powerIntervalFromScaled (977159839032221617/500000000000000000:ℚ) (26613069130019,26651140109263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129231/64000:ℚ) (45625048473629,45946793248032), powerIntervalFromScaled (258981/128000:ℚ) (45823170751180,46147238383523)⟩,⟨powerIntervalFromScaled (2427185158340465629/1000000000000000000:ℚ) (36523272675288,36592433403077), powerIntervalFromScaled (1244450494601971617/500000000000000000:ℚ) (37887819459596,37961597626695)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8930687418867,8935342949059), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (101044271087/51394944000:ℚ) (43068247880885,43360383730796), powerIntervalFromScaled (25313165381/12848736000:ℚ) (43260334133144,43554670244802)⟩,⟨powerIntervalFromScaled (216252700787948831/100000000000000000:ℚ) (30854726193451,30905539354093), powerIntervalFromScaled (2220672334941987277/1000000000000000000:ℚ) (32074120055205,32128760018957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (40537892068573,40801425272128), powerIntervalFromScaled (3150337181/1644638208:ℚ) (40713570691888,40979066360220)⟩,⟨powerIntervalFromScaled (190949142664828831/100000000000000000:ℚ) (25726036411093,25761563032399), powerIntervalFromScaled (1963111946483787277/1000000000000000000:ℚ) (26788154324027,26826732679968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (258981/128000:ℚ) (45823170751180,46147238383523), powerIntervalFromScaled (519/256:ℚ) (46021754129415,46348154052137)⟩,⟨powerIntervalFromScaled (243801929490898831/100000000000000000:ℚ) (36761672918538,36831635051553), powerIntervalFromScaled (2500020715675487277/1000000000000000000:ℚ) (38135351893102,38209975470317)⟩⟩]))

private theorem firstRRRRRLLChecked : firstRRRRRLL.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (245/256:ℚ) (9090958565276,9094952121544)⟩ ![
    ⟨⟨powerIntervalFromScaled (25313165381/12848736000:ℚ) (43260334133144,43554670244802), powerIntervalFromScaled (101461051961/51394944000:ℚ) (43452879524488,43749425165378)⟩,⟨powerIntervalFromScaled (271589344690000583/125000000000000000:ℚ) (31067299495520,31118774767346), powerIntervalFromScaled (446226536929444949/200000000000000000:ℚ) (32295066343872,32350407044654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (40713570691888,40979066360220), powerIntervalFromScaled (526106309227/274106368000:ℚ) (40889657362876,41157123615300)⟩,⟨powerIntervalFromScaled (239754801674300583/125000000000000000:ℚ) (25894425925682,25930432155763), powerIntervalFromScaled (394380505927884949/200000000000000000:ℚ) (26963567593192,27002655957382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/256:ℚ) (46021754129415,46348154052137), powerIntervalFromScaled (260019/128000:ℚ) (46220798756058,46549540414041)⟩,⟨powerIntervalFromScaled (306107094643388083/125000000000000000:ℚ) (37000635275168,37071402976533), powerIntervalFromScaled (502228841902704949/200000000000000000:ℚ) (38383476338060,38458949710316)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9090958565276,9094952121544), powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022)⟩ ![
    ⟨⟨powerIntervalFromScaled (101461051961/51394944000:ℚ) (43452879524488,43749425165378), powerIntervalFromScaled (50834721199/25697472000:ℚ) (43645884205981,43944648656272)⟩,⟨powerIntervalFromScaled (1091452804331396541/500000000000000000:ℚ) (31280397549741,31332538705974), powerIntervalFromScaled (560399139794897689/250000000000000000:ℚ) (32516565205644,32572610618909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (40889657362876,41157123615300), powerIntervalFromScaled (790734632431/411159552000:ℚ) (41066152212002,41335597178746)⟩,⟨powerIntervalFromScaled (963291696250796541/500000000000000000:ℚ) (26063121909698,26099610229621), powerIntervalFromScaled (495172852856747689/250000000000000000:ℚ) (27139307537412,27178908535790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (260019/128000:ℚ) (46220798756058,46549540414041), powerIntervalFromScaled (130269/64000:ℚ) (46420304778584,46751397629140)⟩,⟨powerIntervalFromScaled (1229848765909896541/500000000000000000:ℚ) (37240158734077,37311736164825), powerIntervalFromScaled (630567864116597689/250000000000000000:ℚ) (38632191776289,38708519326619)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022), powerIntervalFromScaled (247/256:ℚ) (9252767805254,9256079880952)⟩ ![
    ⟨⟨powerIntervalFromScaled (50834721199/25697472000:ℚ) (43645884205981,43944648656272), powerIntervalFromScaled (20375566567/10278988800:ℚ) (43839348328426,44140340880952)⟩,⟨powerIntervalFromScaled (274137443562877989/125000000000000000:ℚ) (31494019347657,31546830159554), powerIntervalFromScaled (90082557789867141/40000000000000000:ℚ) (32738615625394,32795369724810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (41066152212002,41335597178746), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (41243055369514,41514487191703)⟩,⟨powerIntervalFromScaled (241890793638140489/125000000000000000:ℚ) (26232122996977,26269095882227), powerIntervalFromScaled (79579143032871141/40000000000000000:ℚ) (27315372762536,27355489015433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (130269/64000:ℚ) (46420304778584,46751397629140), powerIntervalFromScaled (261057/128000:ℚ) (46620272344223,46953725857071)⟩,⟨powerIntervalFromScaled (308817700720415489/125000000000000000:ℚ) (37480242289296,37552633608369), powerIntervalFromScaled (101336097694343141/40000000000000000:ℚ) (38881497194701,38958683304242)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9252767805254,9256079880952), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (20375566567/10278988800:ℚ) (43839348328426,44140340880952), powerIntervalFromScaled (12760777909/6424368000:ℚ) (44033272042367,44336502002608)⟩,⟨powerIntervalFromScaled (2203296564304606231/1000000000000000000:ℚ) (31708163886283,31761648123129), powerIntervalFromScaled (1131267413815055837/500000000000000000:ℚ) (32961216593429,33018683350879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (41243055369514,41514487191703), powerIntervalFromScaled (66157080801/34263296000:ℚ) (41420366965441,41693793795085)⟩,⟨powerIntervalFromScaled (1943667268413406231/1000000000000000000:ℚ) (26401427827268,26438887747749), powerIntervalFromScaled (999132003438905837/500000000000000000:ℚ) (27491761880295,27532396002434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261057/128000:ℚ) (46620272344223,46953725857071), powerIntervalFromScaled (32697/16000:ℚ) (46820701599957,47156525257210)⟩,⟨powerIntervalFromScaled (2481388965884306231/1000000000000000000:ℚ) (37720884939928,37794094304178), powerIntervalFromScaled (1272268576545155837/500000000000000000:ℚ) (39131391585253,39209440633247)⟩⟩]))

private theorem firstRRRRRLRChecked : firstRRRRRLR.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split firstRRRRRLL firstRRRRRLR

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRRLLChecked firstRRRRRLRChecked

private def firstRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (249/256:ℚ) (9416117266122,9418728203996)⟩ ![
    ⟨⟨powerIntervalFromScaled (12760777909/6424368000:ℚ) (44033272042367,44336502002608), powerIntervalFromScaled (102294613709/51394944000:ℚ) (44227655498091,44533132184152)⟩,⟨powerIntervalFromScaled (553374160850068769/250000000000000000:ℚ) (31922830168054,31976991597170), powerIntervalFromScaled (1136504597092433809/500000000000000000:ℚ) (33184367105434,33242550491016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (41420366965441,41693793795085), powerIntervalFromScaled (318184055281/164463820800:ℚ) (41598087129595,41873517129571)⟩,⟨powerIntervalFromScaled (488051533926918769/250000000000000000:ℚ) (26571035046176,26608984466217), powerIntervalFromScaled (1003523844363383809/500000000000000000:ℚ) (27668473508241,27709628108738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32697/16000:ℚ) (46820701599957,47156525257210), powerIntervalFromScaled (52419/25600:ℚ) (47021592692523,47359795988669)⟩,⟨powerIntervalFromScaled (623059899789818769/250000000000000000:ℚ) (37962085690106,38036117254290), powerIntervalFromScaled (1277837787318283809/500000000000000000:ℚ) (39381873944891,39460790308681)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9416117266122,9418728203996), powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935)⟩ ![
    ⟨⟨powerIntervalFromScaled (102294613709/51394944000:ℚ) (44227655498091,44533132184152), powerIntervalFromScaled (51251502073/25697472000:ℚ) (44422498845625,44730231588224)⟩,⟨powerIntervalFromScaled (444739954638110197/200000000000000000:ℚ) (32138017200768,32192859587504), powerIntervalFromScaled (1141743515419544091/500000000000000000:ℚ) (33408066162421,33466970144445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (41598087129595,41873517129571), powerIntervalFromScaled (797035306793/411159552000:ℚ) (41776215991573,42053657335610)⟩,⟨powerIntervalFromScaled (392148587268190197/200000000000000000:ℚ) (26740943305104,26779384683457), powerIntervalFromScaled (1007914802788844091/500000000000000000:ℚ) (27845506269692,27887183952059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52419/25600:ℚ) (47021592692523,47359795988669), powerIntervalFromScaled (131307/64000:ℚ) (47222945768414,47563538210297)⟩,⟨powerIntervalFromScaled (500618698526750197/200000000000000000:ℚ) (38203843548927,38278701465713), powerIntervalFromScaled (1283408846523194091/500000000000000000:ℚ) (39632943275499,39712731330528)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935), powerIntervalFromScaled (251/256:ℚ) (9581009060952,9582899053989)⟩ ![
    ⟨⟨powerIntervalFromScaled (51251502073/25697472000:ℚ) (44422498845625,44730231588224), powerIntervalFromScaled (102711394583/51394944000:ℚ) (44617802234740,44927800377184)⟩,⟨powerIntervalFromScaled (2233905941143214459/1000000000000000000:ℚ) (32353723997521,32409251105257), powerIntervalFromScaled (573492081023178939/250000000000000000:ℚ) (33632312770661,33691941315646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (41776215991573,42053657335610), powerIntervalFromScaled (532406983589/274106368000:ℚ) (41954753680757,42234214553420)⟩,⟨powerIntervalFromScaled (1969277655738014459/1000000000000000000:ℚ) (26911151261198,26950087051044), powerIntervalFromScaled (506152435429078939/250000000000000000:ℚ) (28022858793680,28065062155828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131307/64000:ℚ) (47222945768414,47563538210297), powerIntervalFromScaled (263133/128000:ℚ) (47424760973880,47767752080683)⟩,⟨powerIntervalFromScaled (2513950633422114459/1000000000000000000:ℚ) (38446157530422,38521845950385), powerIntervalFromScaled (644490873610653939/250000000000000000:ℚ) (39884598583855,39965262703669)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9581009060952,9582899053989), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (102711394583/51394944000:ℚ) (44617802234740,44927800377184), powerIntervalFromScaled (5145989251/2569747200:ℚ) (44813565814954,45125838713123)⟩,⟨powerIntervalFromScaled (70128597962268071/31250000000000000:ℚ) (32569949576654,32626165166801), powerIntervalFromScaled (288056632564725489/125000000000000000:ℚ) (33857105941643,33917463014319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (41954753680757,42234214553420), powerIntervalFromScaled (400092821987/205579776000:ℚ) (42133700326311,42415188922988)⟩,⟨powerIntervalFromScaled (15451642807767799/7812500000000000:ℚ) (27081657577287,27121090226239), powerIntervalFromScaled (254173510188037989/125000000000000000:ℚ) (28200529714889,28243261349125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263133/128000:ℚ) (47424760973880,47767752080683), powerIntervalFromScaled (65913/32000:ℚ) (47627038454927,47972437758158)⟩,⟨powerIntervalFromScaled (78900344022080571/31250000000000000:ℚ) (38689026653492,38765549725113), powerIntervalFromScaled (323639120627662989/125000000000000000:ℚ) (40136838881592,40218383437831)⟩⟩]))

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (253/256:ℚ) (9747445288775,9748594381041)⟩ ![
    ⟨⟨powerIntervalFromScaled (5145989251/2569747200:ℚ) (44813565814954,45125838713123), powerIntervalFromScaled (103128175457/51394944000:ℚ) (45009789735527,45324346757856)⟩,⟨powerIntervalFromScaled (2254327341739787471/1000000000000000000:ℚ) (32786692961713,32843600793711), powerIntervalFromScaled (2314941226756802483/1000000000000000000:ℚ) (34082444692002,34143534255307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (42133700326311,42415188922988), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42313056057189,42596580584074)⟩,⟨powerIntervalFromScaled (1986340792875487471/1000000000000000000:ℚ) (27252460921830,27292392871935), powerIntervalFromScaled (2042164609378602483/1000000000000000000:ℚ) (28378517673602,28421780166637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65913/32000:ℚ) (47627038454927,47972437758158), powerIntervalFromScaled (264171/128000:ℚ) (47829778357320,48177595400792)⟩,⟨powerIntervalFromScaled (2535674605737087471/1000000000000000000:ℚ) (38932449941873,39009811811542), powerIntervalFromScaled (2600266091050402483/1000000000000000000:ℚ) (40389663185125,40472092547530)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9747445288775,9748594381041), powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311)⟩ ![
    ⟨⟨powerIntervalFromScaled (103128175457/51394944000:ℚ) (45009789735527,45324346757856), powerIntervalFromScaled (51668282947/25697472000:ℚ) (45206474145468,45523324672928)⟩,⟨powerIntervalFromScaled (2264542549650627841/1000000000000000000:ℚ) (33003953181361,33061557012680), powerIntervalFromScaled (93017312380917281/40000000000000000:ℚ) (34308328043482,34370154058559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42313056057189,42596580584074), powerIntervalFromScaled (3150337181/1612390400:ℚ) (42492821002130,42778389676208)⟩,⟨powerIntervalFromScaled (1994869181816827841/1000000000000000000:ℚ) (27423559968859,27463993656598), powerIntervalFromScaled (82037572394037281/40000000000000000:ℚ) (28556821315652,28600617248597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (264171/128000:ℚ) (47829778357320,48177595400792), powerIntervalFromScaled (26469/12800:ℚ) (48032980826585,48383225166396)⟩,⟨powerIntervalFromScaled (2546541411829927841/1000000000000000000:ℚ) (39176426424071,39254631236083), powerIntervalFromScaled (104456914354789281/40000000000000000:ℚ) (40643070515628,40726389052032)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311), powerIntervalFromScaled (255/256:ℚ) (9915428034785,9915816122253)⟩ ![
    ⟨⟨powerIntervalFromScaled (51668282947/25697472000:ℚ) (45206474145468,45523324672928), powerIntervalFromScaled (103544956331/51394944000:ℚ) (45403619193531,45722772619612)⟩,⟨powerIntervalFromScaled (2274760746256451443/1000000000000000000:ℚ) (33221729269355,33280032855496), powerIntervalFromScaled (2335927795598856127/1000000000000000000:ℚ) (34534755022867,34597321449068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (42492821002130,42778389676208), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (42672995289661,42960616338695)⟩,⟨powerIntervalFromScaled (2003395431922651443/1000000000000000000:ℚ) (27594953397925,27635891254222), powerIntervalFromScaled (2059712167507156127/1000000000000000000:ℚ) (28735439292362,28779771240733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/12800:ℚ) (48032980826585,48383225166396), powerIntervalFromScaled (265209/128000:ℚ) (48236646008004,48589327212527)⟩,⟨powerIntervalFromScaled (2557411414368151443/1000000000000000000:ℚ) (39420955133333,39500007029893), powerIntervalFromScaled (2622583254890356127/1000000000000000000:ℚ) (40897059898976,40981271975310)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9915428034785,9915816122253), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (103544956331/51394944000:ℚ) (45403619193531,45722772619612), powerIntervalFromScaled (6484584173/3212184000:ℚ) (45601225028220,45922690758913)⟩,⟨powerIntervalFromScaled (1142490959676437231/500000000000000000:ℚ) (33440020264480,33499027358970), powerIntervalFromScaled (469285234367326067/200000000000000000:ℚ) (34761724661946,34825035456822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (42672995289661,42960616338695), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42853579048098,43143260710612)⟩,⟨powerIntervalFromScaled (1005959764482937231/500000000000000000:ℚ) (27766639894051,27808084344271), powerIntervalFromScaled (413696633401306067/200000000000000000:ℚ) (28914370260496,28959240794215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265209/128000:ℚ) (48236646008004,48589327212527), powerIntervalFromScaled (519/250:ℚ) (48440774046625,48795901696482)⟩,⟨powerIntervalFromScaled (1284142300400087231/500000000000000000:ℚ) (39666035107591,39745938228808), powerIntervalFromScaled (526749453118706067/200000000000000000:ℚ) (41151630365701,41236740345986)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T0Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T0Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (20157456407,20742336930), powerIntervalFromScaled (51813019/171316480:ℚ) (746428597318,755408508687)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104324911469399511/200000000000000000:ℚ) (3859270901186,3864633133933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (473377589277,480079020097)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104728060597539511/200000000000000000:ℚ) (3881108472854,3886469067272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (519/2000:ℚ) (535399641363,542671110643)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104728060597539511/200000000000000000:ℚ) (3881108472854,3886469067272)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (746428597318,755408508687), powerIntervalFromScaled (10922290031/25697472000:ℚ) (1561991145806,1575412672963)⟩,⟨powerIntervalFromScaled (72871758203672221/200000000000000000:ℚ) (2283145220527,2288068383140), powerIntervalFromScaled (12927407380021139/20000000000000000:ℚ) (5281306407078,5286225641287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (473377589277,480079020097), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1141105308621,1152576729316)⟩,⟨powerIntervalFromScaled (81328477076612221/200000000000000000:ℚ) (2680973814668,2686125534216), powerIntervalFromScaled (13473509396103139/20000000000000000:ℚ) (5610864455706,5615594920954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/2000:ℚ) (535399641363,542671110643), powerIntervalFromScaled (1557/4000:ℚ) (1290613216240,1302848213763)⟩,⟨powerIntervalFromScaled (78323047387672221/200000000000000000:ℚ) (2537281460849,2542361294056), powerIntervalFromScaled (13349465291931139/20000000000000000:ℚ) (5535454194867,5540230405657)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (10922290031/25697472000:ℚ) (1561991145806,1575412672963), powerIntervalFromScaled (8331639081/17131648000:ℚ) (2092381800877,2107519593386)⟩,⟨powerIntervalFromScaled (50834537494984209/100000000000000000:ℚ) (3716390313605,3721758771947), powerIntervalFromScaled (647930300098459183/1000000000000000000:ℚ) (5299963377343,5304872708276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1141105308621,1152576729316), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1594410916818,1607958783879)⟩,⟨powerIntervalFromScaled (55830145590054209/100000000000000000:ℚ) (4262637209339,4267941122116), powerIntervalFromScaled (690018883816959183/1000000000000000000:ℚ) (5811116422979,5815718293683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/4000:ℚ) (1290613216240,1302848213763), powerIntervalFromScaled (3633/8000:ℚ) (1803311040460,1817602399994)⟩,⟨powerIntervalFromScaled (53733709428904209/100000000000000000:ℚ) (4030520108069,4035864738156), powerIntervalFromScaled (675068093055059183/1000000000000000000:ℚ) (5627841172666,5632561135046)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991)⟩ ![
    ⟨⟨powerIntervalFromScaled (8331639081/17131648000:ℚ) (2092381800877,2107519593386), powerIntervalFromScaled (3125892451/6046464000:ℚ) (2389106201558,2404920531248)⟩,⟨powerIntervalFromScaled (280885172017378563/500000000000000000:ℚ) (4301439442914,4306734723280), powerIntervalFromScaled (25305382813059971/40000000000000000:ℚ) (5117927000529,5122928815738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1594410916818,1607958783879), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1851912461310,1866360244608)⟩,⟨powerIntervalFromScaled (307813186349378563/500000000000000000:ℚ) (4917890904540,4922983449883), powerIntervalFromScaled (27297266349295971/40000000000000000:ℚ) (5717875644250,5722538663466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/8000:ℚ) (1803311040460,1817602399994), powerIntervalFromScaled (1557/3200:ℚ) (2094550502771,2109693913714)⟩,⟨powerIntervalFromScaled (295646502894078563/500000000000000000:ℚ) (4636132752038,4641332854939), powerIntervalFromScaled (26461665854727971/40000000000000000:ℚ) (5463636713167,5468455098328)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (3125892451/6046464000:ℚ) (2389106201558,2404920531248), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2707147856455,2723498425204)⟩,⟨powerIntervalFromScaled (567709319682247921/1000000000000000000:ℚ) (4368129238727,4373408492714), powerIntervalFromScaled (127638925812635673/200000000000000000:ℚ) (5183864904740,5188834292787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1851912461310,1866360244608), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2130309893116,2145544457648)⟩,⟨powerIntervalFromScaled (625504716437847921/1000000000000000000:ℚ) (5033764554248,5038805957987), powerIntervalFromScaled (138382800617595673/200000000000000000:ℚ) (5834480270454,5839066475849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/3200:ℚ) (2094550502771,2109693913714), powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494)⟩,⟨powerIntervalFromScaled (597531381353247921/1000000000000000000:ℚ) (4707865146733,4713040176973), powerIntervalFromScaled (133530039788375673/200000000000000000:ℚ) (5537600994480,5542375923583)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2707147856455,2723498425204), powerIntervalFromScaled (19813615343/34263296000:ℚ) (3046716599887,3063449411092)⟩,⟨powerIntervalFromScaled (569017353331988151/1000000000000000000:ℚ) (4382860949223,4388136462021), powerIntervalFromScaled (319568941379995103/500000000000000000:ℚ) (5195077622698,5200041374466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2130309893116,2145544457648), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2429833868654,2445727267712)⟩,⟨powerIntervalFromScaled (630789567669988151/1000000000000000000:ℚ) (5096105829422,5101118103995), powerIntervalFromScaled (348410839546945103/500000000000000000:ℚ) (5895121897038,5899666807740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2409423636864,2425277808494), powerIntervalFromScaled (8823/16000:ℚ) (2748191319820,2764598070605)⟩,⟨powerIntervalFromScaled (598902487380688151/1000000000000000000:ℚ) (4723677561290,4728846849428), powerIntervalFromScaled (334455152359545103/500000000000000000:ℚ) (5552897866941,5557663628386)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (19813615343/34263296000:ℚ) (3046716599887,3063449411092), powerIntervalFromScaled (6259118321/10278988800:ℚ) (3408012726145,3424960602519)⟩,⟨powerIntervalFromScaled (141424954282675783/250000000000000000:ℚ) (4345527849723,4350812702540), powerIntervalFromScaled (79433809963696823/125000000000000000:ℚ) (5151525269628,5156510715500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2429833868654,2445727267712), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2750703359974,2767113457056)⟩,⟨powerIntervalFromScaled (157871132919250783/250000000000000000:ℚ) (5104321827010,5109330179430), powerIntervalFromScaled (87144844104109323/125000000000000000:ℚ) (5899294220874,5903836256846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8823/16000:ℚ) (2748191319820,2764598070605), powerIntervalFromScaled (4671/8000:ℚ) (3111101213462,3127886181552)⟩,⟨powerIntervalFromScaled (148851814806850783/250000000000000000:ℚ) (4683401659571,4688585420813), powerIntervalFromScaled (83165375964534323/125000000000000000:ℚ) (5509385523559,5514177200952)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (6259118321/10278988800:ℚ) (3408012726145,3424960602519), powerIntervalFromScaled (65741520391/102789888000:ℚ) (3791227896779,3808210953373)⟩,⟨powerIntervalFromScaled (557764200202709201/1000000000000000000:ℚ) (4256637541545,4261942743227), powerIntervalFromScaled (627201069644564319/1000000000000000000:ℚ) (5053748642798,5058780830799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2750703359974,2767113457056), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3093126885791,3109897917017)⟩,⟨powerIntervalFromScaled (627595503838309201/1000000000000000000:ℚ) (5058398910411,5063428937386), powerIntervalFromScaled (692932006261664319/1000000000000000000:ℚ) (5847042894552,5851620620386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4671/8000:ℚ) (3111101213462,3127886181552), powerIntervalFromScaled (9861/16000:ℚ) (3498389156679,3515362442357)⟩,⟨powerIntervalFromScaled (587049051304309201/1000000000000000000:ℚ) (4587532996422,4592749168457), powerIntervalFromScaled (656892220912864319/1000000000000000000:ℚ) (5407551389877,5412401754897)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (65741520391/102789888000:ℚ) (3791227896779,3808210953373), powerIntervalFromScaled (5740988131/8565824000:ℚ) (4196545920961,4213371999273)⟩,⟨powerIntervalFromScaled (272610099619949379/500000000000000000:ℚ) (4117318850545,4122650477821), powerIntervalFromScaled (122868184451931719/200000000000000000:ℚ) (4902875387174,4907974270410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3093126885791,3109897917017), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3457303552712,3474266638343)⟩,⟨powerIntervalFromScaled (309565367666449379/500000000000000000:ℚ) (4958899542726,4963974438853), powerIntervalFromScaled (136830204671691719/200000000000000000:ℚ) (5738963380239,5743612762468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9861/16000:ℚ) (3498389156679,3515362442357), powerIntervalFromScaled (519/800:ℚ) (3910280343079,3927237093005)⟩,⟨powerIntervalFromScaled (286916844933349379/500000000000000000:ℚ) (4437239940675,4442501020471), powerIntervalFromScaled (128724959253931719/200000000000000000:ℚ) (5248519635844,5253456040587)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (5740988131/8565824000:ℚ) (4196545920961,4213371999273), powerIntervalFromScaled (37596265967/51394944000:ℚ) (5074190476748,5090078999091)⟩,⟨powerIntervalFromScaled (483132803709682913/1000000000000000000:ℚ) (3449856487862,3455214897811), powerIntervalFromScaled (77208436246089613/125000000000000000:ℚ) (4941763297239,4946845628791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3457303552712,3474266638343), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4251670886305,4268461277744)⟩,⟨powerIntervalFromScaled (565294575844382913/1000000000000000000:ℚ) (4340974494999,4346260455063), powerIntervalFromScaled (86448965849202113/125000000000000000:ℚ) (5830505016145,5835093896563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/800:ℚ) (3910280343079,3927237093005), powerIntervalFromScaled (5709/8000:ℚ) (4808725886657,4824977816903)⟩,⟨powerIntervalFromScaled (509642921928482913/1000000000000000000:ℚ) (3730276253371,3735644453252), powerIntervalFromScaled (80786755969614613/125000000000000000:ℚ) (5280394129864,5285313845856)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (37596265967/51394944000:ℚ) (5074190476748,5090078999091), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6042283479080,6056327984011)⟩,⟨powerIntervalFromScaled (215316015848271109/500000000000000000:ℚ) (2915487029040,2920732187135), powerIntervalFromScaled (564588346889430903/1000000000000000000:ℚ) (4333042806939,4338330679130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4251670886305,4268461277744), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5135240837553,5151036621218)⟩,⟨powerIntervalFromScaled (260580583987921109/500000000000000000:ℚ) (3854256289548,3859618873106), powerIntervalFromScaled (646840305933730903/1000000000000000000:ℚ) (5286924719806,5291840981861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/8000:ℚ) (4808725886657,4824977816903), powerIntervalFromScaled (1557/2000:ℚ) (5808061397533,5822622208387)⟩,⟨powerIntervalFromScaled (227001304629471109/500000000000000000:ℚ) (3149844149255,3155155162488), powerIntervalFromScaled (591134805898530903/1000000000000000000:ℚ) (4634318215449,4639518931709)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6042283479080,6056327984011), powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (261730826046112769/500000000000000000:ℚ) (3879171484798,3884532231792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5135240837553,5151036621218), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762)⟩,⟨powerIntervalFromScaled (22470880736488469/200000000000000000:ℚ) (408364967671,410274018982), powerIntervalFromScaled (307082958122462769/500000000000000000:ℚ) (4900832242706,4905931983156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5808061397533,5822622208387), powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (273441930123462769/500000000000000000:ℚ) (4135711623652,4141040151111)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462), powerIntervalFromScaled (16487325149/12848736000:ℚ) (17135862213305,17178643195484)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1475435798871/2500000000000:ℚ) (4623306361930,4628510778240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15527013717008,15558674784502)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2140887392251/5000000000000:ℚ) (2891207705029,2896444505841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462), powerIntervalFromScaled (519/400:ℚ) (17551405968688,17597176309980)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (316013815499/500000000000:ℚ) (5110745365957,5115750638480)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (16487325149/12848736000:ℚ) (17135862213305,17178643195484), powerIntervalFromScaled (12041662493/8565824000:ℚ) (20868987360444,20940186679963)⟩,⟨powerIntervalFromScaled (450346924949282913/1000000000000000000:ℚ) (3112808384541,3118110733312), powerIntervalFromScaled (910646062560530903/1000000000000000000:ℚ) (8720271187376,8722012754556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15527013717008,15558674784502), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19076387539924,19133513618974)⟩,⟨powerIntervalFromScaled (289462075319582913/1000000000000000000:ℚ) (1630529108959,1634847450572), powerIntervalFromScaled (729978756461630903/1000000000000000000:ℚ) (6309979043093,6314217541069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/400:ℚ) (17551405968688,17597176309980), powerIntervalFromScaled (5709/4000:ℚ) (21563542625229,21640391437314)⟩,⟨powerIntervalFromScaled (491901300487582913/1000000000000000000:ℚ) (3541839549539,3547204708111), powerIntervalFromScaled (980666538295630903/1000000000000000000:ℚ) (9718428840450,9718833634080)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (12041662493/8565824000:ℚ) (20868987360444,20940186679963), powerIntervalFromScaled (75400312139/51394944000:ℚ) (22884315812494,22972193195774)⟩,⟨powerIntervalFromScaled (770104031584409201/1000000000000000000:ℚ) (6823794974006,6827599109785), powerIntervalFromScaled (207060606302991719/200000000000000000:ℚ) (10519885852777,10520664552632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19076387539924,19133513618974), powerIntervalFromScaled (72457755163/51394944000:ℚ) (20998838422061,21071085852942)⟩,⟨powerIntervalFromScaled (590844049532409201/1000000000000000000:ℚ) (4630983855895,4636185696551), powerIntervalFromScaled (169038459446351719/200000000000000000:ℚ) (7818773751627,7821579870805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/4000:ℚ) (21563542625229,21640391437314), powerIntervalFromScaled (11937/8000:ℚ) (23736640202280,23831824877933)⟩,⟨powerIntervalFromScaled (839559558062909201/1000000000000000000:ℚ) (7742659709858,7745549009196), powerIntervalFromScaled (224253239946171719/200000000000000000:ℚ) (11819959264106,11822845978943)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (75400312139/51394944000:ℚ) (22884315812494,22972193195774), powerIntervalFromScaled (1963766233/1284873600:ℚ) (24999738477560,25106013577612)⟩,⟨powerIntervalFromScaled (908413875690588151/1000000000000000000:ℚ) (8689017759607,8690798589983), powerIntervalFromScaled (149420437182434323/125000000000000000:ℚ) (12978194268027,12983136245875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (20998838422061,21071085852942), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23020747858497,23109785100847)⟩,⟨powerIntervalFromScaled (719866136647288151/1000000000000000000:ℚ) (6182506603653,6186843608290), powerIntervalFromScaled (124467581222871823/125000000000000000:ℚ) (9937748768671,9937839268222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/8000:ℚ) (23736640202280,23831824877933), powerIntervalFromScaled (1557/1000:ℚ) (26022163613130,26137635019561)⟩,⟨powerIntervalFromScaled (993646314669188151/1000000000000000000:ℚ) (9907184802921,9907319528108), powerIntervalFromScaled (162315705206796823/125000000000000000:ℚ) (14646433367593,14654598470078)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/1284873600:ℚ) (24999738477560,25106013577612), powerIntervalFromScaled (27233662167/17131648000:ℚ) (27215913194335,27342358931076)⟩,⟨powerIntervalFromScaled (523428122457778563/500000000000000000:ℚ) (10691818714151,10692863302868), powerIntervalFromScaled (271192228465315673/200000000000000000:ℚ) (15602373663001,15612513257559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23020747858497,23109785100847), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25142795600357,25250345868348)⟩,⟨powerIntervalFromScaled (424478591504628563/500000000000000000:ℚ) (7869779071841,7872528845920), powerIntervalFromScaled (229351967210755673/200000000000000000:ℚ) (12214597031813,12218166148896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/1000:ℚ) (26022163613130,26137635019561), powerIntervalFromScaled (519/320:ℚ) (28420881233989,28558652602978)⟩,⟨powerIntervalFromScaled (574549379236278563/500000000000000000:ℚ) (12251007477077,12254640503852), powerIntervalFromScaled (295518101903355673/200000000000000000:ℚ) (17688443540742,17703182980734)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836)⟩ ![
    ⟨⟨powerIntervalFromScaled (27233662167/17131648000:ℚ) (27215913194335,27342358931076), powerIntervalFromScaled (166552310183/102789888000:ℚ) (28361982139805,28499194275664)⟩,⟨powerIntervalFromScaled (307040099615770279/250000000000000000:ℚ) (13501638237253,13507559534686), powerIntervalFromScaled (1398668842245459183/1000000000000000000:ℚ) (16325429807801,16337120123509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25142795600357,25250345868348), powerIntervalFromScaled (3150337181/2015488000:ℚ) (26241577311518,26359046970962)⟩,⟨powerIntervalFromScaled (255212159766320279/250000000000000000:ℚ) (10306020700169,10306474408148), powerIntervalFromScaled (1184654111775259183/1000000000000000000:ℚ) (12808690454962,12813321867690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/320:ℚ) (28420881233989,28558652602978), powerIntervalFromScaled (26469/16000:ℚ) (29662920703718,29812616005902)⟩,⟨powerIntervalFromScaled (337164300607120279/250000000000000000:ℚ) (15479753956626,15489635374272), powerIntervalFromScaled (1530011015269259183/1000000000000000000:ℚ) (18612609117178,18629504210450)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (166552310183/102789888000:ℚ) (28361982139805,28499194275664), powerIntervalFromScaled (42425661841/25697472000:ℚ) (29533475990046,29681917060297)⟩,⟨powerIntervalFromScaled (129991554826894209/100000000000000000:ℚ) (14669340650341,14677552023008), powerIntervalFromScaled (369165605084882789/250000000000000000:ℚ) (17672215656613,17686917865343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (26241577311518,26359046970962), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27365637997291,27493477670576)⟩,⟨powerIntervalFromScaled (108787506544024209/100000000000000000:ℚ) (11309299751052,11311332150356), powerIntervalFromScaled (314454620341857789/250000000000000000:ℚ) (13980569762969,13987413149011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/16000:ℚ) (29662920703718,29812616005902), powerIntervalFromScaled (6747/4000:ℚ) (30933534988539,31095680104166)⟩,⟨powerIntervalFromScaled (143000940466024209/100000000000000000:ℚ) (16862565021261,16875437784003), powerIntervalFromScaled (404509681181607789/250000000000000000:ℚ) (20197479013302,20218225548060)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (42425661841/25697472000:ℚ) (29533475990046,29681917060297), powerIntervalFromScaled (11523532303/6852659200:ℚ) (30730471090470,30890609885368)⟩,⟨powerIntervalFromScaled (685826917894584777/500000000000000000:ℚ) (15866854745569,15877555994867), powerIntervalFromScaled (31093884345393139/20000000000000000:ℚ) (19052880503882,19070826383610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27365637997291,27493477670576), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28515056323057,28653723047297)⟩,⟨powerIntervalFromScaled (577435018256834777/500000000000000000:ℚ) (12340996143808,12344787802015), powerIntervalFromScaled (26620110669251139/20000000000000000:ℚ) (15184678577110,15193944559070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6747/4000:ℚ) (30933534988539,31095680104166), powerIntervalFromScaled (27507/16000:ℚ) (32232813010125,32407941125095)⟩,⟨powerIntervalFromScaled (755829867819234777/500000000000000000:ℚ) (18287391489675,18303520163643), powerIntervalFromScaled (34128546824847139/20000000000000000:ℚ) (21829344998599,21854247491315)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (11523532303/6852659200:ℚ) (30730471090470,30890609885368), powerIntervalFromScaled (88001660863/51394944000:ℚ) (31953042605003,32125354088085)⟩,⟨powerIntervalFromScaled (1443362831258482113/1000000000000000000:ℚ) (17093085156631,17106473113057), powerIntervalFromScaled (816374974369823427/500000000000000000:ℚ) (20466300500243,20487718775777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28515056323057,28653723047297), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29689909693405,29839866833739)⟩,⟨powerIntervalFromScaled (1221821354517182113/1000000000000000000:ℚ) (13399957803767,13405686505314), powerIntervalFromScaled (702100611652523427/500000000000000000:ℚ) (16419848219711,16431744537627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27507/16000:ℚ) (32232813010125,32407941125095), powerIntervalFromScaled (14013/8000:ℚ) (33560842264976,33749493771969)⟩,⟨powerIntervalFromScaled (1593597023223982113/1000000000000000000:ℚ) (19753338041375,19772986251572), powerIntervalFromScaled (897581958564023427/500000000000000000:ℚ) (23507301562023,23536663705905)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480)⟩ ![
    ⟨⟨powerIntervalFromScaled (88001660863/51394944000:ℚ) (31953042605003,32125354088085), powerIntervalFromScaled (118385660211/68526592000:ℚ) (32573942692942,32752520538872)⟩,⟨powerIntervalFromScaled (38516284778470847/25000000000000000:ℚ) (18802002015628,18819347281160), powerIntervalFromScaled (1647445196292637637/1000000000000000000:ℚ) (20735946736227,20758044007023)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29689909693405,29839866833739), powerIntervalFromScaled (343386752729/205579776000:ℚ) (30286898375221,30442676440004)⟩,⟨powerIntervalFromScaled (32858452499475847/25000000000000000:ℚ) (14907706329950,14916402266329), powerIntervalFromScaled (1416460786405837637/1000000000000000000:ℚ) (16629686987523,16642043970852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14013/8000:ℚ) (33560842264976,33749493771969), powerIntervalFromScaled (56571/32000:ℚ) (34235665569975,34431283646088)⟩,⟨powerIntervalFromScaled (42535783928403347/25000000000000000:ℚ) (21736045297230,21760705232740), powerIntervalFromScaled (1815321507014237637/1000000000000000000:ℚ) (23893897016648,23924311982242)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (118385660211/68526592000:ℚ) (32573942692942,32752520538872), powerIntervalFromScaled (179153658907/102789888000:ℚ) (33201264555408,33386229784293)⟩,⟨powerIntervalFromScaled (788560391621362461/500000000000000000:ℚ) (19455704514755,19474624863295), powerIntervalFromScaled (421455728978883163/250000000000000000:ℚ) (21445372311127,21469280336225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343386752729/205579776000:ℚ) (30286898375221,30442676440004), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30890274295572,31051991461193)⟩,⟨powerIntervalFromScaled (674208175735312461/500000000000000000:ℚ) (15475715713039,15485588652244), powerIntervalFromScaled (363099770901383163/250000000000000000:ℚ) (17249636985138,17263377420459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56571/32000:ℚ) (34235665569975,34431283646088), powerIntervalFromScaled (5709/3200:ℚ) (34917708873525,35120431276250)⟩,⟨powerIntervalFromScaled (871646535473012461/500000000000000000:ℚ) (22521691480933,22548411990108), powerIntervalFromScaled (464810766277808163/250000000000000000:ℚ) (24743106308405,24775865897619)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507)⟩ ![
    ⟨⟨powerIntervalFromScaled (179153658907/102789888000:ℚ) (33201264555408,33386229784293), powerIntervalFromScaled (72291530999/41115955200:ℚ) (33835017272784,34026491654508)⟩,⟨powerIntervalFromScaled (1613578030562163117/1000000000000000000:ℚ) (20116189572951,20136734007099), powerIntervalFromScaled (13793580244109021/8000000000000000:ℚ) (22162221680750,22187994314979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30890274295572,31051991461193), powerIntervalFromScaled (116562475697/68526592000:ℚ) (31500046794405,31667822005069)⟩,⟨powerIntervalFromScaled (1382479004578563117/1000000000000000000:ℚ) (16050115064449,16061209278150), powerIntervalFromScaled (11906644524557821/8000000000000000:ℚ) (17876577590739,17891750248101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/3200:ℚ) (34917708873525,35120431276250), powerIntervalFromScaled (57609/32000:ℚ) (35606982733303,35816948094536)⟩,⟨powerIntervalFromScaled (1785222462373863117/1000000000000000000:ℚ) (23317371782973,23346220089290), powerIntervalFromScaled (15225945396131421/8000000000000000:ℚ) (25603155200189,25638332848178)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (72291530999/41115955200:ℚ) (33835017272784,34026491654508), powerIntervalFromScaled (7595999837/4282912000:ℚ) (34475209858636,34673315908197)⟩,⟨powerIntervalFromScaled (330004357118612221/200000000000000000:ℚ) (20783339720090,20805556863367), powerIntervalFromScaled (1762567551255021829/1000000000000000000:ℚ) (22886374551119,22914065266864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (31500046794405,31667822005069), powerIntervalFromScaled (22052360267/12848736000:ℚ) (32116225140613,32290178103410)⟩,⟨powerIntervalFromScaled (283304947551032221/200000000000000000:ℚ) (16630783802260,16643143203685), powerIntervalFromScaled (1524253770776321829/1000000000000000000:ℚ) (18510385807247,18527039094113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57609/32000:ℚ) (35606982733303,35816948094536), powerIntervalFromScaled (3633/2000:ℚ) (36303497626670,36520845447092)⟩,⟨powerIntervalFromScaled (365443666328992221/200000000000000000:ℚ) (24122993572247,24154036772391), powerIntervalFromScaled (1947320505144521829/1000000000000000000:ℚ) (26473950001653,26511619032035)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567)⟩ ![
    ⟨⟨powerIntervalFromScaled (7595999837/4282912000:ℚ) (34475209858636,34673315908197), powerIntervalFromScaled (367758329357/205579776000:ℚ) (35121851260779,35326712233699)⟩,⟨powerIntervalFromScaled (1686450734112596977/1000000000000000000:ℚ) (21457040201160,21480978298041), powerIntervalFromScaled (360186305271519511/200000000000000000:ℚ) (23617713294525,23647375181282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (32116225140613,32290178103410), powerIntervalFromScaled (355988101453/205579776000:ℚ) (32738818533206,32919069713257)⟩,⟨powerIntervalFromScaled (1450552262310296977/1000000000000000000:ℚ) (17217604465206,17231272608956), powerIntervalFromScaled (312033454862679511/200000000000000000:ℚ) (19150941674068,19169123634691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/2000:ℚ) (36303497626670,36520845447092), powerIntervalFromScaled (58647/32000:ℚ) (37007263951991,37232134595534)⟩,⟨powerIntervalFromScaled (1869279510915996977/1000000000000000000:ℚ) (24938466847407,24971771910521), powerIntervalFromScaled (398294752508219511/200000000000000000:ℚ) (27355399598723,27395633222365)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (367758329357/205579776000:ℚ) (35121851260779,35326712233699), powerIntervalFromScaled (185454333269/102789888000:ℚ) (35774950362318,35986690250118)⟩,⟨powerIntervalFromScaled (430715898441901307/250000000000000000:ℚ) (22137178839255,22162885755304), powerIntervalFromScaled (919644019748967951/500000000000000000:ℚ) (24356122818239,24387808582263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (32738818533206,32919069713257), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33367836102458,33554506718133)⟩,⟨powerIntervalFromScaled (371140080252576307/250000000000000000:ℚ) (17810462538443,17825482620422), powerIntervalFromScaled (798034843149717951/500000000000000000:ℚ) (19798128102450,19817886417376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58647/32000:ℚ) (37007263951991,37232134595534), powerIntervalFromScaled (29583/16000:ℚ) (37718292029933,37950826718326)⟩,⟨powerIntervalFromScaled (477851215722201307/250000000000000000:ℚ) (25763704096599,25799337863610), powerIntervalFromScaled (1017850843159367951/500000000000000000:ℚ) (28247415319411,28290286633304)⟩⟩])

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650)⟩ ![
    ⟨⟨powerIntervalFromScaled (185454333269/102789888000:ℚ) (35774950362318,35986690250118), powerIntervalFromScaled (7334490269/4030976000:ℚ) (36434515982664,36653259508407)⟩,⟨powerIntervalFromScaled (35185182254923443/20000000000000000:ℚ) (22823645908617,22851169130680), powerIntervalFromScaled (93881785415846549/50000000000000000:ℚ) (25101490442644,25135252406688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33367836102458,33554506718133), powerIntervalFromScaled (72457755163/41115955200:ℚ) (34003286911022,34196498929230)⟩,⟨powerIntervalFromScaled (30370953735203443/20000000000000000:ℚ) (18409246293336,18425661150788), powerIntervalFromScaled (81597982519961549/50000000000000000:ℚ) (20451830723735,20473212709417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29583/16000:ℚ) (37718292029933,37950826718326), powerIntervalFromScaled (11937/6400:ℚ) (38436592104726,38676932912122)⟩,⟨powerIntervalFromScaled (39071865590153443/20000000000000000:ℚ) (26598620167651,26636649350677), powerIntervalFromScaled (104000152434421549/50000000000000000:ℚ) (29149910809391,29195492795623)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650), powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890)⟩ ![
    ⟨⟨powerIntervalFromScaled (7334490269/4030976000:ℚ) (36434515982664,36653259508407), powerIntervalFromScaled (751268344619/411159552000:ℚ) (36766726476284,36989018819550)⟩,⟨powerIntervalFromScaled (181050915371050759/100000000000000000:ℚ) (23801421879745,23831584167178), powerIntervalFromScaled (941116057863893731/500000000000000000:ℚ) (25191305883274,25225320233255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (34003286911022,34196498929230), powerIntervalFromScaled (242575962937/137053184000:ℚ) (34323427593902,34519956283613)⟩,⟨powerIntervalFromScaled (156738624654630759/100000000000000000:ℚ) (19280527128986,19299022191703), powerIntervalFromScaled (817662931067043731/500000000000000000:ℚ) (20513485966669,20535022686222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/6400:ℚ) (38436592104726,38676932912122), powerIntervalFromScaled (119889/64000:ℚ) (38798472321664,39042769731305)⟩,⟨powerIntervalFromScaled (201071676591670759/100000000000000000:ℚ) (27742394318694,27783767133184), powerIntervalFromScaled (1043803603451643731/500000000000000000:ℚ) (29305718671940,29351772810833)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (751268344619/411159552000:ℚ) (36766726476284,36989018819550), powerIntervalFromScaled (3772093409/2055797760:ℚ) (37100556878527,37326429492422)⟩,⟨powerIntervalFromScaled (1828857117890601519/1000000000000000000:ℚ) (24154605597536,24185735735850), powerIntervalFromScaled (1901231363355346313/1000000000000000000:ℚ) (25563629448287,25598695029543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (242575962937/137053184000:ℚ) (34323427593902,34519956283613), powerIntervalFromScaled (91359778249/51394944000:ℚ) (34645179955013,34845056086559)⟩,⟨powerIntervalFromScaled (1584527229652401519/1000000000000000000:ℚ) (19589321204222,19608567493352), powerIntervalFromScaled (1653094022769046313/1000000000000000000:ℚ) (20839894086924,20862254481879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119889/64000:ℚ) (38798472321664,39042769731305), powerIntervalFromScaled (15051/8000:ℚ) (39162174345387,39410464193077)⟩,⟨powerIntervalFromScaled (2032031702428601519/1000000000000000000:ℚ) (28173053883755,28215703716181), powerIntervalFromScaled (2109634833420846313/1000000000000000000:ℚ) (29758536406814,29805969607804)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883)⟩ ![
    ⟨⟨powerIntervalFromScaled (3772093409/2055797760:ℚ) (37100556878527,37326429492422), powerIntervalFromScaled (252523006327/137053184000:ℚ) (37436008274342,37665492702188)⟩,⟨powerIntervalFromScaled (1847200251126596973/1000000000000000000:ℚ) (24509332339870,24541442170033), powerIntervalFromScaled (30003553957067473/15625000000000000:ℚ) (25937609277872,25973738762028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (34645179955013,34845056086559), powerIntervalFromScaled (734028563173/411159552000:ℚ) (34968545108649,35171799544632)⟩,⟨powerIntervalFromScaled (1601662558775196973/1000000000000000000:ℚ) (19899555905194,19919564101853), powerIntervalFromScaled (26107158398386223/15625000000000000:ℚ) (21167848126348,21191043636507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15051/8000:ℚ) (39162174345387,39410464193077), powerIntervalFromScaled (120927/64000:ℚ) (39527699435468,39780017662088)⟩,⟨powerIntervalFromScaled (2053361997812596973/1000000000000000000:ℚ) (28606112837772,28650056526788), powerIntervalFromScaled (33307499206911223/15625000000000000:ℚ) (30213900379460,30262730576184)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883), powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567)⟩ ![
    ⟨⟨powerIntervalFromScaled (252523006327/137053184000:ℚ) (37436008274342,37665492702188), powerIntervalFromScaled (380359678081/205579776000:ℚ) (37773081744883,38006209619950)⟩,⟨powerIntervalFromScaled (1865538406291443977/1000000000000000000:ℚ) (24865589174426,24898690489857), powerIntervalFromScaled (969610112839094557/500000000000000000:ℚ) (26313232166458,26350438177480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (34968545108649,35171799544632), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35293524165075,35500187860089)⟩,⟨powerIntervalFromScaled (1618792089722143977/1000000000000000000:ℚ) (20211218161413,20231998901613), powerIntervalFromScaled (844309024846044557/500000000000000000:ℚ) (21497334758511,21521376778413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120927/64000:ℚ) (39527699435468,39780017662088), powerIntervalFromScaled (60723/32000:ℚ) (39895048846926,40151431498117)⟩,⟨powerIntervalFromScaled (2074707522404043977/1000000000000000000:ℚ) (29041561297636,29086815665480), powerIntervalFromScaled (1076871206747444557/500000000000000000:ℚ) (30671800623843,30722045735354)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567), powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012)⟩ ![
    ⟨⟨powerIntervalFromScaled (380359678081/205579776000:ℚ) (37773081744883,38006209619950), powerIntervalFromScaled (763869693343/411159552000:ℚ) (38111778367529,38348581412774)⟩,⟨powerIntervalFromScaled (470967859478912943/250000000000000000:ℚ) (25223363296742,25257467843336), powerIntervalFromScaled (3059702379202217/1562500000000000:ℚ) (26690485035241,26728780149435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35293524165075,35500187860089), powerIntervalFromScaled (148065847507/82231910400:ℚ) (35620118230560,35830222230911)⟩,⟨powerIntervalFromScaled (408978919983712943/250000000000000000:ℚ) (20524295044783,20545858919453), powerIntervalFromScaled (10664835028144493/6250000000000000:ℚ) (21828340797735,21853240676653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60723/32000:ℚ) (39895048846926,40151431498117), powerIntervalFromScaled (24393/12800:ℚ) (40264223830266,40524707056104)⟩,⟨powerIntervalFromScaled (524017037029987943/250000000000000000:ℚ) (29479389501846,29525971354322), powerIntervalFromScaled (6799444021945059/3125000000000000:ℚ) (31132227294308,31183905225025)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (763869693343/411159552000:ℚ) (38111778367529,38348581412774), powerIntervalFromScaled (63918335877/34263296000:ℚ) (38452099215921,38692609243722)⟩,⟨powerIntervalFromScaled (951099601076996059/500000000000000000:ℚ) (25582642027348,25617761503502), powerIntervalFromScaled (988597594052432131/500000000000000000:ℚ) (27069354929396,27108751675413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (35620118230560,35830222230911), powerIntervalFromScaled (185869893679/102789888000:ℚ) (35948328407410,36161903850839)⟩,⟨powerIntervalFromScaled (826516594228546059/500000000000000000:ℚ) (20838773766126,20861131321136), powerIntervalFromScaled (862062324408282131/500000000000000000:ℚ) (22160853195720,22186622237658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24393/12800:ℚ) (40264223830266,40524707056104), powerIntervalFromScaled (30621/16000:ℚ) (40635225631510,40899845686192)⟩,⟨powerIntervalFromScaled (1058721874213846059/500000000000000000:ℚ) (29919587807627,29967513934080), powerIntervalFromScaled (1098959416175932131/500000000000000000:ℚ) (31595170662757,31648299302422)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579)⟩ ![
    ⟨⟨powerIntervalFromScaled (63918335877/34263296000:ℚ) (38452099215921,38692609243722), powerIntervalFromScaled (154034073541/82231910400:ℚ) (38794045359986,39038294271880)⟩,⟨powerIntervalFromScaled (1920521556754804749/1000000000000000000:ℚ) (25943412809024,25979558865670), powerIntervalFromScaled (998088533735513263/500000000000000000:ℚ) (27449829015369,27490339874208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (35948328407410,36161903850839), powerIntervalFromScaled (248876637299/137053184000:ℚ) (36278155793998,36495233909404)⟩,⟨powerIntervalFromScaled (1670144475903704749/1000000000000000000:ℚ) (21154641671844,21177803408025), powerIntervalFromScaled (870935515611713263/500000000000000000:ℚ) (22494859038259,22521508501956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30621/16000:ℚ) (40635225631510,40899845686192), powerIntervalFromScaled (123003/64000:ℚ) (41008055492235,41276848733767)⟩,⟨powerIntervalFromScaled (2138834198313704749/1000000000000000000:ℚ) (30362146688119,30411433861416), powerIntervalFromScaled (1110016256829863263/500000000000000000:ℚ) (32060621115905,32115218339538)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (154034073541/82231910400:ℚ) (38794045359986,39038294271880), powerIntervalFromScaled (386660352443/205579776000:ℚ) (39137617865966,39385637652390)⟩,⟨powerIntervalFromScaled (96941918051445249/50000000000000000:ℚ) (26305663204132,26342847444766), powerIntervalFromScaled (201515500802939097/100000000000000000:ℚ) (27831894578271,27873531983290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (36278155793998,36495233909404), powerIntervalFromScaled (22052360267/12092928000:ℚ) (36609601484793,36830213591960)⟩,⟨powerIntervalFromScaled (84362470221505249/50000000000000000:ℚ) (21471886240679,21495862613854), powerIntervalFromScaled (175961260198639097/100000000000000000:ℚ) (22830345542102,22857886641032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123003/64000:ℚ) (41008055492235,41276848733767), powerIntervalFromScaled (61761/32000:ℚ) (41382714649607,41655717539488)⟩,⟨powerIntervalFromScaled (108011968712690249/50000000000000000:ℚ) (30807056729678,30857721706186), powerIntervalFromScaled (224216299673919097/100000000000000000:ℚ) (32528569152627,32584652820482)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684)⟩ ![
    ⟨⟨powerIntervalFromScaled (386660352443/205579776000:ℚ) (39137617865966,39385637652390), powerIntervalFromScaled (258823680689/137053184000:ℚ) (39482817796446,39734640536478)⟩,⟨powerIntervalFromScaled (489287368955029751/250000000000000000:ℚ) (26669380892036,26707614872751), powerIntervalFromScaled (1017064429341683191/500000000000000000:ℚ) (28215539019340,28258315356260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (36609601484793,36830213591960), powerIntervalFromScaled (752930586259/411159552000:ℚ) (36942666570393,37166844079719)⟩,⟨powerIntervalFromScaled (426086959425704751/250000000000000000:ℚ) (21790495080604,21815296501611), powerIntervalFromScaled (888674606503733191/500000000000000000:ℚ) (23167300051901,23195743954283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61761/32000:ℚ) (41382714649607,41655717539488), powerIntervalFromScaled (124041/64000:ℚ) (41759204336414,42036453439328)⟩,⟨powerIntervalFromScaled (545414788546054751/250000000000000000:ℚ) (31254308629267,31306368148836), powerIntervalFromScaled (1132155074484183191/500000000000000000:ℚ) (32999005381384,33056593338915)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (258823680689/137053184000:ℚ) (39482817796446,39734640536478), powerIntervalFromScaled (48726336203/25697472000:ℚ) (39829646210380,40085304071487)⟩,⟨powerIntervalFromScaled (197545476347673411/100000000000000000:ℚ) (27034553666622,27073848896144), powerIntervalFromScaled (2053098469968092647/1000000000000000000:ℚ) (28600749853514,28644677460433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (36942666570393,37166844079719), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37277352137554,37505126549778)⟩,⟨powerIntervalFromScaled (172143964087143411/100000000000000000:ℚ) (22110455925830,22136092760555), powerIntervalFromScaled (1795080717797192647/1000000000000000000:ℚ) (23505710037289,23535067866086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124041/64000:ℚ) (41759204336414,42036453439328), powerIntervalFromScaled (1557/800:ℚ) (42137525781102,42419057764610)⟩,⟨powerIntervalFromScaled (220309341747353411/100000000000000000:ℚ) (31703893191929,31757363977877), powerIntervalFromScaled (2286473839280392647/1000000000000000000:ℚ) (33471920517769,33531030595586)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575)⟩ ![
    ⟨⟨powerIntervalFromScaled (48726336203/25697472000:ℚ) (39829646210380,40085304071487), powerIntervalFromScaled (782771716429/411159552000:ℚ) (40178104163120,40437629400900)⟩,⟨powerIntervalFromScaled (79750163512891913/40000000000000000:ℚ) (27401169433865,27441537373580), powerIntervalFromScaled (103603184700928587/50000000000000000:ℚ) (28987514707035,29032605874439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37277352137554,37505126549778), powerIntervalFromScaled (759231260621/411159552000:ℚ) (37613659269218,37845062175156)⟩,⟨powerIntervalFromScaled (69540987221587913/40000000000000000:ℚ) (22431756633885,22458239203289), powerIntervalFromScaled (90640348572208587/50000000000000000:ℚ) (23845563090035,23875845922970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/800:ℚ) (42137525781102,42419057764610), powerIntervalFromScaled (125079/64000:ℚ) (42517680207804,42803531842041)⟩,⟨powerIntervalFromScaled (88981681795779913/40000000000000000:ℚ) (32155801328330,32210700087425), powerIntervalFromScaled (115432696906633587/50000000000000000:ℚ) (33947305382085,34007955395918)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (782771716429/411159552000:ℚ) (40178104163120,40437629400900), powerIntervalFromScaled (26197401787/13705318400:ℚ) (40528192706442,40791617664371)⟩,⟨powerIntervalFromScaled (251505914266177939/125000000000000000:ℚ) (27769216209506,27810668273505), powerIntervalFromScaled (2091024384540403023/1000000000000000000:ℚ) (29375821315169,29422088285945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (37613659269218,37845062175156), powerIntervalFromScaled (381190798901/205579776000:ℚ) (37951589044542,38186652124821)⟩,⟨powerIntervalFromScaled (219450353092402939/125000000000000000:ℚ) (22754385182834,22781723762986), powerIntervalFromScaled (1830527830585403023/1000000000000000000:ℚ) (24186846921306,24218065790870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125079/64000:ℚ) (42517680207804,42803531842041), powerIntervalFromScaled (62799/32000:ℚ) (42899668836380,43189876993748)⟩,⟨powerIntervalFromScaled (280750614824727939/125000000000000000:ℚ) (32610024052402,32666367474848), powerIntervalFromScaled (2330850317478103023/1000000000000000000:ℚ) (34425150897028,34487358647694)⟩⟩])

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536)⟩ ![
    ⟨⟨powerIntervalFromScaled (26197401787/13705318400:ℚ) (40528192706442,40791617664371), powerIntervalFromScaled (789072390791/411159552000:ℚ) (40879912888572,41147269997756)⟩,⟨powerIntervalFromScaled (253791788636549227/125000000000000000:ℚ) (28138682116784,28181229671895), powerIntervalFromScaled (2109980396780856849/1000000000000000000:ℚ) (29765657519975,29813112489424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (37951589044542,38186652124821), powerIntervalFromScaled (255177311661/137053184000:ℚ) (38291142538932,38529897563722)⟩,⟨powerIntervalFromScaled (221584242862799227/125000000000000000:ℚ) (23078329668553,23106534490664), powerIntervalFromScaled (1848243153377456849/1000000000000000000:ℚ) (24529549359017,24561715252480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62799/32000:ℚ) (42899668836380,43189876993748), powerIntervalFromScaled (126117/64000:ℚ) (43283492882442,43578094537311)⟩,⟨powerIntervalFromScaled (283435240260774227/125000000000000000:ℚ) (33066552479055,33124357238481), powerIntervalFromScaled (2353062850736356849/1000000000000000000:ℚ) (34905448085434,34969231358798)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536), powerIntervalFromScaled (231/256:ℚ) (8001239525022,8009465803401)⟩ ![
    ⟨⟨powerIntervalFromScaled (789072390791/411159552000:ℚ) (40879912888572,41147269997756), powerIntervalFromScaled (527098372921/274106368000:ℚ) (41056385170796,41325720544588)⟩,⟨powerIntervalFromScaled (2057081839673472631/1000000000000000000:ℚ) (28681848167018,28726019122317), powerIntervalFromScaled (2111044888646039701/1000000000000000000:ℚ) (29787597155697,29835119207887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (38291142538932,38529897563722), powerIntervalFromScaled (1534214207147/822319104000:ℚ) (38461528515820,38702141454591)⟩,⟨powerIntervalFromScaled (1798204804709472631/1000000000000000000:ℚ) (23565494192009,23595014221291), powerIntervalFromScaled (1848686979646339701/1000000000000000000:ℚ) (24538154678990,24570344443051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126117/64000:ℚ) (43283492882442,43578094537311), powerIntervalFromScaled (252753/128000:ℚ) (43476093565757,43772905866548)⟩,⟨powerIntervalFromScaled (2297439839060472631/1000000000000000000:ℚ) (33706689872950,33766559222227), powerIntervalFromScaled (2355763420842039701/1000000000000000000:ℚ) (34963984953393,35027960910419)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (8001239525022,8009465803401), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (527098372921/274106368000:ℚ) (41056385170796,41325720544588), powerIntervalFromScaled (198055681993/102789888000:ℚ) (41233265754211,41504587533135)⟩,⟨powerIntervalFromScaled (413252433804771129/200000000000000000:ℚ) (28869028126159,28913762025428), powerIntervalFromScaled (1060238486658147041/500000000000000000:ℚ) (29982219067739,30030337231263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1534214207147/822319104000:ℚ) (38461528515820,38702141454591), powerIntervalFromScaled (192170568041/102789888000:ℚ) (38632320824064,38874799652819)⟩,⟨powerIntervalFromScaled (361355300705251129/200000000000000000:ℚ) (23729772478538,23759739353506), powerIntervalFromScaled (928749092642347041/500000000000000000:ℚ) (24709191516072,24741856640075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252753/128000:ℚ) (43476093565757,43772905866548), powerIntervalFromScaled (31659/16000:ℚ) (43669153557391,43968185785800)⟩,⟨powerIntervalFromScaled (461646601703991129/200000000000000000:ℚ) (33938263949858,33998884583938), powerIntervalFromScaled (1183418399291397041/500000000000000000:ℚ) (35204331904342,35269100505256)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (233/256:ℚ) (8152327609298,8160005741739)⟩ ![
    ⟨⟨powerIntervalFromScaled (198055681993/102789888000:ℚ) (41233265754211,41504587533135), powerIntervalFromScaled (12700766345/6578552832:ℚ) (41410554768860,41683871104323)⟩,⟨powerIntervalFromScaled (2075440887930934709/1000000000000000000:ℚ) (29056558783698,29101858464453), powerIntervalFromScaled (2129907785494257179/1000000000000000000:ℚ) (30177213991205,30225931264599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (38632320824064,38874799652819), powerIntervalFromScaled (513504960503/274106368000:ℚ) (38803519597046,39047872302908)⟩,⟨powerIntervalFromScaled (1815346394916234709/1000000000000000000:ℚ) (23894375561472,23924791836002), powerIntervalFromScaled (1866307905352757179/1000000000000000000:ℚ) (24880573715739,24913716898670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31659/16000:ℚ) (43669153557391,43968185785800), powerIntervalFromScaled (253791/128000:ℚ) (43862673008118,44163934458501)⟩,⟨powerIntervalFromScaled (2319029668248934709/1000000000000000000:ℚ) (34170412693117,34231788800179), powerIntervalFromScaled (2377914120912057179/1000000000000000000:ℚ) (35445283501848,35510849154172)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8152327609298,8160005741739), powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319)⟩ ![
    ⟨⟨powerIntervalFromScaled (12700766345/6578552832:ℚ) (41410554768860,41683871104323), powerIntervalFromScaled (265124355051/137053184000:ℚ) (41588252344566,41863571398845)⟩,⟨powerIntervalFromScaled (2084617980182140689/1000000000000000000:ℚ) (29244438690365,29290306984211), powerIntervalFromScaled (1069668653855786919/500000000000000000:ℚ) (30372580448287,30421899824167)⟩⟩,
    ⟨⟨powerIntervalFromScaled (513504960503/274106368000:ℚ) (38803519597046,39047872302908), powerIntervalFromScaled (154366521869/82231910400:ℚ) (38975124967918,39221359549114)⟩,⟨powerIntervalFromScaled (1823914463000740689/1000000000000000000:ℚ) (24059301991939,24090170214294), powerIntervalFromScaled (937558061369236919/500000000000000000:ℚ) (25052299801627,25085923736847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253791/128000:ℚ) (43862673008118,44163934458501), powerIntervalFromScaled (25431/12800:ℚ) (44056652068450,44360152047808)⟩,⟨powerIntervalFromScaled (2329829804107940689/1000000000000000000:ℚ) (34403135025779,34465270791919), powerIntervalFromScaled (1194497686303936919/500000000000000000:ℚ) (35686838662335,35753205771718)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319), powerIntervalFromScaled (235/256:ℚ) (8304940711654,8312052113684)⟩ ![
    ⟨⟨powerIntervalFromScaled (265124355051/137053184000:ℚ) (41588252344566,41863571398845), powerIntervalFromScaled (1593896467487/822319104000:ℚ) (41766358610937,42043688557162)⟩,⟨powerIntervalFromScaled (523448357412142251/250000000000000000:ℚ) (29432666403121,29479106135749), powerIntervalFromScaled (1074382761294785337/500000000000000000:ℚ) (30568316967372,30618241432435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (38975124967918,39221359549114), powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39147137069605,39395261535449)⟩,⟨powerIntervalFromScaled (458120172995942251/250000000000000000:ℚ) (24224550327848,24255873040677), powerIntervalFromScaled (941961410209135337/500000000000000000:ℚ) (25224368304106,25258475679350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25431/12800:ℚ) (44056652068450,44360152047808), powerIntervalFromScaled (254829/128000:ℚ) (44251090888641,44556838716601)⟩,⟨powerIntervalFromScaled (585158350509242251/250000000000000000:ℚ) (34636429876713,34699329485939), powerIntervalFromScaled (1200040269266735337/500000000000000000:ℚ) (35928996308003,35996169278218)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8304940711654,8312052113684), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (1593896467487/822319104000:ℚ) (41766358610937,42043688557162), powerIntervalFromScaled (399261701167/205579776000:ℚ) (41944873697367,42224222719504)⟩,⟨powerIntervalFromScaled (2102967220283788091/1000000000000000000:ℚ) (29621240485085,29668254476278), powerIntervalFromScaled (1079096206418945037/500000000000000000:ℚ) (30764422082970,30814954617991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39147137069605,39395261535449), powerIntervalFromScaled (129163824421/68526592000:ℚ) (39319556034802,39569578405681)⟩,⟨powerIntervalFromScaled (1841045066150588091/1000000000000000000:ℚ) (24390119133806,24421898874145), powerIntervalFromScaled (946363990727795037/500000000000000000:ℚ) (25396777760197,25431371257576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (254829/128000:ℚ) (44251090888641,44556838716601), powerIntervalFromScaled (63837/32000:ℚ) (44445989618689,44753994627483)⟩,⟨powerIntervalFromScaled (2351440448054188091/1000000000000000000:ℚ) (34870296180530,34933963814765), powerIntervalFromScaled (1205584801817895037/500000000000000000:ℚ) (36171755366747,36239738599692)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (237/256:ℚ) (8459081049574,8465606980758)⟩ ![
    ⟨⟨powerIntervalFromScaled (399261701167/205579776000:ℚ) (41944873697367,42224222719504), powerIntervalFromScaled (533399047283/274106368000:ℚ) (42123797733033,42405174025873)⟩,⟨powerIntervalFromScaled (1056069668061800549/500000000000000000:ℚ) (29810159505485,29857750569119), powerIntervalFromScaled (541904490313669357/250000000000000000:ℚ) (30960894335670,31012037915509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (39319556034802,39569578405681), powerIntervalFromScaled (91359778249/48371712000:ℚ) (39492381995980,39744310303333)⟩,⟨powerIntervalFromScaled (924803784933550549/500000000000000000:ℚ) (24556006981041,24588246280321), powerIntervalFromScaled (475382897250169357/250000000000000000:ℚ) (25569526713512,25604609009512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63837/32000:ℚ) (44445989618689,44753994627483), powerIntervalFromScaled (255867/128000:ℚ) (44641348408335,44951619942785)⟩,⟨powerIntervalFromScaled (1181125464127900549/500000000000000000:ℚ) (35104732877535,35169172716617), powerIntervalFromScaled (605565638236469357/250000000000000000:ℚ) (36415114772130,36483912667821)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8459081049574,8465606980758), powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173)⟩ ![
    ⟨⟨powerIntervalFromScaled (533399047283/274106368000:ℚ) (42123797733033,42405174025873), powerIntervalFromScaled (9431455759/4837171200:ℚ) (42303130846900,42586542616040)⟩,⟨powerIntervalFromScaled (2121309761284730963/1000000000000000000:ℚ) (29999422039584,30047592983632), powerIntervalFromScaled (1088521075362294797/500000000000000000:ℚ) (31157732272063,31209489865662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/48371712000:ℚ) (39492381995980,39744310303333), powerIntervalFromScaled (778133283707/411159552000:ℚ) (39665615085383,39919457371690)⟩,⟨powerIntervalFromScaled (1858168187579430963/1000000000000000000:ℚ) (24722212447347,24754913831391), powerIntervalFromScaled (955166813144794797/500000000000000000:ℚ) (25742613714178,25778187479666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255867/128000:ℚ) (44641348408335,44951619942785), powerIntervalFromScaled (128193/64000:ℚ) (44837167407063,45149714824563)⟩,⟨powerIntervalFromScaled (2373064828814930963/1000000000000000000:ℚ) (35339738913660,35404955135336), powerIntervalFromScaled (1216679685788444797/500000000000000000:ℚ) (36659073463288,36728690419863)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173), powerIntervalFromScaled (239/256:ℚ) (8614750824935,8620672389799)⟩ ![
    ⟨⟨powerIntervalFromScaled (9431455759/4837171200:ℚ) (42303130846900,42586542616040), powerIntervalFromScaled (1606497816211/822319104000:ℚ) (42482873167720,42768328629548)⟩,⟨powerIntervalFromScaled (2130478479964756569/1000000000000000000:ℚ) (30189026668638,30237780295171), powerIntervalFromScaled (27330812052735867/12500000000000000:ℚ) (31354934444694,31407309015083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (39665615085383,39919457371690), powerIntervalFromScaled (103961126973/54821273600:ℚ) (39839255435028,40095019753794)⟩,⟨powerIntervalFromScaled (1866726903813056569/1000000000000000000:ℚ) (24888734117006,24921900106034), powerIntervalFromScaled (23989175958043367/12500000000000000:ℚ) (25916037318776,25952105218997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128193/64000:ℚ) (44837167407063,45149714824563), powerIntervalFromScaled (51381/25600:ℚ) (45033446764106,45348279434600)⟩,⟨powerIntervalFromScaled (2383882135981056569/1000000000000000000:ℚ) (35575313240403,35641310020335), powerIntervalFromScaled (30555750559050867/12500000000000000:ℚ) (36903630384895,36974070798607)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8614750824935,8620672389799), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (1606497816211/822319104000:ℚ) (42482873167720,42768328629548), powerIntervalFromScaled (33534336529/17131648000:ℚ) (42663024824030,42950532205714)⟩,⟨powerIntervalFromScaled (1069822738220442527/500000000000000000:ℚ) (30378971979825,30428311085015), powerIntervalFromScaled (439177276958860997/200000000000000000:ℚ) (31552499412006,31605493916298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103961126973/54821273600:ℚ) (39839255435028,40095019753794), powerIntervalFromScaled (97660452611/51394944000:ℚ) (40013303176710,40270997592446)⟩,⟨powerIntervalFromScaled (937641851585842527/500000000000000000:ℚ) (25055570580715,25089203689346), powerIntervalFromScaled (385586584693500997/200000000000000000:ℚ) (26089796090261,26126360784842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51381/25600:ℚ) (45033446764106,45348279434600), powerIntervalFromScaled (16089/8000:ℚ) (45230186628440,45547313934408)⟩,⟨powerIntervalFromScaled (1197351418039742527/500000000000000000:ℚ) (35811454814781,35878236326541), powerIntervalFromScaled (491112911532740997/200000000000000000:ℚ) (37148784487091,37220052752312)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (241/256:ℚ) (8771952224242,8777250373185)⟩ ![
    ⟨⟨powerIntervalFromScaled (33534336529/17131648000:ℚ) (42663024824030,42950532205714), powerIntervalFromScaled (1612798490573/822319104000:ℚ) (42843585944159,43133153483628)⟩,⟨powerIntervalFromScaled (429762147013860147/200000000000000000:ℚ) (30569256566191,30619183940315), powerIntervalFromScaled (551326598898197973/250000000000000000:ℚ) (31750425738285,31804043127682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (40013303176710,40270997592446), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40187758441999,40447391030209)⟩,⟨powerIntervalFromScaled (376767714067460147/200000000000000000:ℚ) (25222720435530,25256823172785), powerIntervalFromScaled (484182537562722973/250000000000000000:ℚ) (26263888597915,26300952740863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16089/8000:ℚ) (45230186628440,45547313934408), powerIntervalFromScaled (257943/128000:ℚ) (45427387148790,45746818485228)⟩,⟨powerIntervalFromScaled (481105383102060147/200000000000000000:ℚ) (36048162599256,36115733014328), powerIntervalFromScaled (616668223938197973/250000000000000000:ℚ) (37394534725444,37466635234656)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8771952224242,8777250373185), powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478)⟩ ![
    ⟨⟨powerIntervalFromScaled (1612798490573/822319104000:ℚ) (42843585944159,43133153483628), powerIntervalFromScaled (807974413877/411159552000:ℚ) (43024556656222,43316192602152)⟩,⟨powerIntervalFromScaled (1078987120142368709/500000000000000000:ℚ) (30759879026596,30810397454038), powerIntervalFromScaled (1107362489919826951/500000000000000000:ℚ) (31948711993586,32002955213381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40187758441999,40447391030209), powerIntervalFromScaled (261477986023/137053184000:ℚ) (40362621362245,40624200209407)⟩,⟨powerIntervalFromScaled (946195745034368709/500000000000000000:ℚ) (25390182284790,25424757154095), powerIntervalFromScaled (972762870282576951/500000000000000000:ℚ) (26438313417260,26475879656968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257943/128000:ℚ) (45427387148790,45746818485228), powerIntervalFromScaled (129231/64000:ℚ) (45625048473629,45946793248032)⟩,⟨powerIntervalFromScaled (1208177180373918709/500000000000000000:ℚ) (36285435561689,36353799049467), powerIntervalFromScaled (1238892522213826951/500000000000000000:ℚ) (37640880060869,37713817204671)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478), powerIntervalFromScaled (243/256:ℚ) (8930687418867,8935342949059)⟩ ![
    ⟨⟨powerIntervalFromScaled (807974413877/411159552000:ℚ) (43024556656222,43316192602152), powerIntervalFromScaled (107939944329/54821273600:ℚ) (43205937088127,43499649699927)⟩,⟨powerIntervalFromScaled (2167135976599765629/1000000000000000000:ℚ) (30950837965664,31001950224916), powerIntervalFromScaled (1112071060422171617/500000000000000000:ℚ) (32147356753711,32202228743286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (40362621362245,40624200209407), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (40537892068573,40801425272128)⟩,⟨powerIntervalFromScaled (1900942447202065629/1000000000000000000:ℚ) (25557954738072,25593004237257), powerIntervalFromScaled (977159839032221617/500000000000000000:ℚ) (26613069130019,26651140109263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129231/64000:ℚ) (45625048473629,45946793248032), powerIntervalFromScaled (258981/128000:ℚ) (45823170751180,46147238383523)⟩,⟨powerIntervalFromScaled (2427185158340465629/1000000000000000000:ℚ) (36523272675288,36592433403077), powerIntervalFromScaled (1244450494601971617/500000000000000000:ℚ) (37887819459596,37961597626695)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8930687418867,8935342949059), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (107939944329/54821273600:ℚ) (43205937088127,43499649699927), powerIntervalFromScaled (405562375529/205579776000:ℚ) (43387727367570,43683524915366)⟩,⟨powerIntervalFromScaled (217629592860368831/100000000000000000:ℚ) (31142131993713,31193840857381), powerIntervalFromScaled (2233557801998387277/1000000000000000000:ℚ) (32346358600123,32401862292954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (40537892068573,40801425272128), powerIntervalFromScaled (3150337181/1644638208:ℚ) (40713570691888,40979066360220)⟩,⟨powerIntervalFromScaled (190949142664828831/100000000000000000:ℚ) (25726036411093,25761563032399), powerIntervalFromScaled (1963111946483787277/1000000000000000000:ℚ) (26788154324027,26826732679968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (258981/128000:ℚ) (45823170751180,46147238383523), powerIntervalFromScaled (519/256:ℚ) (46021754129415,46348154052137)⟩,⟨powerIntervalFromScaled (243801929490898831/100000000000000000:ℚ) (36761672918538,36831635051553), powerIntervalFromScaled (2500020715675487277/1000000000000000000:ℚ) (38135351893102,38209975470317)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (245/256:ℚ) (9090958565276,9094952121544)⟩ ![
    ⟨⟨powerIntervalFromScaled (405562375529/205579776000:ℚ) (43387727367570,43683524915366), powerIntervalFromScaled (1625399839297/822319104000:ℚ) (43569927622040,43867818386661)⟩,⟨powerIntervalFromScaled (273181760120325583/125000000000000000:ℚ) (31333759726721,31386067961524), powerIntervalFromScaled (448594401355104949/200000000000000000:ℚ) (32545716119914,32601854443570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (40713570691888,40979066360220), powerIntervalFromScaled (526106309227/274106368000:ℚ) (40889657362876,41157123615300)⟩,⟨powerIntervalFromScaled (239754801674300583/125000000000000000:ℚ) (25894425925682,25930432155763), powerIntervalFromScaled (394380505927884949/200000000000000000:ℚ) (26963567593192,27002655957382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/256:ℚ) (46021754129415,46348154052137), powerIntervalFromScaled (260019/128000:ℚ) (46220798756058,46549540414041)⟩,⟨powerIntervalFromScaled (306107094643388083/125000000000000000:ℚ) (37000635275168,37071402976533), powerIntervalFromScaled (502228841902704949/200000000000000000:ℚ) (38383476338060,38458949710316)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9090958565276,9094952121544), powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022)⟩ ![
    ⟨⟨powerIntervalFromScaled (1625399839297/822319104000:ℚ) (43569927622040,43867818386661), powerIntervalFromScaled (271425029413/137053184000:ℚ) (43752537978818,44052530251781)⟩,⟨powerIntervalFromScaled (1097305209208996541/500000000000000000:ℚ) (31525719786254,31578630153032), powerIntervalFromScaled (563096179682622689/250000000000000000:ℚ) (32745427905740,32802203781886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (40889657362876,41157123615300), powerIntervalFromScaled (790734632431/411159552000:ℚ) (41066152212002,41335597178746)⟩,⟨powerIntervalFromScaled (963291696250796541/500000000000000000:ℚ) (26063121909698,26099610229621), powerIntervalFromScaled (495172852856747689/250000000000000000:ℚ) (27139307537412,27178908535790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (260019/128000:ℚ) (46220798756058,46549540414041), powerIntervalFromScaled (130269/64000:ℚ) (46420304778584,46751397629140)⟩,⟨powerIntervalFromScaled (1229848765909896541/500000000000000000:ℚ) (37240158734077,37311736164825), powerIntervalFromScaled (630567864116597689/250000000000000000:ℚ) (38632191776289,38708519326619)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022), powerIntervalFromScaled (247/256:ℚ) (9252767805254,9256079880952)⟩ ![
    ⟨⟨powerIntervalFromScaled (271425029413/137053184000:ℚ) (43752537978818,44052530251781), powerIntervalFromScaled (1631700513659/822319104000:ℚ) (43935558564978,44237660648473)⟩,⟨powerIntervalFromScaled (275470615723340489/125000000000000000:ℚ) (31718010799431,31771526053142), powerIntervalFromScaled (90471836859951141/40000000000000000:ℚ) (32945492555781,33002908900180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (41066152212002,41335597178746), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (41243055369514,41514487191703)⟩,⟨powerIntervalFromScaled (241890793638140489/125000000000000000:ℚ) (26232122996977,26269095882227), powerIntervalFromScaled (79579143032871141/40000000000000000:ℚ) (27315372762536,27355489015433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (130269/64000:ℚ) (46420304778584,46751397629140), powerIntervalFromScaled (261057/128000:ℚ) (46620272344223,46953725857071)⟩,⟨powerIntervalFromScaled (308817700720415489/125000000000000000:ℚ) (37480242289296,37552633608369), powerIntervalFromScaled (101336097694343141/40000000000000000:ℚ) (38881497194701,38958683304242)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9252767805254,9256079880952), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (1631700513659/822319104000:ℚ) (43935558564978,44237660648473), powerIntervalFromScaled (40871271271/20557977600:ℚ) (44118989507387,44423209714263)⟩,⟨powerIntervalFromScaled (2212917587959806231/1000000000000000000:ℚ) (31910631398858,31964754288585), powerIntervalFromScaled (1135602799397805837/500000000000000000:ℚ) (33145908673681,33203968396194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (41243055369514,41514487191703), powerIntervalFromScaled (66157080801/34263296000:ℚ) (41420366965441,41693793795085)⟩,⟨powerIntervalFromScaled (1943667268413406231/1000000000000000000:ℚ) (26401427827268,26438887747749), powerIntervalFromScaled (999132003438905837/500000000000000000:ℚ) (27491761880295,27532396002434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261057/128000:ℚ) (46620272344223,46953725857071), powerIntervalFromScaled (32697/16000:ℚ) (46820701599957,47156525257210)⟩,⟨powerIntervalFromScaled (2481388965884306231/1000000000000000000:ℚ) (37720884939928,37794094304178), powerIntervalFromScaled (1272268576545155837/500000000000000000:ℚ) (39131391585253,39209440633247)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (249/256:ℚ) (9416117266122,9418728203996)⟩ ![
    ⟨⟨powerIntervalFromScaled (40871271271/20557977600:ℚ) (44118989507387,44423209714263), powerIntervalFromScaled (546000396007/274106368000:ℚ) (44302830932708,44609177586456)⟩,⟨powerIntervalFromScaled (555517097475568769/250000000000000000:ℚ) (32103580222587,32158313491538), powerIntervalFromScaled (1140306867207633809/500000000000000000:ℚ) (33346674868498,33405380873087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (41420366965441,41693793795085), powerIntervalFromScaled (318184055281/164463820800:ℚ) (41598087129595,41873517129571)⟩,⟨powerIntervalFromScaled (488051533926918769/250000000000000000:ℚ) (26571035046176,26608984466217), powerIntervalFromScaled (1003523844363383809/500000000000000000:ℚ) (27668473508241,27709628108738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32697/16000:ℚ) (46820701599957,47156525257210), powerIntervalFromScaled (52419/25600:ℚ) (47021592692523,47359795988669)⟩,⟨powerIntervalFromScaled (623059899789818769/250000000000000000:ℚ) (37962085690106,38036117254290), powerIntervalFromScaled (1277837787318283809/500000000000000000:ℚ) (39381873944891,39460790308681)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9416117266122,9418728203996), powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935)⟩ ![
    ⟨⟨powerIntervalFromScaled (546000396007/274106368000:ℚ) (44302830932708,44609177586456), powerIntervalFromScaled (820575762601/411159552000:ℚ) (44487082967396,44795564402139)⟩,⟨powerIntervalFromScaled (446243463330450197/200000000000000000:ℚ) (32296855914061,32352202299575), powerIntervalFromScaled (1145010156115294091/500000000000000000:ℚ) (33547789754659,33607144939388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (41598087129595,41873517129571), powerIntervalFromScaled (797035306793/411159552000:ℚ) (41776215991573,42053657335610)⟩,⟨powerIntervalFromScaled (392148587268190197/200000000000000000:ℚ) (26740943305104,26779384683457), powerIntervalFromScaled (1007914802788844091/500000000000000000:ℚ) (27845506269692,27887183952059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52419/25600:ℚ) (47021592692523,47359795988669), powerIntervalFromScaled (131307/64000:ℚ) (47222945768414,47563538210297)⟩,⟨powerIntervalFromScaled (500618698526750197/200000000000000000:ℚ) (38203843548927,38278701465713), powerIntervalFromScaled (1283408846523194091/500000000000000000:ℚ) (39632943275499,39712731330528)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935), powerIntervalFromScaled (251/256:ℚ) (9581009060952,9582899053989)⟩ ![
    ⟨⟨powerIntervalFromScaled (820575762601/411159552000:ℚ) (44487082967396,44795564402139), powerIntervalFromScaled (1644301862383/822319104000:ℚ) (44671745737705,44982370298180)⟩,⟨powerIntervalFromScaled (2240364353320314459/1000000000000000000:ℚ) (32490457122066,32546419355613), powerIntervalFromScaled (574856329048078939/250000000000000000:ℚ) (33749251951912,33809259208950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (41776215991573,42053657335610), powerIntervalFromScaled (532406983589/274106368000:ℚ) (41954753680757,42234214553420)⟩,⟨powerIntervalFromScaled (1969277655738014459/1000000000000000000:ℚ) (26911151261198,26950087051044), powerIntervalFromScaled (506152435429078939/250000000000000000:ℚ) (28022858793680,28065062155828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131307/64000:ℚ) (47222945768414,47563538210297), powerIntervalFromScaled (263133/128000:ℚ) (47424760973880,47767752080683)⟩,⟨powerIntervalFromScaled (2513950633422114459/1000000000000000000:ℚ) (38446157530422,38521845950385), powerIntervalFromScaled (644490873610653939/250000000000000000:ℚ) (39884598583855,39965262703669)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9581009060952,9582899053989), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (1644301862383/822319104000:ℚ) (44671745737705,44982370298180), powerIntervalFromScaled (137287683297/68526592000:ℚ) (44856819369685,45169595411229)⟩,⟨powerIntervalFromScaled (2196786606532303/976562500000000:ℚ) (32684382500682,32740963307868), powerIntervalFromScaled (288603591291050489/125000000000000000:ℚ) (33951060085275,34011722300896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (41954753680757,42234214553420), powerIntervalFromScaled (400092821987/205579776000:ℚ) (42133700326311,42415188922988)⟩,⟨powerIntervalFromScaled (15451642807767799/7812500000000000:ℚ) (27081657577287,27121090226239), powerIntervalFromScaled (254173510188037989/125000000000000000:ℚ) (28200529714889,28243261349125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263133/128000:ℚ) (47424760973880,47767752080683), powerIntervalFromScaled (65913/32000:ℚ) (47627038454927,47972437758158)⟩,⟨powerIntervalFromScaled (78900344022080571/31250000000000000:ℚ) (38689026653492,38765549725113), powerIntervalFromScaled (323639120627662989/125000000000000000:ℚ) (40136838881592,40218383437831)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (253/256:ℚ) (9747445288775,9748594381041)⟩ ![
    ⟨⟨powerIntervalFromScaled (137287683297/68526592000:ℚ) (44856819369685,45169595411229), powerIntervalFromScaled (330120507349/164463820800:ℚ) (45042303989182,45357239877718)⟩,⟨powerIntervalFromScaled (2258652697212887471/1000000000000000000:ℚ) (32878630709245,32935832809813), powerIntervalFromScaled (2318230538743002483/1000000000000000000:ℚ) (34153212784982,34214532839568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (42133700326311,42415188922988), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42313056057189,42596580584074)⟩,⟨powerIntervalFromScaled (1986340792875487471/1000000000000000000:ℚ) (27252460921830,27292392871935), powerIntervalFromScaled (2042164609378602483/1000000000000000000:ℚ) (28378517673602,28421780166637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65913/32000:ℚ) (47627038454927,47972437758158), powerIntervalFromScaled (264171/128000:ℚ) (47829778357320,48177595400792)⟩,⟨powerIntervalFromScaled (2535674605737087471/1000000000000000000:ℚ) (38932449941873,39009811811542), powerIntervalFromScaled (2600266091050402483/1000000000000000000:ℚ) (40389663185125,40472092547530)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9747445288775,9748594381041), powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311)⟩ ![
    ⟨⟨powerIntervalFromScaled (330120507349/164463820800:ℚ) (45042303989182,45357239877718), powerIntervalFromScaled (826876436963/411159552000:ℚ) (45228199721841,45545303833864)⟩,⟨powerIntervalFromScaled (2267793975016127841/1000000000000000000:ℚ) (33073200412277,33131026520112), powerIntervalFromScaled (93105229024661281/40000000000000000:ℚ) (34355708686454,34417689454496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42313056057189,42596580584074), powerIntervalFromScaled (3150337181/1612390400:ℚ) (42492821002130,42778389676208)⟩,⟨powerIntervalFromScaled (1994869181816827841/1000000000000000000:ℚ) (27423559968859,27463993656598), powerIntervalFromScaled (82037572394037281/40000000000000000:ℚ) (28556821315652,28600617248597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (264171/128000:ℚ) (47829778357320,48177595400792), powerIntervalFromScaled (26469/12800:ℚ) (48032980826585,48383225166396)⟩,⟨powerIntervalFromScaled (2546541411829927841/1000000000000000000:ℚ) (39176426424071,39254631236083), powerIntervalFromScaled (104456914354789281/40000000000000000:ℚ) (40643070515628,40726389052032)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311), powerIntervalFromScaled (255/256:ℚ) (9915428034785,9915816122253)⟩ ![
    ⟨⟨powerIntervalFromScaled (826876436963/411159552000:ℚ) (45228199721841,45545303833864), powerIntervalFromScaled (32488298257/16123904000:ℚ) (45414506693106,45733787415667)⟩,⟨powerIntervalFromScaled (2276933303893751443/1000000000000000000:ℚ) (33268090279459,33326543102589), powerIntervalFromScaled (2337029275204356127/1000000000000000000:ℚ) (34558546430231,34621190780333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (42492821002130,42778389676208), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (42672995289661,42960616338695)⟩,⟨powerIntervalFromScaled (2003395431922651443/1000000000000000000:ℚ) (27594953397925,27635891254222), powerIntervalFromScaled (2059712167507156127/1000000000000000000:ℚ) (28735439292362,28779771240733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/12800:ℚ) (48032980826585,48383225166396), powerIntervalFromScaled (265209/128000:ℚ) (48236646008004,48589327212527)⟩,⟨powerIntervalFromScaled (2557411414368151443/1000000000000000000:ℚ) (39420955133333,39500007029893), powerIntervalFromScaled (2622583254890356127/1000000000000000000:ℚ) (40897059898976,40981271975310)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9915428034785,9915816122253), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (32488298257/16123904000:ℚ) (45414506693106,45733787415667), powerIntervalFromScaled (6484584173/3212184000:ℚ) (45601225028220,45922690758913)⟩,⟨powerIntervalFromScaled (1143035334655187231/500000000000000000:ℚ) (33463298985583,33522381226184), powerIntervalFromScaled (469285234367326067/200000000000000000:ℚ) (34761724661946,34825035456822)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (42672995289661,42960616338695), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42853579048098,43143260710612)⟩,⟨powerIntervalFromScaled (1005959764482937231/500000000000000000:ℚ) (27766639894051,27808084344271), powerIntervalFromScaled (413696633401306067/200000000000000000:ℚ) (28914370260496,28959240794215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265209/128000:ℚ) (48236646008004,48589327212527), powerIntervalFromScaled (519/250:ℚ) (48440774046625,48795901696482)⟩,⟨powerIntervalFromScaled (1284142300400087231/500000000000000000:ℚ) (39666035107591,39745938228808), powerIntervalFromScaled (526749453118706067/200000000000000000:ℚ) (41151630365701,41236740345986)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T0Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T0Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T0Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T0Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T0Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T0Pack4Fast.wy smallRowParametersB6T0Pack4Fast.wz smallRowParametersB6T0Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB6T1Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(296642737/321218400:ℚ),(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(5063540273129/8000000000000:ℚ),(4051932273129/8000000000000:ℚ),(259753/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (232871063/1606092000:ℚ) (151397562009,154349572377)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (106582072298699511/200000000000000000:ℚ) (3982035857455,3987386567934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (473377589277,480079020097)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104728060597539511/200000000000000000:ℚ) (3881108472854,3886469067272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (20157456407,20742336930), powerIntervalFromScaled (649651937/3212184000:ℚ) (311716866023,316738968460)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (105142907336139511/200000000000000000:ℚ) (3903620338555,3908979056510)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (151397562009,154349572377), powerIntervalFromScaled (882523/3212184:ℚ) (605994372676,613874134889)⟩,⟨powerIntervalFromScaled (92102528965152221/200000000000000000:ℚ) (3216139472285,3221464413887), powerIntervalFromScaled (14117469450639139/20000000000000000:ℚ) (6007489221719,6011955218457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (473377589277,480079020097), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1141105308621,1152576729316)⟩,⟨powerIntervalFromScaled (81328477076612221/200000000000000000:ℚ) (2680973814668,2686125534216), powerIntervalFromScaled (13473509396103139/20000000000000000:ℚ) (5610864455706,5615594920954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (311716866023,316738968460), powerIntervalFromScaled (1066432811/3212184000:ℚ) (913816072648,923947854941)⟩,⟨powerIntervalFromScaled (85901054564112221/200000000000000000:ℚ) (2904333665529,2909575021256), powerIntervalFromScaled (13796830842611139/20000000000000000:ℚ) (5808931596623,5813534925248)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (605994372676,613874134889), powerIntervalFromScaled (1090913437/3212184000:ℚ) (959948716132,970371724799)⟩,⟨powerIntervalFromScaled (62206016180854209/100000000000000000:ℚ) (4993262765109,4998322491215), powerIntervalFromScaled (743529977411459183/1000000000000000000:ℚ) (6482080904880,6486180468354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1141105308621,1152576729316), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1594410916818,1607958783879)⟩,⟨powerIntervalFromScaled (55830145590054209/100000000000000000:ℚ) (4262637209339,4267941122116), powerIntervalFromScaled (690018883816959183/1000000000000000000:ℚ) (5811116422979,5815718293683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/3212184000:ℚ) (913816072648,923947854941), powerIntervalFromScaled (79676453/200761500:ℚ) (1346075890621,1358573221701)⟩,⟨powerIntervalFromScaled (58324001211834209/100000000000000000:ℚ) (4544051944720,4549281857485), powerIntervalFromScaled (712747807414259183/1000000000000000000:ℚ) (6093273244056,6097676931073)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (959948716132,970371724799), powerIntervalFromScaled (649651937/1606092000:ℚ) (1402798819763,1415553502343)⟩,⟨powerIntervalFromScaled (330353523462628563/500000000000000000:ℚ) (5453555584220,5458379779752), powerIntervalFromScaled (156222075521155673/200000000000000000:ℚ) (6966942499292,6970615393180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1594410916818,1607958783879), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2130309893116,2145544457648)⟩,⟨powerIntervalFromScaled (293853975697378563/500000000000000000:ℚ) (4595067775224,4600281504906), powerIntervalFromScaled (143532831507435673/200000000000000000:ℚ) (6154859376483,6159217243300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/200761500:ℚ) (1346075890621,1358573221701), powerIntervalFromScaled (296642737/642436800:ℚ) (1869627904179,1884131230000)⟩,⟨powerIntervalFromScaled (306924637079778563/500000000000000000:ℚ) (4897136223189,4902237511170), powerIntervalFromScaled (148499532031375673/200000000000000000:ℚ) (6468918875752,6473029302079)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1402798819763,1415553502343), powerIntervalFromScaled (561399637/1284873600:ℚ) (1658415835225,1672204233935)⟩,⟨powerIntervalFromScaled (708141871047688151/1000000000000000000:ℚ) (6035753739930,6040199402518), powerIntervalFromScaled (384786393214595103/500000000000000000:ℚ) (6816909473373,6820719812423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2130309893116,2145544457648), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2429833868654,2445727267712)⟩,⟨powerIntervalFromScaled (630789567669988151/1000000000000000000:ℚ) (5096105829422,5101118103995), powerIntervalFromScaled (348410839546945103/500000000000000000:ℚ) (5895121897038,5899666807740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1869627904179,1884131230000), powerIntervalFromScaled (3174817807/6424368000:ℚ) (2166395885605,2181719625058)⟩,⟨powerIntervalFromScaled (657190331935388151/1000000000000000000:ℚ) (5411141960879,5415990303863), powerIntervalFromScaled (361444938993795103/500000000000000000:ℚ) (6220535398704,6224843413209)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1658415835225,1672204233935), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1937237882381,1951946113856)⟩,⟨powerIntervalFromScaled (178250316499250783/250000000000000000:ℚ) (6096443474582,6100844825008), powerIntervalFromScaled (96787569521971823/125000000000000000:ℚ) (6878263625397,6882018333446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2429833868654,2445727267712), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2750703359974,2767113457056)⟩,⟨powerIntervalFromScaled (157871132919250783/250000000000000000:ℚ) (5104321827010,5109330179430), powerIntervalFromScaled (87144844104109323/125000000000000000:ℚ) (5899294220874,5903836256846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3174817807/6424368000:ℚ) (2166395885605,2181719625058), powerIntervalFromScaled (845802061/1606092000:ℚ) (2486860102419,2502858928420)⟩,⟨powerIntervalFromScaled (164477496135150783/250000000000000000:ℚ) (5419812858249,5424656303890), powerIntervalFromScaled (90437818892221823/125000000000000000:ℚ) (6228249813452,6232551905699)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1937237882381,1951946113856), powerIntervalFromScaled (6239167681/12848736000:ℚ) (2085440322432,2100560061850)⟩,⟨powerIntervalFromScaled (728529289355009201/1000000000000000000:ℚ) (6291657600912,6295910489826), powerIntervalFromScaled (760650253007108349/1000000000000000000:ℚ) (6701593421581,6705506136906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2750703359974,2767113457056), powerIntervalFromScaled (116562475697/205579776000:ℚ) (2919208214894,2935819080718)⟩,⟨powerIntervalFromScaled (645003387468209201/1000000000000000000:ℚ) (5264974264491,5269902089093), powerIntervalFromScaled (679303705247808349/1000000000000000000:ℚ) (5679574853090,5684262350434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (845802061/1606092000:ℚ) (2486860102419,2502858928420), powerIntervalFromScaled (278992277/513949440:ℚ) (2656059329010,2672335948606)⟩,⟨powerIntervalFromScaled (671351700679409201/1000000000000000000:ℚ) (5582572808876,5587320610674), powerIntervalFromScaled (705688031003308349/1000000000000000000:ℚ) (6005180454983,6009648104153)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (6239167681/12848736000:ℚ) (2085440322432,2100560061850), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2239549394559,2255045436935)⟩,⟨powerIntervalFromScaled (727367227407108079/1000000000000000000:ℚ) (6276981177099,6281245537828), powerIntervalFromScaled (759458310015864319/1000000000000000000:ℚ) (6686235789037,6690161921609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/205579776000:ℚ) (2919208214894,2935819080718), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3093126885791,3109897917017)⟩,⟨powerIntervalFromScaled (641881979398908079/1000000000000000000:ℚ) (5227741015472,5232688147614), powerIntervalFromScaled (676081520769664319/1000000000000000000:ℚ) (5640205520441,5644917786469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (278992277/513949440:ℚ) (2656059329010,2672335948606), powerIntervalFromScaled (3591598681/6424368000:ℚ) (2831278188385,2847790056684)⟩,⟨powerIntervalFromScaled (668092765432208079/1000000000000000000:ℚ) (5542971945135,5547743662349), powerIntervalFromScaled (702396409358064319/1000000000000000000:ℚ) (5964246190904,5968742922320)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2239549394559,2255045436935), powerIntervalFromScaled (429021187/803046000:ℚ) (2565618908931,2581753441240)⟩,⟨powerIntervalFromScaled (354191027521599379/500000000000000000:ℚ) (6038748918563,6043192415031), powerIntervalFromScaled (153901754496331719/200000000000000000:ℚ) (6816079933237,6819891018951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3093126885791,3109897917017), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3457303552712,3474266638343)⟩,⟨powerIntervalFromScaled (309565367666449379/500000000000000000:ℚ) (4958899542726,4963974438853), powerIntervalFromScaled (136830204671691719/200000000000000000:ℚ) (5738963380239,5743612762468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3591598681/6424368000:ℚ) (2831278188385,2847790056684), powerIntervalFromScaled (1899994559/3212184000:ℚ) (3199894911145,3216741753835)⟩,⟨powerIntervalFromScaled (322441611891849379/500000000000000000:ℚ) (5263539362973,5268467938780), powerIntervalFromScaled (142067178619811719/200000000000000000:ℚ) (6063131426502,6067557209038)⟩⟩])

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2565618908931,2581753441240), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2915700903621,2932308057127)⟩,⟨powerIntervalFromScaled (698909897906082913/1000000000000000000:ℚ) (5920985050389,5925512072160), powerIntervalFromScaled (759996806956779593/1000000000000000000:ℚ) (6693172691505,6697092769987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3457303552712,3474266638343), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3843423944257,3860397556268)⟩,⟨powerIntervalFromScaled (606100947991982913/1000000000000000000:ℚ) (4806969152608,4812106926624), powerIntervalFromScaled (670828342578679593/1000000000000000000:ℚ) (5576207225707,5580958899446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/3212184000:ℚ) (3199894911145,3216741753835), powerIntervalFromScaled (801675911/1284873600:ℚ) (3592943509621,3609931863106)⟩,⟨powerIntervalFromScaled (631147517308182913/1000000000000000000:ℚ) (5100337055528,5105347312608), powerIntervalFromScaled (696569206735379593/1000000000000000000:ℚ) (5891997387346,5896544448016)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2915700903621,2932308057127), powerIntervalFromScaled (384895037/642436800:ℚ) (3290037325690,3306935361054)⟩,⟨powerIntervalFromScaled (342336048936840517/500000000000000000:ℚ) (5745359125950,5750004349849), powerIntervalFromScaled (93218998962839613/125000000000000000:ℚ) (6510440257539,6514516283296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3843423944257,3860397556268), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4251670886305,4268461277744)⟩,⟨powerIntervalFromScaled (294259753102340517/500000000000000000:ℚ) (4604353596220,4609564291187), powerIntervalFromScaled (81622460954889613/125000000000000000:ℚ) (5360497223703,5365373765333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (801675911/1284873600:ℚ) (3592943509621,3609931863106), powerIntervalFromScaled (527096249/803046000:ℚ) (4010646827826,4027568404603)⟩,⟨powerIntervalFromScaled (306304396759390517/500000000000000000:ℚ) (4882665158531,4887772466423), powerIntervalFromScaled (84753466387839613/125000000000000000:ℚ) (5663974367661,5668671727569)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3290037325690,3306935361054), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4112386103915,4129260218294)⟩,⟨powerIntervalFromScaled (311669404134121109/500000000000000000:ℚ) (5008285270234,5013338256060), powerIntervalFromScaled (743003661995230903/1000000000000000000:ℚ) (6475369333553,6479474441075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4251670886305,4268461277744), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5135240837553,5151036621218)⟩,⟨powerIntervalFromScaled (260580583987921109/500000000000000000:ℚ) (3854256289548,3859618873106), powerIntervalFromScaled (646840305933730903/1000000000000000000:ℚ) (5286924719806,5291840981861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527096249/803046000:ℚ) (4010646827826,4027568404603), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873)⟩,⟨powerIntervalFromScaled (271283957505171109/500000000000000000:ℚ) (4088049963381,4093386276246), powerIntervalFromScaled (670942711781630903/1000000000000000000:ℚ) (5577598097393,5582348926021)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4112386103915,4129260218294), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (45836771694328469/200000000000000000:ℚ) (1158705125619,1162352773461), powerIntervalFromScaled (358225694804362769/500000000000000000:ℚ) (6139649070783,6144018337951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5135240837553,5151036621218), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762)⟩,⟨powerIntervalFromScaled (22470880736488469/200000000000000000:ℚ) (408364967671,410274018982), powerIntervalFromScaled (307082958122462769/500000000000000000:ℚ) (4900832242706,4905931983156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762)⟩,⟨powerIntervalFromScaled (22470880736488469/200000000000000000:ℚ) (408364967671,410274018982), powerIntervalFromScaled (317801864401062769/500000000000000000:ℚ) (5153105640891,5158090308913)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14376096752231,14400275679592)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (68554722183611531/200000000000000000:ℚ) (2088012134414,2092787178670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15527013717008,15558674784502)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2140887392251/5000000000000:ℚ) (2891207705029,2896444505841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15921246205307,15955563153723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4678663153723/10000000000000:ℚ) (3291549419543,3296887783360)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14376096752231,14400275679592), powerIntervalFromScaled (527096249/401523000:ℚ) (17999801504668,18048848970951)⟩,⟨powerIntervalFromScaled (174370378841882913/1000000000000000000:ℚ) (776788289915,779688206345), powerIntervalFromScaled (621512291659330903/1000000000000000000:ℚ) (4986830344457,4991892936522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15527013717008,15558674784502), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19076387539924,19133513618974)⟩,⟨powerIntervalFromScaled (289462075319582913/1000000000000000000:ℚ) (1630529108959,1634847450572), powerIntervalFromScaled (729978756461630903/1000000000000000000:ℚ) (6309979043093,6314217541069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15921246205307,15955563153723), powerIntervalFromScaled (4400679803/3212184000:ℚ) (19738484639916,19800720869685)⟩,⟨powerIntervalFromScaled (328885324149482913/1000000000000000000:ℚ) (1965413716023,1970082229267), powerIntervalFromScaled (796699481532730903/1000000000000000000:ℚ) (7171294532463,7174772666077)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (527096249/401523000:ℚ) (17999801504668,18048848970951), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22064048533311,22145033384420)⟩,⟨powerIntervalFromScaled (419962444907988151/1000000000000000000:ℚ) (2810417566971,2815624402926), powerIntervalFromScaled (190517410075911719/200000000000000000:ℚ) (9314044711704,9315009982755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19076387539924,19133513618974), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23020747858497,23109785100847)⟩,⟨powerIntervalFromScaled (527621048433588151/1000000000000000000:ℚ) (3924348204585,3929705027354), powerIntervalFromScaled (209812444404451719/200000000000000000:ℚ) (10724747506528,10725843482063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4400679803/3212184000:ℚ) (19738484639916,19800720869685), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23999288687434,24096754193927)⟩,⟨powerIntervalFromScaled (593830758432788151/1000000000000000000:ℚ) (4665271216626,4670461328474), powerIntervalFromScaled (229551826266051719/200000000000000000:ℚ) (12230149066292,12233745461794)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22064048533311,22145033384420), powerIntervalFromScaled (4841941303/3212184000:ℚ) (24263489983829,24363263348420)⟩,⟨powerIntervalFromScaled (376643625245328563/500000000000000000:ℚ) (6606903136297,6610897756971), powerIntervalFromScaled (211610316812195673/200000000000000000:ℚ) (10859262144129,10860569566797)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23020747858497,23109785100847), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25142795600357,25250345868348)⟩,⟨powerIntervalFromScaled (424478591504628563/500000000000000000:ℚ) (7869779071841,7872528845920), powerIntervalFromScaled (229351967210755673/200000000000000000:ℚ) (12214597031813,12218166148896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23999288687434,24096754193927), powerIntervalFromScaled (2512925557/1606092000:ℚ) (26298070264943,26416055809578)⟩,⟨powerIntervalFromScaled (473405632951478563/500000000000000000:ℚ) (9231542172166,9232618686920), powerIntervalFromScaled (252666166035355673/200000000000000000:ℚ) (14070164210762,14077182784171)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (24263489983829,24363263348420), powerIntervalFromScaled (252516587/160609200:ℚ) (26575540285075,26696067852642)⟩,⟨powerIntervalFromScaled (89006633267134209/100000000000000000:ℚ) (8433479745506,8435575408316), powerIntervalFromScaled (1218356199943259183/1000000000000000000:ℚ) (13344478139472,13350102230866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25142795600357,25250345868348), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27365637997291,27493477670576)⟩,⟨powerIntervalFromScaled (97799689432414209/100000000000000000:ℚ) (9679748749428,9680208230049), powerIntervalFromScaled (1298097181736659183/1000000000000000000:ℚ) (14639374125807,14647524979968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2512925557/1606092000:ℚ) (26298070264943,26416055809578), powerIntervalFromScaled (5234241551/3212184000:ℚ) (28710134541965,28850660561383)⟩,⟨powerIntervalFromScaled (109352436078274209/100000000000000000:ℚ) (11395195042079,11397368822039), powerIntervalFromScaled (1433815470817359183/1000000000000000000:ℚ) (16928168479488,16941187393770)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26575540285075,26696067852642), powerIntervalFromScaled (10309053917/6424368000:ℚ) (27774032910288,27905694136237)⟩,⟨powerIntervalFromScaled (537930132646034777/500000000000000000:ℚ) (11127302856713,11129038857737), powerIntervalFromScaled (25124052847131139/20000000000000000:ℚ) (13954341114213,13961133373144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27365637997291,27493477670576), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28515056323057,28653723047297)⟩,⟨powerIntervalFromScaled (577435018256834777/500000000000000000:ℚ) (12340996143808,12344787802015), powerIntervalFromScaled (26620110669251139/20000000000000000:ℚ) (15184678577110,15193944559070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5234241551/3212184000:ℚ) (28710134541965,28850660561383), powerIntervalFromScaled (10676873539/6424368000:ℚ) (29958879584381,30111452430418)⟩,⟨powerIntervalFromScaled (644659845490534777/500000000000000000:ℚ) (14494994065670,14502854600388), powerIntervalFromScaled (29535569435493139/20000000000000000:ℚ) (17674244589529,17688951452001)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309053917/6424368000:ℚ) (27774032910288,27905694136237), powerIntervalFromScaled (5258722177/3212184000:ℚ) (29000961413822,29144270801080)⟩,⟨powerIntervalFromScaled (1147719013240282113/1000000000000000000:ℚ) (12229524588106,12233119887710), powerIntervalFromScaled (667320810019573427/500000000000000000:ℚ) (15245314869009,15254706639713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28515056323057,28653723047297), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29689909693405,29839866833739)⟩,⟨powerIntervalFromScaled (1221821354517182113/1000000000000000000:ℚ) (13399957803767,13405686505314), powerIntervalFromScaled (702100611652523427/500000000000000000:ℚ) (16419848219711,16431744537627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676873539/6424368000:ℚ) (29958879584381,30111452430418), powerIntervalFromScaled (1360657997/803046000:ℚ) (31236220464783,31401367743203)⟩,⟨powerIntervalFromScaled (1366203680649582113/1000000000000000000:ℚ) (15774840167611,15785345276379), powerIntervalFromScaled (780175657125723427/500000000000000000:ℚ) (19154241890179,19172431808833)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (29000961413822,29144270801080), powerIntervalFromScaled (10725834791/6424368000:ℚ) (30256416999395,30411896514260)⟩,⟨powerIntervalFromScaled (609911327665362461/500000000000000000:ℚ) (13367948302325,13373616606977), powerIntervalFromScaled (1413382793831437637/1000000000000000000:ℚ) (16576924042715,16589164827294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29689909693405,29839866833739), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30890274295572,31051991461193)⟩,⟨powerIntervalFromScaled (644358741644512461/500000000000000000:ℚ) (14485104971608,14492945698108), powerIntervalFromScaled (1477392288524737637/1000000000000000000:ℚ) (17684977199809,17699708685224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1360657997/803046000:ℚ) (31236220464783,31401367743203), powerIntervalFromScaled (11093654413/6424368000:ℚ) (32542245765444,32720502364146)⟩,⟨powerIntervalFromScaled (721674280213412461/500000000000000000:ℚ) (17092838272735,17106225674951), powerIntervalFromScaled (1644243378820037637/1000000000000000000:ℚ) (20677101081798,20699049733287)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (30256416999395,30411896514260), powerIntervalFromScaled (2733556307/1606092000:ℚ) (31540489365014,31708668333172)⟩,⟨powerIntervalFromScaled (258432351650832221/200000000000000000:ℚ) (14541693513587,14549647722301), powerIntervalFromScaled (11939321587040221/8000000000000000:ℚ) (17948292909877,17963631471158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30890274295572,31051991461193), powerIntervalFromScaled (22052360267/12848736000:ℚ) (32116225140613,32290178103410)⟩,⟨powerIntervalFromScaled (271109497574372221/200000000000000000:ℚ) (15595421016724,15605545934600), powerIntervalFromScaled (12404529403230621/8000000000000000:ℚ) (18979023213189,18996791770134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11093654413/6424368000:ℚ) (32542245765444,32720502364146), powerIntervalFromScaled (226040897/128487360:ℚ) (33877042655243,34068950646134)⟩,⟨powerIntervalFromScaled (304148926971812221/200000000000000000:ℚ) (18448166183844,18464672696210), powerIntervalFromScaled (13827547437409821/8000000000000000:ℚ) (22241992071969,22267974318048)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567)⟩ ![
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (31540489365014,31708668333172), powerIntervalFromScaled (22076840893/12848736000:ℚ) (32193284472451,32368013936602)⟩,⟨powerIntervalFromScaled (1392978684750396977/1000000000000000000:ℚ) (16228498081537,16239977742972), powerIntervalFromScaled (301012339329579511/200000000000000000:ℚ) (18170905206835,18186761416729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (32116225140613,32290178103410), powerIntervalFromScaled (355988101453/205579776000:ℚ) (32738818533206,32919069713257)⟩,⟨powerIntervalFromScaled (1450552262310296977/1000000000000000000:ℚ) (17217604465206,17231272608956), powerIntervalFromScaled (312033454862679511/200000000000000000:ℚ) (19150941674068,19169123634691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (226040897/128487360:ℚ) (33877042655243,34068950646134), powerIntervalFromScaled (22812480137/12848736000:ℚ) (34555257311853,34754196494737)⟩,⟨powerIntervalFromScaled (1626634013773296977/1000000000000000000:ℚ) (20354406498269,20375544537063), powerIntervalFromScaled (348735990492279511/200000000000000000:ℚ) (22528993287364,22555733137969)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (22076840893/12848736000:ℚ) (32193284472451,32368013936602), powerIntervalFromScaled (2228523133/1284873600:ℚ) (32853266756377,33034681762309)⟩,⟨powerIntervalFromScaled (357501728733701307/250000000000000000:ℚ) (16862522133284,16875394800603), powerIntervalFromScaled (772043595358517951/500000000000000000:ℚ) (18863286435465,18880777968754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (32738818533206,32919069713257), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33367836102458,33554506718133)⟩,⟨powerIntervalFromScaled (371140080252576307/250000000000000000:ℚ) (17810462538443,17825482620422), powerIntervalFromScaled (798034843149717951/500000000000000000:ℚ) (19798128102450,19817886417376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22812480137/12848736000:ℚ) (34555257311853,34754196494737), powerIntervalFromScaled (11510435287/6424368000:ℚ) (35240696938148,35446805482104)⟩,⟨powerIntervalFromScaled (416551049718751307/250000000000000000:ℚ) (21081772863341,21104748463246), powerIntervalFromScaled (892649781348267951/500000000000000000:ℚ) (23318842900265,23347695177872)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650)⟩ ![
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (32853266756377,33034681762309), powerIntervalFromScaled (22493621767/12848736000:ℚ) (33520447028872,33708683514530)⟩,⟨powerIntervalFromScaled (29341815043041443/20000000000000000:ℚ) (17505126962864,17519447096016), powerIntervalFromScaled (79158905446461549/50000000000000000:ℚ) (19564960782656,19584147547973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33367836102458,33554506718133), powerIntervalFromScaled (72457755163/41115955200:ℚ) (34003286911022,34196498929230)⟩,⟨powerIntervalFromScaled (30370953735203443/20000000000000000:ℚ) (18409246293336,18425661150788), powerIntervalFromScaled (81597982519961549/50000000000000000:ℚ) (20451830723735,20473212709417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11510435287/6424368000:ℚ) (35240696938148,35446805482104), powerIntervalFromScaled (23229261011/12848736000:ℚ) (35933372053896,36146788999756)⟩,⟨powerIntervalFromScaled (34116675406583443/20000000000000000:ℚ) (21818253499929,21843127126736), powerIntervalFromScaled (91349432872591549/50000000000000000:ℚ) (24118564223189,24149595246753)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (22493621767/12848736000:ℚ) (33520447028872,33708683514530), powerIntervalFromScaled (5675503051/3212184000:ℚ) (34194836017417,34390030807010)⟩,⟨powerIntervalFromScaled (1504229173149401519/1000000000000000000:ℚ) (18156223960455,18172045908003), powerIntervalFromScaled (811166657236893731/500000000000000000:ℚ) (20275839090888,20296780896762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (34003286911022,34196498929230), powerIntervalFromScaled (91359778249/51394944000:ℚ) (34645179955013,34845056086559)⟩,⟨powerIntervalFromScaled (1552513161364401519/1000000000000000000:ℚ) (19013846639873,19031698751498), powerIntervalFromScaled (833917921214343731/500000000000000000:ℚ) (21111937749255,21134990357764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23229261011/12848736000:ℚ) (35933372053896,36146788999756), powerIntervalFromScaled (2929706431/1606092000:ℚ) (36633293099175,36854158353946)⟩,⟨powerIntervalFromScaled (1745521675651801519/1000000000000000000:ℚ) (22563763276723,22590595275525), powerIntervalFromScaled (934373034583693731/500000000000000000:ℚ) (24928071153681,24961347133950)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567)⟩ ![
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (34194836017417,34390030807010), powerIntervalFromScaled (22910402641/12848736000:ℚ) (34876444366332,35078735164529)⟩,⟨powerIntervalFromScaled (1541421180598943977/1000000000000000000:ℚ) (18815727295062,18833105293392), powerIntervalFromScaled (51923490608950571/31250000000000000:ℚ) (20995834889297,21018591443042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (34645179955013,34845056086559), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35293524165075,35500187860089)⟩,⟨powerIntervalFromScaled (1586455574358543977/1000000000000000000:ℚ) (19624156990398,19643488476563), powerIntervalFromScaled (53240530282575571/31250000000000000:ℚ) (21778339840733,21803109659565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2929706431/1606092000:ℚ) (36633293099175,36854158353946), powerIntervalFromScaled (4729208377/2569747200:ℚ) (37340470435681,37568924767047)⟩,⟨powerIntervalFromScaled (1785266888774743977/1000000000000000000:ℚ) (23318219459983,23347070054592), powerIntervalFromScaled (59705333116819321/31250000000000000:ℚ) (25747279931902,25782866970465)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (22910402641/12848736000:ℚ) (34876444366332,35078735164529), powerIntervalFromScaled (11559396539/6424368000:ℚ) (35565282638173,35774808024389)⟩,⟨powerIntervalFromScaled (789332901017146059/500000000000000000:ℚ) (19483553751935,19502541924560), powerIntervalFromScaled (10630201149068243/6250000000000000:ℚ) (21724864241181,21749495147882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35293524165075,35500187860089), powerIntervalFromScaled (185869893679/102789888000:ℚ) (35948328407410,36161903850839)⟩,⟨powerIntervalFromScaled (810186890954296059/500000000000000000:ℚ) (20240073133616,20260925756622), powerIntervalFromScaled (10872136040599493/6250000000000000:ℚ) (22450929990174,22477463242134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4729208377/2569747200:ℚ) (37340470435681,37568924767047), powerIntervalFromScaled (11927216161/6424368000:ℚ) (38054914348008,38291099378916)⟩,⟨powerIntervalFromScaled (912534204484596059/500000000000000000:ℚ) (24081541586087,24112470878526), powerIntervalFromScaled (6101441622823809/3125000000000000:ℚ) (26576109019273,26614073107671)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (35565282638173,35774808024389), powerIntervalFromScaled (4665436703/2569747200:ℚ) (36261361315095,36478260737868)⟩,⟨powerIntervalFromScaled (80798104442380249/50000000000000000:ℚ) (20159622583198,20180274940146), powerIntervalFromScaled (870086857034913263/500000000000000000:ℚ) (22462845603552,22489410365143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (35948328407410,36161903850839), powerIntervalFromScaled (22052360267/12092928000:ℚ) (36609601484793,36830213591960)⟩,⟨powerIntervalFromScaled (82713333288565249/50000000000000000:ℚ) (20861493117837,20883908282266), powerIntervalFromScaled (887684499739513263/500000000000000000:ℚ) (23129603408380,23157945951542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11927216161/6424368000:ℚ) (38054914348008,38291099378916), powerIntervalFromScaled (24062822759/12848736000:ℚ) (38776635044893,39020693248219)⟩,⟨powerIntervalFromScaled (93246262991555249/50000000000000000:ℚ) (24853651343576,24886719313622), powerIntervalFromScaled (997208482552463263/500000000000000000:ℚ) (27414478985893,27454886004820)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (36261361315095,36478260737868), powerIntervalFromScaled (367743343/200761500:ℚ) (36964690800186,37189104571631)⟩,⟨powerIntervalFromScaled (165330911534163411/100000000000000000:ℚ) (20843855370324,20866225807600), powerIntervalFromScaled (889787631099333191/500000000000000000:ℚ) (23209699697540,23238257711955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (36609601484793,36830213591960), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37277352137554,37505126549778)⟩,⟨powerIntervalFromScaled (168813313231143411/100000000000000000:ℚ) (21488317142619,21512335895726), powerIntervalFromScaled (905588730006683191/500000000000000000:ℚ) (23814257421280,23844454749021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24062822759/12848736000:ℚ) (38776635044893,39020693248219), powerIntervalFromScaled (6067803299/3212184000:ℚ) (39505642660429,39757717353724)⟩,⟨powerIntervalFromScaled (190483648832143411/100000000000000000:ℚ) (25634472463736,25669738968525), powerIntervalFromScaled (1018218270203983191/500000000000000000:ℚ) (28262312405981,28305228124532)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575)⟩ ![
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (36964690800186,37189104571631), powerIntervalFromScaled (47279538341/25697472000:ℚ) (37319077825456,37547301656657)⟩,⟨powerIntervalFromScaled (68290341872115913/40000000000000000:ℚ) (21844879939601,21869822876270), powerIntervalFromScaled (89151545979713587/50000000000000000:ℚ) (23275568167171,23304303681200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37277352137554,37505126549778), powerIntervalFromScaled (759231260621/411159552000:ℚ) (37613659269218,37845062175156)⟩,⟨powerIntervalFromScaled (69540987221587913/40000000000000000:ℚ) (22431756633885,22458239203289), powerIntervalFromScaled (90640348572208587/50000000000000000:ℚ) (23845563090035,23875845922970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6067803299/3212184000:ℚ) (39505642660429,39757717353724), powerIntervalFromScaled (48750816829/25697472000:ℚ) (39872882209478,40129019154382)⟩,⟨powerIntervalFromScaled (78454149313087913/40000000000000000:ℚ) (26753113100929,26791589776938), powerIntervalFromScaled (102060133468338587/50000000000000000:ℚ) (28358992300715,28402196478222)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (47279538341/25697472000:ℚ) (37319077825456,37547301656657), powerIntervalFromScaled (23743964389/12848736000:ℚ) (37675281418752,37907350709112)⟩,⟨powerIntervalFromScaled (215768085045377939/125000000000000000:ℚ) (22198792791364,22224661471030), powerIntervalFromScaled (1802597689014503023/1000000000000000000:ℚ) (23649639707325,23679388408113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (37613659269218,37845062175156), powerIntervalFromScaled (381190798901/205579776000:ℚ) (37951589044542,38186652124821)⟩,⟨powerIntervalFromScaled (219450353092402939/125000000000000000:ℚ) (22754385182834,22781723762986), powerIntervalFromScaled (1830527830585403023/1000000000000000000:ℚ) (24186846921306,24218065790870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48750816829/25697472000:ℚ) (39872882209478,40129019154382), powerIntervalFromScaled (24479603633/12848736000:ℚ) (40241947255253,40502182595565)⟩,⟨powerIntervalFromScaled (247690639845652939/125000000000000000:ℚ) (27155996802447,27195646570317), powerIntervalFromScaled (2062080877659803023/1000000000000000000:ℚ) (28783727134369,28828204269619)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536)⟩ ![
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (37675281418752,37907350709112), powerIntervalFromScaled (9539263843/5139494400:ℚ) (38033302858792,38269253114140)⟩,⟨powerIntervalFromScaled (218130397540424227/125000000000000000:ℚ) (22554728111777,22581536157834), powerIntervalFromScaled (1822178708419256849/1000000000000000000:ℚ) (24025861616309,24056638067831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (37951589044542,38186652124821), powerIntervalFromScaled (255177311661/137053184000:ℚ) (38291142538932,38529897563722)⟩,⟨powerIntervalFromScaled (221584242862799227/125000000000000000:ℚ) (23078329668553,23106534490664), powerIntervalFromScaled (1848243153377456849/1000000000000000000:ℚ) (24529549359017,24561715252480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24479603633/12848736000:ℚ) (40241947255253,40502182595565), powerIntervalFromScaled (49167597703/25697472000:ℚ) (40612839044046,40877209027704)⟩,⟨powerIntervalFromScaled (250213720496686727/125000000000000000:ℚ) (27561041638318,27601879616204), powerIntervalFromScaled (2082974299775656849/1000000000000000000:ℚ) (29210760030842,29256526266805)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (9539263843/5139494400:ℚ) (38033302858792,38269253114140), powerIntervalFromScaled (11976177413/6424368000:ℚ) (38393143419590,38633010251851)⟩,⟨powerIntervalFromScaled (352790787564691129/200000000000000000:ℚ) (22912676855153,22940437876447), powerIntervalFromScaled (1841773859372339701/1000000000000000000:ℚ) (24404224779249,24436043532324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (38291142538932,38529897563722), powerIntervalFromScaled (192170568041/102789888000:ℚ) (38632320824064,38874799652819)⟩,⟨powerIntervalFromScaled (357947581167491129/200000000000000000:ℚ) (23403578302137,23432659552593), powerIntervalFromScaled (1865952799469139701/1000000000000000000:ℚ) (24873658345286,24906782204711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49167597703/25697472000:ℚ) (40612839044046,40877209027704), powerIntervalFromScaled (2468799407/1284873600:ℚ) (40985558817700,41254099796468)⟩,⟨powerIntervalFromScaled (404381511269771129/200000000000000000:ℚ) (27968238733744,28010280024222), powerIntervalFromScaled (2103882813834039701/1000000000000000000:ℚ) (29640082031911,29687153497479)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319)⟩ ![
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (38393143419590,38633010251851), powerIntervalFromScaled (48113100089/25697472000:ℚ) (38754804370491,38998623497356)⟩,⟨powerIntervalFromScaled (1782876845255140689/1000000000000000000:ℚ) (23272630093973,23301357684782), powerIntervalFromScaled (1861383024797557179/1000000000000000000:ℚ) (24784720197806,24817595790065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (38632320824064,38874799652819), powerIntervalFromScaled (154366521869/82231910400:ℚ) (38975124967918,39221359549114)⟩,⟨powerIntervalFromScaled (1806794585702540689/1000000000000000000:ℚ) (23730119407350,23760087227749), powerIntervalFromScaled (1883656629973357179/1000000000000000000:ℚ) (25219161933938,25253254656195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2468799407/1284873600:ℚ) (40985558817700,41254099796468), powerIntervalFromScaled (49584378577/25697472000:ℚ) (41360107813647,41632856242802)⟩,⟨powerIntervalFromScaled (2042118385066140689/1000000000000000000:ℚ) (28377579319656,28420839009703), powerIntervalFromScaled (2124806299342157179/1000000000000000000:ℚ) (30071684283996,30120077093952)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (48113100089/25697472000:ℚ) (38754804370491,38998623497356), powerIntervalFromScaled (24160745263/12848736000:ℚ) (39118286976211,39366094220812)⟩,⟨powerIntervalFromScaled (1801811796239188091/1000000000000000000:ℚ) (23634579015895,23664286755910), powerIntervalFromScaled (940503044477285337/500000000000000000:ℚ) (25167338987296,25201285943141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (38975124967918,39221359549114), powerIntervalFromScaled (129163824421/68526592000:ℚ) (39319556034802,39569578405681)⟩,⟨powerIntervalFromScaled (1823843855981888091/1000000000000000000:ℚ) (24057941418194,24088805905381), powerIntervalFromScaled (950677253720735337/500000000000000000:ℚ) (25566048288130,25601120724914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49584378577/25697472000:ℚ) (41360107813647,41632856242802), powerIntervalFromScaled (24896384507/12848736000:ℚ) (41736487264936,42013479702959)⟩,⟨powerIntervalFromScaled (2062342140554788091/1000000000000000000:ℚ) (28789054730260,28833547891245), powerIntervalFromScaled (1072872318584635337/500000000000000000:ℚ) (30505558035762,30555288290749)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173)⟩ ![
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (39118286976211,39366094220812), powerIntervalFromScaled (48529880963/25697472000:ℚ) (39483592496874,39735423787459)⟩,⟨powerIntervalFromScaled (1820758685602530963/1000000000000000000:ℚ) (23998514920877,24029216375184), powerIntervalFromScaled (475160734353319357/250000000000000000:ℚ) (25552072373867,25587105204440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (39319556034802,39569578405681), powerIntervalFromScaled (778133283707/411159552000:ℚ) (39665615085383,39919457371690)⟩,⟨powerIntervalFromScaled (1840885591461630963/1000000000000000000:ℚ) (24387032876536,24418804082641), powerIntervalFromScaled (479761573959094357/250000000000000000:ℚ) (25914305678013,25950368635862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24896384507/12848736000:ℚ) (41736487264936,42013479702959), powerIntervalFromScaled (50001159451/25697472000:ℚ) (42114698400272,42395971508542)⟩,⟨powerIntervalFromScaled (2082578714475030963/1000000000000000000:ℚ) (29202656400648,29248398088320), powerIntervalFromScaled (541674427380394357/250000000000000000:ℚ) (30941694635795,30992778422281)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (48529880963/25697472000:ℚ) (39483592496874,39735423787459), powerIntervalFromScaled (243691357/128487360:ℚ) (39850722188047,40106613557658)⟩,⟨powerIntervalFromScaled (919858704678142527/500000000000000000:ℚ) (24364429218399,24396137937467), powerIntervalFromScaled (24003668212873367/12500000000000000:ℚ) (25938911691792,25975044894939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (39665615085383,39919457371690), powerIntervalFromScaled (97660452611/51394944000:ℚ) (40013303176710,40270997592446)⟩,⟨powerIntervalFromScaled (928959834103592527/500000000000000000:ℚ) (24717382429829,24750070362309), powerIntervalFromScaled (24209148256358367/12500000000000000:ℚ) (26263922478515,26300986718828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50001159451/25697472000:ℚ) (42114698400272,42395971508542), powerIntervalFromScaled (784524217/401523000:ℚ) (42494742444051,42780332986534)⟩,⟨powerIntervalFromScaled (1051413999848042527/500000000000000000:ℚ) (29618375864522,29665381118996), powerIntervalFromScaled (27345817498968367/12500000000000000:ℚ) (31380085530349,31432538920598)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478)⟩ ![
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (39850722188047,40106613557658), powerIntervalFromScaled (48946661837/25697472000:ℚ) (40219677300774,40479664886930)⟩,⟨powerIntervalFromScaled (929343932336768709/500000000000000000:ℚ) (24732313424775,24765042944435), powerIntervalFromScaled (484989383980747973/250000000000000000:ℚ) (26327848380853,26365096441095)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (40013303176710,40270997592446), powerIntervalFromScaled (261477986023/137053184000:ℚ) (40362621362245,40624200209407)⟩,⟨powerIntervalFromScaled (937472981769918709/500000000000000000:ℚ) (25048978828883,25082593450556), powerIntervalFromScaled (488602767042672973/250000000000000000:ℚ) (26614887167143,26652963406199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (784524217/401523000:ℚ) (42494742444051,42780332986534), powerIntervalFromScaled (2016717613/1027898880:ℚ) (42876620616385,43166565459336)⟩,⟨powerIntervalFromScaled (1061544945136968709/500000000000000000:ℚ) (30036204751956,30084488597703), powerIntervalFromScaled (552161898290897973/250000000000000000:ℚ) (31820722261160,31874561313205)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (48946661837/25697472000:ℚ) (40219677300774,40479664886930), powerIntervalFromScaled (24577526137/12848736000:ℚ) (40590459081617,40854579125996)⟩,⟨powerIntervalFromScaled (187766994986838831/100000000000000000:ℚ) (25102159160563,25135923002001), powerIntervalFromScaled (979817531725621617/500000000000000000:ℚ) (26718873983824,26757251372324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (40362621362245,40624200209407), powerIntervalFromScaled (3150337181/1644638208:ℚ) (40713570691888,40979066360220)⟩,⟨powerIntervalFromScaled (189196435601548831/100000000000000000:ℚ) (25381810925732,25416362154821), powerIntervalFromScaled (986041893436821617/500000000000000000:ℚ) (26967188321895,27006287230878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2016717613/1027898880:ℚ) (42876620616385,43166565459336), powerIntervalFromScaled (25313165381/12848736000:ℚ) (43260334133144,43554670244802)⟩,⟨powerIntervalFromScaled (214336428142948831/100000000000000000:ℚ) (30456134787245,30505712233082), powerIntervalFromScaled (1114822087665921617/500000000000000000:ℚ) (32263596463348,32318837220961)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022)⟩ ![
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (40590459081617,40854579125996), powerIntervalFromScaled (49363442711/25697472000:ℚ) (40963068772685,41231357620811)⟩,⟨powerIntervalFromScaled (948331782187846541/500000000000000000:ℚ) (25473958148075,25508769817814), powerIntervalFromScaled (395865186038104949/200000000000000000:ℚ) (27111980144026,27151501318560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (40713570691888,40979066360220), powerIntervalFromScaled (790734632431/411159552000:ℚ) (41066152212002,41335597178746)⟩,⟨powerIntervalFromScaled (954487362701396541/500000000000000000:ℚ) (25715867671546,25751365381722), powerIntervalFromScaled (397949977196804949/200000000000000000:ℚ) (27320814619222,27360946824239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25313165381/12848736000:ℚ) (43260334133144,43554670244802), powerIntervalFromScaled (50834721199/25697472000:ℚ) (43645884205981,43944648656272)⟩,⟨powerIntervalFromScaled (1081825534764196541/500000000000000000:ℚ) (30878157786827,30929043825911), powerIntervalFromScaled (450131006747324949/200000000000000000:ℚ) (32708699863368,32765358356036)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (49363442711/25697472000:ℚ) (40963068772685,41231357620811), powerIntervalFromScaled (12392958287/6424368000:ℚ) (41337507611674,41610001712600)⟩,⟨powerIntervalFromScaled (1915668608730506231/1000000000000000000:ℚ) (25847702208954,25883575198845), powerIntervalFromScaled (79961201116459141/40000000000000000:ℚ) (27507158602956,27547838007886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (41066152212002,41335597178746), powerIntervalFromScaled (66157080801/34263296000:ℚ) (41420366965441,41693793795085)⟩,⟨powerIntervalFromScaled (1925976952662206231/1000000000000000000:ℚ) (26051138114625,26087592135047), powerIntervalFromScaled (80296369446399141/40000000000000000:ℚ) (27675754832030,27716930914140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50834721199/25697472000:ℚ) (43645884205981,43944648656272), powerIntervalFromScaled (12760777909/6424368000:ℚ) (44033272042367,44336502002608)⟩,⟨powerIntervalFromScaled (2183950152060106231/1000000000000000000:ℚ) (31302265657262,31354475267078), powerIntervalFromScaled (90867202276491141/40000000000000000:ℚ) (33156024277025,33214116519923)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (249/256:ℚ) (9416117266122,9418728203996)⟩ ![
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (41337507611674,41610001712600), powerIntervalFromScaled (99352056733/51394944000:ℚ) (41525413347220,41800023775211)⟩,⟨powerIntervalFromScaled (485980050082743769/250000000000000000:ℚ) (26406446879092,26443921262082), powerIntervalFromScaled (999849176645383809/500000000000000000:ℚ) (27520593902311,27561312831669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (41420366965441,41693793795085), powerIntervalFromScaled (318184055281/164463820800:ℚ) (41598087129595,41873517129571)⟩,⟨powerIntervalFromScaled (488051533926918769/250000000000000000:ℚ) (26571035046176,26608984466217), powerIntervalFromScaled (1003523844363383809/500000000000000000:ℚ) (27668473508241,27709628108738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12760777909/6424368000:ℚ) (44033272042367,44336502002608), powerIntervalFromScaled (102294613709/51394944000:ℚ) (44227655498091,44533132184152)⟩,⟨powerIntervalFromScaled (553374160850068769/250000000000000000:ℚ) (31922830168054,31976991597170), powerIntervalFromScaled (1136504597092433809/500000000000000000:ℚ) (33184367105434,33242550491016)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9416117266122,9418728203996), powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935)⟩ ![
    ⟨⟨powerIntervalFromScaled (99352056733/51394944000:ℚ) (41525413347220,41800023775211), powerIntervalFromScaled (9956044717/5139494400:ℚ) (41713776831898,41990512737901)⟩,⟨powerIntervalFromScaled (390695111620690197/200000000000000000:ℚ) (26596278776960,26634301188176), powerIntervalFromScaled (1004757572903394091/500000000000000000:ℚ) (27718178455997,27759479753525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (41598087129595,41873517129571), powerIntervalFromScaled (797035306793/411159552000:ℚ) (41776215991573,42053657335610)⟩,⟨powerIntervalFromScaled (392148587268190197/200000000000000000:ℚ) (26740943305104,26779384683457), powerIntervalFromScaled (1007914802788844091/500000000000000000:ℚ) (27845506269692,27887183952059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (102294613709/51394944000:ℚ) (44227655498091,44533132184152), powerIntervalFromScaled (51251502073/25697472000:ℚ) (44422498845625,44730231588224)⟩,⟨powerIntervalFromScaled (444739954638110197/200000000000000000:ℚ) (32138017200768,32192859587504), powerIntervalFromScaled (1141743515419544091/500000000000000000:ℚ) (33408066162421,33466970144445)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935), powerIntervalFromScaled (251/256:ℚ) (9581009060952,9582899053989)⟩ ![
    ⟨⟨powerIntervalFromScaled (9956044717/5139494400:ℚ) (41713776831898,41990512737901), powerIntervalFromScaled (99768837607/51394944000:ℚ) (41902598219193,42181468767012)⟩,⟨powerIntervalFromScaled (1963033739770514459/1000000000000000000:ℚ) (26786595355661,26825169186480), powerIntervalFromScaled (504833790768878939/250000000000000000:ℚ) (27916273443636,27958160684859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (41776215991573,42053657335610), powerIntervalFromScaled (532406983589/274106368000:ℚ) (41954753680757,42234214553420)⟩,⟨powerIntervalFromScaled (1969277655738014459/1000000000000000000:ℚ) (26911151261198,26950087051044), powerIntervalFromScaled (506152435429078939/250000000000000000:ℚ) (28022858793680,28065062155828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51251502073/25697472000:ℚ) (44422498845625,44730231588224), powerIntervalFromScaled (102711394583/51394944000:ℚ) (44617802234740,44927800377184)⟩,⟨powerIntervalFromScaled (2233905941143214459/1000000000000000000:ℚ) (32353723997521,32409251105257), powerIntervalFromScaled (573492081023178939/250000000000000000:ℚ) (33632312770661,33691941315646)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9581009060952,9582899053989), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (99768837607/51394944000:ℚ) (41902598219193,42181468767012), powerIntervalFromScaled (24994307011/12848736000:ℚ) (42091877662322,42372892028593)⟩,⟨powerIntervalFromScaled (3852724088355231/1953125000000000:ℚ) (26977395626414,27016524266369), powerIntervalFromScaled (253644799008100489/125000000000000000:ℚ) (28114877870186,28157354628947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (41954753680757,42234214553420), powerIntervalFromScaled (400092821987/205579776000:ℚ) (42133700326311,42415188922988)⟩,⟨powerIntervalFromScaled (15451642807767799/7812500000000000:ℚ) (27081657577287,27121090226239), powerIntervalFromScaled (254173510188037989/125000000000000000:ℚ) (28200529714889,28243261349125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (102711394583/51394944000:ℚ) (44617802234740,44927800377184), powerIntervalFromScaled (5145989251/2569747200:ℚ) (44813565814954,45125838713123)⟩,⟨powerIntervalFromScaled (70128597962268071/31250000000000000:ℚ) (32569949576654,32626165166801), powerIntervalFromScaled (288056632564725489/125000000000000000:ℚ) (33857105941643,33917463014319)⟩⟩]))

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (253/256:ℚ) (9747445288775,9748594381041)⟩ ![
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (42091877662322,42372892028593), powerIntervalFromScaled (100185618481/51394944000:ℚ) (42281615314230,42564782688410)⟩,⟨powerIntervalFromScaled (1982158526476587471/1000000000000000000:ℚ) (27168678606128,27208365442904), powerIntervalFromScaled (2038984819812202483/1000000000000000000:ℚ) (28313990746240,28357060594703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (42133700326311,42415188922988), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42313056057189,42596580584074)⟩,⟨powerIntervalFromScaled (1986340792875487471/1000000000000000000:ℚ) (27252460921830,27292392871935), powerIntervalFromScaled (2042164609378602483/1000000000000000000:ℚ) (28378517673602,28421780166637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5145989251/2569747200:ℚ) (44813565814954,45125838713123), powerIntervalFromScaled (103128175457/51394944000:ℚ) (45009789735527,45324346757856)⟩,⟨powerIntervalFromScaled (2254327341739787471/1000000000000000000:ℚ) (32786692961713,32843600793711), powerIntervalFromScaled (2314941226756802483/1000000000000000000:ℚ) (34082444692002,34143534255307)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9747445288775,9748594381041), powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311)⟩ ![
    ⟨⟨powerIntervalFromScaled (100185618481/51394944000:ℚ) (42281615314230,42564782688410), powerIntervalFromScaled (50197004459/25697472000:ℚ) (42471811327598,42757140911938)⟩,⟨powerIntervalFromScaled (1991725107520927841/1000000000000000000:ℚ) (27360443317308,27400691736741), powerIntervalFromScaled (81952577336957281/40000000000000000:ℚ) (28513611087957,28557277596602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42313056057189,42596580584074), powerIntervalFromScaled (3150337181/1612390400:ℚ) (42492821002130,42778389676208)⟩,⟨powerIntervalFromScaled (1994869181816827841/1000000000000000000:ℚ) (27423559968859,27463993656598), powerIntervalFromScaled (82037572394037281/40000000000000000:ℚ) (28556821315652,28600617248597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103128175457/51394944000:ℚ) (45009789735527,45324346757856), powerIntervalFromScaled (51668282947/25697472000:ℚ) (45206474145468,45523324672928)⟩,⟨powerIntervalFromScaled (2264542549650627841/1000000000000000000:ℚ) (33003953181361,33061557012680), powerIntervalFromScaled (93017312380917281/40000000000000000:ℚ) (34308328043482,34370154058559)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311), powerIntervalFromScaled (255/256:ℚ) (9915428034785,9915816122253)⟩ ![
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (42471811327598,42757140911938), powerIntervalFromScaled (20120479871/10278988800:ℚ) (42662465854838,42949966864370)⟩,⟨powerIntervalFromScaled (2001294464469451443/1000000000000000000:ℚ) (27552688788021,27593502174102), powerIntervalFromScaled (2058647220074656127/1000000000000000000:ℚ) (28713737917005,28758004654631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (42492821002130,42778389676208), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (42672995289661,42960616338695)⟩,⟨powerIntervalFromScaled (2003395431922651443/1000000000000000000:ℚ) (27594953397925,27635891254222), powerIntervalFromScaled (2059712167507156127/1000000000000000000:ℚ) (28735439292362,28779771240733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51668282947/25697472000:ℚ) (45206474145468,45523324672928), powerIntervalFromScaled (103544956331/51394944000:ℚ) (45403619193531,45722772619612)⟩,⟨powerIntervalFromScaled (2274760746256451443/1000000000000000000:ℚ) (33221729269355,33280032855496), powerIntervalFromScaled (2335927795598856127/1000000000000000000:ℚ) (34534755022867,34597321449068)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9915428034785,9915816122253), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (20120479871/10278988800:ℚ) (42662465854838,42949966864370), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42853579048098,43143260710612)⟩,⟨powerIntervalFromScaled (1005433292741787231/500000000000000000:ℚ) (27745414051817,27786795786688), powerIntervalFromScaled (413696633401306067/200000000000000000:ℚ) (28914370260496,28959240794215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (42672995289661,42960616338695), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42853579048098,43143260710612)⟩,⟨powerIntervalFromScaled (1005959764482937231/500000000000000000:ℚ) (27766639894051,27808084344271), powerIntervalFromScaled (413696633401306067/200000000000000000:ℚ) (28914370260496,28959240794215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103544956331/51394944000:ℚ) (45403619193531,45722772619612), powerIntervalFromScaled (6484584173/3212184000:ℚ) (45601225028220,45922690758913)⟩,⟨powerIntervalFromScaled (1142490959676437231/500000000000000000:ℚ) (33440020264480,33499027358970), powerIntervalFromScaled (469285234367326067/200000000000000000:ℚ) (34761724661946,34825035456822)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T1Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T1Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (90713269448,92700585058), powerIntervalFromScaled (739617643/2141456000:ℚ) (995650444459,1006291746999)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (102913795208579511/200000000000000000:ℚ) (3783142253796,3788508782280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (473377589277,480079020097)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104728060597539511/200000000000000000:ℚ) (3881108472854,3886469067272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (20157456407,20742336930), powerIntervalFromScaled (51813019/171316480:ℚ) (746428597318,755408508687)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (104324911469399511/200000000000000000:ℚ) (3859270901186,3864633133933)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (995650444459,1006291746999), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1861475805109,1875953668806)⟩,⟨powerIntervalFromScaled (66860938286812221/200000000000000000:ℚ) (2012973510220,2017684638408), powerIntervalFromScaled (12428963685739139/20000000000000000:ℚ) (4986077845661,4991140772211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (473377589277,480079020097), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1141105308621,1152576729316)⟩,⟨powerIntervalFromScaled (81328477076612221/200000000000000000:ℚ) (2680973814668,2686125534216), powerIntervalFromScaled (13473509396103139/20000000000000000:ℚ) (5610864455706,5615594920954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (746428597318,755408508687), powerIntervalFromScaled (10922290031/25697472000:ℚ) (1561991145806,1575412672963)⟩,⟨powerIntervalFromScaled (72871758203672221/200000000000000000:ℚ) (2283145220527,2288068383140), powerIntervalFromScaled (12927407380021139/20000000000000000:ℚ) (5281306407078,5286225641287)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1861475805109,1875953668806), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2404747175767,2420592247312)⟩,⟨powerIntervalFromScaled (47703810955724209/100000000000000000:ℚ) (3386375041305,3391726713176), powerIntervalFromScaled (617981834168159183/1000000000000000000:ℚ) (4945443037233,4950523779437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1141105308621,1152576729316), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1594410916818,1607958783879)⟩,⟨powerIntervalFromScaled (55830145590054209/100000000000000000:ℚ) (4262637209339,4267941122116), powerIntervalFromScaled (690018883816959183/1000000000000000000:ℚ) (5811116422979,5815718293683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10922290031/25697472000:ℚ) (1561991145806,1575412672963), powerIntervalFromScaled (8331639081/17131648000:ℚ) (2092381800877,2107519593386)⟩,⟨powerIntervalFromScaled (50834537494984209/100000000000000000:ℚ) (3716390313605,3721758771947), powerIntervalFromScaled (647930300098459183/1000000000000000000:ℚ) (5299963377343,5304872708276)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991)⟩ ![
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2404747175767,2420592247312), powerIntervalFromScaled (1654901131/3023232000:ℚ) (2704657345965,2721004413624)⟩,⟨powerIntervalFromScaled (265080977898578563/500000000000000000:ℚ) (3952027245389,3957381288632), powerIntervalFromScaled (24055921313499971/40000000000000000:ℚ) (4752500703909,4757659326905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1594410916818,1607958783879), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1851912461310,1866360244608)⟩,⟨powerIntervalFromScaled (307813186349378563/500000000000000000:ℚ) (4917890904540,4922983449883), powerIntervalFromScaled (27297266349295971/40000000000000000:ℚ) (5717875644250,5722538663466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8331639081/17131648000:ℚ) (2092381800877,2107519593386), powerIntervalFromScaled (3125892451/6046464000:ℚ) (2389106201558,2404920531248)⟩,⟨powerIntervalFromScaled (280885172017378563/500000000000000000:ℚ) (4301439442914,4306734723280), powerIntervalFromScaled (25305382813059971/40000000000000000:ℚ) (5117927000529,5122928815738)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654901131/3023232000:ℚ) (2704657345965,2721004413624), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3023653262450,3040365870691)⟩,⟨powerIntervalFromScaled (536022575133547921/1000000000000000000:ℚ) (4016103323542,4021449850938), powerIntervalFromScaled (121327902924495673/200000000000000000:ℚ) (4813219273973,4818354597883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1851912461310,1866360244608), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2130309893116,2145544457648)⟩,⟨powerIntervalFromScaled (625504716437847921/1000000000000000000:ℚ) (5033764554248,5038805957987), powerIntervalFromScaled (138382800617595673/200000000000000000:ℚ) (5834480270454,5839066475849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3125892451/6046464000:ℚ) (2389106201558,2404920531248), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2707147856455,2723498425204)⟩,⟨powerIntervalFromScaled (567709319682247921/1000000000000000000:ℚ) (4368129238727,4373408492714), powerIntervalFromScaled (127638925812635673/200000000000000000:ℚ) (5183864904740,5188834292787)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3023653262450,3040365870691), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3361902417174,3378833091356)⟩,⟨powerIntervalFromScaled (537478985305588151/1000000000000000000:ℚ) (4032077253034,4037421673689), powerIntervalFromScaled (303743671080245103/500000000000000000:ℚ) (4823063605801,4828195046653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2130309893116,2145544457648), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2429833868654,2445727267712)⟩,⟨powerIntervalFromScaled (630789567669988151/1000000000000000000:ℚ) (5096105829422,5101118103995), powerIntervalFromScaled (348410839546945103/500000000000000000:ℚ) (5895121897038,5899666807740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2707147856455,2723498425204), powerIntervalFromScaled (19813615343/34263296000:ℚ) (3046716599887,3063449411092)⟩,⟨powerIntervalFromScaled (569017353331988151/1000000000000000000:ℚ) (4382860949223,4388136462021), powerIntervalFromScaled (319568941379995103/500000000000000000:ℚ) (5195077622698,5200041374466)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (29/64:ℚ) (1794705161780,1808968196785)⟩ ![
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3361902417174,3378833091356), powerIntervalFromScaled (63682706879/102789888000:ℚ) (3538297416396,3555278480162)⟩,⟨powerIntervalFromScaled (138167007341600783/250000000000000000:ℚ) (4199860556105,4205177342285), powerIntervalFromScaled (29455632594691559/50000000000000000:ℚ) (4611144128337,4616352586792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2429833868654,2445727267712), powerIntervalFromScaled (22052360267/41115955200:ℚ) (2587587160447,2603757539839)⟩,⟨powerIntervalFromScaled (161955030849675783/250000000000000000:ℚ) (5298644967083,5303555000987), powerIntervalFromScaled (34115975337291559/50000000000000000:ℚ) (5716500971512,5721164875769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19813615343/34263296000:ℚ) (3046716599887,3063449411092), powerIntervalFromScaled (122032029239/205579776000:ℚ) (3224636568689,3241498614472)⟩,⟨powerIntervalFromScaled (146011503983850783/250000000000000000:ℚ) (4553241728190,4558468787189), powerIntervalFromScaled (31031561681126559/50000000000000000:ℚ) (4976491544151,4981558717309)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1794705161780,1808968196785), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (63682706879/102789888000:ℚ) (3538297416396,3555278480162), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3719565473592,3736556093916)⟩,⟨powerIntervalFromScaled (110007771205030467/200000000000000000:ℚ) (4170663157570,4175985466260), powerIntervalFromScaled (73289049757334323/125000000000000000:ℚ) (4579113714518,4584332594268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/41115955200:ℚ) (2587587160447,2603757539839), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2750703359974,2767113457056)⟩,⟨powerIntervalFromScaled (129396623942230467/200000000000000000:ℚ) (5288632498870,5293547855764), powerIntervalFromScaled (85172927956696823/125000000000000000:ℚ) (5705031266437,5709702536321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122032029239/205579776000:ℚ) (3224636568689,3241498614472), powerIntervalFromScaled (6259118321/10278988800:ℚ) (3408012726145,3424960602519)⟩,⟨powerIntervalFromScaled (116239681032970467/200000000000000000:ℚ) (4520800541050,4526037553105), powerIntervalFromScaled (77209810353671823/125000000000000000:ℚ) (4941891965976,4946974242021)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009)⟩ ![
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3719565473592,3736556093916), powerIntervalFromScaled (22216378083/34263296000:ℚ) (3905725700742,3922683767600)⟩,⟨powerIntervalFromScaled (546316918780009201/1000000000000000000:ℚ) (4129440830919,4134770428649), powerIntervalFromScaled (582417493886008349/1000000000000000000:ℚ) (4534679929002,4539912724217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2750703359974,2767113457056), powerIntervalFromScaled (116562475697/205579776000:ℚ) (2919208214894,2935819080718)⟩,⟨powerIntervalFromScaled (645003387468209201/1000000000000000000:ℚ) (5264974264491,5269902089093), powerIntervalFromScaled (679303705247808349/1000000000000000000:ℚ) (5679574853090,5684262350434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6259118321/10278988800:ℚ) (3408012726145,3424960602519), powerIntervalFromScaled (42777567867/68526592000:ℚ) (3596868767187,3613857496141)⟩,⟨powerIntervalFromScaled (577199545925909201/1000000000000000000:ℚ) (4475367973315,4480618353195), powerIntervalFromScaled (613572768630708349/1000000000000000000:ℚ) (4893909421321,4899012057047)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (22216378083/34263296000:ℚ) (3905725700742,3922683767600), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4096796852068,4113678998357)⟩,⟨powerIntervalFromScaled (541503871264908079/1000000000000000000:ℚ) (4076326454048,4081664558121), powerIntervalFromScaled (577429772184864319/1000000000000000000:ℚ) (4477979719992,4483229349557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/205579776000:ℚ) (2919208214894,2935819080718), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3093126885791,3109897917017)⟩,⟨powerIntervalFromScaled (641881979398908079/1000000000000000000:ℚ) (5227741015472,5232688147614), powerIntervalFromScaled (676081520769664319/1000000000000000000:ℚ) (5640205520441,5644917786469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42777567867/68526592000:ℚ) (3596868767187,3613857496141), powerIntervalFromScaled (65741520391/102789888000:ℚ) (3791227896779,3808210953373)⟩,⟨powerIntervalFromScaled (572050675763308079/1000000000000000000:ℚ) (4417084034653,4422350578091), powerIntervalFromScaled (608315465540364319/1000000000000000000:ℚ) (4832685290521,4837812907833)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4096796852068,4113678998357), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4493745241104,4510340511886)⟩,⟨powerIntervalFromScaled (257761673989299379/500000000000000000:ℚ) (3793411685671,3798777764046), powerIntervalFromScaled (116756805346151719/200000000000000000:ℚ) (4550253971224,4555481961001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3093126885791,3109897917017), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3457303552712,3474266638343)⟩,⟨powerIntervalFromScaled (309565367666449379/500000000000000000:ℚ) (4958899542726,4963974438853), powerIntervalFromScaled (136830204671691719/200000000000000000:ℚ) (5738963380239,5743612762468)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65741520391/102789888000:ℚ) (3791227896779,3808210953373), powerIntervalFromScaled (5740988131/8565824000:ℚ) (4196545920961,4213371999273)⟩,⟨powerIntervalFromScaled (272610099619949379/500000000000000000:ℚ) (4117318850545,4122650477821), powerIntervalFromScaled (122868184451931719/200000000000000000:ℚ) (4902875387174,4907974270410)⟩⟩])

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4493745241104,4510340511886), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4910554046565,4926674355375)⟩,⟨powerIntervalFromScaled (499473268081282913/1000000000000000000:ℚ) (3621884422214,3627252615070), powerIntervalFromScaled (567184173739479593/1000000000000000000:ℚ) (4362219207411,4367499941933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3457303552712,3474266638343), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3843423944257,3860397556268)⟩,⟨powerIntervalFromScaled (606100947991982913/1000000000000000000:ℚ) (4806969152608,4812106926624), powerIntervalFromScaled (670828342578679593/1000000000000000000:ℚ) (5576207225707,5580958899446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5740988131/8565824000:ℚ) (4196545920961,4213371999273), powerIntervalFromScaled (72042194753/102789888000:ℚ) (4624143431828,4640608499864)⟩,⟨powerIntervalFromScaled (528079853632382913/1000000000000000000:ℚ) (3929341583017,3934697925339), powerIntervalFromScaled (596904105753779593/1000000000000000000:ℚ) (4700636625631,4705814255057)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4910554046565,4926674355375), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5347361788685,5362809640064)⟩,⟨powerIntervalFromScaled (239542334986340517/500000000000000000:ℚ) (3407650093234,3413004215062), powerIntervalFromScaled (68283334676039613/125000000000000000:ℚ) (4128885269381,4134214961263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3843423944257,3860397556268), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4251670886305,4268461277744)⟩,⟨powerIntervalFromScaled (294259753102340517/500000000000000000:ℚ) (4604353596220,4609564291187), powerIntervalFromScaled (81622460954889613/125000000000000000:ℚ) (5360497223703,5365373765333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72042194753/102789888000:ℚ) (4624143431828,4640608499864), powerIntervalFromScaled (37596265967/51394944000:ℚ) (5074190476748,5090078999091)⟩,⟨powerIntervalFromScaled (253178867034990517/500000000000000000:ℚ) (3695151015425,3700519722628), powerIntervalFromScaled (71863467360252113/125000000000000000:ℚ) (4449395427734,4454653147991)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5347361788685,5362809640064), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6281505813724,6294979900733)⟩,⟨powerIntervalFromScaled (203383420012171109/500000000000000000:ℚ) (2682174295201,2687326567132), powerIntervalFromScaled (537271215695730903/1000000000000000000:ℚ) (4029797205792,4035141932809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4251670886305,4268461277744), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5135240837553,5151036621218)⟩,⟨powerIntervalFromScaled (260580583987921109/500000000000000000:ℚ) (3854256289548,3859618873106), powerIntervalFromScaled (646840305933730903/1000000000000000000:ℚ) (5286924719806,5291840981861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37596265967/51394944000:ℚ) (5074190476748,5090078999091), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6042283479080,6056327984011)⟩,⟨powerIntervalFromScaled (215316015848271109/500000000000000000:ℚ) (2915487029040,2920732187135), powerIntervalFromScaled (564588346889430903/1000000000000000000:ℚ) (4333042806939,4338330679130)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6281505813724,6294979900733), powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (249769709313912769/500000000000000000:ℚ) (3622586204529,3627954412495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5135240837553,5151036621218), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762)⟩,⟨powerIntervalFromScaled (22470880736488469/200000000000000000:ℚ) (408364967671,410274018982), powerIntervalFromScaled (307082958122462769/500000000000000000:ℚ) (4900832242706,4905931983156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6042283479080,6056327984011), powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (261730826046112769/500000000000000000:ℚ) (3879171484798,3884532231792)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16725660735960,16765536873412)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1372159218353/2500000000000:ℚ) (4157633579134,4162958256239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9586892881070,9588756906762), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15527013717008,15558674784502)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2140887392251/5000000000000:ℚ) (2891207705029,2896444505841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462), powerIntervalFromScaled (16487325149/12848736000:ℚ) (17135862213305,17178643195484)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1475435798871/2500000000000:ℚ) (4623306361930,4628510778240)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16725660735960,16765536873412), powerIntervalFromScaled (5928876341/4282912000:ℚ) (20186628979194,20252383069413)⟩,⟨powerIntervalFromScaled (409326777214782913/1000000000000000000:ℚ) (2706904949442,2712068426905), powerIntervalFromScaled (841865701505530903/1000000000000000000:ℚ) (7773793660399,7776649066571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15527013717008,15558674784502), powerIntervalFromScaled (34653708991/25697472000:ℚ) (19076387539924,19133513618974)⟩,⟨powerIntervalFromScaled (289462075319582913/1000000000000000000:ℚ) (1630529108959,1634847450572), powerIntervalFromScaled (729978756461630903/1000000000000000000:ℚ) (6309979043093,6314217541069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16487325149/12848736000:ℚ) (17135862213305,17178643195484), powerIntervalFromScaled (12041662493/8565824000:ℚ) (20868987360444,20940186679963)⟩,⟨powerIntervalFromScaled (450346924949282913/1000000000000000000:ℚ) (3112808384541,3118110733312), powerIntervalFromScaled (910646062560530903/1000000000000000000:ℚ) (8720271187376,8722012754556)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (20186628979194,20252383069413), powerIntervalFromScaled (37056471731/25697472000:ℚ) (22048706479003,22129563754136)⟩,⟨powerIntervalFromScaled (701868193459409201/1000000000000000000:ℚ) (5957685607497,5962186961965), powerIntervalFromScaled (190208017470231719/200000000000000000:ℚ) (9291924790569,9292919992207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (19076387539924,19133513618974), powerIntervalFromScaled (72457755163/51394944000:ℚ) (20998838422061,21071085852942)⟩,⟨powerIntervalFromScaled (590844049532409201/1000000000000000000:ℚ) (4630983855895,4636185696551), powerIntervalFromScaled (169038459446351719/200000000000000000:ℚ) (7818773751627,7821579870805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12041662493/8565824000:ℚ) (20868987360444,20940186679963), powerIntervalFromScaled (75400312139/51394944000:ℚ) (22884315812494,22972193195774)⟩,⟨powerIntervalFromScaled (770104031584409201/1000000000000000000:ℚ) (6823794974006,6827599109785), powerIntervalFromScaled (207060606302991719/200000000000000000:ℚ) (10519885852777,10520664552632)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (22048706479003,22129563754136), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23999288687434,24096754193927)⟩,⟨powerIntervalFromScaled (824852942341488151/1000000000000000000:ℚ) (7545047139989,7548147281829), powerIntervalFromScaled (136804694886371823/125000000000000000:ℚ) (11409099096950,11411295851755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (20998838422061,21071085852942), powerIntervalFromScaled (3150337181/2141456000:ℚ) (23020747858497,23109785100847)⟩,⟨powerIntervalFromScaled (719866136647288151/1000000000000000000:ℚ) (6182506603653,6186843608290), powerIntervalFromScaled (124467581222871823/125000000000000000:ℚ) (9937748768671,9937839268222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75400312139/51394944000:ℚ) (22884315812494,22972193195774), powerIntervalFromScaled (1963766233/1284873600:ℚ) (24999738477560,25106013577612)⟩,⟨powerIntervalFromScaled (908413875690588151/1000000000000000000:ℚ) (8689017759607,8690798589983), powerIntervalFromScaled (149420437182434323/125000000000000000:ℚ) (12978194268027,12983136245875)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23999288687434,24096754193927), powerIntervalFromScaled (13340966367/8565824000:ℚ) (26038933219370,26154557046489)⟩,⟨powerIntervalFromScaled (473405632951478563/500000000000000000:ℚ) (9231542172166,9232618686920), powerIntervalFromScaled (247436190773575673/200000000000000000:ℚ) (13646748314301,13652946407462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (23020747858497,23109785100847), powerIntervalFromScaled (3150337181/2055797760:ℚ) (25142795600357,25250345868348)⟩,⟨powerIntervalFromScaled (424478591504628563/500000000000000000:ℚ) (7869779071841,7872528845920), powerIntervalFromScaled (229351967210755673/200000000000000000:ℚ) (12214597031813,12218166148896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/1284873600:ℚ) (24999738477560,25106013577612), powerIntervalFromScaled (27233662167/17131648000:ℚ) (27215913194335,27342358931076)⟩,⟨powerIntervalFromScaled (523428122457778563/500000000000000000:ℚ) (10691818714151,10692863302868), powerIntervalFromScaled (271192228465315673/200000000000000000:ℚ) (15602373663001,15612513257559)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836)⟩ ![
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (26038933219370,26154557046489), powerIntervalFromScaled (81529011887/51394944000:ℚ) (27092323223697,27217621237770)⟩,⟨powerIntervalFromScaled (277615600241645279/250000000000000000:ℚ) (11653956116484,11656561504117), powerIntervalFromScaled (1270511538456059183/1000000000000000000:ℚ) (14187145583332,14194394150604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (25142795600357,25250345868348), powerIntervalFromScaled (3150337181/2015488000:ℚ) (26241577311518,26359046970962)⟩,⟨powerIntervalFromScaled (255212159766320279/250000000000000000:ℚ) (10306020700169,10306474408148), powerIntervalFromScaled (1184654111775259183/1000000000000000000:ℚ) (12808690454962,12813321867690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27233662167/17131648000:ℚ) (27215913194335,27342358931076), powerIntervalFromScaled (166552310183/102789888000:ℚ) (28361982139805,28499194275664)⟩,⟨powerIntervalFromScaled (307040099615770279/250000000000000000:ℚ) (13501638237253,13507559534686), powerIntervalFromScaled (1398668842245459183/1000000000000000000:ℚ) (16325429807801,16337120123509)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (27092323223697,27217621237770), powerIntervalFromScaled (20753056393/12848736000:ℚ) (28168179937475,28303556008164)⟩,⟨powerIntervalFromScaled (117294965665814209/100000000000000000:ℚ) (12624243146074,12628540344467), powerIntervalFromScaled (334706578781557789/250000000000000000:ℚ) (15315194169592,15324731341142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (26241577311518,26359046970962), powerIntervalFromScaled (40954383353/25697472000:ℚ) (27365637997291,27493477670576)⟩,⟨powerIntervalFromScaled (108787506544024209/100000000000000000:ℚ) (11309299751052,11311332150356), powerIntervalFromScaled (314454620341857789/250000000000000000:ℚ) (13980569762969,13987413149011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166552310183/102789888000:ℚ) (28361982139805,28499194275664), powerIntervalFromScaled (42425661841/25697472000:ℚ) (29533475990046,29681917060297)⟩,⟨powerIntervalFromScaled (129991554826894209/100000000000000000:ℚ) (14669340650341,14677552023008), powerIntervalFromScaled (369165605084882789/250000000000000000:ℚ) (17672215656613,17686917865343)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734)⟩ ![
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (28168179937475,28303556008164), powerIntervalFromScaled (28165146419/17131648000:ℚ) (29266568265459,29412431564940)⟩,⟨powerIntervalFromScaled (617562115266034777/500000000000000000:ℚ) (13613619573932,13619754274661), powerIntervalFromScaled (28137527704537139/20000000000000000:ℚ) (16465565451664,16477561801315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (27365637997291,27493477670576), powerIntervalFromScaled (166967870593/102789888000:ℚ) (28515056323057,28653723047297)⟩,⟨powerIntervalFromScaled (577435018256834777/500000000000000000:ℚ) (12340996143808,12344787802015), powerIntervalFromScaled (26620110669251139/20000000000000000:ℚ) (15184678577110,15193944559070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42425661841/25697472000:ℚ) (29533475990046,29681917060297), powerIntervalFromScaled (11523532303/6852659200:ℚ) (30730471090470,30890609885368)⟩,⟨powerIntervalFromScaled (685826917894584777/500000000000000000:ℚ) (15866854745569,15877555994867), powerIntervalFromScaled (31093884345393139/20000000000000000:ℚ) (19052880503882,19070826383610)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4009040251034,4025962482734), powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637)⟩ ![
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (29266568265459,29412431564940), powerIntervalFromScaled (170474092199/102789888000:ℚ) (29824231802235,29975493794436)⟩,⟨powerIntervalFromScaled (1321291455627185147/1000000000000000000:ℚ) (15023058634764,15031991074333), powerIntervalFromScaled (708881959687373427/500000000000000000:ℚ) (16652041222739,16664447510284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (28515056323057,28653723047297), powerIntervalFromScaled (337086078367/205579776000:ℚ) (29099298837917,29243552457372)⟩,⟨powerIntervalFromScaled (1246140261386985147/1000000000000000000:ℚ) (13791356556831,13797832734639), powerIntervalFromScaled (672284892834173427/500000000000000000:ℚ) (15411267077386,15421004913277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11523532303/6852659200:ℚ) (30730471090470,30890609885368), powerIntervalFromScaled (348856306271/205579776000:ℚ) (31338555143290,31504720529131)⟩,⟨powerIntervalFromScaled (1467681738128285147/1000000000000000000:ℚ) (17515429051799,17529772675052), powerIntervalFromScaled (785343296422123427/500000000000000000:ℚ) (19339862339527,19358501193033)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4219062948017,4235874849637), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (29824231802235,29975493794436), powerIntervalFromScaled (42989326471/25697472000:ℚ) (30387552145379,30544317081699)⟩,⟨powerIntervalFromScaled (1352738902434982113/1000000000000000000:ℚ) (15548240567065,15558266009356), powerIntervalFromScaled (1450962198584970927/1000000000000000000:ℚ) (17224713055790,17238397234810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337086078367/205579776000:ℚ) (29099298837917,29243552457372), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29689909693405,29839866833739)⟩,⟨powerIntervalFromScaled (1280245606003182113/1000000000000000000:ℚ) (14346210807689,14353774371045), powerIntervalFromScaled (1380517173788970927/1000000000000000000:ℚ) (16016853810519,16027876473734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348856306271/205579776000:ℚ) (31338555143290,31504720529131), powerIntervalFromScaled (88001660863/51394944000:ℚ) (31953042605003,32125354088085)⟩,⟨powerIntervalFromScaled (1504171236540482113/1000000000000000000:ℚ) (18155202408945,18171021973094), powerIntervalFromScaled (1609065899223570927/1000000000000000000:ℚ) (20034068057996,20054408811196)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480)⟩ ![
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (30387552145379,30544317081699), powerIntervalFromScaled (57813506523/34263296000:ℚ) (30956537141099,31118909917329)⟩,⟨powerIntervalFromScaled (34602558629410847/25000000000000000:ℚ) (16077653942670,16088807473426), powerIntervalFromScaled (1484084134138337637/1000000000000000000:ℚ) (17802117618102,17817118467804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29689909693405,29839866833739), powerIntervalFromScaled (343386752729/205579776000:ℚ) (30286898375221,30442676440004)⟩,⟨powerIntervalFromScaled (32858452499475847/25000000000000000:ℚ) (14907706329950,14916402266329), powerIntervalFromScaled (1416460786405837637/1000000000000000000:ℚ) (16629686987523,16642043970852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88001660863/51394944000:ℚ) (31953042605003,32125354088085), powerIntervalFromScaled (118385660211/68526592000:ℚ) (32573942692942,32752520538872)⟩,⟨powerIntervalFromScaled (38516284778470847/25000000000000000:ℚ) (18802002015628,18819347281160), powerIntervalFromScaled (1647445196292637637/1000000000000000000:ℚ) (20735946736227,20758044007023)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4656510765492,4672940873480), powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662)⟩ ![
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (30956537141099,31118909917329), powerIntervalFromScaled (87461866627/51394944000:ℚ) (31531194578954,31699280731354)⟩,⟨powerIntervalFromScaled (707690114029212461/500000000000000000:ℚ) (16611158033010,16623474182449), powerIntervalFromScaled (379282002655408163/250000000000000000:ℚ) (18384109909094,18400465635285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343386752729/205579776000:ℚ) (30286898375221,30442676440004), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30890274295572,31051991461193)⟩,⟨powerIntervalFromScaled (674208175735312461/500000000000000000:ℚ) (15475715713039,15485588652244), powerIntervalFromScaled (363099770901383163/250000000000000000:ℚ) (17249636985138,17263377420459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (118385660211/68526592000:ℚ) (32573942692942,32752520538872), powerIntervalFromScaled (179153658907/102789888000:ℚ) (33201264555408,33386229784293)⟩,⟨powerIntervalFromScaled (788560391621362461/500000000000000000:ℚ) (19455704514755,19474624863295), powerIntervalFromScaled (421455728978883163/250000000000000000:ℚ) (21445372311127,21469280336225)⟩⟩])

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4883980836375,4900136438662), powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507)⟩ ![
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (31531194578954,31699280731354), powerIntervalFromScaled (176406946939/102789888000:ℚ) (32111532192749,32285437894176)⟩,⟨powerIntervalFromScaled (1446571032916763117/1000000000000000000:ℚ) (17148615250048,17162127994147), powerIntervalFromScaled (12400737235843421/8000000000000000:ℚ) (18970548012379,18988296248231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30890274295572,31051991461193), powerIntervalFromScaled (116562475697/68526592000:ℚ) (31500046794405,31667822005069)⟩,⟨powerIntervalFromScaled (1382479004578563117/1000000000000000000:ℚ) (16050115064449,16061209278150), powerIntervalFromScaled (11906644524557821/8000000000000000:ℚ) (17876577590739,17891750248101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179153658907/102789888000:ℚ) (33201264555408,33386229784293), powerIntervalFromScaled (72291530999/41115955200:ℚ) (33835017272784,34026491654508)⟩,⟨powerIntervalFromScaled (1613578030562163117/1000000000000000000:ℚ) (20116189572951,20136734007099), powerIntervalFromScaled (13793580244109021/8000000000000000:ℚ) (22162221680750,22187994314979)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5117310959259,5133134327507), powerIntervalFromScaled (95/128:ℚ) (5236180262947,5251815407758)⟩ ![
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (32111532192749,32285437894176), powerIntervalFromScaled (354297107563/205579776000:ℚ) (32403833467404,32580688956060)⟩,⟨powerIntervalFromScaled (745610623778719049/500000000000000000:ℚ) (17927320932607,17942610934517), powerIntervalFromScaled (1553304856041321829/1000000000000000000:ℚ) (19028012500699,19045898628353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (31500046794405,31667822005069), powerIntervalFromScaled (702525191363/411159552000:ℚ) (31807334660024,31978183735879)⟩,⟨powerIntervalFromScaled (715036353861519049/500000000000000000:ℚ) (16863655490514,16876530679557), powerIntervalFromScaled (1493054334023221829/1000000000000000000:ℚ) (17959522629179,17974887206959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72291530999/41115955200:ℚ) (33835017272784,34026491654508), powerIntervalFromScaled (726065647171/411159552000:ℚ) (34154308021383,34349082876261)⟩,⟨powerIntervalFromScaled (831784877780469049/500000000000000000:ℚ) (21033097522608,21055948991465), powerIntervalFromScaled (1730144248061421829/1000000000000000000:ℚ) (22273971774641,22300038171183)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5236180262947,5251815407758), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (354297107563/205579776000:ℚ) (32403833467404,32580688956060), powerIntervalFromScaled (3706045013/2141456000:ℚ) (32697557661395,32877389717493)⟩,⟨powerIntervalFromScaled (301380681011012221/200000000000000000:ℚ) (18203396355479,18219328453281), powerIntervalFromScaled (1569570159677029757/1000000000000000000:ℚ) (19319784131119,19338374297952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (702525191363/411159552000:ℚ) (31807334660024,31978183735879), powerIntervalFromScaled (22052360267/12848736000:ℚ) (32116225140613,32290178103410)⟩,⟨powerIntervalFromScaled (289450704863412221/200000000000000000:ℚ) (17160435678252,17173975019318), powerIntervalFromScaled (1510848998268729757/1000000000000000000:ℚ) (18273065528836,18289160635338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (726065647171/411159552000:ℚ) (34154308021383,34349082876261), powerIntervalFromScaled (7595999837/4282912000:ℚ) (34475209858636,34673315908197)⟩,⟨powerIntervalFromScaled (336390172090592221/200000000000000000:ℚ) (21373455116150,21397177993664), powerIntervalFromScaled (1749162778747429757/1000000000000000000:ℚ) (22632553608317,22659568147827)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (97/128:ℚ) (5478340593184,5493554173519)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (32697557661395,32877389717493), powerIntervalFromScaled (357263534933/205579776000:ℚ) (32992705726147,33175541208413)⟩,⟨powerIntervalFromScaled (1522563155545935889/1000000000000000000:ℚ) (18480401675857,18496984192640), powerIntervalFromScaled (317162884765799511/200000000000000000:ℚ) (19612572360014,19631875503874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (32116225140613,32290178103410), powerIntervalFromScaled (9451011543/5482127360:ℚ) (32426719383871,32603806349966)⟩,⟨powerIntervalFromScaled (1464429903467735889/1000000000000000000:ℚ) (17458766645254,17472981180759), powerIntervalFromScaled (305728187596859511/200000000000000000:ℚ) (18588266477962,18605103914672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7595999837/4282912000:ℚ) (34475209858636,34673315908197), powerIntervalFromScaled (732366321533/411159552000:ℚ) (34797723900973,34999191959167)⟩,⟨powerIntervalFromScaled (1700328375270035889/1000000000000000000:ℚ) (21715464171984,21740070680282), powerIntervalFromScaled (353635899780879511/200000000000000000:ℚ) (22992902283773,23020878018965)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5478340593184,5493554173519), powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567)⟩ ![
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (32992705726147,33175541208413), powerIntervalFromScaled (179373374309/102789888000:ℚ) (33289278609761,33475144455200)⟩,⟨powerIntervalFromScaled (1538200320863696977/1000000000000000000:ℚ) (18758320697998,18775561887606), powerIntervalFromScaled (50063670473976047/31250000000000000:ℚ) (19906360567403,19926385555445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/5482127360:ℚ) (32426719383871,32603806349966), powerIntervalFromScaled (355988101453/205579776000:ℚ) (32738818533206,32919069713257)⟩,⟨powerIntervalFromScaled (1481601686636096977/1000000000000000000:ℚ) (17758634039561,17773534766735), powerIntervalFromScaled (12081484226351043/7812500000000000:ℚ) (18905110885434,18922702408695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (732366321533/411159552000:ℚ) (34797723900973,34999191959167), powerIntervalFromScaled (367758329357/205579776000:ℚ) (35121851260779,35326712233699)⟩,⟨powerIntervalFromScaled (1718702138346296977/1000000000000000000:ℚ) (22059110619571,22084612933082), powerIntervalFromScaled (27924909890892711/15625000000000000:ℚ) (23355003468246,23383953404243)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5601636846242,5616616727567), powerIntervalFromScaled (99/128:ℚ) (5726413938365,5741144606319)⟩ ![
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (33289278609761,33475144455200), powerIntervalFromScaled (120076654101/68526592000:ℚ) (33587277257036,33776200480703)⟩,⟨powerIntervalFromScaled (1553814724866112689/1000000000000000000:ℚ) (19037137389039,19055045436172), powerIntervalFromScaled (809119531278217951/500000000000000000:ℚ) (20201132294799,20221887923553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (32738818533206,32919069713257), powerIntervalFromScaled (715126540087/411159552000:ℚ) (33052523727762,33235969426436)⟩,⟨powerIntervalFromScaled (1498768717210612689/1000000000000000000:ℚ) (18060023684744,18075621555633), powerIntervalFromScaled (782107978564867951/500000000000000000:ℚ) (19223584333136,19241941654122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (367758329357/205579776000:ℚ) (35121851260779,35326712233699), powerIntervalFromScaled (49244466393/27410636800:ℚ) (35447593046430,35655877932024)⟩,⟨powerIntervalFromScaled (1737071989967912689/1000000000000000000:ℚ) (22404380542982,22430790788446), powerIntervalFromScaled (903103403844267951/500000000000000000:ℚ) (23718842981932,23748780076243)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5726413938365,5741144606319), powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988)⟩ ![
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (33587277257036,33776200480703), powerIntervalFromScaled (90428293997/51394944000:ℚ) (33886702609496,34078710304267)⟩,⟨powerIntervalFromScaled (392351548348326307/250000000000000000:ℚ) (19316835875302,19335418895624), powerIntervalFromScaled (326883811402243463/200000000000000000:ℚ) (20496871241601,20518366237056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (715126540087/411159552000:ℚ) (33052523727762,33235969426436), powerIntervalFromScaled (59856406439/34263296000:ℚ) (33367836102458,33554506718133)⟩,⟨powerIntervalFromScaled (378982710116476307/250000000000000000:ℚ) (18362921575160,18379227496629), powerIntervalFromScaled (316399739679563463/200000000000000000:ℚ) (19543672571364,19562807356059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49244466393/27410636800:ℚ) (35447593046430,35655877932024), powerIntervalFromScaled (185454333269/102789888000:ℚ) (35774950362318,35986690250118)⟩,⟨powerIntervalFromScaled (438859443083176307/250000000000000000:ℚ) (22751260177121,22778590433603), powerIntervalFromScaled (365043410319263463/200000000000000000:ℚ) (24084406794304,24115343956813)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5852674427580,5867140191988), powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657)⟩ ![
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (33886702609496,34078710304267), powerIntervalFromScaled (363196389673/205579776000:ℚ) (34187555605416,34382674941759)⟩,⟨powerIntervalFromScaled (1584974554227936767/1000000000000000000:ℚ) (19597400438746,19616666478992), powerIntervalFromScaled (82528862582606549/50000000000000000:ℚ) (20793561261618,20815804279299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (33367836102458,33554506718133), powerIntervalFromScaled (721427214449/411159552000:ℚ) (33684756788022,33874682812498)⟩,⟨powerIntervalFromScaled (1533087903524136767/1000000000000000000:ℚ) (18667313871411,18684338705152), powerIntervalFromScaled (79988901936301549/50000000000000000:ℚ) (19865361514409,19885285383588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185454333269/102789888000:ℚ) (35774950362318,35986690250118), powerIntervalFromScaled (744967670257/411159552000:ℚ) (36103924308888,36319150379728)⟩,⟨powerIntervalFromScaled (1773799329510136767/1000000000000000000:ℚ) (23099735904075,23127998202983), powerIntervalFromScaled (92211239772451549/50000000000000000:ℚ) (24451681020537,24483631113489)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5980420850558,5994605846657), powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650)⟩ ![
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (34187555605416,34382674941759), powerIntervalFromScaled (3575290229/2015488000:ℚ) (34489837179840,34688095405595)⟩,⟨powerIntervalFromScaled (32010392741119443/20000000000000000:ℚ) (19878815513536,19898772551620), powerIntervalFromScaled (833356730831462449/500000000000000000:ℚ) (21091186359704,21114185984753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (721427214449/411159552000:ℚ) (33684756788022,33874682812498), powerIntervalFromScaled (72457755163/41115955200:ℚ) (34003286911022,34196498929230)⟩,⟨powerIntervalFromScaled (31004795106331443/20000000000000000:ℚ) (18973186895972,18990941458513), powerIntervalFromScaled (808776907013212449/500000000000000000:ℚ) (20188637236291,20209361765503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (744967670257/411159552000:ℚ) (36103924308888,36319150379728), powerIntervalFromScaled (7334490269/4030976000:ℚ) (36434515982664,36653259508407)⟩,⟨powerIntervalFromScaled (35843130148063443/20000000000000000:ℚ) (23449794249605,23479000574703), powerIntervalFromScaled (931614935972062449/500000000000000000:ℚ) (24820651918066,24853627756060)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6109655723002,6123543912650), powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890)⟩ ![
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (34489837179840,34688095405595), powerIntervalFromScaled (366162817043/205579776000:ℚ) (34793548264616,34994972704765)⟩,⟨powerIntervalFromScaled (161604127342810759/100000000000000000:ℚ) (20161065682715,20181721627846), powerIntervalFromScaled (841413752124643731/500000000000000000:ℚ) (21389730688512,21413495435778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (34003286911022,34196498929230), powerIntervalFromScaled (242575962937/137053184000:ℚ) (34323427593902,34519956283613)⟩,⟨powerIntervalFromScaled (156738624654630759/100000000000000000:ℚ) (19280527128986,19299022191703), powerIntervalFromScaled (817662931067043731/500000000000000000:ℚ) (20513485966669,20535022686222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7334490269/4030976000:ℚ) (36434515982664,36653259508407), powerIntervalFromScaled (751268344619/411159552000:ℚ) (36766726476284,36989018819550)⟩,⟨powerIntervalFromScaled (181050915371050759/100000000000000000:ℚ) (23801421879745,23831584167178), powerIntervalFromScaled (941116057863893731/500000000000000000:ℚ) (25191305883274,25225320233255)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6240381540023,6253956712890), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (34793548264616,34994972704765), powerIntervalFromScaled (45955753841/25697472000:ℚ) (35098689788409,35303307844859)⟩,⟨powerIntervalFromScaled (1631539296723801519/1000000000000000000:ℚ) (20444135675028,20465498367817), powerIntervalFromScaled (1698919198599046313/1000000000000000000:ℚ) (21689178545374,21713716859497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (242575962937/137053184000:ℚ) (34323427593902,34519956283613), powerIntervalFromScaled (91359778249/51394944000:ℚ) (34645179955013,34845056086559)⟩,⟨powerIntervalFromScaled (1584527229652401519/1000000000000000000:ℚ) (19589321204222,19608567493352), powerIntervalFromScaled (1653094022769046313/1000000000000000000:ℚ) (20839894086924,20862254481879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (751268344619/411159552000:ℚ) (36766726476284,36989018819550), powerIntervalFromScaled (3772093409/2055797760:ℚ) (37100556878527,37326429492422)⟩,⟨powerIntervalFromScaled (1828857117890601519/1000000000000000000:ℚ) (24154605597536,24185735735850), powerIntervalFromScaled (1901231363355346313/1000000000000000000:ℚ) (25563629448287,25598695029543)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883)⟩ ![
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (35098689788409,35303307844859), powerIntervalFromScaled (123043081471/68526592000:ℚ) (35405262676731,35613101828092)⟩,⟨powerIntervalFromScaled (1647013542114796973/1000000000000000000:ℚ) (20728010361816,20750087574398), powerIntervalFromScaled (26796693216292473/15625000000000000:ℚ) (21989514369259,22014834624762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (34645179955013,34845056086559), powerIntervalFromScaled (734028563173/411159552000:ℚ) (34968545108649,35171799544632)⟩,⟨powerIntervalFromScaled (1601662558775196973/1000000000000000000:ℚ) (19899555905194,19919564101853), powerIntervalFromScaled (26107158398386223/15625000000000000:ℚ) (21167848126348,21191043636507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3772093409/2055797760:ℚ) (37100556878527,37326429492422), powerIntervalFromScaled (252523006327/137053184000:ℚ) (37436008274342,37665492702188)⟩,⟨powerIntervalFromScaled (1847200251126596973/1000000000000000000:ℚ) (24509332339870,24541442170033), powerIntervalFromScaled (30003553957067473/15625000000000000:ℚ) (25937609277872,25973738762028)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6506315887494,6519215712883), powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567)⟩ ![
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (35405262676731,35613101828092), powerIntervalFromScaled (185306229049/102789888000:ℚ) (35713267851963,35924355653327)⟩,⟨powerIntervalFromScaled (1662463846530343977/1000000000000000000:ℚ) (21012674754038,21035474190184), powerIntervalFromScaled (865517414507944557/500000000000000000:ℚ) (22290722737854,22316833239233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (34968545108649,35171799544632), powerIntervalFromScaled (122863150059/68526592000:ℚ) (35293524165075,35500187860089)⟩,⟨powerIntervalFromScaled (1618792089722143977/1000000000000000000:ℚ) (20211218161413,20231998901613), powerIntervalFromScaled (844309024846044557/500000000000000000:ℚ) (21497334758511,21521376778413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252523006327/137053184000:ℚ) (37436008274342,37665492702188), powerIntervalFromScaled (380359678081/205579776000:ℚ) (37773081744883,38006209619950)⟩,⟨powerIntervalFromScaled (1865538406291443977/1000000000000000000:ℚ) (24865589174426,24898690489857), powerIntervalFromScaled (969610112839094557/500000000000000000:ℚ) (26313232166458,26350438177480)⟩⟩])

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6641529308480,6654066464567), powerIntervalFromScaled (213/256:ℚ) (6709698641068,6722048140097)⟩ ![
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (35713267851963,35924355653327), powerIntervalFromScaled (247569376627/137053184000:ℚ) (35867807834565,36080530317930)⟩,⟨powerIntervalFromScaled (1685598138485701407/1000000000000000000:ℚ) (21441195349131,21465092611158), powerIntervalFromScaled (1352659697816421/781250000000000:ℚ) (22297675423910,22323804236940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (35293524165075,35500187860089), powerIntervalFromScaled (1477508137889/822319104000:ℚ) (35456619252698,35664999213872)⟩,⟨powerIntervalFromScaled (1643623769796901407/1000000000000000000:ℚ) (20665719487581,20687639422241), powerIntervalFromScaled (5280785321247559/3125000000000000:ℚ) (21520273944679,21544375176066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380359678081/205579776000:ℚ) (37773081744883,38006209619950), powerIntervalFromScaled (101639269967/54821273600:ℚ) (37942227095003,38177188584195)⟩,⟨powerIntervalFromScaled (1891579527777701407/1000000000000000000:ℚ) (25374269460039,25408799395944), powerIntervalFromScaled (12131688998946993/6250000000000000:ℚ) (26349911132323,26387222687150)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6709698641068,6722048140097), powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012)⟩ ![
    ⟨⟨powerIntervalFromScaled (247569376627/137053184000:ℚ) (35867807834565,36080530317930), powerIntervalFromScaled (372095671783/205579776000:ℚ) (36022706233380,36237070316102)⟩,⟨powerIntervalFromScaled (423336011720962943/250000000000000000:ℚ) (21585282767577,21609551996544), powerIntervalFromScaled (434842756388900677/250000000000000000:ℚ) (22447710946641,22474235687755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1477508137889/822319104000:ℚ) (35456619252698,35664999213872), powerIntervalFromScaled (148065847507/82231910400:ℚ) (35620118230560,35830222230911)⟩,⟨powerIntervalFromScaled (413056297174287943/250000000000000000:ℚ) (20823895496433,20846215344290), powerIntervalFromScaled (424671554259125677/250000000000000000:ℚ) (21684833665853,21709360712319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101639269967/54821273600:ℚ) (37942227095003,38177188584195), powerIntervalFromScaled (763869693343/411159552000:ℚ) (38111778367529,38348581412774)⟩,⟨powerIntervalFromScaled (475196493231912943/250000000000000000:ℚ) (25554881534241,25589922324769), powerIntervalFromScaled (487630533805700677/250000000000000000:ℚ) (26537558688649,26575411367408)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6778243455802,6790401055012), powerIntervalFromScaled (215/256:ℚ) (6847164051780,6859125487630)⟩ ![
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (36022706233380,36237070316102), powerIntervalFromScaled (745674557251/411159552000:ℚ) (36177963162835,36393975771770)⟩,⟨powerIntervalFromScaled (170108390122345253/100000000000000000:ℚ) (21729561269010,21754204369341), powerIntervalFromScaled (873665920454832131/500000000000000000:ℚ) (22597953960341,22624876648559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (35620118230560,35830222230911), powerIntervalFromScaled (494602937417/274106368000:ℚ) (35784021236324,35995857060293)⟩,⟨powerIntervalFromScaled (166082510094145253/100000000000000000:ℚ) (20982423629467,21005146045835), powerIntervalFromScaled (853759984880982131/500000000000000000:ℚ) (21849766563822,21874722225764)⟩⟩,
    ⟨⟨powerIntervalFromScaled (763869693343/411159552000:ℚ) (38111778367529,38348581412774), powerIntervalFromScaled (1530889723867/822319104000:ℚ) (38281735696550,38520388250947)⟩,⟨powerIntervalFromScaled (190999111463835253/100000000000000000:ℚ) (25735871533994,25771426123513), powerIntervalFromScaled (979986544413682131/500000000000000000:ℚ) (26725606990473,26764003898453)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6847164051780,6859125487630), powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178)⟩ ![
    ⟨⟨powerIntervalFromScaled (745674557251/411159552000:ℚ) (36177963162835,36393975771770), powerIntervalFromScaled (31131573789/17131648000:ℚ) (36333578737167,36551246808655)⟩,⟨powerIntervalFromScaled (854408840842296059/500000000000000000:ℚ) (21874029025774,21899047893357), powerIntervalFromScaled (87764341895516059/50000000000000000:ℚ) (22748402591583,22775725237239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (494602937417/274106368000:ℚ) (35784021236324,35995857060293), powerIntervalFromScaled (185869893679/102789888000:ℚ) (35948328407410,36161903850839)⟩,⟨powerIntervalFromScaled (834711744516746059/500000000000000000:ℚ) (21141302302046,21164429936588), powerIntervalFromScaled (85817627106436059/50000000000000000:ℚ) (22015071027407,22040458099585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1530889723867/822319104000:ℚ) (38281735696550,38520388250947), powerIntervalFromScaled (63918335877/34263296000:ℚ) (38452099215921,38692609243722)⟩,⟨powerIntervalFromScaled (959597467528046059/500000000000000000:ℚ) (25917237886329,25953309213257), powerIntervalFromScaled (98471154070851059/50000000000000000:ℚ) (26914054437046,26952998673596)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6916460726946,6928221715178), powerIntervalFromScaled (217/256:ℚ) (6986133778090,6997690013803)⟩ ![
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (36333578737167,36551246808655), powerIntervalFromScaled (748640984621/411159552000:ℚ) (36489553070421,36708883550275)⟩,⟨powerIntervalFromScaled (1716545368550149493/1000000000000000000:ℚ) (22018684218285,22044080740486), powerIntervalFromScaled (881617997655263263/500000000000000000:ℚ) (22899054974972,22926779579721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (35948328407410,36161903850839), powerIntervalFromScaled (1490109486613/822319104000:ℚ) (36113039880991,36328362751110)⟩,⟨powerIntervalFromScaled (1678020335574449493/1000000000000000000:ℚ) (21300529937844,21324065434574), powerIntervalFromScaled (862591957697013263/500000000000000000:ℚ) (22180745453671,22206566725206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63918335877/34263296000:ℚ) (38452099215921,38692609243722), powerIntervalFromScaled (1537190398229/822319104000:ℚ) (38622869059268,38865244535861)⟩,⟨powerIntervalFromScaled (1928397416425549493/1000000000000000000:ℚ) (26098979025784,26135570022584), powerIntervalFromScaled (989436046934563263/500000000000000000:ℚ) (27102899435071,27142394093607)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (6986133778090,6997690013803), powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579)⟩ ![
    ⟨⟨powerIntervalFromScaled (748640984621/411159552000:ℚ) (36489553070421,36708883550275), powerIntervalFromScaled (375062099153/205579776000:ℚ) (36645886276452,36866886119945)⟩,⟨powerIntervalFromScaled (1724266942204804749/1000000000000000000:ℚ) (22163525034958,22189301090623), powerIntervalFromScaled (177117929197306879/100000000000000000:ℚ) (23049909253086,23078037809913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1490109486613/822319104000:ℚ) (36113039880991,36328362751110), powerIntervalFromScaled (248876637299/137053184000:ℚ) (36278155793998,36495233909404)⟩,⟨powerIntervalFromScaled (1686615623261804749/1000000000000000000:ℚ) (21460104968742,21484050966024), powerIntervalFromScaled (173401407091896879/100000000000000000:ℚ) (22346788247832,22373046502208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1537190398229/822319104000:ℚ) (38622869059268,38865244535861), powerIntervalFromScaled (154034073541/82231910400:ℚ) (38794045359986,39038294271880)⟩,⟨powerIntervalFromScaled (1937598541089504749/1000000000000000000:ℚ) (26281093394330,26318206987517), powerIntervalFromScaled (198832010716656879/100000000000000000:ℚ) (27292140398645,27332188566647)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7056183500870,7067530658579), powerIntervalFromScaled (219/256:ℚ) (7126610189812,7137743923519)⟩ ![
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (36645886276452,36866886119945), powerIntervalFromScaled (250535803997/137053184000:ℚ) (36802578468925,37025254640776)⟩,⟨powerIntervalFromScaled (1731982383133885889/1000000000000000000:ℚ) (22308549672118,22334707131583), powerIntervalFromScaled (177911670686799097/100000000000000000:ℚ) (23200963576372,23229498069595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (36278155793998,36495233909404), powerIntervalFromScaled (59856406439/32892764160:ℚ) (36443676283117,36662517473761)⟩,⟨powerIntervalFromScaled (1695209334888485889/1000000000000000000:ℚ) (21620025834732,21644384965287), powerIntervalFromScaled (174284299016649097/100000000000000000:ℚ) (22513197823149,22539895838214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154034073541/82231910400:ℚ) (38794045359986,39038294271880), powerIntervalFromScaled (514497024197/274106368000:ℚ) (38965628251240,39211758596047)⟩,⟨powerIntervalFromScaled (1946798291487285889/1000000000000000000:ℚ) (26463579441284,26501218551422), powerIntervalFromScaled (199776710239509097/100000000000000000:ℚ) (27481775749149,27522380508159)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7126610189812,7137743923519), powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580)⟩ ![
    ⟨⟨powerIntervalFromScaled (250535803997/137053184000:ℚ) (36802578468925,37025254640776), powerIntervalFromScaled (188272656419/102789888000:ℚ) (36959629761318,37183989235678)⟩,⟨powerIntervalFromScaled (86984583596140249/50000000000000000:ℚ) (22453756333929,22480297059031), powerIntervalFromScaled (446762054768222643/250000000000000000:ℚ) (23352216103089,23381158508366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/32892764160:ℚ) (36443676283117,36662517473761), powerIntervalFromScaled (22052360267/12092928000:ℚ) (36609601484793,36830213591960)⟩,⟨powerIntervalFromScaled (85190072667100249/50000000000000000:ℚ) (21780290983826,21805065874728), powerIntervalFromScaled (437917663675272643/250000000000000000:ℚ) (22679972600844,22707113148807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (514497024197/274106368000:ℚ) (38965628251240,39211758596047), powerIntervalFromScaled (386660352443/205579776000:ℚ) (39137617865966,39385637652390)⟩,⟨powerIntervalFromScaled (97799832507715249/50000000000000000:ℚ) (26646435623232,26684603164939), powerIntervalFromScaled (501803265186022643/250000000000000000:ℚ) (27671803915199,27712968340830)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7197414138322,7208330081580), powerIntervalFromScaled (221/256:ℚ) (7268595638698,7279289404676)⟩ ![
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (36959629761318,37183989235678), powerIntervalFromScaled (44386696433/24185856000:ℚ) (37117040266920,37343090027360)⟩,⟨powerIntervalFromScaled (436848697313973039/250000000000000000:ℚ) (22599143232321,22626069076399), powerIntervalFromScaled (897486903885783191/500000000000000000:ℚ) (23503664999230,23533017283567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (36609601484793,36830213591960), powerIntervalFromScaled (500903611779/274106368000:ℚ) (36775931535231,36998322411525)⟩,⟨powerIntervalFromScaled (428097990400848039/250000000000000000:ℚ) (21940898871954,21966092144636), powerIntervalFromScaled (880248523094033191/500000000000000000:ℚ) (22847111010011,22874696857446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (386660352443/205579776000:ℚ) (39137617865966,39385637652390), powerIntervalFromScaled (91164220409/48371712000:ℚ) (39310014336874,39559931584687)⟩,⟨powerIntervalFromScaled (491298399930173039/250000000000000000:ℚ) (26829660403948,26868359285900), powerIntervalFromScaled (1008328981752133191/500000000000000000:ℚ) (27862223332551,27903950494476)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7268595638698,7279289404676), powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684)⟩ ![
    ⟨⟨powerIntervalFromScaled (44386696433/24185856000:ℚ) (37117040266920,37343090027360), powerIntervalFromScaled (126009508841/68526592000:ℚ) (37274810098832,37502557138330)⟩,⟨powerIntervalFromScaled (438772928978879751/250000000000000000:ℚ) (22744708586907,22772021394815), powerIntervalFromScaled (901446726126332619/500000000000000000:ℚ) (23655308438441,23685072560196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (500903611779/274106368000:ℚ) (36775931535231,36998322411525), powerIntervalFromScaled (752930586259/411159552000:ℚ) (36942666570393,37166844079719)⟩,⟨powerIntervalFromScaled (430245210686654751/250000000000000000:ℚ) (22101847962885,22127462233139), powerIntervalFromScaled (884661073195782619/500000000000000000:ℚ) (23014611487508,23042645395352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91164220409/48371712000:ℚ) (39310014336874,39559931584687), powerIntervalFromScaled (258823680689/137053184000:ℚ) (39482817796446,39734640536478)⟩,⟨powerIntervalFromScaled (493597280727729751/250000000000000000:ℚ) (27013252254327,27052485379255), powerIntervalFromScaled (1013050896033732619/500000000000000000:ℚ) (28053032444031,28095325405995)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7340154982137,7350622163684), powerIntervalFromScaled (223/256:ℚ) (7412092458743,7422328628452)⟩ ![
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (37274810098832,37502557138330), powerIntervalFromScaled (757540266731/411159552000:ℚ) (37432939369971,37662390690897)⟩,⟨powerIntervalFromScaled (440695608195324103/250000000000000000:ℚ) (22890450624916,22918152233031), powerIntervalFromScaled (1810807131909092647/1000000000000000000:ℚ) (23807144601950,23837322510841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (36942666570393,37166844079719), powerIntervalFromScaled (1509011509699/822319104000:ℚ) (37109806726006,37335778743552)⟩,⟨powerIntervalFromScaled (432392019984349103/250000000000000000:ℚ) (22263136728124,22289174606104), powerIntervalFromScaled (1778145937174592647/1000000000000000000:ℚ) (23182472477885,23210957201439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (258823680689/137053184000:ℚ) (39482817796446,39734640536478), powerIntervalFromScaled (311218484263/164463820800:ℚ) (39656028376938,39909764651060)⟩,⟨powerIntervalFromScaled (495895800635674103/250000000000000000:ℚ) (27197209652302,27236979916999), powerIntervalFromScaled (2035544527925392647/1000000000000000000:ℚ) (28244229699463,28287091519277)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7412092458743,7422328628452), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (757540266731/411159552000:ℚ) (37432939369971,37662390690897), powerIntervalFromScaled (23719483763/12848736000:ℚ) (37591428193066,37822590807169)⟩,⟨powerIntervalFromScaled (177046692082923411/100000000000000000:ℚ) (23036367581120,23064459817347), powerIntervalFromScaled (1818714826236910633/1000000000000000000:ℚ) (23959171678498,23989765315612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1509011509699/822319104000:ℚ) (37109806726006,37335778743552), powerIntervalFromScaled (3150337181/1713164800:ℚ) (37277352137554,37505126549778)⟩,⟨powerIntervalFromScaled (173815365643273411/100000000000000000:ℚ) (22424763646838,22451227737059), powerIntervalFromScaled (1786968400497810633/1000000000000000000:ℚ) (23350692433290,23379630722223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (311218484263/164463820800:ℚ) (39656028376938,39909764651060), powerIntervalFromScaled (48726336203/25697472000:ℚ) (39829646210380,40085304071487)⟩,⟨powerIntervalFromScaled (199277582152593411/100000000000000000:ℚ) (27381531082773,27421841378093), powerIntervalFromScaled (2044986152668710633/1000000000000000000:ℚ) (28435813555593,28479247285136)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (225/256:ℚ) (7557102966475,7566863749579)⟩ ![
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (37591428193066,37822590807169), powerIntervalFromScaled (253502231367/137053184000:ℚ) (37750276680660,37983157609060)⟩,⟨powerIntervalFromScaled (1778145161130325749/1000000000000000000:ℚ) (23182457697752,23210942381534), powerIntervalFromScaled (91330825741728587/50000000000000000:ℚ) (24111387864270,24142399162066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (37277352137554,37505126549778), powerIntervalFromScaled (1515312184061/822319104000:ℚ) (37445302940287,37674887644897)⟩,⟨powerIntervalFromScaled (1746737555579125749/1000000000000000000:ℚ) (22586727205745,22613620107088), powerIntervalFromScaled (89789475920913587/50000000000000000:ℚ) (23519269813383,23548664411725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48726336203/25697472000:ℚ) (39829646210380,40085304071487), powerIntervalFromScaled (520797698559/274106368000:ℚ) (40003671428580,40261258940575)⟩,⟨powerIntervalFromScaled (2001966962861725749/1000000000000000000:ℚ) (27566215037524,27607068248386), powerIntervalFromScaled (102721332399303587/50000000000000000:ℚ) (28627782476016,28671791161235)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7557102966475,7566863749579), powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575)⟩ ![
    ⟨⟨powerIntervalFromScaled (253502231367/137053184000:ℚ) (37750276680660,37983157609060), powerIntervalFromScaled (380994953893/205579776000:ℚ) (37909484945114,38144091218282)⟩,⟨powerIntervalFromScaled (71432685394011913/40000000000000000:ℚ) (23328719224447,23357598166773), powerIntervalFromScaled (73380487096071229/40000000000000000:ℚ) (24263791362821,24295222245136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1515312184061/822319104000:ℚ) (37445302940287,37674887644897), powerIntervalFromScaled (759231260621/411159552000:ℚ) (37613659269218,37845062175156)⟩,⟨powerIntervalFromScaled (70212790432519913/40000000000000000:ℚ) (22749025899055,22776350204768), powerIntervalFromScaled (72184370923567229/40000000000000000:ℚ) (23688203085254,23718056731406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (520797698559/274106368000:ℚ) (40003671428580,40261258940575), powerIntervalFromScaled (782771716429/411159552000:ℚ) (40178104163120,40437629400900)⟩,⟨powerIntervalFromScaled (80446264385691913/40000000000000000:ℚ) (27751260015174,27792659020562), powerIntervalFromScaled (82554639826543229/40000000000000000:ℚ) (28820134931110,28864721612025)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7630176572433,7639692940575), powerIntervalFromScaled (227/256:ℚ) (7703629461241,7712896906620)⟩ ![
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (37909484945114,38144091218282), powerIntervalFromScaled (763473121471/411159552000:ℚ) (38069053098603,38305391756351)⟩,⟨powerIntervalFromScaled (89674141162438461/50000000000000000:ℚ) (23475150418175,23504425421587), powerIntervalFromScaled (1842401793738403023/1000000000000000000:ℚ) (24416380385002,24448232767062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (37613659269218,37845062175156), powerIntervalFromScaled (507204286141/274106368000:ℚ) (37782421259122,38015650286550)⟩,⟨powerIntervalFromScaled (88195012782958461/50000000000000000:ℚ) (22911658228373,22939416526074), powerIntervalFromScaled (1813427646758303023/1000000000000000000:ℚ) (23857490723336,23887806150064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (782771716429/411159552000:ℚ) (40178104163120,40437629400900), powerIntervalFromScaled (1568693770039/822319104000:ℚ) (40352944545362,40614415594799)⟩,⟨powerIntervalFromScaled (101017237252468461/50000000000000000:ℚ) (27936664521084,27978612194054), powerIntervalFromScaled (2073304177583203023/1000000000000000000:ℚ) (29012869397960,29058037108660)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7703629461241,7712896906620), powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552)⟩ ![
    ⟨⟨powerIntervalFromScaled (763473121471/411159552000:ℚ) (38069053098603,38305391756351), powerIntervalFromScaled (63746361263/34263296000:ℚ) (38228981253119,38467059344590)⟩,⟨powerIntervalFromScaled (225142775959715439/125000000000000000:ℚ) (23621749543157,23651422401759), powerIntervalFromScaled (1850285343744313671/1000000000000000000:ℚ) (24569153148911,24601428937336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (507204286141/274106368000:ℚ) (37782421259122,38015650286550), powerIntervalFromScaled (381190798901/205579776000:ℚ) (37951589044542,38186652124821)⟩,⟨powerIntervalFromScaled (221559877966202939/125000000000000000:ℚ) (23074622702608,23102817574286), powerIntervalFromScaled (1822244621767413671/1000000000000000000:ℚ) (24027131209324,24057911143762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1568693770039/822319104000:ℚ) (40352944545362,40614415594799), powerIntervalFromScaled (26197401787/13705318400:ℚ) (40528192706442,40791617664371)⟩,⟨powerIntervalFromScaled (253691419044202939/125000000000000000:ℚ) (28122427067300,28164926274977), powerIntervalFromScaled (2082741175722413671/1000000000000000000:ℚ) (29205984360292,29251736128939)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7777461917679,7786475912552), powerIntervalFromScaled (229/256:ℚ) (7851674225486,7860430222228)⟩ ![
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (38228981253119,38467059344590), powerIntervalFromScaled (766439548841/411159552000:ℚ) (38389269520472,38629094104123)⟩,⟨powerIntervalFromScaled (452198817395367667/250000000000000000:ℚ) (23768514870813,23798587370281), powerIntervalFromScaled (1858162807417556849/1000000000000000000:ℚ) (24722107879806,24754808972615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (37951589044542,38186652124821), powerIntervalFromScaled (305582706557/164463820800:ℚ) (38121162759787,38358067835464)⟩,⟨powerIntervalFromScaled (445264012180942667/250000000000000000:ℚ) (23237917837913,23266551859929), powerIntervalFromScaled (1831060180551656849/1000000000000000000:ℚ) (24197123032101,24228370195751)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26197401787/13705318400:ℚ) (40528192706442,40791617664371), powerIntervalFromScaled (1574994444401/822319104000:ℚ) (40703848777280,40969235751481)⟩,⟨powerIntervalFromScaled (509679103728442667/250000000000000000:ℚ) (28308546172476,28351599776059), powerIntervalFromScaled (2092176972153356849/1000000000000000000:ℚ) (29399478308411,29445817157239)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7851674225486,7860430222228), powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536)⟩ ![
    ⟨⟨powerIntervalFromScaled (766439548841/411159552000:ℚ) (38389269520472,38629094104123), powerIntervalFromScaled (383961381263/205579776000:ℚ) (38549918012291,38791496155881)⟩,⟨powerIntervalFromScaled (227055248811924227/125000000000000000:ℚ) (23915444679691,23945918597276), powerIntervalFromScaled (933017082427134633/500000000000000000:ℚ) (24875242810056,24908371096676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (305582706557/164463820800:ℚ) (38121162759787,38358067835464), powerIntervalFromScaled (255177311661/137053184000:ℚ) (38291142538932,38529897563722)⟩,⟨powerIntervalFromScaled (223703914303361727/125000000000000000:ℚ) (23401542157589,23430617900681), powerIntervalFromScaled (919937152819184633/500000000000000000:ℚ) (24367464687652,24399181796386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1574994444401/822319104000:ℚ) (40703848777280,40969235751481), powerIntervalFromScaled (789072390791/411159552000:ℚ) (40879912888572,41147269997756)⟩,⟨powerIntervalFromScaled (255987489522024227/125000000000000000:ℚ) (28495020361821,28538631216586), powerIntervalFromScaled (1050805774520884633/500000000000000000:ℚ) (29593349739129,29640278684446)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7926266667371,7934760098536), powerIntervalFromScaled (231/256:ℚ) (8001239525022,8009465803401)⟩ ![
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (38549918012291,38791496155881), powerIntervalFromScaled (256468658737/137053184000:ℚ) (38710926840021,38954265620599)⟩,⟨powerIntervalFromScaled (1824082352045372631/1000000000000000000:ℚ) (24062537255403,24093414359944), powerIntervalFromScaled (1873899396247139701/1000000000000000000:ℚ) (25028556179062,25062113540333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (38291142538932,38529897563722), powerIntervalFromScaled (1534214207147/822319104000:ℚ) (38461528515820,38702141454591)⟩,⟨powerIntervalFromScaled (1798204804709472631/1000000000000000000:ℚ) (23565494192009,23595014221291), powerIntervalFromScaled (1848686979646339701/1000000000000000000:ℚ) (24538154678990,24570344443051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (789072390791/411159552000:ℚ) (40879912888572,41147269997756), powerIntervalFromScaled (527098372921/274106368000:ℚ) (41056385170796,41325720544588)⟩,⟨powerIntervalFromScaled (2057081839673472631/1000000000000000000:ℚ) (28681848167018,28726019122317), powerIntervalFromScaled (2111044888646039701/1000000000000000000:ℚ) (29787597155697,29835119207887)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (8001239525022,8009465803401), powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795)⟩ ![
    ⟨⟨powerIntervalFromScaled (256468658737/137053184000:ℚ) (38710926840021,38954265620599), powerIntervalFromScaled (96361148737/51394944000:ℚ) (38872296114929,39117402618822)⟩,⟨powerIntervalFromScaled (366343267189271129/200000000000000000:ℚ) (24209790890548,24241072942479), powerIntervalFromScaled (940879240942497041/500000000000000000:ℚ) (25182046233202,25216034541387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1534214207147/822319104000:ℚ) (38461528515820,38702141454591), powerIntervalFromScaled (192170568041/102789888000:ℚ) (38632320824064,38874799652819)⟩,⟨powerIntervalFromScaled (361355300705251129/200000000000000000:ℚ) (23729772478538,23759739353506), powerIntervalFromScaled (928749092642347041/500000000000000000:ℚ) (24709191516072,24741856640075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (527098372921/274106368000:ℚ) (41056385170796,41325720544588), powerIntervalFromScaled (198055681993/102789888000:ℚ) (41233265754211,41504587533135)⟩,⟨powerIntervalFromScaled (413252433804771129/200000000000000000:ℚ) (28869028126159,28913762025428), powerIntervalFromScaled (1060238486658147041/500000000000000000:ℚ) (29982219067739,30030337231263)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8076593079109,8084547597795), powerIntervalFromScaled (233/256:ℚ) (8152327609298,8160005741739)⟩ ![
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (38872296114929,39117402618822), powerIntervalFromScaled (772372403581/411159552000:ℚ) (39034025948100,39280907270899)⟩,⟨powerIntervalFromScaled (1839343924002734709/1000000000000000000:ℚ) (24357203884676,24388892636032), powerIntervalFromScaled (1889611402151857179/1000000000000000000:ℚ) (25335711225771,25370132344560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (38632320824064,38874799652819), powerIntervalFromScaled (513504960503/274106368000:ℚ) (38803519597046,39047872302908)⟩,⟨powerIntervalFromScaled (1815346394916234709/1000000000000000000:ℚ) (23894375561472,23924791836002), powerIntervalFromScaled (1866307905352757179/1000000000000000000:ℚ) (24880573715739,24913716898670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (198055681993/102789888000:ℚ) (41233265754211,41504587533135), powerIntervalFromScaled (12700766345/6578552832:ℚ) (41410554768860,41683871104323)⟩,⟨powerIntervalFromScaled (2075440887930934709/1000000000000000000:ℚ) (29056558783698,29101858464453), powerIntervalFromScaled (2129907785494257179/1000000000000000000:ℚ) (30177213991205,30225931264599)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8152327609298,8160005741739), powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319)⟩ ![
    ⟨⟨powerIntervalFromScaled (772372403581/411159552000:ℚ) (39034025948100,39280907270899), powerIntervalFromScaled (128975936211/68526592000:ℚ) (39196116450440,39444779696988)⟩,⟨powerIntervalFromScaled (1846965098106140689/1000000000000000000:ℚ) (24504774544191,24536871738621), powerIntervalFromScaled (948729068762936919/500000000000000000:ℚ) (25489549416909,25524405201426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (513504960503/274106368000:ℚ) (38803519597046,39047872302908), powerIntervalFromScaled (154366521869/82231910400:ℚ) (38975124967918,39221359549114)⟩,⟨powerIntervalFromScaled (1823914463000740689/1000000000000000000:ℚ) (24059301991939,24090170214294), powerIntervalFromScaled (937558061369236919/500000000000000000:ℚ) (25052299801627,25085923736847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12700766345/6578552832:ℚ) (41410554768860,41683871104323), powerIntervalFromScaled (265124355051/137053184000:ℚ) (41588252344566,41863571398845)⟩,⟨powerIntervalFromScaled (2084617980182140689/1000000000000000000:ℚ) (29244438690365,29290306984211), powerIntervalFromScaled (1069668653855786919/500000000000000000:ℚ) (30372580448287,30421899824167)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8228443394254,8235840494319), powerIntervalFromScaled (235/256:ℚ) (8304940711654,8312052113684)⟩ ![
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (39196116450440,39444779696988), powerIntervalFromScaled (775338830951/411159552000:ℚ) (39358567732678,39609020017057)⟩,⟨powerIntervalFromScaled (463644960058992251/250000000000000000:ℚ) (24652501182322,24685008555093), powerIntervalFromScaled (952649334289535337/500000000000000000:ℚ) (25643559073554,25678851370368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (38975124967918,39221359549114), powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39147137069605,39395261535449)⟩,⟨powerIntervalFromScaled (458120172995942251/250000000000000000:ℚ) (24224550327848,24255873040677), powerIntervalFromScaled (941961410209135337/500000000000000000:ℚ) (25224368304106,25258475679350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265124355051/137053184000:ℚ) (41588252344566,41863571398845), powerIntervalFromScaled (1593896467487/822319104000:ℚ) (41766358610937,42043688557162)⟩,⟨powerIntervalFromScaled (523448357412142251/250000000000000000:ℚ) (29432666403121,29479106135749), powerIntervalFromScaled (1074382761294785337/500000000000000000:ℚ) (30568316967372,30618241432435)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8304940711654,8312052113684), powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061)⟩ ![
    ⟨⟨powerIntervalFromScaled (775338830951/411159552000:ℚ) (39358567732678,39609020017057), powerIntervalFromScaled (194205511159/102789888000:ℚ) (39521379905363,39773628350881)⟩,⟨powerIntervalFromScaled (1862188132457888091/1000000000000000000:ℚ) (24800382119045,24833301397050), powerIntervalFromScaled (956566487987795037/500000000000000000:ℚ) (25797738469366,25833469116493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1546815555871/822319104000:ℚ) (39147137069605,39395261535449), powerIntervalFromScaled (129163824421/68526592000:ℚ) (39319556034802,39569578405681)⟩,⟨powerIntervalFromScaled (1841045066150588091/1000000000000000000:ℚ) (24390119133806,24421898874145), powerIntervalFromScaled (946363990727795037/500000000000000000:ℚ) (25396777760197,25431371257576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1593896467487/822319104000:ℚ) (41766358610937,42043688557162), powerIntervalFromScaled (399261701167/205579776000:ℚ) (41944873697367,42224222719504)⟩,⟨powerIntervalFromScaled (2102967220283788091/1000000000000000000:ℚ) (29621240485085,29668254476278), powerIntervalFromScaled (1079096206418945037/500000000000000000:ℚ) (30764422082970,30814954617991)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8381819838188,8388640857061), powerIntervalFromScaled (237/256:ℚ) (8459081049574,8465606980758)⟩ ![
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (39521379905363,39773628350881), powerIntervalFromScaled (259435086107/137053184000:ℚ) (39684553078867,39938604818047)⟩,⟨powerIntervalFromScaled (934894978461600549/500000000000000000:ℚ) (24948415681022,24981748582794), powerIntervalFromScaled (480240260118019357/250000000000000000:ℚ) (25952085884686,25988256711600)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (39319556034802,39569578405681), powerIntervalFromScaled (91359778249/48371712000:ℚ) (39492381995980,39744310303333)⟩,⟨powerIntervalFromScaled (924803784933550549/500000000000000000:ℚ) (24556006981041,24588246280321), powerIntervalFromScaled (475382897250169357/250000000000000000:ℚ) (25569526713512,25604609009512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (399261701167/205579776000:ℚ) (41944873697367,42224222719504), powerIntervalFromScaled (533399047283/274106368000:ℚ) (42123797733033,42405174025873)⟩,⟨powerIntervalFromScaled (1056069668061800549/500000000000000000:ℚ) (29810159505485,29857750569119), powerIntervalFromScaled (541904490313669357/250000000000000000:ℚ) (30960894335670,31012037915509)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8459081049574,8465606980758), powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173)⟩ ![
    ⟨⟨powerIntervalFromScaled (259435086107/137053184000:ℚ) (39684553078867,39938604818047), powerIntervalFromScaled (22934955059/12092928000:ℚ) (39848087363386,40103949537952)⟩,⟨powerIntervalFromScaled (1877385295868130963/1000000000000000000:ℚ) (25096600201552,25130348437266), powerIntervalFromScaled (964391421457894797/500000000000000000:ℚ) (26106599606462,26143212434101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/48371712000:ℚ) (39492381995980,39744310303333), powerIntervalFromScaled (778133283707/411159552000:ℚ) (39665615085383,39919457371690)⟩,⟨powerIntervalFromScaled (1858168187579430963/1000000000000000000:ℚ) (24722212447347,24754913831391), powerIntervalFromScaled (955166813144794797/500000000000000000:ℚ) (25742613714178,25778187479666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (533399047283/274106368000:ℚ) (42123797733033,42405174025873), powerIntervalFromScaled (9431455759/4837171200:ℚ) (42303130846900,42586542616040)⟩,⟨powerIntervalFromScaled (2121309761284730963/1000000000000000000:ℚ) (29999422039584,30047592983632), powerIntervalFromScaled (1088521075362294797/500000000000000000:ℚ) (31157732272063,31209489865662)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8536724620560,8542950740173), powerIntervalFromScaled (239/256:ℚ) (8614750824935,8620672389799)⟩ ![
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (39848087363386,40103949537952), powerIntervalFromScaled (781271685691/411159552000:ℚ) (40011982868937,40269662629803)⟩,⟨powerIntervalFromScaled (1884974131613356569/1000000000000000000:ℚ) (25244934020507,25279099291993), powerIntervalFromScaled (24207479553054617/12500000000000000:ℚ) (26261277928201,26298334568973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (39665615085383,39919457371690), powerIntervalFromScaled (103961126973/54821273600:ℚ) (39839255435028,40095019753794)⟩,⟨powerIntervalFromScaled (1866726903813056569/1000000000000000000:ℚ) (24888734117006,24921900106034), powerIntervalFromScaled (23989175958043367/12500000000000000:ℚ) (25916037318776,25952105218997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9431455759/4837171200:ℚ) (42303130846900,42586542616040), powerIntervalFromScaled (1606497816211/822319104000:ℚ) (42482873167720,42768328629548)⟩,⟨powerIntervalFromScaled (2130478479964756569/1000000000000000000:ℚ) (30189026668638,30237780295171), powerIntervalFromScaled (27330812052735867/12500000000000000:ℚ) (31354934444694,31407309015083)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8614750824935,8620672389799), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (781271685691/411159552000:ℚ) (40011982868937,40269662629803), powerIntervalFromScaled (16307393737/8565824000:ℚ) (40176239705365,40435744212620)⟩,⟨powerIntervalFromScaled (946278223281292527/500000000000000000:ℚ) (25393415484271,25427999485019), powerIntervalFromScaled (388881517096980997/200000000000000000:ℚ) (26416119149905,26453621407697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103961126973/54821273600:ℚ) (39839255435028,40095019753794), powerIntervalFromScaled (97660452611/51394944000:ℚ) (40013303176710,40270997592446)⟩,⟨powerIntervalFromScaled (937641851585842527/500000000000000000:ℚ) (25055570580715,25089203689346), powerIntervalFromScaled (385586584693500997/200000000000000000:ℚ) (26089796090261,26126360784842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1606497816211/822319104000:ℚ) (42482873167720,42768328629548), powerIntervalFromScaled (33534336529/17131648000:ℚ) (42663024824030,42950532205714)⟩,⟨powerIntervalFromScaled (1069822738220442527/500000000000000000:ℚ) (30378971979825,30428311085015), powerIntervalFromScaled (439177276958860997/200000000000000000:ℚ) (31552499412006,31605493916298)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (241/256:ℚ) (8771952224242,8777250373185)⟩ ![
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (40176239705365,40435744212620), powerIntervalFromScaled (784238113061/411159552000:ℚ) (40340857982337,40602194405237)⟩,⟨powerIntervalFromScaled (380026444640560147/200000000000000000:ℚ) (25542042945698,25577047360869), powerIntervalFromScaled (488052621938422973/250000000000000000:ℚ) (26571121578034,26609071248218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (40013303176710,40270997592446), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40187758441999,40447391030209)⟩,⟨powerIntervalFromScaled (376767714067460147/200000000000000000:ℚ) (25222720435530,25256823172785), powerIntervalFromScaled (484182537562722973/250000000000000000:ℚ) (26263888597915,26300952740863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33534336529/17131648000:ℚ) (42663024824030,42950532205714), powerIntervalFromScaled (1612798490573/822319104000:ℚ) (42843585944159,43133153483628)⟩,⟨powerIntervalFromScaled (429762147013860147/200000000000000000:ℚ) (30569256566191,30619183940315), powerIntervalFromScaled (551326598898197973/250000000000000000:ℚ) (31750425738285,31804043127682)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8771952224242,8777250373185), powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478)⟩ ![
    ⟨⟨powerIntervalFromScaled (784238113061/411159552000:ℚ) (40340857982337,40602194405237), powerIntervalFromScaled (392860663373/205579776000:ℚ) (40505837809348,40769013326299)⟩,⟨powerIntervalFromScaled (953850722051268709/500000000000000000:ℚ) (25690814764037,25726241270470), powerIntervalFromScaled (980003526127176951/500000000000000000:ℚ) (26726283525422,26764682394864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (40187758441999,40447391030209), powerIntervalFromScaled (261477986023/137053184000:ℚ) (40362621362245,40624200209407)⟩,⟨powerIntervalFromScaled (946195745034368709/500000000000000000:ℚ) (25390182284790,25424757154095), powerIntervalFromScaled (972762870282576951/500000000000000000:ℚ) (26438313417260,26475879656968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1612798490573/822319104000:ℚ) (42843585944159,43133153483628), powerIntervalFromScaled (807974413877/411159552000:ℚ) (43024556656222,43316192602152)⟩,⟨powerIntervalFromScaled (1078987120142368709/500000000000000000:ℚ) (30759879026596,30810397454038), powerIntervalFromScaled (1107362489919826951/500000000000000000:ℚ) (31948711993586,32002955213381)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8851127962014,8856107211478), powerIntervalFromScaled (243/256:ℚ) (8930687418867,8935342949059)⟩ ![
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (40505837809348,40769013326299), powerIntervalFromScaled (262401513477/137053184000:ℚ) (40671179295717,40936201094266)⟩,⟨powerIntervalFromScaled (1915264091912365629/1000000000000000000:ℚ) (25839729304900,25875579571122), powerIntervalFromScaled (983898630139121617/500000000000000000:ℚ) (26881603311249,26920453158314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (40362621362245,40624200209407), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (40537892068573,40801425272128)⟩,⟨powerIntervalFromScaled (1900942447202065629/1000000000000000000:ℚ) (25557954738072,25593004237257), powerIntervalFromScaled (977159839032221617/500000000000000000:ℚ) (26613069130019,26651140109263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (807974413877/411159552000:ℚ) (43024556656222,43316192602152), powerIntervalFromScaled (107939944329/54821273600:ℚ) (43205937088127,43499649699927)⟩,⟨powerIntervalFromScaled (2167135976599765629/1000000000000000000:ℚ) (30950837965664,31001950224916), powerIntervalFromScaled (1112071060422171617/500000000000000000:ℚ) (32147356753711,32202228743286)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8930687418867,8935342949059), powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010)⟩ ![
    ⟨⟨powerIntervalFromScaled (262401513477/137053184000:ℚ) (40671179295717,40936201094266), powerIntervalFromScaled (197171938529/102789888000:ℚ) (40836882550592,41103757827412)⟩,⟨powerIntervalFromScaled (192282014936268831/100000000000000000:ℚ) (25988784940180,26025060626414), powerIntervalFromScaled (1975581093202987277/1000000000000000000:ℚ) (27037079260973,27076381855534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (40537892068573,40801425272128), powerIntervalFromScaled (3150337181/1644638208:ℚ) (40713570691888,40979066360220)⟩,⟨powerIntervalFromScaled (190949142664828831/100000000000000000:ℚ) (25726036411093,25761563032399), powerIntervalFromScaled (1963111946483787277/1000000000000000000:ℚ) (26788154324027,26826732679968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107939944329/54821273600:ℚ) (43205937088127,43499649699927), powerIntervalFromScaled (405562375529/205579776000:ℚ) (43387727367570,43683524915366)⟩,⟨powerIntervalFromScaled (217629592860368831/100000000000000000:ℚ) (31142131993713,31193840857381), powerIntervalFromScaled (2233557801998387277/1000000000000000000:ℚ) (32346358600123,32401862292954)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9010630863895,9014957836010), powerIntervalFromScaled (245/256:ℚ) (9090958565276,9094952121544)⟩ ![
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (40836882550592,41103757827412), powerIntervalFromScaled (790170967801/411159552000:ℚ) (41002947682946,41271683643826)⟩,⟨powerIntervalFromScaled (241296199908100583/125000000000000000:ℚ) (26137980048032,26174682806204), powerIntervalFromScaled (396671706498404949/200000000000000000:ℚ) (27192709706281,27232466809727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (40713570691888,40979066360220), powerIntervalFromScaled (526106309227/274106368000:ℚ) (40889657362876,41157123615300)⟩,⟨powerIntervalFromScaled (239754801674300583/125000000000000000:ℚ) (25894425925682,25930432155763), powerIntervalFromScaled (394380505927884949/200000000000000000:ℚ) (26963567593192,27002655957382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (405562375529/205579776000:ℚ) (43387727367570,43683524915366), powerIntervalFromScaled (1625399839297/822319104000:ℚ) (43569927622040,43867818386661)⟩,⟨powerIntervalFromScaled (273181760120325583/125000000000000000:ℚ) (31333759726721,31386067961524), powerIntervalFromScaled (448594401355104949/200000000000000000:ℚ) (32545716119914,32601854443570)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9090958565276,9094952121544), powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022)⟩ ![
    ⟨⟨powerIntervalFromScaled (790170967801/411159552000:ℚ) (41002947682946,41271683643826), powerIntervalFromScaled (131942363581/68526592000:ℚ) (41169374801581,41439978661415)⟩,⟨powerIntervalFromScaled (968956212254296541/500000000000000000:ℚ) (26287313012787,26324444486538), powerIntervalFromScaled (497782389923472689/250000000000000000:ℚ) (27348492985042,27388706350284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (40889657362876,41157123615300), powerIntervalFromScaled (790734632431/411159552000:ℚ) (41066152212002,41335597178746)⟩,⟨powerIntervalFromScaled (963291696250796541/500000000000000000:ℚ) (26063121909698,26099610229621), powerIntervalFromScaled (495172852856747689/250000000000000000:ℚ) (27139307537412,27178908535790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1625399839297/822319104000:ℚ) (43569927622040,43867818386661), powerIntervalFromScaled (271425029413/137053184000:ℚ) (43752537978818,44052530251781)⟩,⟨powerIntervalFromScaled (1097305209208996541/500000000000000000:ℚ) (31525719786254,31578630153032), powerIntervalFromScaled (563096179682622689/250000000000000000:ℚ) (32745427905740,32802203781886)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9171670790275,9175326054022), powerIntervalFromScaled (247/256:ℚ) (9252767805254,9256079880952)⟩ ![
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (41169374801581,41439978661415), powerIntervalFromScaled (793137395171/411159552000:ℚ) (41336164015129,41608642997900)⟩,⟨powerIntervalFromScaled (243181076007877989/125000000000000000:ℚ) (26436782224926,26474344049616), powerIntervalFromScaled (79955766257659141/40000000000000000:ℚ) (27504427441249,27545098812729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (41066152212002,41335597178746), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (41243055369514,41514487191703)⟩,⟨powerIntervalFromScaled (241890793638140489/125000000000000000:ℚ) (26232122996977,26269095882227), powerIntervalFromScaled (79579143032871141/40000000000000000:ℚ) (27315372762536,27355489015433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (271425029413/137053184000:ℚ) (43752537978818,44052530251781), powerIntervalFromScaled (1631700513659/822319104000:ℚ) (43935558564978,44237660648473)⟩,⟨powerIntervalFromScaled (275470615723340489/125000000000000000:ℚ) (31718010799431,31771526053142), powerIntervalFromScaled (90471836859951141/40000000000000000:ℚ) (32945492555781,33002908900180)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9252767805254,9256079880952), powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001)⟩ ![
    ⟨⟨powerIntervalFromScaled (793137395171/411159552000:ℚ) (41336164015129,41608642997900), powerIntervalFromScaled (99327576107/51394944000:ℚ) (41503315432050,41777676770819)⟩,⟨powerIntervalFromScaled (1952978132974906231/1000000000000000000:ℚ) (26586386081013,26624379883735), powerIntervalFromScaled (1003326152225605837/500000000000000000:ℚ) (27660511424972,27701642538669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (41243055369514,41514487191703), powerIntervalFromScaled (66157080801/34263296000:ℚ) (41420366965441,41693793795085)⟩,⟨powerIntervalFromScaled (1943667268413406231/1000000000000000000:ℚ) (26401427827268,26438887747749), powerIntervalFromScaled (999132003438905837/500000000000000000:ℚ) (27491761880295,27532396002434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1631700513659/822319104000:ℚ) (43935558564978,44237660648473), powerIntervalFromScaled (40871271271/20557977600:ℚ) (44118989507387,44423209714263)⟩,⟨powerIntervalFromScaled (2212917587959806231/1000000000000000000:ℚ) (31910631398858,31964754288585), powerIntervalFromScaled (1135602799397805837/500000000000000000:ℚ) (33145908673681,33203968396194)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9334249875678,9337213849001), powerIntervalFromScaled (249/256:ℚ) (9416117266122,9418728203996)⟩ ![
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (41503315432050,41777676770819), powerIntervalFromScaled (265367940847/137053184000:ℚ) (41670829160632,41947080097529)⟩,⟨powerIntervalFromScaled (490125245592143769/250000000000000000:ℚ) (26736122983657,26774550383242), powerIntervalFromScaled (1007201992761283809/500000000000000000:ℚ) (27816743292310,27858335875747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (41420366965441,41693793795085), powerIntervalFromScaled (318184055281/164463820800:ℚ) (41598087129595,41873517129571)⟩,⟨powerIntervalFromScaled (488051533926918769/250000000000000000:ℚ) (26571035046176,26608984466217), powerIntervalFromScaled (1003523844363383809/500000000000000000:ℚ) (27668473508241,27709628108738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40871271271/20557977600:ℚ) (44118989507387,44423209714263), powerIntervalFromScaled (546000396007/274106368000:ℚ) (44302830932708,44609177586456)⟩,⟨powerIntervalFromScaled (555517097475568769/250000000000000000:ℚ) (32103580222587,32158313491538), powerIntervalFromScaled (1140306867207633809/500000000000000000:ℚ) (33346674868498,33405380873087)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9416117266122,9418728203996), powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935)⟩ ![
    ⟨⟨powerIntervalFromScaled (265367940847/137053184000:ℚ) (41670829160632,41947080097529), powerIntervalFromScaled (398793518113/205579776000:ℚ) (41838705308996,42116853095206)⟩,⟨powerIntervalFromScaled (393603427888930197/200000000000000000:ℚ) (26885991341447,26924853948472), powerIntervalFromScaled (1011074590768644091/500000000000000000:ℚ) (27973121405339,28015177177595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (41598087129595,41873517129571), powerIntervalFromScaled (797035306793/411159552000:ℚ) (41776215991573,42053657335610)⟩,⟨powerIntervalFromScaled (392148587268190197/200000000000000000:ℚ) (26740943305104,26779384683457), powerIntervalFromScaled (1007914802788844091/500000000000000000:ℚ) (27845506269692,27887183952059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (546000396007/274106368000:ℚ) (44302830932708,44609177586456), powerIntervalFromScaled (820575762601/411159552000:ℚ) (44487082967396,44795564402139)⟩,⟨powerIntervalFromScaled (446243463330450197/200000000000000000:ℚ) (32296855914061,32352202299575), powerIntervalFromScaled (1145010156115294091/500000000000000000:ℚ) (33547789754659,33607144939388)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9498370240276,9500623190935), powerIntervalFromScaled (251/256:ℚ) (9581009060952,9582899053989)⟩ ![
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (41838705308996,42116853095206), powerIntervalFromScaled (799070249911/411159552000:ℚ) (42006943985094,42286995880842)⟩,⟨powerIntervalFromScaled (1975526587480314459/1000000000000000000:ℚ) (27035989568922,27075288985723), powerIntervalFromScaled (507471968614628939/250000000000000000:ℚ) (28129644132062,28172164803774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (41776215991573,42053657335610), powerIntervalFromScaled (532406983589/274106368000:ℚ) (41954753680757,42234214553420)⟩,⟨powerIntervalFromScaled (1969277655738014459/1000000000000000000:ℚ) (26911151261198,26950087051044), powerIntervalFromScaled (506152435429078939/250000000000000000:ℚ) (28022858793680,28065062155828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (820575762601/411159552000:ℚ) (44487082967396,44795564402139), powerIntervalFromScaled (1644301862383/822319104000:ℚ) (44671745737705,44982370298180)⟩,⟨powerIntervalFromScaled (2240364353320314459/1000000000000000000:ℚ) (32490457122066,32546419355613), powerIntervalFromScaled (574856329048078939/250000000000000000:ℚ) (33749251951912,33809259208950)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9581009060952,9582899053989), powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512)⟩ ![
    ⟨⟨powerIntervalFromScaled (799070249911/411159552000:ℚ) (42006943985094,42286995880842), powerIntervalFromScaled (66712788633/34263296000:ℚ) (42175545296707,42457508571252)⟩,⟨powerIntervalFromScaled (61969665932124321/31250000000000000:ℚ) (27186116086510,27225853907186), powerIntervalFromScaled (254702505791337989/125000000000000000:ℚ) (28286309846372,28329297119747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (41954753680757,42234214553420), powerIntervalFromScaled (400092821987/205579776000:ℚ) (42133700326311,42415188922988)⟩,⟨powerIntervalFromScaled (15451642807767799/7812500000000000:ℚ) (27081657577287,27121090226239), powerIntervalFromScaled (254173510188037989/125000000000000000:ℚ) (28200529714889,28243261349125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1644301862383/822319104000:ℚ) (44671745737705,44982370298180), powerIntervalFromScaled (137287683297/68526592000:ℚ) (44856819369685,45169595411229)⟩,⟨powerIntervalFromScaled (2196786606532303/976562500000000:ℚ) (32684382500682,32740963307868), powerIntervalFromScaled (288603591291050489/125000000000000000:ℚ) (33951060085275,34011722300896)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9664033990093,9665556036512), powerIntervalFromScaled (253/256:ℚ) (9747445288775,9748594381041)⟩ ![
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (42175545296707,42457508571252), powerIntervalFromScaled (802036677281/411159552000:ℚ) (42344509351450,42628391283069)⟩,⟨powerIntervalFromScaled (1990525289915087471/1000000000000000000:ℚ) (27336369320485,27376547130912), powerIntervalFromScaled (2045345679278102483/1000000000000000000:ℚ) (28443116927990,28486572496810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (42133700326311,42415188922988), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42313056057189,42596580584074)⟩,⟨powerIntervalFromScaled (1986340792875487471/1000000000000000000:ℚ) (27252460921830,27292392871935), powerIntervalFromScaled (2042164609378602483/1000000000000000000:ℚ) (28378517673602,28421780166637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137287683297/68526592000:ℚ) (44856819369685,45169595411229), powerIntervalFromScaled (330120507349/164463820800:ℚ) (45042303989182,45357239877718)⟩,⟨powerIntervalFromScaled (2258652697212887471/1000000000000000000:ℚ) (32878630709245,32935832809813), powerIntervalFromScaled (2318230538743002483/1000000000000000000:ℚ) (34153212784982,34214532839568)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9747445288775,9748594381041), powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311)⟩ ![
    ⟨⟨powerIntervalFromScaled (802036677281/411159552000:ℚ) (42344509351450,42628391283069), powerIntervalFromScaled (401759945483/205579776000:ℚ) (42513836256770,42799644132747)⟩,⟨powerIntervalFromScaled (1998014511242927841/1000000000000000000:ℚ) (27486747702916,27527367080749), powerIntervalFromScaled (82122590220193281/40000000000000000:ℚ) (28600063762430,28643989312059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (42313056057189,42596580584074), powerIntervalFromScaled (3150337181/1612390400:ℚ) (42492821002130,42778389676208)⟩,⟨powerIntervalFromScaled (1994869181816827841/1000000000000000000:ℚ) (27423559968859,27463993656598), powerIntervalFromScaled (82037572394037281/40000000000000000:ℚ) (28556821315652,28600617248597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (330120507349/164463820800:ℚ) (45042303989182,45357239877718), powerIntervalFromScaled (826876436963/411159552000:ℚ) (45228199721841,45545303833864)⟩,⟨powerIntervalFromScaled (2267793975016127841/1000000000000000000:ℚ) (33073200412277,33131026520112), powerIntervalFromScaled (93105229024661281/40000000000000000:ℚ) (34355708686454,34417689454496)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9831243217217,9832014329311), powerIntervalFromScaled (255/256:ℚ) (9915428034785,9915816122253)⟩ ![
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (42513836256770,42799644132747), powerIntervalFromScaled (15784374601/8061952000:ℚ) (42683526119948,42971267236562)⟩,⟨powerIntervalFromScaled (2005496957386651443/1000000000000000000:ℚ) (27637249671626,27678312186314), powerIntervalFromScaled (2060777257293856127/1000000000000000000:ℚ) (28757148740947,28801545948343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (42492821002130,42778389676208), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (42672995289661,42960616338695)⟩,⟨powerIntervalFromScaled (2003395431922651443/1000000000000000000:ℚ) (27594953397925,27635891254222), powerIntervalFromScaled (2059712167507156127/1000000000000000000:ℚ) (28735439292362,28779771240733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (826876436963/411159552000:ℚ) (45228199721841,45545303833864), powerIntervalFromScaled (32488298257/16123904000:ℚ) (45414506693106,45733787415667)⟩,⟨powerIntervalFromScaled (2276933303893751443/1000000000000000000:ℚ) (33268090279459,33326543102589), powerIntervalFromScaled (2337029275204356127/1000000000000000000:ℚ) (34558546430231,34621190780333)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9915428034785,9915816122253), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (15784374601/8061952000:ℚ) (42683526119948,42971267236562), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42853579048098,43143260710612)⟩,⟨powerIntervalFromScaled (1006486305997287231/500000000000000000:ℚ) (27787873670148,27829380882940), powerIntervalFromScaled (413696633401306067/200000000000000000:ℚ) (28914370260496,28959240794215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (42672995289661,42960616338695), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42853579048098,43143260710612)⟩,⟨powerIntervalFromScaled (1005959764482937231/500000000000000000:ℚ) (27766639894051,27808084344271), powerIntervalFromScaled (413696633401306067/200000000000000000:ℚ) (28914370260496,28959240794215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32488298257/16123904000:ℚ) (45414506693106,45733787415667), powerIntervalFromScaled (6484584173/3212184000:ℚ) (45601225028220,45922690758913)⟩,⟨powerIntervalFromScaled (1143035334655187231/500000000000000000:ℚ) (33463298985583,33522381226184), powerIntervalFromScaled (469285234367326067/200000000000000000:ℚ) (34761724661946,34825035456822)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T1Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T1Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T1Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T1Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T1Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T1Pack4Fast.wy smallRowParametersB6T1Pack4Fast.wz smallRowParametersB6T1Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((4497934273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4162838273129/8000000000000:ℚ)):ℝ)*|v|^p+(((307457/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(296642737/321218400:ℚ),(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5063540273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4051932273129/8000000000000:ℚ)):ℝ)*|v|^p+(((259753/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB6T0Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB6T1Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
