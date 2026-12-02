-- Prove2me | solution 1 for Hlawka310.small_row_band_8_packet_19_20_21
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:47:44.462425+00:00
-- url     : https://prove2.me/submissions/6a1c5b4c-0238-4619-96a2-78653b7b23e6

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

def smallRowParametersB8T19Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(2414697937/3212184000:ℚ),(649651937/803046000:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(7267741273129/8000000000000:ℚ),(2823765273129/8000000000000:ℚ),(9023/62500:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (963258959775,973606579121), powerIntervalFromScaled (44982853/535364000:ℚ) (44099255068,45205083425)⟩,⟨powerIntervalFromScaled (2204962753287231/500000000000000000:ℚ) (3663491016,3705348714), powerIntervalFromScaled (624466467073601391/1000000000000000000:ℚ) (5031598366817,5036563251513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (2444473/151161600:ℚ) (1194397385,1244690593)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (567331596679101391/1000000000000000000:ℚ) (4374396558936,4379593094321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (12240313/401523000:ℚ) (4787841776,4957913770)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (567331596679101391/1000000000000000000:ℚ) (4374396558936,4379593094321)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/535364000:ℚ) (44099255068,45205083425), powerIntervalFromScaled (18788821/107072800:ℚ) (221229281265,225112911368)⟩,⟨powerIntervalFromScaled (251432128672860057/500000000000000000:ℚ) (3668610281198,3673896502308), powerIntervalFromScaled (885075631874902759/1000000000000000000:ℚ) (8368728121011,8370868381567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2444473/151161600:ℚ) (1194397385,1244690593), powerIntervalFromScaled (559686231/2141456000:ℚ) (529353359349,536504438021)⟩,⟨powerIntervalFromScaled (235862552340210057/500000000000000000:ℚ) (3341989182118,3347252912520), powerIntervalFromScaled (880435683793902759/1000000000000000000:ℚ) (8304807671504,8307023041529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (4787841776,4957913770), powerIntervalFromScaled (232871063/803046000:ℚ) (664662955422,672942137495)⟩,⟨powerIntervalFromScaled (229040667366510057/500000000000000000:ℚ) (3201928847373,3207169135079), powerIntervalFromScaled (880076339354802759/1000000000000000000:ℚ) (8299863735524,8302084885571)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB8T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (221229281265,225112911368), powerIntervalFromScaled (257351689/1070728000:ℚ) (440612506441,446939091098)⟩,⟨powerIntervalFromScaled (104267781927286771/125000000000000000:ℚ) (7675589454833,7678505634925), powerIntervalFromScaled (460547277134015701/500000000000000000:ℚ) (8870130333551,8871657545834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/2141456000:ℚ) (529353359349,536504438021), powerIntervalFromScaled (663312269/2055797760:ℚ) (839721814559,849274450797)⟩,⟨powerIntervalFromScaled (99238589931049271/125000000000000000:ℚ) (7141571191664,7145024291043), powerIntervalFromScaled (445141073229815701/500000000000000000:ℚ) (8440636869709,8442691797482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (664662955422,672942137495), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1034246746945,1045017580251)⟩,⟨powerIntervalFromScaled (96791800812874271/125000000000000000:ℚ) (6886179731799,6889869611254), powerIntervalFromScaled (438375593426165701/500000000000000000:ℚ) (8254159542637,8256433925747)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/1070728000:ℚ) (440612506441,446939091098), powerIntervalFromScaled (584166857/2141456000:ℚ) (581383617559,588985376757)⟩,⟨powerIntervalFromScaled (176557525826787449/200000000000000000:ℚ) (8337189075401,8339366483634), powerIntervalFromScaled (57924513860904901/62500000000000000:ℚ) (8950281260458,8951706645200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (663312269/2055797760:ℚ) (839721814559,849274450797), powerIntervalFromScaled (12105316877/34263296000:ℚ) (1024334931110,1035048052904)⟩,⟨powerIntervalFromScaled (167636272303847449/200000000000000000:ℚ) (7729865618609,7732724179608), powerIntervalFromScaled (55430080685167401/62500000000000000:ℚ) (8393644707862,8395755500311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1034246746945,1045017580251), powerIntervalFromScaled (497627963/1284873600:ℚ) (1252613741438,1264552102479)⟩,⟨powerIntervalFromScaled (163046191312347449/200000000000000000:ℚ) (7423072785040,7426249732317), powerIntervalFromScaled (54214299857754901/62500000000000000:ℚ) (8126447490772,8128868693377)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (584166857/2141456000:ℚ) (581383617559,588985376757), powerIntervalFromScaled (5106487/16730125:ℚ) (743574466377,752451024180)⟩,⟨powerIntervalFromScaled (223547306381571751/250000000000000000:ℚ) (8494725621032,8496715783275), powerIntervalFromScaled (29310398555906779/31250000000000000:ℚ) (9107651999962,9108874467389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12105316877/34263296000:ℚ) (1024334931110,1035048052904), powerIntervalFromScaled (9866571953/25697472000:ℚ) (1229034828126,1240856131803)⟩,⟨powerIntervalFromScaled (211337178690996751/250000000000000000:ℚ) (7826473598644,7829228251472), powerIntervalFromScaled (436346495329061/488281250000000:ℚ) (8487082763143,8489082106935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1252613741438,1264552102479), powerIntervalFromScaled (674132563/1606092000:ℚ) (1493877554261,1506902845995)⟩,⟨powerIntervalFromScaled (204686010836196751/250000000000000000:ℚ) (7469780783991,7472910413709), powerIntervalFromScaled (3401600552348113/3906250000000000:ℚ) (8172692328016,8175060697044)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB8T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (743574466377,752451024180), powerIntervalFromScaled (144618763/428291200:ℚ) (927648028672,937774396092)⟩,⟨powerIntervalFromScaled (180199273524958207/200000000000000000:ℚ) (8589221301017,8591097131336), powerIntervalFromScaled (944549496830557037/1000000000000000000:ℚ) (9201527197472,9202626758900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9866571953/25697472000:ℚ) (1229034828126,1240856131803), powerIntervalFromScaled (42616624993/102789888000:ℚ) (1454141823464,1467001233567)⟩,⟨powerIntervalFromScaled (169614736775458207/200000000000000000:ℚ) (7863302029968,7866016619946), powerIntervalFromScaled (896003460655657037/1000000000000000000:ℚ) (8519878407195,8521838283204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1493877554261,1506902845995), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1758391088591,1772402832515)⟩,⟨powerIntervalFromScaled (163506704796498207/200000000000000000:ℚ) (7453676006330,7456821998456), powerIntervalFromScaled (869519188042157037/1000000000000000000:ℚ) (8155030291577,8157418883456)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/428291200:ℚ) (927648028672,937774396092), powerIntervalFromScaled (1515651109/4282912000:ℚ) (1028024815306,1038759472680)⟩,⟨powerIntervalFromScaled (913863142211433409/1000000000000000000:ℚ) (8768730863337,8770385408932), powerIntervalFromScaled (936678979007351489/1000000000000000000:ℚ) (9089898185437,9091143741433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42616624993/102789888000:ℚ) (1454141823464,1467001233567), powerIntervalFromScaled (88383587167/205579776000:ℚ) (1574442504645,1587789382046)⟩,⟨powerIntervalFromScaled (858960151274833409/1000000000000000000:ℚ) (8010975610357,8013527084068), powerIntervalFromScaled (884029599528151489/1000000000000000000:ℚ) (8354304408697,8356461679146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1758391088591,1772402832515), powerIntervalFromScaled (1203646363/2569747200:ℚ) (1899470831816,1913932177103)⟩,⟨powerIntervalFromScaled (826345871769133409/1000000000000000000:ℚ) (7571165085052,7574190569222), powerIntervalFromScaled (853604673015451489/1000000000000000000:ℚ) (7938221239561,7940853568280)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (1515651109/4282912000:ℚ) (1028024815306,1038759472680), powerIntervalFromScaled (396278647/1070728000:ℚ) (1134028869292,1145357055701)⟩,⟨powerIntervalFromScaled (913807136285176779/1000000000000000000:ℚ) (8767946975213,8769602498657), powerIntervalFromScaled (936597567275916351/1000000000000000000:ℚ) (9088745748407,9089992801412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88383587167/205579776000:ℚ) (1574442504645,1587789382046), powerIntervalFromScaled (7627827029/17131648000:ℚ) (1699956112710,1713766671096)⟩,⟨powerIntervalFromScaled (856966174745676779/1000000000000000000:ℚ) (7983862978797,7986444695165), powerIntervalFromScaled (881955798342016351/1000000000000000000:ℚ) (8325731963735,8327922824176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1203646363/2569747200:ℚ) (1899470831816,1913932177103), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2046485767029,2061364570645)⟩,⟨powerIntervalFromScaled (822206384790776779/1000000000000000000:ℚ) (7515904143195,7518986636492), powerIntervalFromScaled (849452965624916351/1000000000000000000:ℚ) (7881963975126,7884658169672)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB8T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1134028869292,1145357055701), powerIntervalFromScaled (862020773/2141456000:ℚ) (1363109616535,1375570000846)⟩,⟨powerIntervalFromScaled (450405053877170491/500000000000000000:ℚ) (8586631299119,8588510283074), powerIntervalFromScaled (944189638392927123/1000000000000000000:ℚ) (9196413917698,9197520209176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7627827029/17131648000:ℚ) (1699956112710,1713766671096), powerIntervalFromScaled (9783459871/20557977600:ℚ) (1966760394162,1981419046073)⟩,⟨powerIntervalFromScaled (420112601615820491/500000000000000000:ℚ) (7757375869005,7760205016369), powerIntervalFromScaled (887596914051127123/1000000000000000000:ℚ) (8403526151870,8405625228435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2046485767029,2061364570645), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2358474252600,2374082667771)⟩,⟨powerIntervalFromScaled (400479420530920491/500000000000000000:ℚ) (7234269685299,7237633575480), powerIntervalFromScaled (852943948619227123/1000000000000000000:ℚ) (7929259748727,7931901970748)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1363109616535,1375570000846), powerIntervalFromScaled (232871063/535364000:ℚ) (1615255883624,1628758398196)⟩,⟨powerIntervalFromScaled (55863864213020377/62500000000000000:ℚ) (8489634815055,8491631094103), powerIntervalFromScaled (937219076684585881/1000000000000000000:ℚ) (9097544789556,9098780407349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9783459871/20557977600:ℚ) (1966760394162,1981419046073), powerIntervalFromScaled (6508454567/12848736000:ℚ) (2254821997337,2270210292397)⟩,⟨powerIntervalFromScaled (51854789874264127/62500000000000000:ℚ) (7615722157658,7618701253666), powerIntervalFromScaled (876853998921885881/1000000000000000000:ℚ) (8255571504298,8257844248276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2358474252600,2374082667771), powerIntervalFromScaled (882523/1606092:ℚ) (2694652669069,2710835959806)⟩,⟨powerIntervalFromScaled (49100879452957877/62500000000000000:ℚ) (7032991682777,7036547077880), powerIntervalFromScaled (837682613078085881/1000000000000000000:ℚ) (7723157096722,7726022809114)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB8T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB8T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1615255883624,1628758398196), powerIntervalFromScaled (107041121/214145600:ℚ) (2190094578157,2205334416376)⟩,⟨powerIntervalFromScaled (852240551809931759/1000000000000000000:ℚ) (7919722985322,7922375719779), powerIntervalFromScaled (937319944851129659/1000000000000000000:ℚ) (9098973086661,9100206847090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6508454567/12848736000:ℚ) (2254821997337,2270210292397), powerIntervalFromScaled (29184155449/51394944000:ℚ) (2895719859858,2912153596476)⟩,⟨powerIntervalFromScaled (781558633799931759/1000000000000000000:ℚ) (6980095515476,6983699876645), powerIntervalFromScaled (873363333479829659/1000000000000000000:ℚ) (8207675232450,8210003384923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2694652669069,2710835959806), powerIntervalFromScaled (1973436437/3212184000:ℚ) (3440691816787,3457494892804)⟩,⟨powerIntervalFromScaled (727024504167131759/1000000000000000000:ℚ) (6281153953833,6285349567289), powerIntervalFromScaled (829380266306629659/1000000000000000000:ℚ) (7611754136535,7614737378832)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2190094578157,2205334416376), powerIntervalFromScaled (151167271/267682000:ℚ) (2861057220312,2877452463131)⟩,⟨powerIntervalFromScaled (81061337328425459/100000000000000000:ℚ) (7361820361704,7365058721407), powerIntervalFromScaled (896811309119674121/1000000000000000000:ℚ) (8531086043370,8533032390052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29184155449/51394944000:ℚ) (2895719859858,2912153596476), powerIntervalFromScaled (1077816421/1713164800:ℚ) (3624540703066,3641375992953)⟩,⟨powerIntervalFromScaled (73422102030205459/100000000000000000:ℚ) (6372054488582,6376179268875), powerIntervalFromScaled (826248780949574121/1000000000000000000:ℚ) (7569867493697,7572894323157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1973436437/3212184000:ℚ) (3440691816787,3457494892804), powerIntervalFromScaled (1090913437/1606092000:ℚ) (4286704236330,4303316824065)⟩,⟨powerIntervalFromScaled (66802693719085459/100000000000000000:ℚ) (5551677616871,5556370847122), powerIntervalFromScaled (771751585256674121/1000000000000000000:ℚ) (6852699982525,6856419905134)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2861057220312,2877452463131), powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030)⟩,⟨powerIntervalFromScaled (10373572684605901/15625000000000000:ℚ) (5501823372939,5506545782609), powerIntervalFromScaled (420792138984512769/500000000000000000:ℚ) (7775686113286,7778495605955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1077816421/1713164800:ℚ) (3624540703066,3641375992953), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5352746157913,5368043474920)⟩,⟨powerIntervalFromScaled (1130404339112847/1953125000000000:ℚ) (4503607723576,4508769284951), powerIntervalFromScaled (382617964846812769/500000000000000000:ℚ) (6768469388450,6772263855201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/1606092000:ℚ) (4286704236330,4303316824065), powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410)⟩,⟨powerIntervalFromScaled (7587747648074651/15625000000000000:ℚ) (3486506599723,3491785683707), powerIntervalFromScaled (349509788183612769/500000000000000000:ℚ) (5931358479549,5935808810388)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T19Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030), powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (115815608081150729/125000000000000000:ℚ) (8946515194214,8947945386663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5352746157913,5368043474920), powerIntervalFromScaled (1595946611/1284873600:ℚ) (16042215185457,16077033513239)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (105158652460075729/125000000000000000:ℚ) (7771440256425,7774254312221)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6286215840990,6299555196410), powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (93490281421613229/125000000000000000:ℚ) (6546247818485,6550231684043)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB8T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948), powerIntervalFromScaled (89889427/66920500:ℚ) (19026800652629,19083026894539)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (533477812986302759/1000000000000000000:ℚ) (3998898503596,4004164963467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (16042215185457,16077033513239), powerIntervalFromScaled (11689756467/8565824000:ℚ) (19696051474318,19757388229815)⟩,⟨powerIntervalFromScaled (35880829038558537/500000000000000000:ℚ) (214324833165,215510747153), powerIntervalFromScaled (600913946513902759/1000000000000000000:ℚ) (4757184863538,4762262455331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18559270614827,18611991051773), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22741500694215,22827371409908)⟩,⟨powerIntervalFromScaled (161733600507058537/500000000000000000:ℚ) (1927443879048,1932005894811), powerIntervalFromScaled (907912264523202759/1000000000000000000:ℚ) (8685562654517,8687320384940)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (89889427/66920500:ℚ) (19026800652629,19083026894539), powerIntervalFromScaled (157715779/107072800:ℚ) (23263081840577,23353351086527)⟩,⟨powerIntervalFromScaled (86337806872710057/500000000000000000:ℚ) (771501856418,774345297118), powerIntervalFromScaled (804773217462697333/1000000000000000000:ℚ) (7284579459309,7287894218695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11689756467/8565824000:ℚ) (19696051474318,19757388229815), powerIntervalFromScaled (19109803291/12848736000:ℚ) (23758710596344,23853209665055)⟩,⟨powerIntervalFromScaled (119800347957160057/500000000000000000:ℚ) (1244083635472,1247812398741), powerIntervalFromScaled (854759075315497333/1000000000000000000:ℚ) (7953886184770,7956501184868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22741500694215,22827371409908), powerIntervalFromScaled (79676453/50190375:ℚ) (27387148864129,27514011720655)⟩,⟨powerIntervalFromScaled (272072808952010057/500000000000000000:ℚ) (4116077535948,4121327396074), powerIntervalFromScaled (1220839280875497333/1000000000000000000:ℚ) (13372991949315,13378582383812)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB8T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23263081840577,23353351086527), powerIntervalFromScaled (1646621269/1070728000:ℚ) (25554873937890,25665095731684)⟩,⟨powerIntervalFromScaled (30092311346504433/62500000000000000:ℚ) (3443245382775,3448520789374), powerIntervalFromScaled (838235382329901391/1000000000000000000:ℚ) (7730592346934,7733450132728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19109803291/12848736000:ℚ) (23758710596344,23853209665055), powerIntervalFromScaled (5305970023/3426329600:ℚ) (25945361460968,26059080173680)⟩,⟨powerIntervalFromScaled (33189991070048183/62500000000000000:ℚ) (3972268902274,3977538452175), powerIntervalFromScaled (877633826529501391/1000000000000000000:ℚ) (8266283679139,8268543976187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (27387148864129,27514011720655), powerIntervalFromScaled (5307683429/3212184000:ℚ) (29886015844033,30036482237187)⟩,⟨powerIntervalFromScaled (55867730243704433/62500000000000000:ℚ) (8490491854582,8492487104170), powerIntervalFromScaled (1275374032880201391/1000000000000000000:ℚ) (14251937325344,14259200358498)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (1646621269/1070728000:ℚ) (25554873937890,25665095731684), powerIntervalFromScaled (429021187/267682000:ℚ) (27963650543560,28095868522916)⟩,⟨powerIntervalFromScaled (584914412891293181/1000000000000000000:ℚ) (4573555346084,4578695744362), powerIntervalFromScaled (483121586170039859/500000000000000000:ℚ) (9511419896396,9512104056013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5305970023/3426329600:ℚ) (25945361460968,26059080173680), powerIntervalFromScaled (41369943763/25697472000:ℚ) (28236578647070,28371351117638)⟩,⟨powerIntervalFromScaled (623963165199093181/1000000000000000000:ℚ) (5025683898380,5030651443091), powerIntervalFromScaled (496895715906139859/500000000000000000:ℚ) (9909563755917,9909693026558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (29886015844033,30036482237187), powerIntervalFromScaled (2758036933/1606092000:ℚ) (32503389777367,32679616582891)⟩,⟨powerIntervalFromScaled (1018028603505593181/1000000000000000000:ℚ) (10263685847768,10264069985699), powerIntervalFromScaled (712308989168789859/500000000000000000:ℚ) (16744814779461,16757232040502)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB8T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (27963650543560,28095868522916), powerIntervalFromScaled (1785548227/1070728000:ℚ) (30490285188197,30646607819512)⟩,⟨powerIntervalFromScaled (68898858082182663/100000000000000000:ℚ) (5807608820534,5812142263218), powerIntervalFromScaled (273803140828482311/250000000000000000:ℚ) (11416532671412,11418707727009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41369943763/25697472000:ℚ) (28236578647070,28371351117638), powerIntervalFromScaled (85890224707/51394944000:ℚ) (30633095513650,30790810327109)⟩,⟨powerIntervalFromScaled (71628139117282663/100000000000000000:ℚ) (6146222625094,6150519893480), powerIntervalFromScaled (277408203518407311/250000000000000000:ℚ) (11636144467623,11638680243789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (32503389777367,32679616582891), powerIntervalFromScaled (5724464303/3212184000:ℚ) (35240095170988,35444301079301)⟩,⟨powerIntervalFromScaled (114296250420252663/100000000000000000:ℚ) (12148722323232,12152123066737), powerIntervalFromScaled (393745472323207311/250000000000000000:ℚ) (19380087364967,19398535426020)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (30490285188197,30646607819512), powerIntervalFromScaled (3640559933/2141456000:ℚ) (31798064392772,31967249802199)⟩,⟨powerIntervalFromScaled (217264658198704879/250000000000000000:ℚ) (8148730212483,8151126004619), powerIntervalFromScaled (544990288930648209/500000000000000000:ℚ) (11337177623055,11339223825529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85890224707/51394944000:ℚ) (30633095513650,30790810327109), powerIntervalFromScaled (34986157319/20557977600:ℚ) (31871064291317,32040975136938)⟩,⟨powerIntervalFromScaled (220834916335029879/250000000000000000:ℚ) (8344795207756,8346963672881), powerIntervalFromScaled (548676555667598209/500000000000000000:ℚ) (11449048964618,11451277048473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (35240095170988,35444301079301), powerIntervalFromScaled (11657319043/6424368000:ℚ) (36653447895377,36872494251376)⟩,⟨powerIntervalFromScaled (336009907768479879/250000000000000000:ℚ) (15383236798674,15392767023826), powerIntervalFromScaled (790252511389498209/500000000000000000:ℚ) (19479161348894,19497846685691)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/2141456000:ℚ) (31798064392772,31967249802199), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (462213219638487231/500000000000000000:ℚ) (8916973511337,8918441337353), powerIntervalFromScaled (1152186314853371391/1000000000000000000:ℚ) (12291794060711,12295441854382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34986157319/20557977600:ℚ) (31871064291317,32040975136938), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (465863214565737231/500000000000000000:ℚ) (9019875261956,9021211395943), powerIntervalFromScaled (1152186314853371391/1000000000000000000:ℚ) (12291794060711,12295441854382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (36653447895377,36872494251376), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (704982394768737231/500000000000000000:ℚ) (16494528143293,16506402337246), powerIntervalFromScaled (1653503677756771391/1000000000000000000:ℚ) (20803363190339,20825288225145)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB8T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB8T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB8T19Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T19Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T19Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (963258959775,973606579121), powerIntervalFromScaled (221487453/428291200:ℚ) (2359423232668,2375033565409)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (430779913184001391/1000000000000000000:ℚ) (2927404340802,2932572772271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (5357254913/12848736000:ℚ) (1472242579383,1485178162650)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (487468587992301391/1000000000000000000:ℚ) (3505927170913,3511207654456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (461763727/1070728000:ℚ) (1585192592513,1598580929523)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (487468587992301391/1000000000000000000:ℚ) (3505927170913,3511207654456)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2359423232668,2375033565409), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3314324630844,3331079680869)⟩,⟨powerIntervalFromScaled (96133790197810057/500000000000000000:ℚ) (902448864111,905571043549), powerIntervalFromScaled (488875785543197333/1000000000000000000:ℚ) (3520700189777,3525981634451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5357254913/12848736000:ℚ) (1472242579383,1485178162650), powerIntervalFromScaled (772306339/1511616000:ℚ) (2297642105801,2313123922701)⟩,⟨powerIntervalFromScaled (147031578106210057/500000000000000000:ℚ) (1677281796567,1681587357343), powerIntervalFromScaled (577593850871697333/1000000000000000000:ℚ) (4490297461614,4495462874215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1585192592513,1598580929523), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2514396308795,2530296856662)⟩,⟨powerIntervalFromScaled (136172931408160057/500000000000000000:ℚ) (1499691310652,1503782638507), powerIntervalFromScaled (566298849558697333/1000000000000000000:ℚ) (4362785699232,4367985111448)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3314324630844,3331079680869), powerIntervalFromScaled (5545143123/8565824000:ℚ) (3858375692398,3875190678098)⟩,⟨powerIntervalFromScaled (167700535860808537/500000000000000000:ℚ) (2032045639462,2036700672151), powerIntervalFromScaled (47639891416893311/100000000000000000:ℚ) (3390399922479,3395669776882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (772306339/1511616000:ℚ) (2297642105801,2313123922701), powerIntervalFromScaled (28673113463/51394944000:ℚ) (2785827741511,2802132803394)⟩,⟨powerIntervalFromScaled (221353429596008537/500000000000000000:ℚ) (3046381265277,3051585185495), powerIntervalFromScaled (57806716667323311/100000000000000000:ℚ) (4495665996588,4500829862648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2514396308795,2530296856662), powerIntervalFromScaled (499341369/856582400:ℚ) (3067087724042,3083684328928)⟩,⟨powerIntervalFromScaled (207275853319308537/500000000000000000:ℚ) (2767936331028,2773046247623), powerIntervalFromScaled (55639174637383311/100000000000000000:ℚ) (4251897879635,4257122514576)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (5545143123/8565824000:ℚ) (3858375692398,3875190678098), powerIntervalFromScaled (674240251/1007744000:ℚ) (4147316269182,4164017162498)⟩,⟨powerIntervalFromScaled (389584004642695661/1000000000000000000:ℚ) (2528153650499,2533150474245), powerIntervalFromScaled (459628124243833969/1000000000000000000:ℚ) (3217712479021,3222955841446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28673113463/51394944000:ℚ) (2785827741511,2802132803394), powerIntervalFromScaled (59760924863/102789888000:ℚ) (3049176391868,3065758065065)⟩,⟨powerIntervalFromScaled (499409914385995661/1000000000000000000:ℚ) (3631907307423,3637193155789), powerIntervalFromScaled (566882919332533969/1000000000000000000:ℚ) (4369351024736,4374548815699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3067087724042,3083684328928), powerIntervalFromScaled (919405471/1511616000:ℚ) (3365919087331,3382696357843)⟩,⟨powerIntervalFromScaled (467716085108195661/1000000000000000000:ℚ) (3300639118408,3305896821054), powerIntervalFromScaled (538756921079433969/1000000000000000000:ℚ) (4056753121258,4062011992649)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (674240251/1007744000:ℚ) (4147316269182,4164017162498), powerIntervalFromScaled (739617643/1070728000:ℚ) (4447628910713,4464113865602)⟩,⟨powerIntervalFromScaled (397263516913204321/1000000000000000000:ℚ) (2601176501506,2606211090265), powerIntervalFromScaled (465823496614202759/1000000000000000000:ℚ) (3281174808334,3286429416637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59760924863/102789888000:ℚ) (3049176391868,3065758065065), powerIntervalFromScaled (51813019/85658240:ℚ) (3325498493672,3342258665322)⟩,⟨powerIntervalFromScaled (509449036941204321/1000000000000000000:ℚ) (3738895176284,3744180643999), powerIntervalFromScaled (575637484345602759/1000000000000000000:ℚ) (4468128993775,4473300694856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (919405471/1511616000:ℚ) (3365919087331,3382696357843), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3679904705512,3696741251515)⟩,⟨powerIntervalFromScaled (474000778321904321/1000000000000000000:ℚ) (3365532978944,3370799812552), powerIntervalFromScaled (543963214799302759/1000000000000000000:ℚ) (4114065026766,4119315212804)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4447628910713,4464113865602), powerIntervalFromScaled (12205680309/17131648000:ℚ) (4759382810256,4775545741585)⟩,⟨powerIntervalFromScaled (50160198796199271/125000000000000000:ℚ) (2639643130146,2644696422904), powerIntervalFromScaled (117091484070514257/250000000000000000:ℚ) (3307330851526,3312589579863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/85658240:ℚ) (3325498493672,3342258665322), powerIntervalFromScaled (64590320737/102789888000:ℚ) (3614892075461,3631726752942)⟩,⟨powerIntervalFromScaled (64457936154236771/125000000000000000:ℚ) (3805610676072,3810893672929), powerIntervalFromScaled (145144744496539257/250000000000000000:ℚ) (4524189682067,4529345177091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3679904705512,3696741251515), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4009162317155,4025929636012)⟩,⟨powerIntervalFromScaled (59530400115861771/125000000000000000:ℚ) (3388783541321,3394053207349), powerIntervalFromScaled (136284589200539257/250000000000000000:ℚ) (4127036151843,4132284212522)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (29/64:ℚ) (1766515581109,1780554585457)⟩ ![
    ⟨⟨powerIntervalFromScaled (12205680309/17131648000:ℚ) (4759382810256,4775545741585), powerIntervalFromScaled (24783158639/34263296000:ℚ) (4919571376364,4935532213092)⟩,⟨powerIntervalFromScaled (208971866143599461/500000000000000000:ℚ) (2801035738568,2806158861488), powerIntervalFromScaled (452543523408319179/1000000000000000000:ℚ) (3145620943828,3150849348241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64590320737/102789888000:ℚ) (3614892075461,3631726752942), powerIntervalFromScaled (43865113137/68526592000:ℚ) (3764520468828,3781351605149)⟩,⟨powerIntervalFromScaled (266680896540749461/500000000000000000:ℚ) (3997629959740,4002896572598), powerIntervalFromScaled (566992596887819179/1000000000000000000:ℚ) (4370584218226,4375781703082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4009162317155,4025929636012), powerIntervalFromScaled (34508045699/51394944000:ℚ) (4179553881760,4196236226425)⟩,⟨powerIntervalFromScaled (245936665476949461/500000000000000000:ℚ) (3552234008334,3557517207268), powerIntervalFromScaled (527565572718419179/1000000000000000000:ℚ) (3934416402044,3939689902721)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1766515581109,1780554585457), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (24783158639/34263296000:ℚ) (4919571376364,4935532213092), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5082645421504,5098376091723)⟩,⟨powerIntervalFromScaled (417061030780299567/1000000000000000000:ℚ) (2792410426409,2797530162317), powerIntervalFromScaled (225630172379065701/500000000000000000:ℚ) (3132618616058,3137844071644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43865113137/68526592000:ℚ) (3764520468828,3781351605149), powerIntervalFromScaled (33502509337/51394944000:ℚ) (3917452127598,3934251586041)⟩,⟨powerIntervalFromScaled (533473481348499567/1000000000000000000:ℚ) (3998851139858,4004117605452), powerIntervalFromScaled (283382717755865701/500000000000000000:ℚ) (4368030180490,4373228298763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34508045699/51394944000:ℚ) (4179553881760,4196236226425), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4353805912764,4370368572967)⟩,⟨powerIntervalFromScaled (489861782655899567/1000000000000000000:ℚ) (3531063000473,3536345066206), powerIntervalFromScaled (262631047109265701/500000000000000000:ℚ) (3909382809075,3914658635645)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (27/64:ℚ) (1510610504881,1523704192721)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5082645421504,5098376091723), powerIntervalFromScaled (25526754681/34263296000:ℚ) (5248613121129,5264085046730)⟩,⟨powerIntervalFromScaled (83055532427327449/200000000000000000:ℚ) (2775009798439,2780122584815), powerIntervalFromScaled (449075421824674511/1000000000000000000:ℚ) (3110518013011,3115738278334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33502509337/51394944000:ℚ) (3917452127598,3934251586041), powerIntervalFromScaled (27284947057/41115955200:ℚ) (4073698484101,4090437433026)⟩,⟨powerIntervalFromScaled (106528484701407449/200000000000000000:ℚ) (3989767309077,3995034857277), powerIntervalFromScaled (565594751215274511/1000000000000000000:ℚ) (4354875302634,4360076649415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4353805912764,4370368572967), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4531932115438,4548339541642)⟩,⟨powerIntervalFromScaled (97370442529087449/200000000000000000:ℚ) (3499462504127,3504742538984), powerIntervalFromScaled (521959372698674511/1000000000000000000:ℚ) (3873577515499,3878856268378)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1510610504881,1523704192721), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (25526754681/34263296000:ℚ) (5248613121129,5264085046730), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5417482553393,5432666654962)⟩,⟨powerIntervalFromScaled (412596736394845551/1000000000000000000:ℚ) (2748916013203,2754018084077), powerIntervalFromScaled (27874510019104901/62500000000000000:ℚ) (3079414521792,3084627100123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27284947057/41115955200:ℚ) (4073698484101,4090437433026), powerIntervalFromScaled (23139905537/34263296000:ℚ) (4233270804996,4249919725996)⟩,⟨powerIntervalFromScaled (530871429291445551/1000000000000000000:ℚ) (3970431245480,3975700999183), powerIntervalFromScaled (35217726500529901/62500000000000000:ℚ) (4331184314540,4336391331639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4531932115438,4548339541642), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4713945991409,4730161804944)⟩,⟨powerIntervalFromScaled (482847221396645551/1000000000000000000:ℚ) (3457548902046,3462825610399), powerIntervalFromScaled (32353766304673651/62500000000000000:ℚ) (3827125721590,3832407562078)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646)⟩ ![
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5417482553393,5432666654962), powerIntervalFromScaled (26270350723/34263296000:ℚ) (5589261701691,5604128403305)⟩,⟨powerIntervalFromScaled (102255371903446751/250000000000000000:ℚ) (2714238557416,2719325836653), powerIntervalFromScaled (442014104341956399/1000000000000000000:ℚ) (3039430025573,3044632058515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23139905537/34263296000:ℚ) (4233270804996,4249919725996), powerIntervalFromScaled (141254131159/205579776000:ℚ) (4396180196537,4412708892376)⟩,⟨powerIntervalFromScaled (132040859676671751/250000000000000000:ℚ) (3940922059512,3946194918246), powerIntervalFromScaled (560435279181656399/1000000000000000000:ℚ) (4297047707143,4302262567249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4713945991409,4730161804944), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4899860845306,4915847848194)⟩,⟨powerIntervalFromScaled (119462385781221751/250000000000000000:ℚ) (3405469815540,3410741373023), powerIntervalFromScaled (512367760540356399/1000000000000000000:ℚ) (3770183035871,3775467555818)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (26270350723/34263296000:ℚ) (5589261701691,5604128403305), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5763958457116,5778477691017)⟩,⟨powerIntervalFromScaled (202277640760295613/500000000000000000:ℚ) (2671114451599,2676182447467), powerIntervalFromScaled (13660779542994279/31250000000000000:ℚ) (2990713114706,2995901277158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (141254131159/205579776000:ℚ) (4396180196537,4412708892376), powerIntervalFromScaled (17958603637/25697472000:ℚ) (4562437609590,4578815211910)⟩,⟨powerIntervalFromScaled (262260764715645613/500000000000000000:ℚ) (3901345228752,3906621753359), powerIntervalFromScaled (17389159246600529/31250000000000000:ℚ) (4252581783260,4257806275253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4899860845306,4915847848194), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5089689791066,5105409975575)⟩,⟨powerIntervalFromScaled (235931026532395613/500000000000000000:ℚ) (3343404560328,3348668483996), powerIntervalFromScaled (3953789304799351/7812500000000000:ℚ) (3702935903708,3708221996164)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081)⟩ ![
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5763958457116,5778477691017), powerIntervalFromScaled (5402789353/6852659200:ℚ) (5941580620804,5955721831972)⟩,⟨powerIntervalFromScaled (79840324807358207/200000000000000000:ℚ) (2619708608590,2624752309671), powerIntervalFromScaled (107847133014855681/250000000000000000:ℚ) (2933439434032,2938609830551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17958603637/25697472000:ℚ) (4562437609590,4578815211910), powerIntervalFromScaled (2864382883/4030976000:ℚ) (4732053844409,4748248821226)⟩,⟨powerIntervalFromScaled (103989785022278207/200000000000000000:ℚ) (3851832744958,3857113043351), powerIntervalFromScaled (137885154203005681/250000000000000000:ℚ) (4197928811055,4203164226450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5089689791066,5105409975575), powerIntervalFromScaled (38405957321/51394944000:ℚ) (5283445757934,5298860315858)⟩,⟨powerIntervalFromScaled (92977555129638207/200000000000000000:ℚ) (3271564778036,3276817797496), powerIntervalFromScaled (124703849666105681/250000000000000000:ℚ) (3625602193373,3630887924249)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (5402789353/6852659200:ℚ) (5941580620804,5955721831972), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6122135906197,6135868056819)⟩,⟨powerIntervalFromScaled (392964170818519711/1000000000000000000:ℚ) (2560214355031,2565228127574), powerIntervalFromScaled (424748881387857037/1000000000000000000:ℚ) (2867812175519,2872960238150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2864382883/4030976000:ℚ) (4732053844409,4748248821226), powerIntervalFromScaled (14849822497/20557977600:ℚ) (4905039555190,4921019718188)⟩,⟨powerIntervalFromScaled (514449004681619711/1000000000000000000:ℚ) (3792543376890,3797826990887), powerIntervalFromScaled (545701559027357037/1000000000000000000:ℚ) (4133257283595,4138504304143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38405957321/51394944000:ℚ) (5283445757934,5298860315858), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5481141496183,5496210827861)⟩,⟨powerIntervalFromScaled (456929893714319711/1000000000000000000:ℚ) (3190195259249,3195433188820), powerIntervalFromScaled (490562367674857037/1000000000000000000:ℚ) (3538431953322,3543714434111)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6122135906197,6135868056819), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6492076270349,6504895277008)⟩,⟨powerIntervalFromScaled (367249561778633409/1000000000000000000:ℚ) (2319542013481,2324413942181), powerIntervalFromScaled (427186458186816351/1000000000000000000:ℚ) (2891851268119,2897007759388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14849822497/20557977600:ℚ) (4905039555190,4921019718188), powerIntervalFromScaled (12777301737/17131648000:ℚ) (5261161316967,5276612697365)⟩,⟨powerIntervalFromScaled (490077819742933409/1000000000000000000:ℚ) (3533334824928,3538617020974), powerIntervalFromScaled (548896093287516351/1000000000000000000:ℚ) (4168599804739,4173840661738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5481141496183,5496210827861), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5888402425433,5902659383473)⟩,⟨powerIntervalFromScaled (427473151132133409/1000000000000000000:ℚ) (2894682744508,2899840209614), powerIntervalFromScaled (491285899188216351/1000000000000000000:ℚ) (3546047332745,3551330219317)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6492076270349,6504895277008), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7267484608312,7278084103744)⟩,⟨powerIntervalFromScaled (155279348732270491/500000000000000000:ℚ) (1816277025356,1820731228310), powerIntervalFromScaled (424322411303185881/1000000000000000000:ℚ) (2863612868604,2868759429235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12777301737/17131648000:ℚ) (5261161316967,5276612697365), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6014292100486,6028271543084)⟩,⟨powerIntervalFromScaled (217769976765270491/500000000000000000:ℚ) (2974709184943,2979892542991), powerIntervalFromScaled (547413906641385881/1000000000000000000:ℚ) (4152189962802,4157433735313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5888402425433,5902659383473), powerIntervalFromScaled (536919011/642436800:ℚ) (6750743909362,6762867046268)⟩,⟨powerIntervalFromScaled (181040201606070491/500000000000000000:ℚ) (2272071541331,2276911367775), powerIntervalFromScaled (484689795794785881/1000000000000000000:ℚ) (3476812346263,3482090673552)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7267484608312,7278084103744), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (200470769584512769/500000000000000000:ℚ) (2636380810678,2641432548586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6014292100486,6028271543084), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (114271071673031759/1000000000000000000:ℚ) (422471083560,424394969550), powerIntervalFromScaled (263130394975812769/500000000000000000:ℚ) (3920230198747,3925505045649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6750743909362,6762867046268), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (226307804532012769/500000000000000000:ℚ) (3146351883240,3151580451129)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15196313775478,15225512285644)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (987153071411/2500000000000:ℚ) (2578263421106,2583286481004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14046739977331,14068652261360)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (34896903267/125000000000:ℚ) (1554862386085,1559023348297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15989954069519,16024419112136)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (593439889017/1250000000000:ℚ) (3373315494098,3378583301389)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15196313775478,15225512285644), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17670613104088,17716821103936)⟩,⟨powerIntervalFromScaled (51805036956358207/200000000000000000:ℚ) (1393903839309,1397853387773), powerIntervalFromScaled (589832148731685881/1000000000000000000:ℚ) (4629754896518,4634877177564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14046739977331,14068652261360), powerIntervalFromScaled (32446791259/25697472000:ℚ) (16626213391762,16665032454004)⟩,⟨powerIntervalFromScaled (28813560993418207/200000000000000000:ℚ) (592363746241,594772567920), powerIntervalFromScaled (484653283738485881/1000000000000000000:ℚ) (3476430299267,3481708595940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15989954069519,16024419112136), powerIntervalFromScaled (574496653/428291200:ℚ) (18969479158864,19025272689412)⟩,⟨powerIntervalFromScaled (67677842837178207/200000000000000000:ℚ) (2058507845377,2063185166903), powerIntervalFromScaled (720677307279285881/1000000000000000000:ℚ) (6201323037472,6205579302372)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17670613104088,17716821103936), powerIntervalFromScaled (11493911459/8565824000:ℚ) (18983800755995,19039702323206)⟩,⟨powerIntervalFromScaled (90673495443687449/200000000000000000:ℚ) (3153978913459,3159209172616), powerIntervalFromScaled (5036416780199351/7812500000000000:ℚ) (5270709467982,5275558583266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32446791259/25697472000:ℚ) (16626213391762,16665032454004), powerIntervalFromScaled (263954041/201548800:ℚ) (18004574186616,18053205909882)⟩,⟨powerIntervalFromScaled (69785501197167449/200000000000000000:ℚ) (2152686135530,2157438858918), powerIntervalFromScaled (533214557161247/976562500000000:ℚ) (4136684430866,4141930872675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18969479158864,19025272689412), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20562999904365,20631112630006)⟩,⟨powerIntervalFromScaled (116650816539207449/200000000000000000:ℚ) (4554630004659,4559776281445), powerIntervalFromScaled (6279706082386851/7812500000000000:ℚ) (7271764165494,7275091487303)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (18983800755995,19039702323206), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19659537383505,19720592567210)⟩,⟨powerIntervalFromScaled (277248514597949461/500000000000000000:ℚ) (4230793255623,4236022224052), powerIntervalFromScaled (329948369557765701/500000000000000000:ℚ) (5453393044216,5458143179152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263954041/201548800:ℚ) (18004574186616,18053205909882), powerIntervalFromScaled (137031258847/102789888000:ℚ) (18716083537644,18769973847250)⟩,⟨powerIntervalFromScaled (228287186128999461/500000000000000000:ℚ) (3186575108829,3191812298347), powerIntervalFromScaled (282417433559765701/500000000000000000:ℚ) (4346343231731,4351546641990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20562999904365,20631112630006), powerIntervalFromScaled (12139584997/8565824000:ℚ) (21385904920967,21460605866086)⟩,⟨powerIntervalFromScaled (356208472016449461/500000000000000000:ℚ) (6097911811252,6102244447636), powerIntervalFromScaled (416949034501565701/500000000000000000:ℚ) (7672312016121,7675231657926)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19659537383505,19720592567210), powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814)⟩,⟨powerIntervalFromScaled (73676237859824271/125000000000000000:ℚ) (4624921034420,4630044912436), powerIntervalFromScaled (174799763033689257/250000000000000000:ℚ) (5933580084593,5938028889288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137031258847/102789888000:ℚ) (18716083537644,18769973847250), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19442542783739,19501931139934)⟩,⟨powerIntervalFromScaled (61883064786561771/125000000000000000:ℚ) (3585901923871,3591186552167), powerIntervalFromScaled (151985485336689257/250000000000000000:ℚ) (4838561695801,4843608176994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12139584997/8565824000:ℚ) (21385904920967,21460605866086), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22226315485872,22307895928718)⟩,⟨powerIntervalFromScaled (95255832078099271/125000000000000000:ℚ) (6727359926101,6731190229826), powerIntervalFromScaled (222134605056289257/250000000000000000:ℚ) (8416532195202,8418615825818)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (33/64:ℚ) (2344290271583,2359869817094)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814), powerIntervalFromScaled (47834635941/34263296000:ℚ) (20697174915956,20766351621870)⟩,⟨powerIntervalFromScaled (320499185562513357/500000000000000000:ℚ) (5227080463574,5231951884968), powerIntervalFromScaled (701810285719402759/1000000000000000000:ℚ) (5965932291928,5970358737069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19442542783739,19501931139934), powerIntervalFromScaled (56261322301/41115955200:ℚ) (19811393356785,19873621602957)⟩,⟨powerIntervalFromScaled (275222059485013357/500000000000000000:ℚ) (4185760289052,4190997997978), powerIntervalFromScaled (612537283828102759/1000000000000000000:ℚ) (4892005078828,4897030057650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22226315485872,22307895928718), powerIntervalFromScaled (24928821931/17131648000:ℚ) (22653102819226,22738233518931)⟩,⟨powerIntervalFromScaled (414410694591663357/500000000000000000:ℚ) (7604273287708,7607264338866), powerIntervalFromScaled (898998475425502759/1000000000000000000:ℚ) (8561452801690,8563362385019)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2344290271583,2359869817094), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (47834635941/34263296000:ℚ) (20697174915956,20766351621870), powerIntervalFromScaled (1417836293/1007744000:ℚ) (21049480988807,21121470486914)⟩,⟨powerIntervalFromScaled (658012395069004321/1000000000000000000:ℚ) (5430692463384,5435455381759), powerIntervalFromScaled (720093779055256673/1000000000000000000:ℚ) (6193999931326,6198261686397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56261322301/41115955200:ℚ) (19811393356785,19873621602957), powerIntervalFromScaled (47286884907/34263296000:ℚ) (20183999007044,20249128286176)⟩,⟨powerIntervalFromScaled (569434239151904321/1000000000000000000:ℚ) (4398065891166,4403256425090), powerIntervalFromScaled (632859558981456673/1000000000000000000:ℚ) (5130549997499,5135468908060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24928821931/17131648000:ℚ) (22653102819226,22738233518931), powerIntervalFromScaled (443741869/302323200:ℚ) (23084287403507,23173042707969)⟩,⟨powerIntervalFromScaled (853605185396004321/1000000000000000000:ℚ) (7938228190280,7940860511320), powerIntervalFromScaled (925251001160756673/1000000000000000000:ℚ) (8928578048532,8930031108076)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (35/64:ℚ) (2666704379162,2682847539836)⟩ ![
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (21049480988807,21121470486914), powerIntervalFromScaled (48578231983/34263296000:ℚ) (21405008009637,21479863656203)⟩,⟨powerIntervalFromScaled (168679016165233529/250000000000000000:ℚ) (5632954087570,5637598372223), powerIntervalFromScaled (738072059103933969/1000000000000000000:ℚ) (6420866065237,6424952040201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47286884907/34263296000:ℚ) (20183999007044,20249128286176), powerIntervalFromScaled (286136007379/205579776000:ℚ) (20560365516215,20628457392131)⟩,⟨powerIntervalFromScaled (147041966621158529/250000000000000000:ℚ) (4610711435817,4615839966256), powerIntervalFromScaled (652931432696733969/1000000000000000000:ℚ) (5369631052632,5374427679284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (23084287403507,23173042707969), powerIntervalFromScaled (76085769667/51394944000:ℚ) (23519876090039,23612330850379)⟩,⟨powerIntervalFromScaled (219549176532733529/250000000000000000:ℚ) (8274018441247,8276269738569), powerIntervalFromScaled (951318778521533969/1000000000000000000:ℚ) (9297879204516,9298851189052)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2666704379162,2682847539836), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (21405008009637,21479863656203), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21763760435961,21841535913017)⟩,⟨powerIntervalFromScaled (691106521856195661/1000000000000000000:ℚ) (5833668900376,5838185152615), powerIntervalFromScaled (377871002583990211/500000000000000000:ℚ) (6646325661340,6650225548781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286136007379/205579776000:ℚ) (20560365516215,20628457392131), powerIntervalFromScaled (72137676329/51394944000:ℚ) (20940498625784,21011615080749)⟩,⟨powerIntervalFromScaled (606642272513995661/1000000000000000000:ℚ) (4823480199644,4828532595831), powerIntervalFromScaled (336374960970590211/500000000000000000:ℚ) (5609025871939,5613684742324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76085769667/51394944000:ℚ) (23519876090039,23612330850379), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23959875681933,24056105249583)⟩,⟨powerIntervalFromScaled (902593329896395661/1000000000000000000:ℚ) (8611437639988,8613286373298), powerIntervalFromScaled (488599469412290211/500000000000000000:ℚ) (9669143962972,9669611108130)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (37/64:ℚ) (3011810428243,3028359400294)⟩ ![
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21763760435961,21841535913017), powerIntervalFromScaled (1972873121/1370531840:ℚ) (22125742697403,22206492011072)⟩,⟨powerIntervalFromScaled (353590491192172957/500000000000000000:ℚ) (6032646816576,6037026360065), powerIntervalFromScaled (77310057836053311/100000000000000000:ℚ) (6870179867356,6873884133540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72137676329/51394944000:ℚ) (20940498625784,21011615080749), powerIntervalFromScaled (96988467751/68526592000:ℚ) (21324404037643,21398607469990)⟩,⟨powerIntervalFromScaled (312427400683322957/500000000000000000:ℚ) (5036163307592,5041126132395), powerIntervalFromScaled (69231212425233311/100000000000000000:ℚ) (5848519540958,5853025922250)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23959875681933,24056105249583), powerIntervalFromScaled (77385073541/51394944000:ℚ) (24404292934830,24504373158661)⟩,⟨powerIntervalFromScaled (463396253490772957/500000000000000000:ℚ) (8950285278230,8951710657841), powerIntervalFromScaled (100288869311943311/100000000000000000:ℚ) (10042105047015,10042165720700)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3011810428243,3028359400294), powerIntervalFromScaled (75/128:ℚ) (3101661028549,3118285105878)⟩ ![
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (22125742697403,22206492011072), powerIntervalFromScaled (99015454071/68526592000:ℚ) (22307946393020,22390202978118)⟩,⟨powerIntervalFromScaled (366619188317771909/500000000000000000:ℚ) (6359618337525,6363752918998), powerIntervalFromScaled (771691447629265133/1000000000000000000:ℚ) (6851921061651,6855641680438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96988467751/68526592000:ℚ) (21324404037643,21398607469990), powerIntervalFromScaled (584345504443/411159552000:ℚ) (21517773128094,21593543577889)⟩,⟨powerIntervalFromScaled (326552255329771909/500000000000000000:ℚ) (5371707474878,5376502971568), powerIntervalFromScaled (692025507606365133/1000000000000000000:ℚ) (5844987914182,5849496647791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (24404292934830,24504373158661), powerIntervalFromScaled (51806599673/34263296000:ℚ) (24628160282494,24730194432416)⟩,⟨powerIntervalFromScaled (480546700189121909/500000000000000000:ℚ) (9437563889950,9438348383413), powerIntervalFromScaled (1005690593059065133/1000000000000000000:ℚ) (10082997956034,10083117800067)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3101661028549,3118285105878), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (99015454071/68526592000:ℚ) (22307946393020,22390202978118), powerIntervalFromScaled (24846813023/17131648000:ℚ) (22490959196085,22574736674928)⟩,⟨powerIntervalFromScaled (741157101518956299/1000000000000000000:ℚ) (6460053104393,6464107540085), powerIntervalFromScaled (780012454964357819/1000000000000000000:ℚ) (6959961380435,6963584228939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (584345504443/411159552000:ℚ) (21517773128094,21593543577889), powerIntervalFromScaled (29338010119/20557977600:ℚ) (21712087414689,21789440636486)⟩,⟨powerIntervalFromScaled (662139775026356299/1000000000000000000:ℚ) (5480453549956,5485188269105), powerIntervalFromScaled (701482851120157819/1000000000000000000:ℚ) (5961872466995,5966301731841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51806599673/34263296000:ℚ) (24628160282494,24730194432416), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24853134557636,24957141781125)⟩,⟨powerIntervalFromScaled (973178490466356299/1000000000000000000:ℚ) (9611169085512,9611716431032), powerIntervalFromScaled (1018252965584057819/1000000000000000000:ℚ) (10266980891963,10267369892363)⟩⟩]))

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (77/128:ℚ) (3285676901055,3302418032559)⟩ ![
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (22490959196085,22574736674928), powerIntervalFromScaled (99759050113/68526592000:ℚ) (22674781652626,22760093687581)⟩,⟨powerIntervalFromScaled (748995540494854129/1000000000000000000:ℚ) (6559955569996,6563928061990), powerIntervalFromScaled (78825374291875211/100000000000000000:ℚ) (7067489033468,7071012186565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29338010119/20557977600:ℚ) (21712087414689,21789440636486), powerIntervalFromScaled (196391633439/137053184000:ℚ) (21907347599295,21986299399002)⟩,⟨powerIntervalFromScaled (671108362355254129/1000000000000000000:ℚ) (5589072429296,5593743350558), powerIntervalFromScaled (71087431406085211/100000000000000000:ℚ) (6078660360398,6083006937844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24853134557636,24957141781125), powerIntervalFromScaled (156719102893/102789888000:ℚ) (25079216591682,25185216097605)⟩,⟨powerIntervalFromScaled (985213076649954129/1000000000000000000:ℚ) (9785034348686,9785339684149), powerIntervalFromScaled (103076598392115211/100000000000000000:ℚ) (10451274297930,10451937669074)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3285676901055,3302418032559), powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145)⟩ ![
    ⟨⟨powerIntervalFromScaled (99759050113/68526592000:ℚ) (22674781652626,22760093687581), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22859414307001,22946274600383)⟩,⟨powerIntervalFromScaled (151350673683804699/200000000000000000:ℚ) (6659303999892,6663192837783), powerIntervalFromScaled (159282992316645741/200000000000000000:ℚ) (7174481428525,7177903052924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (196391633439/137053184000:ℚ) (21907347599295,21986299399002), powerIntervalFromScaled (295794799127/205579776000:ℚ) (22103554381413,22184120616153)⟩,⟨powerIntervalFromScaled (136001992617184699/200000000000000000:ℚ) (5697540495311,5702144684084), powerIntervalFromScaled (144039912632045741/200000000000000000:ℚ) (6195327288532,6199588049397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156719102893/102789888000:ℚ) (25079216591682,25185216097605), powerIntervalFromScaled (5245625161/3426329600:ℚ) (25306407213227,25414418271667)⟩,⟨powerIntervalFromScaled (199439372464924699/200000000000000000:ℚ) (9959136495787,9959195052435), powerIntervalFromScaled (208645865742325741/200000000000000000:ℚ) (10635854447143,10636797307151)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145), powerIntervalFromScaled (79/128:ℚ) (3475469618542,3492282158191)⟩ ![
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22859414307001,22946274600383), powerIntervalFromScaled (20100529231/13705318400:ℚ) (23044857701905,23133279995879)⟩,⟨powerIntervalFromScaled (764430264003059121/1000000000000000000:ℚ) (6758076991952,6761880552142), powerIntervalFromScaled (402247882601117029/500000000000000000:ℚ) (7280916302419,7284234655985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (295794799127/205579776000:ℚ) (22103554381413,22184120616153), powerIntervalFromScaled (594004296191/411159552000:ℚ) (22300708458197,22382905036168)⟩,⟨powerIntervalFromScaled (688844271444259121/1000000000000000000:ℚ) (5805834509932,5810369116942), powerIntervalFromScaled (364729134615567029/500000000000000000:ℚ) (6311849317772,6316021221949)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (25306407213227,25414418271667), powerIntervalFromScaled (158018406767/102789888000:ℚ) (25534707248052,25644749190140)⟩,⟨powerIntervalFromScaled (1009129554625659121/1000000000000000000:ℚ) (10133259739773,10133452637603), powerIntervalFromScaled (527821342314167029/500000000000000000:ℚ) (10820697903047,10821925273998)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3475469618542,3492282158191), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (20100529231/13705318400:ℚ) (23044857701905,23133279995879), powerIntervalFromScaled (6304652761/4282912000:ℚ) (23231112378385,23321110454863)⟩,⟨powerIntervalFromScaled (386012954860958537/500000000000000000:ℚ) (6856253469753,6859970214740), powerIntervalFromScaled (406247906036468601/500000000000000000:ℚ) (7386771714581,7389985145655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (594004296191/411159552000:ℚ) (22300708458197,22382905036168), powerIntervalFromScaled (12425395711/8565824000:ℚ) (22498810524471,22582653404803)⟩,⟨powerIntervalFromScaled (348805492675558537/500000000000000000:ℚ) (5913931603830,5918393864707), powerIntervalFromScaled (369325053533468601/500000000000000000:ℚ) (6428202876412,6432282972467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158018406767/102789888000:ℚ) (25534707248052,25644749190140), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25764117519149,25876209736893)⟩,⟨powerIntervalFromScaled (510505432168308537/500000000000000000:ℚ) (10307511236631,10307960171752), powerIntervalFromScaled (534002870137968601/500000000000000000:ℚ) (11005781511918,11007298320074)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (81/128:ℚ) (3671067397343,3687903999442)⟩ ![
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (23231112378385,23321110454863), powerIntervalFromScaled (101246242197/68526592000:ℚ) (23418178875847,23509766556394)⟩,⟨powerIntervalFromScaled (389769995862712551/500000000000000000:ℚ) (6953812676293,6957441153945), powerIntervalFromScaled (820414764449397333/1000000000000000000:ℚ) (7492026040961,7495132987670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12425395711/8565824000:ℚ) (22498810524471,22582653404803), powerIntervalFromScaled (119766738413/82231910400:ℚ) (22697861272748,22783366465366)⟩,⟨powerIntervalFromScaled (353154903167012551/500000000000000000:ℚ) (6021809266221,6026196501055), powerIntervalFromScaled (747774755346597333/1000000000000000000:ℚ) (6544364744906,6548350169668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25764117519149,25876209736893), powerIntervalFromScaled (53105903547/34263296000:ℚ) (25994638846738,26108800792854)⟩,⟨powerIntervalFromScaled (516420252900912551/500000000000000000:ℚ) (10481927312750,10482636775416), powerIntervalFromScaled (1080318188095397333/1000000000000000000:ℚ) (11191082395789,11192893471835)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3671067397343,3687903999442), powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191)⟩ ![
    ⟨⟨powerIntervalFromScaled (101246242197/68526592000:ℚ) (23418178875847,23509766556394), powerIntervalFromScaled (50809020109/34263296000:ℚ) (23606057732071,23699248877802)⟩,⟨powerIntervalFromScaled (786972199751361121/1000000000000000000:ℚ) (7050734167973,7054273010791), powerIntervalFromScaled (828252288449227233/1000000000000000000:ℚ) (7596657968200,7599656957745)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119766738413/82231910400:ℚ) (22697861272748,22783366465366), powerIntervalFromScaled (300624195001/205579776000:ℚ) (22897861393245,22985044958728)⟩,⟨powerIntervalFromScaled (714940439441461121/1000000000000000000:ℚ) (6129445335178,6133754948070), powerIntervalFromScaled (756831896541827233/1000000000000000000:ℚ) (6660312046602,6664200024738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53105903547/34263296000:ℚ) (25994638846738,26108800792854), powerIntervalFromScaled (79983681289/51394944000:ℚ) (26226272048294,26342523236038)⟩,⟨powerIntervalFromScaled (1044618196840461121/1000000000000000000:ℚ) (10656486010171,10657460398354), powerIntervalFromScaled (1092579724272827233/1000000000000000000:ℚ) (11376577945711,11378688024989)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191), powerIntervalFromScaled (83/128:ℚ) (3872497880873,3889309527998)⟩ ![
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (23606057732071,23699248877802), powerIntervalFromScaled (101989838239/68526592000:ℚ) (23794749483220,23889557994705)⟩,⟨powerIntervalFromScaled (397161113522146769/500000000000000000:ℚ) (7146997808895,7150445733271), powerIntervalFromScaled (418004026982087959/500000000000000000:ℚ) (7700646488068,7703536136012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (300624195001/205579776000:ℚ) (22897861393245,22985044958728), powerIntervalFromScaled (201221029313/137053184000:ℚ) (23098811573901,23187689623347)⟩,⟨powerIntervalFromScaled (361751296580846769/500000000000000000:ℚ) (6236817988484,6241047467074), powerIntervalFromScaled (382910608414187959/500000000000000000:ℚ) (6776022238953,6779810082526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (26226272048294,26342523236038), powerIntervalFromScaled (32123402903/20557977600:ℚ) (26459017938557,26577377941562)⟩,⟨powerIntervalFromScaled (528171829333296769/500000000000000000:ℚ) (10831165636599,10832409256272), powerIntervalFromScaled (552395024324937959/500000000000000000:ℚ) (11562245815267,11564659538036)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3872497880873,3889309527998), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (101989838239/68526592000:ℚ) (23794749483220,23889557994705), powerIntervalFromScaled (5118081813/3426329600:ℚ) (23984254663850,24080694481014)⟩,⟨powerIntervalFromScaled (801589770274159881/1000000000000000000:ℚ) (7242583765371,7245939570832), powerIntervalFromScaled (843681734573232663/1000000000000000000:ℚ) (7803970892142,7806749901685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (201221029313/137053184000:ℚ) (23098811573901,23187689623347), powerIntervalFromScaled (151519446469/102789888000:ℚ) (23300712500392,23391301195281)⟩,⟨powerIntervalFromScaled (731995979342259881/1000000000000000000:ℚ) (6343905734900,6348052649891), powerIntervalFromScaled (774742405999932663/1000000000000000000:ℚ) (6891473105153,6895158213175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32123402903/20557977600:ℚ) (26459017938557,26577377941562), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26692877329565,26813365781668)⟩,⟨powerIntervalFromScaled (1068016615807859881/1000000000000000000:ℚ) (11005944758984,11007461824419), powerIntervalFromScaled (1116948864638632663/1000000000000000000:ℚ) (11748063914397,11750785826087)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (85/128:ℚ) (4079788164994,4096524194815)⟩ ![
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (23984254663850,24080694481014), powerIntervalFromScaled (6043143193/4030976000:ℚ) (24174573806922,24272658908951)⟩,⟨powerIntervalFromScaled (161754905891981453/200000000000000000:ℚ) (7337472500722,7340735069167), powerIntervalFromScaled (851273007459060869/1000000000000000000:ℚ) (7906610766732,7909277927973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151519446469/102789888000:ℚ) (23300712500392,23391301195281), powerIntervalFromScaled (608492483813/411159552000:ℚ) (23503564856151,23595880408208)⟩,⟨powerIntervalFromScaled (148084062622821453/200000000000000000:ℚ) (6450687405911,6454749410580), powerIntervalFromScaled (783595157384760869/1000000000000000000:ℚ) (7006642746197,7010222604162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26692877329565,26813365781668), powerIntervalFromScaled (9524489317/6046464000:ℚ) (26927851030661,27050487625749)⟩,⟨powerIntervalFromScaled (215927359206281453/200000000000000000:ℚ) (11180802197456,11182596831527), powerIntervalFromScaled (1129055879138860869/1000000000000000000:ℚ) (11934010403465,11937044954947)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4079788164994,4096524194815), powerIntervalFromScaled (171/256:ℚ) (4132529454958,4149238474172)⟩ ![
    ⟨⟨powerIntervalFromScaled (6043143193/4030976000:ℚ) (24174573806922,24272658908951), powerIntervalFromScaled (205838666583/137053184000:ℚ) (24270038780490,24368951779390)⟩,⟨powerIntervalFromScaled (205465476799574433/250000000000000000:ℚ) (7511311208682,7514398414037), powerIntervalFromScaled (424565773180395807/500000000000000000:ℚ) (7877613868092,7880312822491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (608492483813/411159552000:ℚ) (23503564856151,23595880408208), powerIntervalFromScaled (1219399665563/822319104000:ℚ) (23605348032968,23698533108671)⟩,⟨powerIntervalFromScaled (188690253030299433/250000000000000000:ℚ) (6633744658389,6637655222390), powerIntervalFromScaled (391044839644445807/500000000000000000:ℚ) (6987014937483,6990612925932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (26927851030661,27050487625749), powerIntervalFromScaled (21632152581/13705318400:ℚ) (27045755999683,27169474070189)⟩,⟨powerIntervalFromScaled (274297407393049433/250000000000000000:ℚ) (11446564549738,11448788577258), powerIntervalFromScaled (564591887720345807/500000000000000000:ℚ) (11935979589568,11939017474374)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (171/256:ℚ) (4132529454958,4149238474172), powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707)⟩ ![
    ⟨⟨powerIntervalFromScaled (205838666583/137053184000:ℚ) (24270038780490,24368951779390), powerIntervalFromScaled (51552616151/34263296000:ℚ) (24365707443811,24465451849057)⟩,⟨powerIntervalFromScaled (825422705251373317/1000000000000000000:ℚ) (7558830055091,7561868314820), powerIntervalFromScaled (426416985399770649/500000000000000000:ℚ) (7927768414311,7930412281325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1219399665563/822319104000:ℚ) (23605348032968,23698533108671), powerIntervalFromScaled (814542909/548212736:ℚ) (23707369322379,23801427993441)⟩,⟨powerIntervalFromScaled (758953630499173317/1000000000000000000:ℚ) (6687566389791,6691431040074), powerIntervalFromScaled (393215792618970649/500000000000000000:ℚ) (7043669937882,7047215378731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21632152581/13705318400:ℚ) (27045755999683,27169474070189), powerIntervalFromScaled (81282985163/51394944000:ℚ) (27163939848524,27288744340362)⟩,⟨powerIntervalFromScaled (1102994427170673317/1000000000000000000:ℚ) (11534882887016,11537251588645), powerIntervalFromScaled (567581609965020649/500000000000000000:ℚ) (12028157122973,12031351562884)⟩⟩]))

private theorem secondRRLRLRLChecked : secondRRLRLRL.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707), powerIntervalFromScaled (173/256:ℚ) (4239117375987,4255762470734)⟩ ![
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (24365707443811,24465451849057), powerIntervalFromScaled (1652658101/1096425472:ℚ) (24461579863061,24562159189009)⟩,⟨powerIntervalFromScaled (414481333159448777/500000000000000000:ℚ) (7606164134110,7609153212510), powerIntervalFromScaled (428257794104973523/500000000000000000:ℚ) (7977740238350,7980328766037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (814542909/548212736:ℚ) (23707369322379,23801427993441), powerIntervalFromScaled (1224229061437/822319104000:ℚ) (23809628809189,23904565153565)⟩,⟨powerIntervalFromScaled (381564427087848777/500000000000000000:ℚ) (6741300532717,6745118724062), powerIntervalFromScaled (395378092332773523/500000000000000000:ℚ) (7100241923977,7103734241914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (27163939848524,27288744340362), powerIntervalFromScaled (325781592589/205579776000:ℚ) (27282402677603,27408298544149)⟩,⟨powerIntervalFromScaled (554392953395098777/500000000000000000:ℚ) (11623210357483,11625724722332), powerIntervalFromScaled (570564761861973523/500000000000000000:ℚ) (12120353328881,12123705373452)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (173/256:ℚ) (4239117375987,4255762470734), powerIntervalFromScaled (87/128:ℚ) (4292964821674,4309572952744)⟩ ![
    ⟨⟨powerIntervalFromScaled (1652658101/1096425472:ℚ) (24461579863061,24562159189009), powerIntervalFromScaled (103477030323/68526592000:ℚ) (24557656104318,24659073870200)⟩,⟨powerIntervalFromScaled (104060219249763983/125000000000000000:ℚ) (7653311101451,7656250772904), powerIntervalFromScaled (860176359647321997/1000000000000000000:ℚ) (8027526905616,8030059852537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1224229061437/822319104000:ℚ) (23809628809189,23904565153565), powerIntervalFromScaled (613321879687/411159552000:ℚ) (23912126578066,24007944679946)⟩,⟨powerIntervalFromScaled (95910831076363983/125000000000000000:ℚ) (6794944549228,6798715746616), powerIntervalFromScaled (795063440621921997/1000000000000000000:ℚ) (7156728279601,7160166909877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (325781592589/205579776000:ℚ) (27282402677603,27408298544149), powerIntervalFromScaled (54405207421/34263296000:ℚ) (27401144587179,27528136789255)⟩,⟨powerIntervalFromScaled (139320504431538983/125000000000000000:ℚ) (11711544398170,11714205403990), powerIntervalFromScaled (1147082651552821997/1000000000000000000:ℚ) (12212565573509,12216076260630)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4292964821674,4309572952744), powerIntervalFromScaled (175/256:ℚ) (4347181797381,4363749597423)⟩ ![
    ⟨⟨powerIntervalFromScaled (103477030323/68526592000:ℚ) (24557656104318,24659073870200), powerIntervalFromScaled (207325858667/137053184000:ℚ) (24653936233563,24756195963479)⟩,⟨powerIntervalFromScaled (835979932080005713/1000000000000000000:ℚ) (7700268630247,7703158679162), powerIntervalFromScaled (431908123186272347/500000000000000000:ℚ) (8077125998900,8079603134073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (613321879687/411159552000:ℚ) (23912126578066,24007944679946), powerIntervalFromScaled (409686152437/274106368000:ℚ) (24014862713539,24111566663340)⟩,⟨powerIntervalFromScaled (771426979454805713/1000000000000000000:ℚ) (6848495919764,6852219598340), powerIntervalFromScaled (399676658179322347/500000000000000000:ℚ) (7213126406851,7216510795244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (27401144587179,27528136789255), powerIntervalFromScaled (327080896463/205579776000:ℚ) (27520165677343,27648259183213)⟩,⟨powerIntervalFromScaled (1120328780366105713/1000000000000000000:ℚ) (11799882460615,11802691073816), powerIntervalFromScaled (576511284172972347/500000000000000000:ℚ) (12304791237487,12308461593407)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (175/256:ℚ) (4347181797381,4363749597423), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (207325858667/137053184000:ℚ) (24653936233563,24756195963479), powerIntervalFromScaled (12981103543/8565824000:ℚ) (24750420316680,24853525539591)⟩,⟨powerIntervalFromScaled (839457164547274001/1000000000000000000:ℚ) (7747034410917,7749874631688), powerIntervalFromScaled (867435209850242011/1000000000000000000:ℚ) (8126535118252,8128956221100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (409686152437/274106368000:ℚ) (24014862713539,24111566663340), powerIntervalFromScaled (76967072203/51394944000:ℚ) (24117837300003,24215431194360)⟩,⟨powerIntervalFromScaled (775549812544874001/1000000000000000000:ℚ) (6901952142932,6905627787978), powerIntervalFromScaled (803625775327142011/1000000000000000000:ℚ) (7269433725889,7272763328674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (327080896463/205579776000:ℚ) (27520165677343,27648259183213), powerIntervalFromScaled (819326371/513949440:ℚ) (27639466048024,27768665833382)⟩,⟨powerIntervalFromScaled (1126080108925274001/1000000000000000000:ℚ) (11888222010690,11891179186365), powerIntervalFromScaled (1158949239229342011/1000000000000000000:ℚ) (12397027715716,12400858755057)⟩⟩]))

private theorem secondRRLRLRRChecked : secondRRLRLRR.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split secondRRLRLRL secondRRLRLRR

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLRLChecked secondRRLRLRRChecked

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (177/256:ℚ) (4456725947299,4473202884624)⟩ ![
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (24750420316680,24853525539591), powerIntervalFromScaled (208069454709/137053184000:ℚ) (24847108419456,24951062669183)⟩,⟨powerIntervalFromScaled (52682088473239759/62500000000000000:ℚ) (7793606151033,7796396347982), powerIntervalFromScaled (217758302936755251/250000000000000000:ℚ) (8175751880859,8178116741165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76967072203/51394944000:ℚ) (24117837300003,24215431194360), powerIntervalFromScaled (246777570637/164463820800:ℚ) (24221050421717,24319538363474)⟩,⟨powerIntervalFromScaled (48728444619008509/62500000000000000:ℚ) (6955310735311,6958937842206), powerIntervalFromScaled (201970195294030251/250000000000000000:ℚ) (7325647674744,7328921958664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27639466048024,27768665833382), powerIntervalFromScaled (109460066779/68526592000:ℚ) (27759045798989,27889356846948)⟩,⟨powerIntervalFromScaled (70738624294139759/62500000000000000:ℚ) (11976560528454,11979667210397), powerIntervalFromScaled (291215657380880251/250000000000000000:ℚ) (12489272417205,12493265142985)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (177/256:ℚ) (4456725947299,4473202884624), powerIntervalFromScaled (89/128:ℚ) (4512053921102,4528480277668)⟩ ![
    ⟨⟨powerIntervalFromScaled (208069454709/137053184000:ℚ) (24847108419456,24951062669183), powerIntervalFromScaled (20844125273/13705318400:ℚ) (24944000607581,25048807422794)⟩,⟨powerIntervalFromScaled (211587162378314327/250000000000000000:ℚ) (7839981575197,7842721562529), powerIntervalFromScaled (874610213928439069/1000000000000000000:ℚ) (8224773920911,8227082338765)⟩⟩,
    ⟨⟨powerIntervalFromScaled (246777570637/164463820800:ℚ) (24221050421717,24319538363474), powerIntervalFromScaled (206050425187/137053184000:ℚ) (24324502162802,24423888261006)⟩,⟨powerIntervalFromScaled (195935712434839327/250000000000000000:ℚ) (7008569231254,7012147305444), powerIntervalFromScaled (812118297749639069/1000000000000000000:ℚ) (7381765709126,7384984151355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (109460066779/68526592000:ℚ) (27759045798989,27889356846948), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27878905029843,28010332330927)⟩,⟨powerIntervalFromScaled (284385596866639327/250000000000000000:ℚ) (12064895508007,12068152628731), powerIntervalFromScaled (1170762704741739069/1000000000000000000:ℚ) (12581522764936,12585678168585)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4512053921102,4528480277668), powerIntervalFromScaled (179/256:ℚ) (4567753024149,4584125334459)⟩ ![
    ⟨⟨powerIntervalFromScaled (20844125273/13705318400:ℚ) (24944000607581,25048807422794), powerIntervalFromScaled (208813050751/137053184000:ℚ) (25041096946649,25146759870864)⟩,⟨powerIntervalFromScaled (849762830916493029/1000000000000000000:ℚ) (7886158424914,7888848026663), powerIntervalFromScaled (439083089228824281/500000000000000000:ℚ) (8273598889485,8275850675239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (206050425187/137053184000:ℚ) (24324502162802,24423888261006), powerIntervalFromScaled (1238717249059/822319104000:ℚ) (24428192607247,24528480977138)⟩,⟨powerIntervalFromScaled (787812986438593029/1000000000000000000:ℚ) (7061725182697,7065253739660), powerIntervalFromScaled (408169144542524281/500000000000000000:ℚ) (7437785302232,7440947390345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27878905029843,28010332330927), powerIntervalFromScaled (329679504211/205579776000:ℚ) (27999043840029,28131592392161)⟩,⟨powerIntervalFromScaled (1143253273142693029/1000000000000000000:ℚ) (12153224457335,12156632938097), powerIntervalFromScaled (588324715293674281/500000000000000000:ℚ) (12673776195707,12678095257089)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (179/256:ℚ) (4567753024149,4584125334459), powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939)⟩ ![
    ⟨⟨powerIntervalFromScaled (208813050751/137053184000:ℚ) (25041096946649,25146759870864), powerIntervalFromScaled (52296212193/34263296000:ℚ) (25138397502158,25244920083731)⟩,⟨powerIntervalFromScaled (853155924510184909/1000000000000000000:ℚ) (7932134458473,7934773508455), powerIntervalFromScaled (881701067592841419/1000000000000000000:ℚ) (8322224454423,8324419428637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1238717249059/822319104000:ℚ) (24428192607247,24528480977138), powerIntervalFromScaled (18251940397/12092928000:ℚ) (24532121838907,24633316601909)⟩,⟨powerIntervalFromScaled (791865490569984909/1000000000000000000:ℚ) (7114776158974,7118254724187), powerIntervalFromScaled (820540719410641419/1000000000000000000:ℚ) (7493703944568,7496809176508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (329679504211/205579776000:ℚ) (27999043840029,28131592392161), powerIntervalFromScaled (27527429679/17131648000:ℚ) (28119462328830,28253137137323)⟩,⟨powerIntervalFromScaled (1148950613848184909/1000000000000000000:ℚ) (12241544898171,12245105648993), powerIntervalFromScaled (1182522772952041419/1000000000000000000:ℚ) (12766030159996,12770513847423)⟩⟩]))

private theorem secondRRLRRLLChecked : secondRRLRRLL.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939), powerIntervalFromScaled (181/256:ℚ) (4680266197200,4696519921355)⟩ ![
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (25138397502158,25244920083731), powerIntervalFromScaled (209556646793/137053184000:ℚ) (25235902339512,25343288131631)⟩,⟨powerIntervalFromScaled (171305579040903601/200000000000000000:ℚ) (7977907450829,7980495792588), powerIntervalFromScaled (221303710946361213/250000000000000000:ℚ) (8370648300215,8372786293612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18251940397/12092928000:ℚ) (24532121838907,24633316601909), powerIntervalFromScaled (414515548311/274106368000:ℚ) (24636289941499,24738395225215)⟩,⟨powerIntervalFromScaled (159180065775883601/200000000000000000:ℚ) (7167719746636,7171147855540), powerIntervalFromScaled (206181388285961213/250000000000000000:ℚ) (7549519143765,7552567027811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (28119462328830,28253137137323), powerIntervalFromScaled (66195761617/41115955200:ℚ) (28240160595367,28374966672915)⟩,⟨powerIntervalFromScaled (230926875574343601/200000000000000000:ℚ) (12329854365852,12333568285540), powerIntervalFromScaled (297095674478461213/250000000000000000:ℚ) (12858282121819,12862931392076)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (181/256:ℚ) (4680266197200,4696519921355), powerIntervalFromScaled (91/128:ℚ) (4737081052374,4753270188278)⟩ ![
    ⟨⟨powerIntervalFromScaled (209556646793/137053184000:ℚ) (25235902339512,25343288131631), powerIntervalFromScaled (104964222407/68526592000:ℚ) (25333611524017,25441864084701)⟩,⟨powerIntervalFromScaled (429939354044639109/500000000000000000:ℚ) (8023475193481,8026012680239), powerIntervalFromScaled (2221768674195133/2500000000000000:ℚ) (8418868127888,8420948981301)⟩⟩,
    ⟨⟨powerIntervalFromScaled (414515548311/274106368000:ℚ) (24636289941499,24738395225215), powerIntervalFromScaled (124596134287/82231910400:ℚ) (24740696998612,24843716936813)⟩,⟨powerIntervalFromScaled (399958734143989109/500000000000000000:ℚ) (7220553549263,7223930747227), powerIntervalFromScaled (2072231887223133/2500000000000000:ℚ) (7605228424413,7608218479143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66195761617/41115955200:ℚ) (28240160595367,28374966672915), powerIntervalFromScaled (165814230011/102789888000:ℚ) (28361138738602,28497081105270)⟩,⟨powerIntervalFromScaled (580152266837389109/500000000000000000:ℚ) (12418150409170,12422018385336), powerIntervalFromScaled (2985572929337383/2500000000000000:ℚ) (12950529558593,12955345356956)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4737081052374,4753270188278), powerIntervalFromScaled (183/256:ℚ) (4794268607166,4810389592615)⟩ ![
    ⟨⟨powerIntervalFromScaled (104964222407/68526592000:ℚ) (25333611524017,25441864084701), powerIntervalFromScaled (42060048567/27410636800:ℚ) (25431525120887,25540648012973)⟩,⟨powerIntervalFromScaled (172641665686419813/200000000000000000:ℚ) (8068835494363,8071321988968), powerIntervalFromScaled (446089454051068197/500000000000000000:ℚ) (8466881654888,8468905219208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124596134287/82231910400:ℚ) (24740696998612,24843716936813), powerIntervalFromScaled (1248376040807/822319104000:ℚ) (24845343093697,24949281826317)⟩,⟨powerIntervalFromScaled (160783375178319813/200000000000000000:ℚ) (7273275187305,7276601029592), powerIntervalFromScaled (416521144718268197/500000000000000000:ℚ) (7660829327883,7663761082144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (28361138738602,28497081105270), powerIntervalFromScaled (110759370653/68526592000:ℚ) (28482396857340,28619480540553)⟩,⟨powerIntervalFromScaled (233192209978119813/200000000000000000:ℚ) (12506430590250,12510453499335), powerIntervalFromScaled (600031080430068197/500000000000000000:ℚ) (13042769961007,13047753221262)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (183/256:ℚ) (4794268607166,4810389592615), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (42060048567/27410636800:ℚ) (25431525120887,25540648012973), powerIntervalFromScaled (26334005107/17131648000:ℚ) (25529643195239,25639639986383)⟩,⟨powerIntervalFromScaled (216629180419229767/250000000000000000:ℚ) (8113986177737,8116421552612), powerIntervalFromScaled (447814561038398673/500000000000000000:ℚ) (8514686614979,8516652751110)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1248376040807/822319104000:ℚ) (24845343093697,24949281826317), powerIntervalFromScaled (52116280781/34263296000:ℚ) (24950228310076,25055089983199)⟩,⟨powerIntervalFromScaled (201974629739479767/250000000000000000:ℚ) (7325882297900,7329156349633), powerIntervalFromScaled (418587060879198673/500000000000000000:ℚ) (7716319412158,7719192405031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110759370653/68526592000:ℚ) (28482396857340,28619480540553), powerIntervalFromScaled (41615970487/25697472000:ℚ) (28603935050223,28742165084757)⟩,⟨powerIntervalFromScaled (292900973830554767/250000000000000000:ℚ) (12594692484414,12598871191709), powerIntervalFromScaled (602940815957098673/500000000000000000:ℚ) (13135000832879,13140152477342)⟩⟩]))

private theorem secondRRLRRLRChecked : secondRRLRRLR.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) true)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split secondRRLRRLL secondRRLRRLR

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRRLLChecked secondRRLRRLRChecked

private def secondRRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (185/256:ℚ) (4909763366772,4925737268951)⟩ ![
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (25529643195239,25639639986383), powerIntervalFromScaled (211043838877/137053184000:ℚ) (25627965812096,25738840074765)⟩,⟨powerIntervalFromScaled (869803853441564681/1000000000000000000:ℚ) (8158925084071,8161309221164), powerIntervalFromScaled (899058074806142107/1000000000000000000:ℚ) (8562280758129,8564189336932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52116280781/34263296000:ℚ) (24950228310076,25055089983199), powerIntervalFromScaled (1253205436681/822319104000:ℚ) (25055352730937,25161141496795)⟩,⟨powerIntervalFromScaled (811862364925264681/1000000000000000000:ℚ) (7378372534714,7381594370839), powerIntervalFromScaled (841288217009142107/1000000000000000000:ℚ) (7771696251684,7774510032450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (28603935050223,28742165084757), powerIntervalFromScaled (333577415833/205579776000:ℚ) (28725753415740,28865134843713)⟩,⟨powerIntervalFromScaled (1177233038939964681/1000000000000000000:ℚ) (12682933680038,12687269039704), powerIntervalFromScaled (1211687551700942107/1000000000000000000:ℚ) (13227219691045,13232540630582)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (185/256:ℚ) (4909763366772,4925737268951), powerIntervalFromScaled (93/128:ℚ) (4968071342901,4983966264607)⟩ ![
    ⟨⟨powerIntervalFromScaled (211043838877/137053184000:ℚ) (25627965812096,25738840074765), powerIntervalFromScaled (105707818449/68526592000:ℚ) (25726493036389,25838248347853)⟩,⟨powerIntervalFromScaled (873069689516133217/1000000000000000000:ℚ) (8203650069943,8205982860671), powerIntervalFromScaled (225616432419447083/250000000000000000:ℚ) (8609661850407,8611512752652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1253205436681/822319104000:ℚ) (25055352730937,25161141496795), powerIntervalFromScaled (627810067309/411159552000:ℚ) (25160716439337,25267436456297)⟩,⟨powerIntervalFromScaled (815808381400233217/1000000000000000000:ℚ) (7430743567773,7433912773023), powerIntervalFromScaled (211346135130547083/250000000000000000:ℚ) (7826957437192,7829711565298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (333577415833/205579776000:ℚ) (28725753415740,28865134843713), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28847852052219,28988389923079)⟩,⟨powerIntervalFromScaled (1182848449880533217/1000000000000000000:ℚ) (12771151778435,12775644633529), powerIntervalFromScaled (304369971800097083/250000000000000000:ℚ) (13319424065211,13324915199261)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4968071342901,4983966264607), powerIntervalFromScaled (187/256:ℚ) (5026753561310,5042565845020)⟩ ![
    ⟨⟨powerIntervalFromScaled (105707818449/68526592000:ℚ) (25726493036389,25838248347853), powerIntervalFromScaled (12458084407/8061952000:ℚ) (25825224932953,25937864875283)⟩,⟨powerIntervalFromScaled (43815709793091981/50000000000000000:ℚ) (8248159007936,8250440353138), powerIntervalFromScaled (905852050260697131/1000000000000000000:ℚ) (8656827673880,8658620790194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (627810067309/411159552000:ℚ) (25160716439337,25267436456297), powerIntervalFromScaled (83868988837/54821273600:ℚ) (25266319518203,25373974950762)⟩,⟨powerIntervalFromScaled (40986826807831981/50000000000000000:ℚ) (7482993083309,7486109252171), powerIntervalFromScaled (849463057808597131/1000000000000000000:ℚ) (7882100575556,7884794620578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28847852052219,28988389923079), powerIntervalFromScaled (19698630571/12092928000:ℚ) (28970231057832,29111930428351)⟩,⟨powerIntervalFromScaled (59422504872241981/50000000000000000:ℚ) (12859344393726,12863995576219), powerIntervalFromScaled (1223258605567497131/1000000000000000000:ℚ) (13411611497845,13417273714436)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (187/256:ℚ) (5026753561310,5042565845020), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (12458084407/8061952000:ℚ) (25825224932953,25937864875283), powerIntervalFromScaled (10607961647/6852659200:ℚ) (25924161566531,26037689726589)⟩,⟨powerIntervalFromScaled (439768669304236927/500000000000000000:ℚ) (8292449786531,8294679596411), powerIntervalFromScaled (90921700030353261/100000000000000000:ℚ) (8703776026514,8705511257330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83868988837/54821273600:ℚ) (25266319518203,25373974950762), powerIntervalFromScaled (315112382623/205579776000:ℚ) (25372162050329,25480757069105)⟩,⟨powerIntervalFromScaled (411823398566736927/500000000000000000:ℚ) (7535118783604,7538181520281), powerIntervalFromScaled (85352373455513261/100000000000000000:ℚ) (7937123289633,7939756831247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19698630571/12092928000:ℚ) (28970231057832,29111930428351), powerIntervalFromScaled (83881592911/51394944000:ℚ) (29092890530595,29235756464856)⟩,⟨powerIntervalFromScaled (597018975548186927/500000000000000000:ℚ) (12947509152714,12952319483515), powerIntervalFromScaled (122902367413023261/100000000000000000:ℚ) (13503779544048,13509613719822)⟩⟩]))

private theorem secondRRLRRRLChecked : secondRRLRRRL.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (189/256:ℚ) (5145242249169,5160878189928)⟩ ![
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (25924161566531,26037689726589), powerIntervalFromScaled (212531030961/137053184000:ℚ) (26023303001772,26137722971209)⟩,⟨powerIntervalFromScaled (110342385506638671/125000000000000000:ℚ) (8336520310011,8338698504086), powerIntervalFromScaled (912560543733006491/1000000000000000000:ℚ) (8750504722076,8752181977580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (315112382623/205579776000:ℚ) (25372162050329,25480757069105), powerIntervalFromScaled (1262864228429/822319104000:ℚ) (25478244118381,25587782900104)⟩,⟨powerIntervalFromScaled (103442391554113671/125000000000000000:ℚ) (7587118386832,7590127305206), powerIntervalFromScaled (857566536622506491/1000000000000000000:ℚ) (7992023218118,7994595846057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (29092890530595,29235756464856), powerIntervalFromScaled (112058674527/68526592000:ℚ) (29215830568368,29359868137758)⟩,⟨powerIntervalFromScaled (149951497557438671/125000000000000000:ℚ) (13035643694762,13040613983741), powerIntervalFromScaled (1234775060387906491/1000000000000000000:ℚ) (13595925771439,13601932771669)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (189/256:ℚ) (5145242249169,5160878189928), powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428)⟩ ![
    ⟨⟨powerIntervalFromScaled (212531030961/137053184000:ℚ) (26023303001772,26137722971209), powerIntervalFromScaled (106451414491/68526592000:ℚ) (26122649303232,26237964678482)⟩,⟨powerIntervalFromScaled (221479849664637467/250000000000000000:ℚ) (8380368498362,8382495005413), powerIntervalFromScaled (915882644651661039/1000000000000000000:ℚ) (8797011590034,8798630790116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1262864228429/822319104000:ℚ) (25478244118381,25587782900104), powerIntervalFromScaled (210879821061/137053184000:ℚ) (25584565804895,25695052532400)⟩,⟨powerIntervalFromScaled (207853377579862467/250000000000000000:ℚ) (7638989626921,7641944350519), powerIntervalFromScaled (861591430043461039/1000000000000000000:ℚ) (8046798015394,8049309329420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112058674527/68526592000:ℚ) (29215830568368,29359868137758), powerIntervalFromScaled (168412837759/102789888000:ℚ) (29339051268856,29484265552054)⟩,⟨powerIntervalFromScaled (301293038829537467/250000000000000000:ℚ) (13123745671679,13128876717690), powerIntervalFromScaled (1240512732008861039/1000000000000000000:ℚ) (13688047760028,13694228438642)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428), powerIntervalFromScaled (191/256:ℚ) (5265232462356,5280677147726)⟩ ![
    ⟨⟨powerIntervalFromScaled (106451414491/68526592000:ℚ) (26122649303232,26237964678482), powerIntervalFromScaled (213274627003/137053184000:ℚ) (26222200535374,26338414917647)⟩,⟨powerIntervalFromScaled (444539124525643353/500000000000000000:ℚ) (8423992287176,8426067045191), powerIntervalFromScaled (919183267336528603/1000000000000000000:ℚ) (8843294475467,8844855549666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (210879821061/137053184000:ℚ) (25584565804895,25695052532400), powerIntervalFromScaled (1267693624303/822319104000:ℚ) (25691127192275,25802566054497)⟩,⟨powerIntervalFromScaled (417634949608793353/500000000000000000:ℚ) (7690730253399,7693630415354), powerIntervalFromScaled (865598381021528603/1000000000000000000:ℚ) (8101445351397,8103894961262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (29339051268856,29484265552054), powerIntervalFromScaled (67495065491/41115955200:ℚ) (29462552729609,29608948812579)⟩,⟨powerIntervalFromScaled (605359222806843353/500000000000000000:ℚ) (13211812747599,13217105338500), powerIntervalFromScaled (1246236656829728603/1000000000000000000:ℚ) (13780143102116,13786498301715)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (191/256:ℚ) (5265232462356,5280677147726), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (213274627003/137053184000:ℚ) (26222200535374,26338414917647), powerIntervalFromScaled (3338225391/2141456000:ℚ) (26321956762572,26439073757848)⟩,⟨powerIntervalFromScaled (446107801009960057/500000000000000000:ℚ) (8467389627555,8469412583678), powerIntervalFromScaled (230615594059344059/250000000000000000:ℚ) (8889351238975,8890854126427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1267693624303/822319104000:ℚ) (25691127192275,25802566054497), powerIntervalFromScaled (3969088507/2569747200:ℚ) (25797928362799,25910323554761)⟩,⟨powerIntervalFromScaled (419554133855010057/500000000000000000:ℚ) (7742338031249,7745183274263), powerIntervalFromScaled (217396838982169059/250000000000000000:ℚ) (8155962911466,8158350436876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67495065491/41115955200:ℚ) (29462552729609,29608948812579), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29586335048022,29733918024001)⟩,⟨powerIntervalFromScaled (608125410721710057/500000000000000000:ℚ) (13299842598862,13305297511539), powerIntervalFromScaled (312986700713169059/250000000000000000:ℚ) (13872209402167,13878739954050)⟩⟩]))

private theorem secondRRLRRRRChecked : secondRRLRRRR.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split secondRRLRRRL secondRRLRRRR

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRRLChecked secondRRLRRRRChecked

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601)⟩ ![
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (26321956762572,26439073757848), powerIntervalFromScaled (107195010533/68526592000:ℚ) (26522084459159,26641017517438)⟩,⟨powerIntervalFromScaled (888429554989689831/1000000000000000000:ℚ) (8415027998557,8417113417028), powerIntervalFromScaled (935827560905301391/1000000000000000000:ℚ) (9077848070634,9079109269300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3969088507/2569747200:ℚ) (25797928362799,25910323554761), powerIntervalFromScaled (637468859057/411159552000:ℚ) (26012250381748,26126570842577)⟩,⟨powerIntervalFromScaled (836026715012389831/1000000000000000000:ℚ) (7700897229216,7703786611066), powerIntervalFromScaled (884382893419201391/1000000000000000000:ℚ) (8359175093731,8361326624169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29586335048022,29733918024001), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29834742646648,29984714717408)⟩,⟨powerIntervalFromScaled (1214867383534689831/1000000000000000000:ℚ) (13277812483413,13283226694910), powerIntervalFromScaled (1270197280902301391/1000000000000000000:ℚ) (14167751822589,14174851193545)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5448039711080,5463169144601), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (107195010533/68526592000:ℚ) (26522084459159,26641017517438), powerIntervalFromScaled (53783404277/34263296000:ℚ) (26723032906131,26843796508447)⟩,⟨powerIntervalFromScaled (894512221255775209/1000000000000000000:ℚ) (8499201963510,8501186743636), powerIntervalFromScaled (23557991516647987/25000000000000000:ℚ) (9169857533182,9170998712297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (637468859057/411159552000:ℚ) (26012250381748,26126570842577), powerIntervalFromScaled (106647259499/68526592000:ℚ) (26227532517398,26343795100065)⟩,⟨powerIntervalFromScaled (843528813514675209/1000000000000000000:ℚ) (7801907618356,7804688856512), powerIntervalFromScaled (22307987995692987/25000000000000000:ℚ) (8468828266905,8470849500302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29834742646648,29984714717408), powerIntervalFromScaled (17036179357/10278988800:ℚ) (30084274840838,30236656466383)⟩,⟨powerIntervalFromScaled (1225778040004675209/1000000000000000000:ℚ) (13451866180627,13457603389058), powerIntervalFromScaled (32040141411487987/25000000000000000:ℚ) (14353484511537,14360945912119)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464)⟩ ![
    ⟨⟨powerIntervalFromScaled (53783404277/34263296000:ℚ) (26723032906131,26843796508447), powerIntervalFromScaled (4317544263/2741063680:ℚ) (26924802615171,27047411280521)⟩,⟨powerIntervalFromScaled (1758805112634807/1953125000000000:ℚ) (8582433944568,8584318036922), powerIntervalFromScaled (94872517087988169/100000000000000000:ℚ) (9260925247578,9261946331855)⟩⟩,
    ⟨⟨powerIntervalFromScaled (106647259499/68526592000:ℚ) (26227532517398,26343795100065), powerIntervalFromScaled (642298254931/411159552000:ℚ) (26443775423372,26561997029284)⟩,⟨powerIntervalFromScaled (26592443087366287/31250000000000000:ℚ) (7902345663512,7905017510736), powerIntervalFromScaled (90018374575618169/100000000000000000:ℚ) (8577923341306,8579812920017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (30084274840838,30236656466383), powerIntervalFromScaled (57003815169/34263296000:ℚ) (30334932404264,30489744102455)⟩,⟨powerIntervalFromScaled (38644762848116287/31250000000000000:ℚ) (13625725376698,13631788460277), powerIntervalFromScaled (129295845307328169/100000000000000000:ℚ) (14539063327053,14546889915895)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5697065893628,5711721066464), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (4317544263/2741063680:ℚ) (26924802615171,27047411280521), powerIntervalFromScaled (27077601149/17131648000:ℚ) (27127394096512,27251862381772)⟩,⟨powerIntervalFromScaled (453208643371217077/500000000000000000:ℚ) (8664708367696,8666491792869), powerIntervalFromScaled (238760953604666017/250000000000000000:ℚ) (9351034740615,9351935729651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (642298254931/411159552000:ℚ) (26443775423372,26561997029284), powerIntervalFromScaled (161178238217/102789888000:ℚ) (26660979751275,26781177330153)⟩,⟨powerIntervalFromScaled (429157283781267077/500000000000000000:ℚ) (8002194272174,8004755555420), powerIntervalFromScaled (226993827314191017/250000000000000000:ℚ) (8686442447373,8688199092216)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (30334932404264,30489744102455), powerIntervalFromScaled (42915274361/25697472000:ℚ) (30586716108183,30743978454586)⟩,⟨powerIntervalFromScaled (623715132825867077/500000000000000000:ℚ) (13799372103661,13805763854383), powerIntervalFromScaled (326063855425016017/250000000000000000:ℚ) (14724469615882,14732664461785)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328)⟩ ![
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (27127394096512,27251862381772), powerIntervalFromScaled (108682202617/68526592000:ℚ) (27330807858949,27457150358783)⟩,⟨powerIntervalFromScaled (114029896673778971/125000000000000000:ℚ) (8746009897401,8747692745126), powerIntervalFromScaled (961275316733235531/1000000000000000000:ℚ) (9440169776681,9440950744099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161178238217/102789888000:ℚ) (26660979751275,26781177330153), powerIntervalFromScaled (43141843387/27410636800:ℚ) (26879146150705,27001336700459)⟩,⟨powerIntervalFromScaled (108199717358316471/125000000000000000:ℚ) (8101436584286,8103886204093), powerIntervalFromScaled (915693950900835531/1000000000000000000:ℚ) (8794367946132,8795990455796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (30586716108183,30743978454586), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30839626721453,30999360349192)⟩,⟨powerIntervalFromScaled (157271421819666471/125000000000000000:ℚ) (13972788576427,13979511700448), powerIntervalFromScaled (1315496315774135531/1000000000000000000:ℚ) (14909684906691,14918250988981)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5952151476527,5966269420328), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (108682202617/68526592000:ℚ) (27330807858949,27457150358783), powerIntervalFromScaled (3207470607/2015488000:ℚ) (27535044409845,27663275756621)⟩,⟨powerIntervalFromScaled (229493406220701909/250000000000000000:ℚ) (8826323434258,8827905862529), powerIntervalFromScaled (967419405805626737/1000000000000000000:ℚ) (9528314355327,9528975447912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43141843387/27410636800:ℚ) (26879146150705,27001336700459), powerIntervalFromScaled (324771174371/205579776000:ℚ) (27098275269270,27222475835879)⟩,⟨powerIntervalFromScaled (218201863514601909/250000000000000000:ℚ) (8200055968465,8202392898338), powerIntervalFromScaled (923339413731426737/1000000000000000000:ℚ) (8901682425537,8903169675983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30839626721453,30999360349192), powerIntervalFromScaled (1695690209/1007744000:ℚ) (31093665010550,31255890610161)⟩,⟨powerIntervalFromScaled (317213877783301909/250000000000000000:ℚ) (14145957189648,14153014307667), powerIntervalFromScaled (1326680891159626737/1000000000000000000:ℚ) (15094690907017,15103631115900)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158)⟩ ![
    ⟨⟨powerIntervalFromScaled (3207470607/2015488000:ℚ) (27535044409845,27663275756621), powerIntervalFromScaled (109425798659/68526592000:ℚ) (27740104255146,27870239118843)⟩,⟨powerIntervalFromScaled (461810195401168249/500000000000000000:ℚ) (8905634112535,8907116346718), powerIntervalFromScaled (973475812101490491/1000000000000000000:ℚ) (9615452708934,9615994145763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324771174371/205579776000:ℚ) (27098275269270,27222475835879), powerIntervalFromScaled (651957046679/411159552000:ℚ) (27318367752596,27444595429987)⟩,⟨powerIntervalFromScaled (439971738372418249/500000000000000000:ℚ) (8298036018383,8300259304171), powerIntervalFromScaled (930911443215890491/1000000000000000000:ℚ) (9008368696938,9009719640801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (31093665010550,31255890610161), powerIntervalFromScaled (34722010651/20557977600:ℚ) (31348831739582,31513570058865)⟩,⟨powerIntervalFromScaled (639741225436418249/500000000000000000:ℚ) (14318860514695,14326254162339), powerIntervalFromScaled (1337808906103690491/1000000000000000000:ℚ) (15279469500301,15288786637223)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6213319531320,6226835834158), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (109425798659/68526592000:ℚ) (27740104255146,27870239118843), powerIntervalFromScaled (2744939917/1713164800:ℚ) (27945987899380,28078040987509)⟩,⟨powerIntervalFromScaled (58073701437560683/62500000000000000:ℚ) (8983927297933,8985309629876), powerIntervalFromScaled (24486106713086873/25000000000000000:ℚ) (9701569300469,9701991372036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (651957046679/411159552000:ℚ) (27318367752596,27444595429987), powerIntervalFromScaled (27265489359/17131648000:ℚ) (27539424244347,27667696174274)⟩,⟨powerIntervalFromScaled (55437848296623183/62500000000000000:ℚ) (8395360549289,8397469308556), powerIntervalFromScaled (23460244679999373/25000000000000000:ℚ) (9114409791698,9115623457671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (31348831739582,31513570058865), powerIntervalFromScaled (21782463149/12848736000:ℚ) (31605127670310,31772399514185)⟩,⟨powerIntervalFromScaled (80628248215285683/62500000000000000:ℚ) (14491481296738,14499213924951), powerIntervalFromScaled (33722003029776873/25000000000000000:ℚ) (15464002743030,15473699521046)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496)⟩ ![
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (27945987899380,28078040987509), powerIntervalFromScaled (110169394701/68526592000:ℚ) (28152695845675,28286681903187)⟩,⟨powerIntervalFromScaled (116831234444707947/125000000000000000:ℚ) (9061188585390,9062471372524), powerIntervalFromScaled (492662255183589859/500000000000000000:ℚ) (9786648821355,9786951888688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27265489359/17131648000:ℚ) (27539424244347,27667696174274), powerIntervalFromScaled (656786442553/411159552000:ℚ) (27761445386233,27891778758160)⟩,⟨powerIntervalFromScaled (111749188756795447/125000000000000000:ℚ) (8492013594676,8494007016071), powerIntervalFromScaled (472917097932239859/500000000000000000:ℚ) (9219788957960,9220864450185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (31605127670310,31772399514185), powerIntervalFromScaled (58303119043/34263296000:ℚ) (31862553562160,32032379792521)⟩,⟨powerIntervalFromScaled (162570481581332947/125000000000000000:ℚ) (14663802451927,14671876427365), powerIntervalFromScaled (679947149650289859/500000000000000000:ℚ) (15648272861986,15658351906126)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6480592762369,6493441587496), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (110169394701/68526592000:ℚ) (28152695845675,28286681903187), powerIntervalFromScaled (55270596361/34263296000:ℚ) (28360228595763,28496162404966)⟩,⟨powerIntervalFromScaled (470016052369797933/500000000000000000:ℚ) (9137403797025,9138587461463), powerIntervalFromScaled (991116275277010239/1000000000000000000:ℚ) (9870676189408,9870860683180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (656786442553/411159552000:ℚ) (27761445386233,27891778758160), powerIntervalFromScaled (65920114049/41115955200:ℚ) (27984431818028,28116843869006)⟩,⟨powerIntervalFromScaled (450453529397697933/500000000000000000:ℚ) (8587979403090,8589856745708), powerIntervalFromScaled (953184421681010239/1000000000000000000:ℚ) (9324489657511,9325426154959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (31862553562160,32032379792521), powerIntervalFromScaled (87779504533/51394944000:ℚ) (32121110172240,32293511707812)⟩,⟨powerIntervalFromScaled (655508938194047933/500000000000000000:ℚ) (14835807064677,14844224670101), powerIntervalFromScaled (1370851205561610239/1000000000000000000:ℚ) (15832262251570,15842726099213)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680)⟩ ![
    ⟨⟨powerIntervalFromScaled (55270596361/34263296000:ℚ) (28360228595763,28496162404966), powerIntervalFromScaled (110912990743/68526592000:ℚ) (28568586649989,28706483030463)⟩,⟨powerIntervalFromScaled (5908285431009563/6250000000000000:ℚ) (9212558980131,9213644007756), powerIntervalFromScaled (249204825800978127/250000000000000000:ℚ) (9953636546873,9953702966511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65920114049/41115955200:ℚ) (27984431818028,28116843869006), powerIntervalFromScaled (12972859577/8061952000:ℚ) (28208384177576,28342892192128)⟩,⟨powerIntervalFromScaled (1418353111231297/1562500000000000:ℚ) (8683242435051,8685003027790), powerIntervalFromScaled (240115054842603127/250000000000000000:ℚ) (9428495562798,9429292318642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (32121110172240,32293511707812), powerIntervalFromScaled (176208661003/102789888000:ℚ) (32380798255355,32555796071553)⟩,⟨powerIntervalFromScaled (1032354552038461/781250000000000:ℚ) (15007478385024,15016241819699), powerIntervalFromScaled (345437651828228127/250000000000000000:ℚ) (16015953471229,16026804572475)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6753993519662,6766107623680), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (110912990743/68526592000:ℚ) (28568586649989,28706483030463), powerIntervalFromScaled (27821197191/17131648000:ℚ) (28777770507320,28917644315832)⟩,⟨powerIntervalFromScaled (23763258218703559/25000000000000000:ℚ) (9286640405274,9287627344829), powerIntervalFromScaled (501216668182217961/500000000000000000:ℚ) (10035464171331,10035515258552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12972859577/8061952000:ℚ) (28208384177576,28342892192128), powerIntervalFromScaled (166007634091/102789888000:ℚ) (28433303100812,28569924410814)⟩,⟨powerIntervalFromScaled (22862752037671059/25000000000000000:ℚ) (8777787360105,8779430601023), powerIntervalFromScaled (483830672931317961/500000000000000000:ℚ) (9531790554054,9532446895042)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (32380798255355,32555796071553), powerIntervalFromScaled (2947638549/1713164800:ℚ) (32641618564023,32819233692809)⟩,⟨powerIntervalFromScaled (33293787232118559/25000000000000000:ℚ) (15178799826092,15187911206183), powerIntervalFromScaled (696296137031067961/500000000000000000:ℚ) (16199329242964,16210569961017)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641)⟩ ![
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (28777770507320,28917644315832), powerIntervalFromScaled (56014192403/34263296000:ℚ) (29198617620328,29342491003542)⟩,⟨powerIntervalFromScaled (939670971636190071/1000000000000000000:ℚ) (9132283681188,9133474033309), powerIntervalFromScaled (514621269988517129/500000000000000000:ℚ) (10428781907985,10429411540698)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166007634091/102789888000:ℚ) (28433303100812,28569924410814), powerIntervalFromScaled (111476655373/68526592000:ℚ) (28886043172590,29026943257956)⟩,⟨powerIntervalFromScaled (905224230985390071/1000000000000000000:ℚ) (8648077076094,8649880941242), powerIntervalFromScaled (498843882709217129/500000000000000000:ℚ) (9966288968432,9966337293048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (32641618564023,32819233692809), powerIntervalFromScaled (89078808407/51394944000:ℚ) (33166658856753,33349571932079)⟩,⟨powerIntervalFromScaled (1326055777306490071/1000000000000000000:ℚ) (15084331933669,15093251107495), powerIntervalFromScaled (714975316415367129/500000000000000000:ℚ) (16836192998028,16848809877519)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7175631818493,7186514725641), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (56014192403/34263296000:ℚ) (29198617620328,29342491003542), powerIntervalFromScaled (7048248803/4282912000:ℚ) (29622773899280,29770706728409)⟩,⟨powerIntervalFromScaled (949288781135093181/1000000000000000000:ℚ) (9268951681469,9269962119184), powerIntervalFromScaled (1040191848301262883/1000000000000000000:ℚ) (10590776544152,10591650718943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (111476655373/68526592000:ℚ) (28886043172590,29026943257956), powerIntervalFromScaled (42105583007/25697472000:ℚ) (29342657083044,29487905836624)⟩,⟨powerIntervalFromScaled (918031336361293181/1000000000000000000:ℚ) (8827132881828,8828714292661), powerIntervalFromScaled (1011911759122762883/1000000000000000000:ℚ) (10173980044025,10174232390771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (33166658856753,33349571932079), powerIntervalFromScaled (11216057543/6424368000:ℚ) (33696237025416,33884532850183)⟩,⟨powerIntervalFromScaled (1346092904777593181/1000000000000000000:ℚ) (15417480481990,15427081248909), powerIntervalFromScaled (1451574460478662883/1000000000000000000:ℚ) (17208323058646,17221760208995)⟩⟩])

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (29622773899280,29770706728409), powerIntervalFromScaled (11351557689/6852659200:ℚ) (30050243287150,30202295727903)⟩,⟨powerIntervalFromScaled (958546109372628271/1000000000000000000:ℚ) (9401098632233,9401932358754), powerIntervalFromScaled (262695338538257311/250000000000000000:ℚ) (10748190423555,10749305644647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42105583007/25697472000:ℚ) (29342657083044,29487905836624), powerIntervalFromScaled (339259361993/205579776000:ℚ) (29803149852048,29952817541370)⟩,⟨powerIntervalFromScaled (930534427749028271/1000000000000000000:ℚ) (9003047280687,9004405066515), powerIntervalFromScaled (256458383874932311/250000000000000000:ℚ) (10378505844855,10379060316648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (33696237025416,33884532850183), powerIntervalFromScaled (30126037427/17131648000:ℚ) (34230359009376,34424122833838)⟩,⟨powerIntervalFromScaled (1365892421986228271/1000000000000000000:ℚ) (15748910385857,15759199523843), powerIntervalFromScaled (368241016186632311/250000000000000000:ℚ) (17578921264136,17593186836025)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7759465220946,7768458357841), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (11351557689/6852659200:ℚ) (30050243287150,30202295727903), powerIntervalFromScaled (28564793233/17131648000:ℚ) (30481029705650,30637262216921)⟩,⟨powerIntervalFromScaled (967441144298156541/1000000000000000000:ℚ) (9528626678042,9529287343789), powerIntervalFromScaled (530504544095620263/500000000000000000:ℚ) (10900915846887,10902268108866)⟩⟩,
    ⟨⟨powerIntervalFromScaled (339259361993/205579776000:ℚ) (29803149852048,29952817541370), powerIntervalFromScaled (11389135331/6852659200:ℚ) (30267526470055,30421683735511)⟩,⟨powerIntervalFromScaled (942731800787956541/1000000000000000000:ℚ) (9175708443182,9176841945305), powerIntervalFromScaled (519725620025120263/500000000000000000:ℚ) (10579794609336,10580652092763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (34230359009376,34424122833838), powerIntervalFromScaled (45513882109/25697472000:ℚ) (34769030712835,34968348232415)⟩,⟨powerIntervalFromScaled (1385452716520756541/1000000000000000000:ℚ) (16078497287971,16089480937232), powerIntervalFromScaled (747058844870320263/500000000000000000:ℚ) (17947855887267,17962957347591)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667)⟩ ![
    ⟨⟨powerIntervalFromScaled (28564793233/17131648000:ℚ) (30481029705650,30637262216921), powerIntervalFromScaled (57501384487/34263296000:ℚ) (30915137055481,31075610388054)⟩,⟨powerIntervalFromScaled (975972103253098077/1000000000000000000:ℚ) (9651441368351,9651933055643), powerIntervalFromScaled (1070873113183153797/1000000000000000000:ℚ) (11048848454629,11050433257374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11389135331/6852659200:ℚ) (30267526470055,30421683735511), powerIntervalFromScaled (344088757867/205579776000:ℚ) (30735791898472,30894509751530)⟩,⟨powerIntervalFromScaled (954621779693598077/1000000000000000000:ℚ) (9345007602218,9345916663035), powerIntervalFromScaled (1052763049530753797/1000000000000000000:ℚ) (10777729257813,10778890082887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (34769030712835,34968348232415), powerIntervalFromScaled (18335483231/10278988800:ℚ) (35312258005298,35517215358422)⟩,⟨powerIntervalFromScaled (1404772203971598077/1000000000000000000:ℚ) (16406119179753,16417802849470), powerIntervalFromScaled (1515033610219953797/1000000000000000000:ℚ) (18314997536650,18330941674879)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8368194434974,8375004365667), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (57501384487/34263296000:ℚ) (30915137055481,31075610388054), powerIntervalFromScaled (14468295627/8565824000:ℚ) (31352569216585,31517344411850)⟩,⟨powerIntervalFromScaled (98413723201392663/100000000000000000:ℚ) (9769451617991,9769778825581), powerIntervalFromScaled (540185761473708497/500000000000000000:ℚ) (11191887186515,11193699550304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (344088757867/205579776000:ℚ) (30735791898472,30894509751530), powerIntervalFromScaled (86625863951/51394944000:ℚ) (31207951070040,31371300891474)⟩,⟨powerIntervalFromScaled (96620271631302663/100000000000000000:ℚ) (9510838986730,9511523938733), powerIntervalFromScaled (532883585454908497/500000000000000000:ℚ) (10972195652463,10973659603277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (35312258005298,35517215358422), powerIntervalFromScaled (7693922341/4282912000:ℚ) (35860046722019,36070730487983)⟩,⟨powerIntervalFromScaled (142384932699562663/100000000000000000:ℚ) (16731656340256,16744044915394), powerIntervalFromScaled (767855065280358497/500000000000000000:ℚ) (18680219097141,18697012031762)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236)⟩ ![
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (31352569216585,31517344411850), powerIntervalFromScaled (1172335571/685265920:ℚ) (32237423390024,32410986590949)⟩,⟨powerIntervalFromScaled (238821758908404879/250000000000000000:ℚ) (9354508772657,9355405106601), powerIntervalFromScaled (567177128368148209/500000000000000000:ℚ) (12015673362245,12018846539887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86625863951/51394944000:ℚ) (31207951070040,31371300891474), powerIntervalFromScaled (10333319167/6046464000:ℚ) (32163970232421,32336799601422)⟩,⟨powerIntervalFromScaled (235206305244779879/250000000000000000:ℚ) (9148651701525,9149820659970), powerIntervalFromScaled (563467778891798209/500000000000000000:ℚ) (11901379212810,11904358596300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (35860046722019,36070730487983), powerIntervalFromScaled (46813185983/25697472000:ℚ) (36969331600629,37191729683094)⟩,⟨powerIntervalFromScaled (351508696544254879/250000000000000000:ℚ) (16427602197302,16439332100626), powerIntervalFromScaled (806214282975398209/500000000000000000:ℚ) (20054896748540,20074975193469)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9328324751361,9331286843236), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172335571/685265920:ℚ) (32237423390024,32410986590949), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (484181169501087231/500000000000000000:ℚ) (9541864686006,9542507246454), powerIntervalFromScaled (1152186314853371391/1000000000000000000:ℚ) (12291794060711,12295441854382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10333319167/6046464000:ℚ) (32163970232421,32336799601422), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (480508511620937231/500000000000000000:ℚ) (9436469882218,9437255855684), powerIntervalFromScaled (1152186314853371391/1000000000000000000:ℚ) (12291794060711,12295441854382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (36969331600629,37191729683094), powerIntervalFromScaled (296642737/160609200:ℚ) (38096931362212,38331395316430)⟩,⟨powerIntervalFromScaled (720776580031337231/500000000000000000:ℚ) (17035546846586,17048601695803), powerIntervalFromScaled (1653503677756771391/1000000000000000000:ℚ) (20803363190339,20825288225145)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T19Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T19Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T19Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T19Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T19Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T19Pack4Fast.wy smallRowParametersB8T19Pack4Fast.wz smallRowParametersB8T19Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB8T20Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(2414697937/3212184000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(7337175273129/8000000000000:ℚ),(3610151273129/8000000000000:ℚ),(32907/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (963258959775,973606579121), powerIntervalFromScaled (44982853/535364000:ℚ) (44099255068,45205083425)⟩,⟨powerIntervalFromScaled (2204962753287231/500000000000000000:ℚ) (3663491016,3705348714), powerIntervalFromScaled (624466467073601391/1000000000000000000:ℚ) (5031598366817,5036563251513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (3978399/2141456000:ℚ) (10449804,11128030)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (567331596679101391/1000000000000000000:ℚ) (4374396558936,4379593094321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (2444473/151161600:ℚ) (1194397385,1244690593)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (567331596679101391/1000000000000000000:ℚ) (4374396558936,4379593094321)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/535364000:ℚ) (44099255068,45205083425), powerIntervalFromScaled (18788821/107072800:ℚ) (221229281265,225112911368)⟩,⟨powerIntervalFromScaled (251432128672860057/500000000000000000:ℚ) (3668610281198,3673896502308), powerIntervalFromScaled (885075631874902759/1000000000000000000:ℚ) (8368728121011,8370868381567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/2141456000:ℚ) (10449804,11128030), powerIntervalFromScaled (747574441/3212184000:ℚ) (410591851483,416621603309)⟩,⟨powerIntervalFromScaled (241856694075810057/500000000000000000:ℚ) (3466600167937,3471877656117), powerIntervalFromScaled (880554078552002759/1000000000000000000:ℚ) (8306436774109,8308650238603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2444473/151161600:ℚ) (1194397385,1244690593), powerIntervalFromScaled (559686231/2141456000:ℚ) (529353359349,536504438021)⟩,⟨powerIntervalFromScaled (235862552340210057/500000000000000000:ℚ) (3341989182118,3347252912520), powerIntervalFromScaled (880435683793902759/1000000000000000000:ℚ) (8304807671504,8307023041529)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB8T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (221229281265,225112911368), powerIntervalFromScaled (257351689/1070728000:ℚ) (440612506441,446939091098)⟩,⟨powerIntervalFromScaled (104267781927286771/125000000000000000:ℚ) (7675589454833,7678505634925), powerIntervalFromScaled (460547277134015701/500000000000000000:ℚ) (8870130333551,8871657545834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (410591851483,416621603309), powerIntervalFromScaled (7463809213/25697472000:ℚ) (666996539179,675293981672)⟩,⟨powerIntervalFromScaled (101413345795111771/125000000000000000:ℚ) (7371008060776,7374237255236), powerIntervalFromScaled (451079148623115701/500000000000000000:ℚ) (8605383840893,8607239966107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/2141456000:ℚ) (529353359349,536504438021), powerIntervalFromScaled (663312269/2055797760:ℚ) (839721814559,849274450797)⟩,⟨powerIntervalFromScaled (99238589931049271/125000000000000000:ℚ) (7141571191664,7145024291043), powerIntervalFromScaled (445141073229815701/500000000000000000:ℚ) (8440636869709,8442691797482)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/1070728000:ℚ) (440612506441,446939091098), powerIntervalFromScaled (5106487/16730125:ℚ) (743574466377,752451024180)⟩,⟨powerIntervalFromScaled (173288212878327449/200000000000000000:ℚ) (8112952774069,8115389323004), powerIntervalFromScaled (29750308278150529/31250000000000000:ℚ) (9307733671422,9308692526984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (666996539179,675293981672), powerIntervalFromScaled (1491170483/4282912000:ℚ) (992009982862,1002531809067)⟩,⟨powerIntervalFromScaled (168286597180587449/200000000000000000:ℚ) (7773647147306,7776458831717), powerIntervalFromScaled (29042858175844279/31250000000000000:ℚ) (8986638729362,8988017583934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (663312269/2055797760:ℚ) (839721814559,849274450797), powerIntervalFromScaled (9866571953/25697472000:ℚ) (1229034828126,1240856131803)⟩,⟨powerIntervalFromScaled (163520110725867449/200000000000000000:ℚ) (7454567484402,7457712572093), powerIntervalFromScaled (28503091690281779/31250000000000000:ℚ) (8744048677468,8745733964201)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB8T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (743574466377,752451024180), powerIntervalFromScaled (144618763/428291200:ℚ) (927648028672,937774396092)⟩,⟨powerIntervalFromScaled (180199273524958207/200000000000000000:ℚ) (8589221301017,8591097131336), powerIntervalFromScaled (944549496830557037/1000000000000000000:ℚ) (9201527197472,9202626758900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (992009982862,1002531809067), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1181012753473,1192589188509)⟩,⟨powerIntervalFromScaled (175102977676618207/200000000000000000:ℚ) (8237186881580,8239480940947), powerIntervalFromScaled (919705945182057037/1000000000000000000:ℚ) (8850630712030,8852182540832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9866571953/25697472000:ℚ) (1229034828126,1240856131803), powerIntervalFromScaled (42616624993/102789888000:ℚ) (1454141823464,1467001233567)⟩,⟨powerIntervalFromScaled (169614736775458207/200000000000000000:ℚ) (7863302029968,7866016619946), powerIntervalFromScaled (896003460655657037/1000000000000000000:ℚ) (8519878407195,8521838283204)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/428291200:ℚ) (927648028672,937774396092), powerIntervalFromScaled (396278647/1070728000:ℚ) (1134028869292,1145357055701)⟩,⟨powerIntervalFromScaled (903203383909333409/1000000000000000000:ℚ) (8619929244655,8621767599128), powerIntervalFromScaled (946635245939316351/1000000000000000000:ℚ) (9231181498964,9232241949415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1181012753473,1192589188509), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1388047185101,1400619576316)⟩,⟨powerIntervalFromScaled (877677131847833409/1000000000000000000:ℚ) (8266878674703,8269138279817), powerIntervalFromScaled (921298773459216351/1000000000000000000:ℚ) (8872999231156,8874522816522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42616624993/102789888000:ℚ) (1454141823464,1467001233567), powerIntervalFromScaled (7627827029/17131648000:ℚ) (1699956112710,1713766671096)⟩,⟨powerIntervalFromScaled (846362422369833409/1000000000000000000:ℚ) (7840167681897,7842907466941), powerIntervalFromScaled (893985866460116351/1000000000000000000:ℚ) (8491907683031,8493901231679)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1134028869292,1145357055701), powerIntervalFromScaled (862020773/2141456000:ℚ) (1363109616535,1375570000846)⟩,⟨powerIntervalFromScaled (450405053877170491/500000000000000000:ℚ) (8586631299119,8588510283074), powerIntervalFromScaled (944189638392927123/1000000000000000000:ℚ) (9196413917698,9197520209176)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1388047185101,1400619576316), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1613367934420,1626863354712)⟩,⟨powerIntervalFromScaled (437840386183870491/500000000000000000:ℚ) (8239463600101,8241755022999), powerIntervalFromScaled (918787806812027123/1000000000000000000:ℚ) (8837745115699,8839313177609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7627827029/17131648000:ℚ) (1699956112710,1713766671096), powerIntervalFromScaled (9783459871/20557977600:ℚ) (1966760394162,1981419046073)⟩,⟨powerIntervalFromScaled (420112601615820491/500000000000000000:ℚ) (7757375869005,7760205016369), powerIntervalFromScaled (887596914051127123/1000000000000000000:ℚ) (8403526151870,8405625228435)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1363109616535,1375570000846), powerIntervalFromScaled (232871063/535364000:ℚ) (1615255883624,1628758398196)⟩,⟨powerIntervalFromScaled (55863864213020377/62500000000000000:ℚ) (8489634815055,8491631094103), powerIntervalFromScaled (937219076684585881/1000000000000000000:ℚ) (9097544789556,9098780407349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1613367934420,1626863354712), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1857215368432,1871547255358)⟩,⟨powerIntervalFromScaled (54346433855757877/62500000000000000:ℚ) (8155355266694,8157743486975), powerIntervalFromScaled (912193244896085881/1000000000000000000:ℚ) (8745367580921,8747051227512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9783459871/20557977600:ℚ) (1966760394162,1981419046073), powerIntervalFromScaled (6508454567/12848736000:ℚ) (2254821997337,2270210292397)⟩,⟨powerIntervalFromScaled (51854789874264127/62500000000000000:ℚ) (7615722157658,7618701253666), powerIntervalFromScaled (876853998921885881/1000000000000000000:ℚ) (8255571504298,8257844248276)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB8T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1615255883624,1628758398196), powerIntervalFromScaled (107041121/214145600:ℚ) (2190094578157,2205334416376)⟩,⟨powerIntervalFromScaled (852240551809931759/1000000000000000000:ℚ) (7919722985322,7922375719779), powerIntervalFromScaled (937319944851129659/1000000000000000000:ℚ) (9098973086661,9100206847090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1857215368432,1871547255358), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2401390088138,2417083485569)⟩,⟨powerIntervalFromScaled (831065644890631759/1000000000000000000:ℚ) (7634327768739,7637287383733), powerIntervalFromScaled (913123996370329659/1000000000000000000:ℚ) (8758387167092,8760054607685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6508454567/12848736000:ℚ) (2254821997337,2270210292397), powerIntervalFromScaled (29184155449/51394944000:ℚ) (2895719859858,2912153596476)⟩,⟨powerIntervalFromScaled (781558633799931759/1000000000000000000:ℚ) (6980095515476,6983699876645), powerIntervalFromScaled (873363333479829659/1000000000000000000:ℚ) (8207675232450,8210003384923)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2190094578157,2205334416376), powerIntervalFromScaled (151167271/267682000:ℚ) (2861057220312,2877452463131)⟩,⟨powerIntervalFromScaled (81061337328425459/100000000000000000:ℚ) (7361820361704,7365058721407), powerIntervalFromScaled (896811309119674121/1000000000000000000:ℚ) (8531086043370,8533032390052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2401390088138,2417083485569), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3022265536330,3038823870605)⟩,⟨powerIntervalFromScaled (79447623253685459/100000000000000000:ℚ) (7149019212712,7152465207898), powerIntervalFromScaled (875681758121574121/1000000000000000000:ℚ) (8239477129931,8241768537158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29184155449/51394944000:ℚ) (2895719859858,2912153596476), powerIntervalFromScaled (1077816421/1713164800:ℚ) (3624540703066,3641375992953)⟩,⟨powerIntervalFromScaled (73422102030205459/100000000000000000:ℚ) (6372054488582,6376179268875), powerIntervalFromScaled (826248780949574121/1000000000000000000:ℚ) (7569867493697,7572894323157)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2861057220312,2877452463131), powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030)⟩,⟨powerIntervalFromScaled (10373572684605901/15625000000000000:ℚ) (5501823372939,5506545782609), powerIntervalFromScaled (420792138984512769/500000000000000000:ℚ) (7775686113286,7778495605955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3022265536330,3038823870605), powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030)⟩,⟨powerIntervalFromScaled (10373572684605901/15625000000000000:ℚ) (5501823372939,5506545782609), powerIntervalFromScaled (412731723183612769/500000000000000000:ℚ) (7559374290297,7562411986963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1077816421/1713164800:ℚ) (3624540703066,3641375992953), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5352746157913,5368043474920)⟩,⟨powerIntervalFromScaled (1130404339112847/1953125000000000:ℚ) (4503607723576,4508769284951), powerIntervalFromScaled (382617964846812769/500000000000000000:ℚ) (6768469388450,6772263855201)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T20Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030), powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (115815608081150729/125000000000000000:ℚ) (8946515194214,8947945386663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (115815608081150729/125000000000000000:ℚ) (8946515194214,8947945386663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5352746157913,5368043474920), powerIntervalFromScaled (1595946611/1284873600:ℚ) (16042215185457,16077033513239)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (105158652460075729/125000000000000000:ℚ) (7771440256425,7774254312221)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB8T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948), powerIntervalFromScaled (157715779/107072800:ℚ) (23263081840577,23353351086527)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (960510232185102759/1000000000000000000:ℚ) (9429211739402,9430007527272)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20407623847694,20474509532685)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (672626076800902759/1000000000000000000:ℚ) (5607519732971,5612179516546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (16042215185457,16077033513239), powerIntervalFromScaled (19109803291/12848736000:ℚ) (23758710596344,23853209665055)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1010496090037902759/1000000000000000000:ℚ) (10153253934882,10153475993509)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23263081840577,23353351086527), powerIntervalFromScaled (429021187/267682000:ℚ) (27963650543560,28095868522916)⟩,⟨powerIntervalFromScaled (355735203159993181/1000000000000000000:ℚ) (2214224885499,2219023663168), powerIntervalFromScaled (1081312661453101391/1000000000000000000:ℚ) (11206091382619,11207926488204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20407623847694,20474509532685), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24292727903141,24391837923762)⟩,⟨powerIntervalFromScaled (70189403871693181/1000000000000000000:ℚ) (207509661400,208667547550), powerIntervalFromScaled (710909601537701391/1000000000000000000:ℚ) (6079100521067,6083446780744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19109803291/12848736000:ℚ) (23758710596344,23853209665055), powerIntervalFromScaled (41369943763/25697472000:ℚ) (28236578647070,28371351117638)⟩,⟨powerIntervalFromScaled (405298078736693181/1000000000000000000:ℚ) (2678271571726,2683342836762), powerIntervalFromScaled (1108860920925301391/1000000000000000000:ℚ) (11624355803914,11626872064115)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (27963650543560,28095868522916), powerIntervalFromScaled (1785548227/1070728000:ℚ) (30490285188197,30646607819512)⟩,⟨powerIntervalFromScaled (68898858082182663/100000000000000000:ℚ) (5807608820534,5812142263218), powerIntervalFromScaled (273803140828482311/250000000000000000:ℚ) (11416532671412,11418707727009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24292727903141,24391837923762), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26373273328993,26490855328218)⟩,⟨powerIntervalFromScaled (32189631677992663/100000000000000000:ℚ) (1913804899943,1918354195219), powerIntervalFromScaled (169909328546132311/250000000000000000:ℚ) (5692986547791,5697593598268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41369943763/25697472000:ℚ) (28236578647070,28371351117638), powerIntervalFromScaled (85890224707/51394944000:ℚ) (30633095513650,30790810327109)⟩,⟨powerIntervalFromScaled (71628139117282663/100000000000000000:ℚ) (6146222625094,6150519893480), powerIntervalFromScaled (277408203518407311/250000000000000000:ℚ) (11636144467623,11638680243789)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (30490285188197,30646607819512), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (396824259409737231/500000000000000000:ℚ) (7138157144497,7141613496594), powerIntervalFromScaled (612538883190498209/500000000000000000:ℚ) (13440673647631,13446389987666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26373273328993,26490855328218), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (190973666449537231/500000000000000000:ℚ) (2456190004128,2461146646031), powerIntervalFromScaled (380845187124748209/500000000000000000:ℚ) (6722772368921,6726606649514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85890224707/51394944000:ℚ) (30633095513650,30790810327109), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (403964775682387231/500000000000000000:ℚ) (7326292778880,7329566424367), powerIntervalFromScaled (612538883190498209/500000000000000000:ℚ) (13440673647631,13446389987666)⟩⟩])))

private theorem firstRRChecked : firstRR.check smallRowParametersB8T20Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T20Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T20Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (963258959775,973606579121), powerIntervalFromScaled (221487453/428291200:ℚ) (2359423232668,2375033565409)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (430779913184001391/1000000000000000000:ℚ) (2927404340802,2932572772271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1363814134157,1376277711349)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (487468587992301391/1000000000000000000:ℚ) (3505927170913,3511207654456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (5357254913/12848736000:ℚ) (1472242579383,1485178162650)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (487468587992301391/1000000000000000000:ℚ) (3505927170913,3511207654456)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2359423232668,2375033565409), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3314324630844,3331079680869)⟩,⟨powerIntervalFromScaled (96133790197810057/500000000000000000:ℚ) (902448864111,905571043549), powerIntervalFromScaled (488875785543197333/1000000000000000000:ℚ) (3520700189777,3525981634451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1363814134157,1376277711349), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2091461892492,2106458581406)⟩,⟨powerIntervalFromScaled (157364845170960057/500000000000000000:ℚ) (1851969856980,1856459713958), powerIntervalFromScaled (588436695394297333/1000000000000000000:ℚ) (4613785824458,4618913353621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5357254913/12848736000:ℚ) (1472242579383,1485178162650), powerIntervalFromScaled (772306339/1511616000:ℚ) (2297642105801,2313123922701)⟩,⟨powerIntervalFromScaled (147031578106210057/500000000000000000:ℚ) (1677281796567,1681587357343), powerIntervalFromScaled (577593850871697333/1000000000000000000:ℚ) (4490297461614,4495462874215)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3314324630844,3331079680869), powerIntervalFromScaled (5545143123/8565824000:ℚ) (3858375692398,3875190678098)⟩,⟨powerIntervalFromScaled (167700535860808537/500000000000000000:ℚ) (2032045639462,2036700672151), powerIntervalFromScaled (47639891416893311/100000000000000000:ℚ) (3390399922479,3395669776882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2091461892492,2106458581406), powerIntervalFromScaled (13692872393/25697472000:ℚ) (2519202676286,2535111512005)⟩,⟨powerIntervalFromScaled (234704494165458537/500000000000000000:ℚ) (3318080410102,3323340745416), powerIntervalFromScaled (59868518800413311/100000000000000000:ℚ) (4731468974890,4736555984069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (772306339/1511616000:ℚ) (2297642105801,2313123922701), powerIntervalFromScaled (28673113463/51394944000:ℚ) (2785827741511,2802132803394)⟩,⟨powerIntervalFromScaled (221353429596008537/500000000000000000:ℚ) (3046381265277,3051585185495), powerIntervalFromScaled (57806716667323311/100000000000000000:ℚ) (4495665996588,4500829862648)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (5545143123/8565824000:ℚ) (3858375692398,3875190678098), powerIntervalFromScaled (739617643/1070728000:ℚ) (4447628910713,4464113865602)⟩,⟨powerIntervalFromScaled (359574334332295661/1000000000000000000:ℚ) (2249168678282,2253992508656), powerIntervalFromScaled (494717554292602759/1000000000000000000:ℚ) (3582236520091,3587521014869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/25697472000:ℚ) (2519202676286,2535111512005), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868)⟩,⟨powerIntervalFromScaled (505282468705695661/1000000000000000000:ℚ) (3694373138166,3699659305654), powerIntervalFromScaled (628634855903802759/1000000000000000000:ℚ) (5080666472264,5085608905032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28673113463/51394944000:ℚ) (2785827741511,2802132803394), powerIntervalFromScaled (51813019/85658240:ℚ) (3325498493672,3342258665322)⟩,⟨powerIntervalFromScaled (471759854360295661/1000000000000000000:ℚ) (3342348306443,3347612085964), powerIntervalFromScaled (601972349381302759/1000000000000000000:ℚ) (4769412280749,4774485324693)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4447628910713,4464113865602), powerIntervalFromScaled (12205680309/17131648000:ℚ) (4759382810256,4775545741585)⟩,⟨powerIntervalFromScaled (50160198796199271/125000000000000000:ℚ) (2639643130146,2644696422904), powerIntervalFromScaled (117091484070514257/250000000000000000:ℚ) (3307330851526,3312589579863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3242694058690,3259412163280)⟩,⟨powerIntervalFromScaled (69111868525011771/125000000000000000:ℚ) (4212973996871,4218206506544), powerIntervalFromScaled (153519628239764257/250000000000000000:ℚ) (4909970717054,4914988278932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/85658240:ℚ) (3325498493672,3342258665322), powerIntervalFromScaled (64590320737/102789888000:ℚ) (3614892075461,3631726752942)⟩,⟨powerIntervalFromScaled (64457936154236771/125000000000000000:ℚ) (3805610676072,3810893672929), powerIntervalFromScaled (145144744496539257/250000000000000000:ℚ) (4524189682067,4529345177091)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (12205680309/17131648000:ℚ) (4759382810256,4775545741585), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5082645421504,5098376091723)⟩,⟨powerIntervalFromScaled (200829672212049461/500000000000000000:ℚ) (2643268643284,2648323657199), powerIntervalFromScaled (233639600684465701/500000000000000000:ℚ) (3296142778080,3301399780597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3242694058690,3259412163280), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3506016809074,3522836349372)⟩,⟨powerIntervalFromScaled (279606659329599461/500000000000000000:ℚ) (4283387566010,4288605455691), powerIntervalFromScaled (309474038262765701/500000000000000000:ℚ) (4966869595965,4971863046700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64590320737/102789888000:ℚ) (3614892075461,3631726752942), powerIntervalFromScaled (33502509337/51394944000:ℚ) (3917452127598,3934251586041)⟩,⟨powerIntervalFromScaled (259035897496149461/500000000000000000:ℚ) (3831564705220,3836846285482), powerIntervalFromScaled (290864137424215701/500000000000000000:ℚ) (4537259797205,4542411370110)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5082645421504,5098376091723), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5417482553393,5432666654962)⟩,⟨powerIntervalFromScaled (79683900262687449/200000000000000000:ℚ) (2612225001983,2617265046086), powerIntervalFromScaled (28911808141761151/62500000000000000:ℚ) (3247992882660,3253241833017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3506016809074,3522836349372), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3780547068088,3797376195641)⟩,⟨powerIntervalFromScaled (112389709449107449/200000000000000000:ℚ) (4313983282228,4319194299795), powerIntervalFromScaled (38765736969448651/62500000000000000:ℚ) (4982137924768,4987124745830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33502509337/51394944000:ℚ) (3917452127598,3934251586041), powerIntervalFromScaled (23139905537/34263296000:ℚ) (4233270804996,4249919725996)⟩,⟨powerIntervalFromScaled (103338838842007449/200000000000000000:ℚ) (3816711672251,3821994094209), powerIntervalFromScaled (36194266228673651/62500000000000000:ℚ) (4507481580292,4512642010179)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5417482553393,5432666654962), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5763958457116,5778477691017)⟩,⟨powerIntervalFromScaled (97896639710646751/250000000000000000:ℚ) (2547132439224,2552139366123), powerIntervalFromScaled (14197589381425529/31250000000000000:ℚ) (3163678792721,3168911164537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3780547068088,3797376195641), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4066358390767,4083100802957)⟩,⟨powerIntervalFromScaled (140281061912146751/250000000000000000:ℚ) (4304755625221,4309968748324), powerIntervalFromScaled (9656506386501827/15625000000000000:ℚ) (4955967493858,4960965637192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23139905537/34263296000:ℚ) (4233270804996,4249919725996), powerIntervalFromScaled (17958603637/25697472000:ℚ) (4562437609590,4578815211910)⟩,⟨powerIntervalFromScaled (127888201688321751/250000000000000000:ℚ) (3761438721960,3766723544460), powerIntervalFromScaled (8949125547583077/15625000000000000:ℚ) (4435405345958,4440586040903)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5763958457116,5778477691017), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6122135906197,6135868056819)⟩,⟨powerIntervalFromScaled (76237400310418207/200000000000000000:ℚ) (2449060922371,2454013420175), powerIntervalFromScaled (442511097756657037/1000000000000000000:ℚ) (3044416450028,3049619839107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4066358390767,4083100802957), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4363522342262,4380077380038)⟩,⟨powerIntervalFromScaled (111353213846038207/200000000000000000:ℚ) (4256071242230,4261295002406), powerIntervalFromScaled (612271104391557037/1000000000000000000:ℚ) (4888904404112,4893930653446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17958603637/25697472000:ℚ) (4562437609590,4578815211910), powerIntervalFromScaled (14849822497/20557977600:ℚ) (4905039555190,4921019718188)⟩,⟨powerIntervalFromScaled (100534367083038207/200000000000000000:ℚ) (3666562715313,3671848929565), powerIntervalFromScaled (562663182509257037/1000000000000000000:ℚ) (4321988323954,4327197492001)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6122135906197,6135868056819), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6492076270349,6504895277008)⟩,⟨powerIntervalFromScaled (367249561778633409/1000000000000000000:ℚ) (2319542013481,2324413942181), powerIntervalFromScaled (427186458186816351/1000000000000000000:ℚ) (2891851268119,2897007759388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4363522342262,4380077380038), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4672108614277,4688371354763)⟩,⟨powerIntervalFromScaled (548901954003133409/1000000000000000000:ℚ) (4168664731301,4173905576579), powerIntervalFromScaled (603047814580316351/1000000000000000000:ℚ) (4781846919560,4786915292436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14849822497/20557977600:ℚ) (4905039555190,4921019718188), powerIntervalFromScaled (12777301737/17131648000:ℚ) (5261161316967,5276612697365)⟩,⟨powerIntervalFromScaled (490077819742933409/1000000000000000000:ℚ) (3533334824928,3538617020974), powerIntervalFromScaled (548896093287516351/1000000000000000000:ℚ) (4168599804739,4173840661738)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6492076270349,6504895277008), powerIntervalFromScaled (2887293687/3426329600:ℚ) (6873839583752,6885615609083)⟩,⟨powerIntervalFromScaled (174902773465320491/500000000000000000:ℚ) (2160592582673,2165351363107), powerIntervalFromScaled (408384898287227123/1000000000000000000:ℚ) (2708078613314,2713163198695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4672108614277,4688371354763), powerIntervalFromScaled (37424291353/51394944000:ℚ) (4992185131255,5008046475652)⟩,⟨powerIntervalFromScaled (268781230136870491/500000000000000000:ℚ) (4043639964211,4048900660013), powerIntervalFromScaled (590381663894427123/1000000000000000000:ℚ) (4636048112561,4641168303655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12777301737/17131648000:ℚ) (5261161316967,5276612697365), powerIntervalFromScaled (79078508359/102789888000:ℚ) (5630885367423,5645671509985)⟩,⟨powerIntervalFromScaled (236899978420220491/500000000000000000:ℚ) (3363453218175,3368719787206), powerIntervalFromScaled (531476393625427123/1000000000000000000:ℚ) (3977033042961,3982302058820)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (2887293687/3426329600:ℚ) (6873839583752,6885615609083), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7267484608312,7278084103744)⟩,⟨powerIntervalFromScaled (20555578553345377/62500000000000000:ℚ) (1974753293982,1979358364330), powerIntervalFromScaled (386146079962885881/1000000000000000000:ℚ) (2495675744156,2500654802928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (4992185131255,5008046475652), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5323818147507,5339164904658)⟩,⟨powerIntervalFromScaled (32673823547632877/62500000000000000:ℚ) (3882477130485,3887755200221), powerIntervalFromScaled (574311525212585881/1000000000000000000:ℚ) (4453123586063,4458299454136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79078508359/102789888000:ℚ) (5630885367423,5645671509985), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6014292100486,6028271543084)⟩,⟨powerIntervalFromScaled (28366907057470377/62500000000000000:ℚ) (3159085002022,3164316378631), powerIntervalFromScaled (510441501595785881/1000000000000000000:ℚ) (3749524904412,3754810092142)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7267484608312,7278084103744), powerIntervalFromScaled (814772927/856582400:ℚ) (8962015703256,8966501513318)⟩,⟨powerIntervalFromScaled (176123842115731759/1000000000000000000:ℚ) (794078018861,796971658347), powerIntervalFromScaled (389072306104174121/1000000000000000000:ℚ) (2523311299473,2528305512730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5323818147507,5339164904658), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6767186630561,6779263988814)⟩,⟨powerIntervalFromScaled (394847594566131759/1000000000000000000:ℚ) (2578133561758,2583156555486), powerIntervalFromScaled (583438952184674121/1000000000000000000:ℚ) (4556736025919,4561881654115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6014292100486,6028271543084), powerIntervalFromScaled (7595999837/8565824000:ℚ) (7686287092406,7695528375369)⟩,⟨powerIntervalFromScaled (303221155910631759/1000000000000000000:ℚ) (1754019828248,1758409416590), powerIntervalFromScaled (514391556886774121/1000000000000000000:ℚ) (3791925615032,3797209256606)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (814772927/856582400:ℚ) (8962015703256,8966501513318), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (119004964447569/3906250000000000:ℚ) (61419004214,61869781240), powerIntervalFromScaled (115744214837312769/500000000000000000:ℚ) (1183120454158,1186752114954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6767186630561,6779263988814), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (1073689384941319/3906250000000000:ℚ) (1519965009259,1524082259190), powerIntervalFromScaled (225485668472062769/500000000000000000:ℚ) (3129692464887,3134917246171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7595999837/8565824000:ℚ) (7686287092406,7695528375369), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (4908388979477427/31250000000000000:ℚ) (671927497566,674537781183), powerIntervalFromScaled (179530645379812769/500000000000000000:ℚ) (2244488999574,2249309520394)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15196313775478,15225512285644)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (987153071411/2500000000000:ℚ) (2578263421106,2583286481004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12239023791606,12250372290700)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14046739977331,14068652261360)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (34896903267/125000000000:ℚ) (1554862386085,1559023348297)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15196313775478,15225512285644), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17670613104088,17716821103936)⟩,⟨powerIntervalFromScaled (51805036956358207/200000000000000000:ℚ) (1393903839309,1397853387773), powerIntervalFromScaled (589832148731685881/1000000000000000000:ℚ) (4629754896518,4634877177564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12239023791606,12250372290700), powerIntervalFromScaled (894817157/755808000:ℚ) (14449198035868,14473613514701)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (265511389808185881/1000000000000000000:ℚ) (1445110702704,1449130269719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14046739977331,14068652261360), powerIntervalFromScaled (32446791259/25697472000:ℚ) (16626213391762,16665032454004)⟩,⟨powerIntervalFromScaled (28813560993418207/200000000000000000:ℚ) (592363746241,594772567920), powerIntervalFromScaled (484653283738485881/1000000000000000000:ℚ) (3476430299267,3481708595940)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17670613104088,17716821103936), powerIntervalFromScaled (11493911459/8565824000:ℚ) (18983800755995,19039702323206)⟩,⟨powerIntervalFromScaled (90673495443687449/200000000000000000:ℚ) (3153978913459,3159209172616), powerIntervalFromScaled (5036416780199351/7812500000000000:ℚ) (5270709467982,5275558583266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14449198035868,14473613514701), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15629054792571,15661101827909)⟩,⟨powerIntervalFromScaled (26245194079287449/200000000000000000:ℚ) (516941878172,519145513153), powerIntervalFromScaled (9587540572994279/31250000000000000:ℚ) (1784311130037,1788732546598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32446791259/25697472000:ℚ) (16626213391762,16665032454004), powerIntervalFromScaled (263954041/201548800:ℚ) (18004574186616,18053205909882)⟩,⟨powerIntervalFromScaled (69785501197167449/200000000000000000:ℚ) (2152686135530,2157438858918), powerIntervalFromScaled (533214557161247/976562500000000:ℚ) (4136684430866,4141930872675)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (18983800755995,19039702323206), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19659537383505,19720592567210)⟩,⟨powerIntervalFromScaled (277248514597949461/500000000000000000:ℚ) (4230793255623,4236022224052), powerIntervalFromScaled (329948369557765701/500000000000000000:ℚ) (5453393044216,5458143179152)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15629054792571,15661101827909), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16237819329180,16273966899160)⟩,⟨powerIntervalFromScaled (109511216426749461/500000000000000000:ℚ) (1091340903713,1094817775757), powerIntervalFromScaled (157617086155265701/500000000000000000:ℚ) (1856301693535,1860795809975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263954041/201548800:ℚ) (18004574186616,18053205909882), powerIntervalFromScaled (137031258847/102789888000:ℚ) (18716083537644,18769973847250)⟩,⟨powerIntervalFromScaled (228287186128999461/500000000000000000:ℚ) (3186575108829,3191812298347), powerIntervalFromScaled (282417433559765701/500000000000000000:ℚ) (4346343231731,4351546641990)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19659537383505,19720592567210), powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814)⟩,⟨powerIntervalFromScaled (73676237859824271/125000000000000000:ℚ) (4624921034420,4630044912436), powerIntervalFromScaled (174799763033689257/250000000000000000:ℚ) (5933580084593,5938028889288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16237819329180,16273966899160), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198)⟩,⟨powerIntervalFromScaled (30904762180761771/125000000000000000:ℚ) (1302350732096,1306168283593), powerIntervalFromScaled (86928112243289257/250000000000000000:ℚ) (2141760025515,2146504309812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137031258847/102789888000:ℚ) (18716083537644,18769973847250), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19442542783739,19501931139934)⟩,⟨powerIntervalFromScaled (61883064786561771/125000000000000000:ℚ) (3585901923871,3591186552167), powerIntervalFromScaled (151985485336689257/250000000000000000:ℚ) (4838561695801,4843608176994)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814), powerIntervalFromScaled (1417836293/1007744000:ℚ) (21049480988807,21121470486914)⟩,⟨powerIntervalFromScaled (623103434002304321/1000000000000000000:ℚ) (5015585971379,5020558034508), powerIntervalFromScaled (737322172223802759/1000000000000000000:ℚ) (6411352134305,6415445714768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17493219368479,17538151757389)⟩,⟨powerIntervalFromScaled (274214350115704321/1000000000000000000:ℚ) (1514723556766,1518834142419), powerIntervalFromScaled (378990299271302759/1000000000000000000:ℚ) (2428500675295,2433441054235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19442542783739,19501931139934), powerIntervalFromScaled (47286884907/34263296000:ℚ) (20183999007044,20249128286176)⟩,⟨powerIntervalFromScaled (532549181847304321/1000000000000000000:ℚ) (3988748541774,3994016209541), powerIntervalFromScaled (650087952150002759/1000000000000000000:ℚ) (5335553891469,5340368897511)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (35/64:ℚ) (2666704379162,2682847539836)⟩ ![
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (21049480988807,21121470486914), powerIntervalFromScaled (48578231983/34263296000:ℚ) (21405008009637,21479863656203)⟩,⟨powerIntervalFromScaled (168679016165233529/250000000000000000:ℚ) (5632954087570,5637598372223), powerIntervalFromScaled (738072059103933969/1000000000000000000:ℚ) (6420866065237,6424952040201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17493219368479,17538151757389), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17814987570707,17862239822079)⟩,⟨powerIntervalFromScaled (79772475657033529/250000000000000000:ℚ) (1889514572323,1894040866455), powerIntervalFromScaled (376309675691533969/1000000000000000000:ℚ) (2403485095124,2408410391615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47286884907/34263296000:ℚ) (20183999007044,20249128286176), powerIntervalFromScaled (286136007379/205579776000:ℚ) (20560365516215,20628457392131)⟩,⟨powerIntervalFromScaled (147041966621158529/250000000000000000:ℚ) (4610711435817,4615839966256), powerIntervalFromScaled (652931432696733969/1000000000000000000:ℚ) (5369631052632,5374427679284)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2666704379162,2682847539836), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (21405008009637,21479863656203), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21763760435961,21841535913017)⟩,⟨powerIntervalFromScaled (691106521856195661/1000000000000000000:ℚ) (5833668900376,5838185152615), powerIntervalFromScaled (377871002583990211/500000000000000000:ℚ) (6646325661340,6650225548781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17814987570707,17862239822079), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18139932654785,18189554924292)⟩,⟨powerIntervalFromScaled (332104477963195661/1000000000000000000:ℚ) (2002977101962,2007607079456), powerIntervalFromScaled (195271953147740211/500000000000000000:ℚ) (2537245347691,2542247036751)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286136007379/205579776000:ℚ) (20560365516215,20628457392131), powerIntervalFromScaled (72137676329/51394944000:ℚ) (20940498625784,21011615080749)⟩,⟨powerIntervalFromScaled (606642272513995661/1000000000000000000:ℚ) (4823480199644,4828532595831), powerIntervalFromScaled (336374960970590211/500000000000000000:ℚ) (5609025871939,5613684742324)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (37/64:ℚ) (3011810428243,3028359400294)⟩ ![
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21763760435961,21841535913017), powerIntervalFromScaled (1972873121/1370531840:ℚ) (22125742697403,22206492011072)⟩,⟨powerIntervalFromScaled (353590491192172957/500000000000000000:ℚ) (6032646816576,6037026360065), powerIntervalFromScaled (77310057836053311/100000000000000000:ℚ) (6870179867356,6873884133540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18139932654785,18189554924292), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18468059365742,18520102151954)⟩,⟨powerIntervalFromScaled (172399102133372957/500000000000000000:ℚ) (2115625760048,2120349533101), powerIntervalFromScaled (40446159244873311/100000000000000000:ℚ) (2670212151272,2675279733041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72137676329/51394944000:ℚ) (20940498625784,21011615080749), powerIntervalFromScaled (96988467751/68526592000:ℚ) (21324404037643,21398607469990)⟩,⟨powerIntervalFromScaled (312427400683322957/500000000000000000:ℚ) (5036163307592,5041126132395), powerIntervalFromScaled (69231212425233311/100000000000000000:ℚ) (5848519540958,5853025922250)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3011810428243,3028359400294), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (22125742697403,22206492011072), powerIntervalFromScaled (24846813023/17131648000:ℚ) (22490959196085,22574736674928)⟩,⟨powerIntervalFromScaled (722936731957256299/1000000000000000000:ℚ) (6229703796177,6233938666779), powerIntervalFromScaled (790144817310265133/1000000000000000000:ℚ) (7092235724776,7095735600191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18468059365742,18520102151954), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18799372416582,18853886559073)⟩,⟨powerIntervalFromScaled (357168398791156299/1000000000000000000:ℚ) (2227249708052,2232057915749), powerIntervalFromScaled (418059805724765133/1000000000000000000:ℚ) (2802170571598,2807294137304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96988467751/68526592000:ℚ) (21324404037643,21398607469990), powerIntervalFromScaled (29338010119/20557977600:ℚ) (21712087414689,21789440636486)⟩,⟨powerIntervalFromScaled (642802865981256299/1000000000000000000:ℚ) (5248559199261,5253419704311), powerIntervalFromScaled (711615213466065133/1000000000000000000:ℚ) (6087904121493,6092244015912)⟩⟩])

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145)⟩ ![
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (22490959196085,22574736674928), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22859414307001,22946274600383)⟩,⟨powerIntervalFromScaled (147674224552984699/200000000000000000:ℚ) (6424661569419,6428744504586), powerIntervalFromScaled (80687183419895211/100000000000000000:ℚ) (7312305910099,7315593379526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18799372416582,18853886559073), powerIntervalFromScaled (138426044297/102789888000:ℚ) (19133876488768,19190913166241)⟩,⟨powerIntervalFromScaled (73842488962924699/200000000000000000:ℚ) (2337648640625,2342532444723), powerIntervalFromScaled (43133569078475211/100000000000000000:ℚ) (2932915302557,2938085529125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29338010119/20557977600:ℚ) (21712087414689,21789440636486), powerIntervalFromScaled (295794799127/205579776000:ℚ) (22103554381413,22184120616153)⟩,⟨powerIntervalFromScaled (132096788925064699/200000000000000000:ℚ) (5460473157051,5465219277173), powerIntervalFromScaled (73065643577595211/100000000000000000:ℚ) (6326978223565,6331138363224)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145), powerIntervalFromScaled (79/128:ℚ) (3475469618542,3492282158191)⟩ ![
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22859414307001,22946274600383), powerIntervalFromScaled (20100529231/13705318400:ℚ) (23044857701905,23133279995879)⟩,⟨powerIntervalFromScaled (764430264003059121/1000000000000000000:ℚ) (6758076991952,6761880552142), powerIntervalFromScaled (402247882601117029/500000000000000000:ℚ) (7280916302419,7284234655985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (19133876488768,19190913166241), powerIntervalFromScaled (277967482657/205579776000:ℚ) (19302326612311,19360643854760)⟩,⟨powerIntervalFromScaled (391876482179759121/1000000000000000000:ℚ) (2549883823711,2554892198383), powerIntervalFromScaled (213616075545167029/500000000000000000:ℚ) (2892302488296,2897459135022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (295794799127/205579776000:ℚ) (22103554381413,22184120616153), powerIntervalFromScaled (594004296191/411159552000:ℚ) (22300708458197,22382905036168)⟩,⟨powerIntervalFromScaled (688844271444259121/1000000000000000000:ℚ) (5805834509932,5810369116942), powerIntervalFromScaled (364729134615567029/500000000000000000:ℚ) (6311849317772,6316021221949)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3475469618542,3492282158191), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (20100529231/13705318400:ℚ) (23044857701905,23133279995879), powerIntervalFromScaled (6304652761/4282912000:ℚ) (23231112378385,23321110454863)⟩,⟨powerIntervalFromScaled (386012954860958537/500000000000000000:ℚ) (6856253469753,6859970214740), powerIntervalFromScaled (406247906036468601/500000000000000000:ℚ) (7386771714581,7389985145655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (277967482657/205579776000:ℚ) (19302326612311,19360643854760), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19471576232680,19531186961120)⟩,⟨powerIntervalFromScaled (198886400381258537/500000000000000000:ℚ) (2606042246197,2611079245773), powerIntervalFromScaled (216751731349318601/500000000000000000:ℚ) (2954441543793,2959618639895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (594004296191/411159552000:ℚ) (22300708458197,22382905036168), powerIntervalFromScaled (12425395711/8565824000:ℚ) (22498810524471,22582653404803)⟩,⟨powerIntervalFromScaled (348805492675558537/500000000000000000:ℚ) (5913931603830,5918393864707), powerIntervalFromScaled (369325053533468601/500000000000000000:ℚ) (6428202876412,6432282972467)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (81/128:ℚ) (3671067397343,3687903999442)⟩ ![
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (23231112378385,23321110454863), powerIntervalFromScaled (101246242197/68526592000:ℚ) (23418178875847,23509766556394)⟩,⟨powerIntervalFromScaled (389769995862712551/500000000000000000:ℚ) (6953812676293,6957441153945), powerIntervalFromScaled (820414764449397333/1000000000000000000:ℚ) (7492026040961,7495132987670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19471576232680,19531186961120), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19641625926391,19702543103711)⟩,⟨powerIntervalFromScaled (201793188577462551/500000000000000000:ℚ) (2661787763998,2666851458348), powerIntervalFromScaled (439692419181097333/1000000000000000000:ℚ) (3016170226210,3021365777736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12425395711/8565824000:ℚ) (22498810524471,22582653404803), powerIntervalFromScaled (119766738413/82231910400:ℚ) (22697861272748,22783366465366)⟩,⟨powerIntervalFromScaled (353154903167012551/500000000000000000:ℚ) (6021809266221,6026196501055), powerIntervalFromScaled (747774755346597333/1000000000000000000:ℚ) (6544364744906,6548350169668)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3671067397343,3687903999442), powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191)⟩ ![
    ⟨⟨powerIntervalFromScaled (101246242197/68526592000:ℚ) (23418178875847,23509766556394), powerIntervalFromScaled (50809020109/34263296000:ℚ) (23606057732071,23699248877802)⟩,⟨powerIntervalFromScaled (786972199751361121/1000000000000000000:ℚ) (7050734167973,7054273010791), powerIntervalFromScaled (828252288449227233/1000000000000000000:ℚ) (7596657968200,7599656957745)⟩⟩,
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19641625926391,19702543103711), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19812476268072,19874712898928)⟩,⟨powerIntervalFromScaled (409316904805761121/1000000000000000000:ℚ) (2717098650786,2722187173965), powerIntervalFromScaled (445798690561827233/1000000000000000000:ℚ) (3077466107097,3082678188921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119766738413/82231910400:ℚ) (22697861272748,22783366465366), powerIntervalFromScaled (300624195001/205579776000:ℚ) (22897861393245,22985044958728)⟩,⟨powerIntervalFromScaled (714940439441461121/1000000000000000000:ℚ) (6129445335178,6133754948070), powerIntervalFromScaled (756831896541827233/1000000000000000000:ℚ) (6660312046602,6664200024738)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191), powerIntervalFromScaled (83/128:ℚ) (3872497880873,3889309527998)⟩ ![
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (23606057732071,23699248877802), powerIntervalFromScaled (101989838239/68526592000:ℚ) (23794749483220,23889557994705)⟩,⟨powerIntervalFromScaled (397161113522146769/500000000000000000:ℚ) (7146997808895,7150445733271), powerIntervalFromScaled (418004026982087959/500000000000000000:ℚ) (7700646488068,7703536136012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19812476268072,19874712898928), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19984127830482,20047696961177)⟩,⟨powerIntervalFromScaled (207482040322196769/500000000000000000:ℚ) (2771953668846,2777065218499), powerIntervalFromScaled (225910975305687959/500000000000000000:ℚ) (3138307230846,3143533986083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (300624195001/205579776000:ℚ) (22897861393245,22985044958728), powerIntervalFromScaled (201221029313/137053184000:ℚ) (23098811573901,23187689623347)⟩,⟨powerIntervalFromScaled (361751296580846769/500000000000000000:ℚ) (6236817988484,6241047467074), powerIntervalFromScaled (382910608414187959/500000000000000000:ℚ) (6776022238953,6779810082526)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3872497880873,3889309527998), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (101989838239/68526592000:ℚ) (23794749483220,23889557994705), powerIntervalFromScaled (5118081813/3426329600:ℚ) (23984254663850,24080694481014)⟩,⟨powerIntervalFromScaled (801589770274159881/1000000000000000000:ℚ) (7242583765371,7245939570832), powerIntervalFromScaled (843681734573232663/1000000000000000000:ℚ) (7803970892142,7806749901685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19984127830482,20047696961177), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20156581184517,20221495902899)⟩,⟨powerIntervalFromScaled (420527605000359881/1000000000000000000:ℚ) (2826332054175,2831464890925), powerIntervalFromScaled (457761876761732663/1000000000000000000:ℚ) (3198672100860,3203911740249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (201221029313/137053184000:ℚ) (23098811573901,23187689623347), powerIntervalFromScaled (151519446469/102789888000:ℚ) (23300712500392,23391301195281)⟩,⟨powerIntervalFromScaled (731995979342259881/1000000000000000000:ℚ) (6343905734900,6348052649891), powerIntervalFromScaled (774742405999932663/1000000000000000000:ℚ) (6891473105153,6895158213175)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (85/128:ℚ) (4079788164994,4096524194815)⟩ ![
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (23984254663850,24080694481014), powerIntervalFromScaled (6043143193/4030976000:ℚ) (24174573806922,24272658908951)⟩,⟨powerIntervalFromScaled (161754905891981453/200000000000000000:ℚ) (7337472500722,7340735069167), powerIntervalFromScaled (851273007459060869/1000000000000000000:ℚ) (7906610766732,7909277927973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20156581184517,20221495902899), powerIntervalFromScaled (56931969407/41115955200:ℚ) (20329836899229,20396110334576)⟩,⟨powerIntervalFromScaled (85201436305321453/200000000000000000:ℚ) (2880213502556,2885365949359), powerIntervalFromScaled (463618150021560869/1000000000000000000:ℚ) (3258539666564,3263790467828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151519446469/102789888000:ℚ) (23300712500392,23391301195281), powerIntervalFromScaled (608492483813/411159552000:ℚ) (23503564856151,23595880408208)⟩,⟨powerIntervalFromScaled (148084062622821453/200000000000000000:ℚ) (6450687405911,6454749410580), powerIntervalFromScaled (783595157384760869/1000000000000000000:ℚ) (7006642746197,7010222604162)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4079788164994,4096524194815), powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707)⟩ ![
    ⟨⟨powerIntervalFromScaled (6043143193/4030976000:ℚ) (24174573806922,24272658908951), powerIntervalFromScaled (51552616151/34263296000:ℚ) (24365707443811,24465451849057)⟩,⟨powerIntervalFromScaled (815876207894573317/1000000000000000000:ℚ) (7431644770277,7434813065209), powerIntervalFromScaled (429390776663745807/500000000000000000:ℚ) (8008545988028,8011100177225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (20329836899229,20396110334576), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20503895541838,20571540864748)⟩,⟨powerIntervalFromScaled (431402517125273317/1000000000000000000:ℚ) (2933578156530,2938748598008), powerIntervalFromScaled (234695227448295807/500000000000000000:ℚ) (3317889311240,3323149618422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (608492483813/411159552000:ℚ) (23503564856151,23595880408208), powerIntervalFromScaled (814542909/548212736:ℚ) (23707369322379,23801427993441)⟩,⟨powerIntervalFromScaled (748775312817473317/1000000000000000000:ℚ) (6557142147859,6561116977553), powerIntervalFromScaled (396189583882945807/500000000000000000:ℚ) (7121509573319,7124981752734)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707), powerIntervalFromScaled (87/128:ℚ) (4292964821674,4309572952744)⟩ ![
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (24365707443811,24465451849057), powerIntervalFromScaled (103477030323/68526592000:ℚ) (24557656104318,24659073870200)⟩,⟨powerIntervalFromScaled (102861814009138983/125000000000000000:ℚ) (7525081616618,7528154682356), powerIntervalFromScaled (433103528164523523/500000000000000000:ℚ) (8109756717455,8112196896265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20503895541838,20571540864748), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20678757677743,20747788100027)⟩,⟨powerIntervalFromScaled (54589165234476483/125000000000000000:ℚ) (2986406593172,2991593474924), powerIntervalFromScaled (237539239655873523/500000000000000000:ℚ) (3376700840600,3381969063386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (814542909/548212736:ℚ) (23707369322379,23801427993441), powerIntervalFromScaled (613321879687/411159552000:ℚ) (23912126578066,24007944679946)⟩,⟨powerIntervalFromScaled (94632587491238983/125000000000000000:ℚ) (6663249414460,6667134886092), powerIntervalFromScaled (400547068651823523/500000000000000000:ℚ) (7236052300804,7239414458700)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4292964821674,4309572952744), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (103477030323/68526592000:ℚ) (24557656104318,24659073870200), powerIntervalFromScaled (12981103543/8565824000:ℚ) (24750420316680,24853525539591)⟩,⟨powerIntervalFromScaled (829829151622774001/1000000000000000000:ℚ) (7617764365016,7620741325913), powerIntervalFromScaled (436774601991872347/500000000000000000:ℚ) (8210223397231,8212548611952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20678757677743,20747788100027), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20854423870536,20924852645111)⟩,⟨powerIntervalFromScaled (441939308965274001/1000000000000000000:ℚ) (3038679812641,3043881640535), powerIntervalFromScaled (240340957267872347/500000000000000000:ℚ) (3434954472057,3440229085064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (613321879687/411159552000:ℚ) (23912126578066,24007944679946), powerIntervalFromScaled (76967072203/51394944000:ℚ) (24117837300003,24215431194360)⟩,⟨powerIntervalFromScaled (765276198997574001/1000000000000000000:ℚ) (6768988959695,6772782971215), powerIntervalFromScaled (404869884730322347/500000000000000000:ℚ) (7350249939123,7353499817564)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (89/128:ℚ) (4512053921102,4528480277668)⟩ ![
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (24750420316680,24853525539591), powerIntervalFromScaled (20844125273/13705318400:ℚ) (24944000607581,25048807422794)⟩,⟨powerIntervalFromScaled (209169959808914327/250000000000000000:ℚ) (7709674619080,7712554678725), powerIntervalFromScaled (220201921777030251/250000000000000000:ℚ) (8309926746124,8312136126921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20854423870536,20924852645111), powerIntervalFromScaled (289121423287/205579776000:ℚ) (21030894682018,21102735102796)⟩,⟨powerIntervalFromScaled (111770048655314327/250000000000000000:ℚ) (3090379227432,3095594566870), powerIntervalFromScaled (121550113777080251/250000000000000000:ℚ) (3492630824621,3497910366681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76967072203/51394944000:ℚ) (24117837300003,24215431194360), powerIntervalFromScaled (206050425187/137053184000:ℚ) (24324502162802,24423888261006)⟩,⟨powerIntervalFromScaled (193355384391989327/250000000000000000:ℚ) (6874340831016,6878041360891), powerIntervalFromScaled (204578942732330251/250000000000000000:ℚ) (7464081788403,7467217213984)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4512053921102,4528480277668), powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939)⟩ ![
    ⟨⟨powerIntervalFromScaled (20844125273/13705318400:ℚ) (24944000607581,25048807422794), powerIntervalFromScaled (52296212193/34263296000:ℚ) (25138397502158,25244920083731)⟩,⟨powerIntervalFromScaled (843446290603384909/1000000000000000000:ℚ) (7800794256588,7803576697000), powerIntervalFromScaled (443991099872174281/500000000000000000:ℚ) (8408847755377,8410940515504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (21030894682018,21102735102796), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21208170672205,21281436073989)⟩,⟨powerIntervalFromScaled (452135698047084909/1000000000000000000:ℚ) (3141486652277,3146714127449), powerIntervalFromScaled (245816899385074281/500000000000000000:ℚ) (3549710909414,3554993982828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (206050425187/137053184000:ℚ) (24324502162802,24423888261006), powerIntervalFromScaled (18251940397/12092928000:ℚ) (24532121838907,24633316601909)⟩,⟨powerIntervalFromScaled (781496446125484909/1000000000000000000:ℚ) (6979285362899,6982890469569), powerIntervalFromScaled (413410925781074281/500000000000000000:ℚ) (7577527432199,7580546315528)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939), powerIntervalFromScaled (91/128:ℚ) (4737081052374,4753270188278)⟩ ![
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (25138397502158,25244920083731), powerIntervalFromScaled (104964222407/68526592000:ℚ) (25333611524017,25441864084701)⟩,⟨powerIntervalFromScaled (425064112176939109/500000000000000000:ℚ) (7891105425498,7893789606318), powerIntervalFromScaled (223768109773111213/250000000000000000:ℚ) (8506967684825,8508943119837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21208170672205,21281436073989), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21386252399346,21460956157725)⟩,⟨powerIntervalFromScaled (228552770679289109/500000000000000000:ℚ) (3191984294655,3197222587773), powerIntervalFromScaled (124245411598711213/250000000000000000:ℚ) (3606176120727,3611461390511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18251940397/12092928000:ℚ) (24532121838907,24633316601909), powerIntervalFromScaled (124596134287/82231910400:ℚ) (24740696998612,24843716936813)⟩,⟨powerIntervalFromScaled (394750329014389109/500000000000000000:ℚ) (7083803170673,7087310992005), powerIntervalFromScaled (208814431075911213/250000000000000000:ℚ) (7690566731538,7693467066718)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4737081052374,4753270188278), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (104964222407/68526592000:ℚ) (25333611524017,25441864084701), powerIntervalFromScaled (26334005107/17131648000:ℚ) (25529643195239,25639639986383)⟩,⟨powerIntervalFromScaled (214181340497479767/250000000000000000:ℚ) (7980590540131,7983175897802), powerIntervalFromScaled (451039052721568197/500000000000000000:ℚ) (8604268059154,8606125546111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21386252399346,21460956157725), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21565140419934,21641295951173)⟩,⟨powerIntervalFromScaled (115497362380704767/250000000000000000:ℚ) (3241854745864,3247102596378), powerIntervalFromScaled (251121850961068197/500000000000000000:ℚ) (3662008227585,3667294420693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124596134287/82231910400:ℚ) (24740696998612,24843716936813), powerIntervalFromScaled (52116280781/34263296000:ℚ) (24950228310076,25055089983199)⟩,⟨powerIntervalFromScaled (199358477362354767/250000000000000000:ℚ) (7187875144632,7191283897372), powerIntervalFromScaled (421811552562368197/500000000000000000:ℚ) (7803179819242,7805959683342)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (25529643195239,25639639986383), powerIntervalFromScaled (10607961647/6852659200:ℚ) (25924161566531,26037689726589)⟩,⟨powerIntervalFromScaled (424989582418536927/500000000000000000:ℚ) (7889087215841,7891773608755), powerIntervalFromScaled (928943039988542107/1000000000000000000:ℚ) (8980596404782,8981983006939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21565140419934,21641295951173), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21925337558712,22004437046664)⟩,⟨powerIntervalFromScaled (226764443653286927/500000000000000000:ℚ) (3155617031463,3160847650410), powerIntervalFromScaled (525617771996042107/1000000000000000000:ℚ) (3913244939465,3918520422179)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52116280781/34263296000:ℚ) (24950228310076,25055089983199), powerIntervalFromScaled (315112382623/205579776000:ℚ) (25372162050329,25480757069105)⟩,⟨powerIntervalFromScaled (396018838160386927/500000000000000000:ℚ) (7117032991420,7120509417330), powerIntervalFromScaled (873249774240142107/1000000000000000000:ℚ) (8206118530895,8208448477515)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (25924161566531,26037689726589), powerIntervalFromScaled (3338225391/2141456000:ℚ) (26321956762572,26439073757848)⟩,⟨powerIntervalFromScaled (431205852567810057/500000000000000000:ℚ) (8057975567058,8060474303316), powerIntervalFromScaled (942695622396906491/1000000000000000000:ℚ) (9175194792936,9176328969234)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21925337558712,22004437046664), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22288766505808,22370864101080)⟩,⟨powerIntervalFromScaled (231264652176860057/500000000000000000:ℚ) (3247382204101,3252631045782), powerIntervalFromScaled (535874656720106491/1000000000000000000:ℚ) (4025133517753,4030396684398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (315112382623/205579776000:ℚ) (25372162050329,25480757069105), powerIntervalFromScaled (3969088507/2569747200:ℚ) (25797928362799,25910323554761)⟩,⟨powerIntervalFromScaled (403605876757710057/500000000000000000:ℚ) (7316799963465,7320082995370), powerIntervalFromScaled (889820602088206491/1000000000000000000:ℚ) (8434254528915,8436317066135)⟩⟩])

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (26321956762572,26439073757848), powerIntervalFromScaled (53783404277/34263296000:ℚ) (26723032906131,26843796508447)⟩,⟨powerIntervalFromScaled (874499451597075209/1000000000000000000:ℚ) (8223254564986,8225564738485), powerIntervalFromScaled (956105460006201391/1000000000000000000:ℚ) (9366201655537,9367082307804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22288766505808,22370864101080), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22655431651160,22740581826065)⟩,⟨powerIntervalFromScaled (471180425920675209/1000000000000000000:ℚ) (3336361726693,3341624680155), powerIntervalFromScaled (545783991768001391/1000000000000000000:ℚ) (4134168082829,4139414949969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3969088507/2569747200:ℚ) (25797928362799,25910323554761), powerIntervalFromScaled (106647259499/68526592000:ℚ) (26227532517398,26343795100065)⟩,⟨powerIntervalFromScaled (822096611619775209/1000000000000000000:ℚ) (7514440436954,7517524432358), powerIntervalFromScaled (906105319168001391/1000000000000000000:ℚ) (8660358544883,8662147320444)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (53783404277/34263296000:ℚ) (26723032906131,26843796508447), powerIntervalFromScaled (27077601149/17131648000:ℚ) (27127394096512,27251862381772)⟩,⟨powerIntervalFromScaled (443120157919217077/500000000000000000:ℚ) (8384797119988,8386918388379), powerIntervalFromScaled (96917028100498169/100000000000000000:ℚ) (9553479954753,9554106607591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22655431651160,22740581826065), powerIntervalFromScaled (15069537899/10278988800:ℚ) (23025337357741,23113594904672)⟩,⟨powerIntervalFromScaled (239740095170667077/500000000000000000:ℚ) (3422434901727,3427708261899), powerIntervalFromScaled (55534353329498169/100000000000000000:ℚ) (4240218101728,4245445153552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (106647259499/68526592000:ℚ) (26227532517398,26343795100065), powerIntervalFromScaled (161178238217/102789888000:ℚ) (26660979751275,26781177330153)⟩,⟨powerIntervalFromScaled (418345138482567077/500000000000000000:ℚ) (7709814918105,7712694828625), powerIntervalFromScaled (92210177584308169/100000000000000000:ℚ) (8884282740903,8885792048536)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (27127394096512,27251862381772), powerIntervalFromScaled (3207470607/2015488000:ℚ) (27535044409845,27663275756621)⟩,⟨powerIntervalFromScaled (224408062159776909/250000000000000000:ℚ) (8542480042771,8544412613510), powerIntervalFromScaled (981887856517035531/1000000000000000000:ℚ) (9736896498966,9737269286277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (23025337357741,23113594904672), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23398487961930,23489907991756)⟩,⟨powerIntervalFromScaled (121856643690501909/250000000000000000:ℚ) (3505486408684,3510766862180), powerIntervalFromScaled (564551080030535531/1000000000000000000:ℚ) (4343158185591,4348362359992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161178238217/102789888000:ℚ) (26660979751275,26781177330153), powerIntervalFromScaled (324771174371/205579776000:ℚ) (27098275269270,27222475835879)⟩,⟨powerIntervalFromScaled (212747703528851909/250000000000000000:ℚ) (7902787752934,7905459114596), powerIntervalFromScaled (937807864442835531/1000000000000000000:ℚ) (9105883042130,9107107812288)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (3207470607/2015488000:ℚ) (27535044409845,27663275756621), powerIntervalFromScaled (2744939917/1713164800:ℚ) (27945987899380,28078040987509)⟩,⟨powerIntervalFromScaled (56792077404429433/62500000000000000:ℚ) (8696183961398,8697928577604), powerIntervalFromScaled (994255998968090491/1000000000000000000:ℚ) (9916321861534,9916441512838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23398487961930,23489907991756), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23774887773863,23869525714345)⟩,⟨powerIntervalFromScaled (30938599604960683/62500000000000000:ℚ) (3585406133039,3590690743590), powerIntervalFromScaled (573404471651690491/1000000000000000000:ℚ) (4442867931547,4448046605867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324771174371/205579776000:ℚ) (27098275269270,27222475835879), powerIntervalFromScaled (27265489359/17131648000:ℚ) (27539424244347,27667696174274)⟩,⟨powerIntervalFromScaled (54062270275835683/62500000000000000:ℚ) (8093226999572,8095685922922), powerIntervalFromScaled (953221517644590491/1000000000000000000:ℚ) (9325019015285,9325954805688)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (27945987899380,28078040987509), powerIntervalFromScaled (27821197191/17131648000:ℚ) (28777770507320,28917644315832)⟩,⟨powerIntervalFromScaled (22206761342181059/25000000000000000:ℚ) (8412829839624,8414917870086), powerIntervalFromScaled (524210375815839859/500000000000000000:ℚ) (10713036845969,10714097947063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23774887773863,23869525714345), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24537452132401,24638693437239)⟩,⟨powerIntervalFromScaled (11779011028388559/25000000000000000:ℚ) (3336155306693,3341418231397), powerIntervalFromScaled (310262831886189859/500000000000000000:ℚ) (4985347225162,4990332644162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27265489359/17131648000:ℚ) (27539424244347,27667696174274), powerIntervalFromScaled (166007634091/102789888000:ℚ) (28433303100812,28569924410814)⟩,⟨powerIntervalFromScaled (21190352204598559/25000000000000000:ℚ) (7857086703327,7859808071872), powerIntervalFromScaled (506824380564939859/500000000000000000:ℚ) (10199428723055,10199718342402)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (28777770507320,28917644315832), powerIntervalFromScaled (7048248803/4282912000:ℚ) (29622773899280,29770706728409)⟩,⟨powerIntervalFromScaled (907204069834293181/1000000000000000000:ℚ) (8675681682913,8677451596730), powerIntervalFromScaled (536032056231867129/500000000000000000:ℚ) (11066752340880,11068365481690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24537452132401,24638693437239), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25313064402768,25421134546922)⟩,⟨powerIntervalFromScaled (483172232342393181/1000000000000000000:ℚ) (3460944327838,3466221332713), powerIntervalFromScaled (318553447157517129/500000000000000000:ℚ) (5180854973407,5185749458090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166007634091/102789888000:ℚ) (28433303100812,28569924410814), powerIntervalFromScaled (42105583007/25697472000:ℚ) (29342657083044,29487905836624)⟩,⟨powerIntervalFromScaled (872757329183493181/1000000000000000000:ℚ) (8199369031990,8201706752715), powerIntervalFromScaled (521892011642617129/500000000000000000:ℚ) (10644092902557,10645048345275)⟩⟩])

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (29622773899280,29770706728409), powerIntervalFromScaled (28564793233/17131648000:ℚ) (30481029705650,30637262216921)⟩,⟨powerIntervalFromScaled (924694205511156541/1000000000000000000:ℚ) (8920741420338,8922204454160), powerIntervalFromScaled (273569500763707311/250000000000000000:ℚ) (11402345198232,11404497158373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25313064402768,25421134546922), powerIntervalFromScaled (4694662691/3023232000:ℚ) (26101758156196,26216885094616)⟩,⟨powerIntervalFromScaled (493723255859956541/1000000000000000000:ℚ) (3571739065572,3577023148147), powerIntervalFromScaled (163060072706082311/250000000000000000:ℚ) (5361341917294,5366143043302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42105583007/25697472000:ℚ) (29342657083044,29487905836624), powerIntervalFromScaled (11389135331/6852659200:ℚ) (30267526470055,30421683735511)⟩,⟨powerIntervalFromScaled (896682523887556541/1000000000000000000:ℚ) (8529299038926,8531247544210), powerIntervalFromScaled (268180038728457311/250000000000000000:ℚ) (11076618284032,11078247058376)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (28564793233/17131648000:ℚ) (30481029705650,30637262216921), powerIntervalFromScaled (14468295627/8565824000:ℚ) (31352569216585,31517344411850)⟩,⟨powerIntervalFromScaled (94072649703082663/100000000000000000:ℚ) (9147251370108,9148422160488), powerIntervalFromScaled (1115046515562753797/1000000000000000000:ℚ) (11718929866566,11721603176375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (26101758156196,26216885094616), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26903566575949,27025980719967)⟩,⟨powerIntervalFromScaled (50279934208542663/100000000000000000:ℚ) (3667919476343,3673205695323), powerIntervalFromScaled (665910146374453797/1000000000000000000:ℚ) (5526034966865,5530743286228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11389135331/6852659200:ℚ) (30267526470055,30421683735511), powerIntervalFromScaled (86625863951/51394944000:ℚ) (31207951070040,31371300891474)⟩,⟨powerIntervalFromScaled (91937617347132663/100000000000000000:ℚ) (8846001857522,8847559520794), powerIntervalFromScaled (1100442163525153797/1000000000000000000:ℚ) (11496024713737,11498329641425)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (31352569216585,31517344411850), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (439938460829137231/500000000000000000:ℚ) (8297120504606,8299344859980), powerIntervalFromScaled (612538883190498209/500000000000000000:ℚ) (13440673647631,13446389987666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26903566575949,27025980719967), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (217488328797337231/500000000000000000:ℚ) (2969098771298,2974280415849), powerIntervalFromScaled (380845187124748209/500000000000000000:ℚ) (6722772368921,6726606649514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86625863951/51394944000:ℚ) (31207951070040,31371300891474), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (432707553501887231/500000000000000000:ℚ) (8098943298387,8101395744981), powerIntervalFromScaled (612538883190498209/500000000000000000:ℚ) (13440673647631,13446389987666)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T20Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T20Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T20Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T20Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T20Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T20Pack4Fast.wy smallRowParametersB8T20Pack4Fast.wz smallRowParametersB8T20Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB8T21Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(159/50:ℚ), (319/100:ℚ)⟩ : RatInterval),⟨![(409375663/642436800:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(7533409273129/8000000000000:ℚ),(3501953273129/8000000000000:ℚ),(30431/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (963258959775,973606579121), powerIntervalFromScaled (943419449/6424368000:ℚ) (149780394041,152681432036)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (977915781444502759/1000000000000000000:ℚ) (9679492347040,9679945124102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (747574441/3212184000:ℚ) (410591851483,416621603309)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (920780911050002759/1000000000000000000:ℚ) (8865724801221,8867257580472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (963258959775,973606579121), powerIntervalFromScaled (18788821/107072800:ℚ) (221229281265,225112911368)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (977915781444502759/1000000000000000000:ℚ) (9679492347040,9679945124102)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB8T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (943419449/6424368000:ℚ) (149780394041,152681432036), powerIntervalFromScaled (3565897591/17131648000:ℚ) (321536067337,326622424651)⟩,⟨powerIntervalFromScaled (105771740257874271/125000000000000000:ℚ) (7837620678759,7840363231705), powerIntervalFromScaled (464119721495215701/500000000000000000:ℚ) (8970675866528,8972075176346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (410591851483,416621603309), powerIntervalFromScaled (7463809213/25697472000:ℚ) (666996539179,675293981672)⟩,⟨powerIntervalFromScaled (101413345795111771/125000000000000000:ℚ) (7371008060776,7374237255236), powerIntervalFromScaled (451079148623115701/500000000000000000:ℚ) (8605383840893,8607239966107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (221229281265,225112911368), powerIntervalFromScaled (257351689/1070728000:ℚ) (440612506441,446939091098)⟩,⟨powerIntervalFromScaled (104267781927286771/125000000000000000:ℚ) (7675589454833,7678505634925), powerIntervalFromScaled (460547277134015701/500000000000000000:ℚ) (8870130333551,8871657545834)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (3565897591/17131648000:ℚ) (321536067337,326622424651), powerIntervalFromScaled (6924014977/25697472000:ℚ) (565879599658,573349399045)⟩,⟨powerIntervalFromScaled (176870245381027449/200000000000000000:ℚ) (8358738487020,8360890532158), powerIntervalFromScaled (30122422150350529/31250000000000000:ℚ) (9478043725922,9478773329505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (666996539179,675293981672), powerIntervalFromScaled (1491170483/4282912000:ℚ) (992009982862,1002531809067)⟩,⟨powerIntervalFromScaled (168286597180587449/200000000000000000:ℚ) (7773647147306,7776458831717), powerIntervalFromScaled (29042858175844279/31250000000000000:ℚ) (8986638729362,8988017583934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/1070728000:ℚ) (440612506441,446939091098), powerIntervalFromScaled (5106487/16730125:ℚ) (743574466377,752451024180)⟩,⟨powerIntervalFromScaled (173288212878327449/200000000000000000:ℚ) (8112952774069,8115389323004), powerIntervalFromScaled (29750308278150529/31250000000000000:ℚ) (9307733671422,9308692526984)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB8T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (6924014977/25697472000:ℚ) (565879599658,573349399045), powerIntervalFromScaled (10282132363/34263296000:ℚ) (716450803736,725126594900)⟩,⟨powerIntervalFromScaled (184452229548798207/200000000000000000:ℚ) (8886522715573,8888029186379), powerIntervalFromScaled (962318983502457037/1000000000000000000:ℚ) (9455124301154,9455885013551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (992009982862,1002531809067), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1181012753473,1192589188509)⟩,⟨powerIntervalFromScaled (175102977676618207/200000000000000000:ℚ) (8237186881580,8239480940947), powerIntervalFromScaled (919705945182057037/1000000000000000000:ℚ) (8850630712030,8852182540832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (743574466377,752451024180), powerIntervalFromScaled (144618763/428291200:ℚ) (927648028672,937774396092)⟩,⟨powerIntervalFromScaled (180199273524958207/200000000000000000:ℚ) (8589221301017,8591097131336), powerIntervalFromScaled (944549496830557037/1000000000000000000:ℚ) (9201527197472,9202626758900)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709)⟩ ![
    ⟨⟨powerIntervalFromScaled (10282132363/34263296000:ℚ) (716450803736,725126594900), powerIntervalFromScaled (64843131359/205579776000:ℚ) (799015241797,808288180054)⟩,⟨powerIntervalFromScaled (936910271474033409/1000000000000000000:ℚ) (9093172534334,9094413835825), powerIntervalFromScaled (957798701500951489/1000000000000000000:ℚ) (9390407684452,9391255806791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1181012753473,1192589188509), powerIntervalFromScaled (13412577549/34263296000:ℚ) (1282259738739,1294342391444)⟩,⟨powerIntervalFromScaled (888304850335033409/1000000000000000000:ℚ) (8413305051725,8415392517580), powerIntervalFromScaled (911342506527251489/1000000000000000000:ℚ) (8733472567420,8735170995910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/428291200:ℚ) (927648028672,937774396092), powerIntervalFromScaled (1515651109/4282912000:ℚ) (1028024815306,1038759472680)⟩,⟨powerIntervalFromScaled (913863142211433409/1000000000000000000:ℚ) (8768730863337,8770385408932), powerIntervalFromScaled (936678979007351489/1000000000000000000:ℚ) (9089898185437,9091143741433)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (64843131359/205579776000:ℚ) (799015241797,808288180054), powerIntervalFromScaled (3399673427/10278988800:ℚ) (886494629888,896357467770)⟩,⟨powerIntervalFromScaled (938707095078276779/1000000000000000000:ℚ) (9118622337361,9119830513214), powerIntervalFromScaled (959498524626816351/1000000000000000000:ℚ) (9414727554422,9415542903739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13412577549/34263296000:ℚ) (1282259738739,1294342391444), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1388047185101,1400619576316)⟩,⟨powerIntervalFromScaled (888280884223676779/1000000000000000000:ℚ) (8412973943389,8415061802643), powerIntervalFromScaled (911174074932616351/1000000000000000000:ℚ) (8731118162754,8732819514302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1515651109/4282912000:ℚ) (1028024815306,1038759472680), powerIntervalFromScaled (396278647/1070728000:ℚ) (1134028869292,1145357055701)⟩,⟨powerIntervalFromScaled (913807136285176779/1000000000000000000:ℚ) (8767946975213,8769602498657), powerIntervalFromScaled (936597567275916351/1000000000000000000:ℚ) (9088745748407,9089992801412)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB8T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (19/64:ℚ) (699739262695,708289015824)⟩ ![
    ⟨⟨powerIntervalFromScaled (3399673427/10278988800:ℚ) (886494629888,896357467770), powerIntervalFromScaled (23714601907/68526592000:ℚ) (978933483883,989376558949)⟩,⟨powerIntervalFromScaled (469714725972020491/500000000000000000:ℚ) (9128859938232,9130054760008), powerIntervalFromScaled (192026328019269509/200000000000000000:ℚ) (9423790778347,9424593891171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1388047185101,1400619576316), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1498406433442,1511450321432)⟩,⟨powerIntervalFromScaled (443611037847870491/500000000000000000:ℚ) (8398349864824,8400455080707), powerIntervalFromScaled (181995276915009509/200000000000000000:ℚ) (8714382122592,8716104226142)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1134028869292,1145357055701), powerIntervalFromScaled (1654578067/4282912000:ℚ) (1245708319969,1257612611716)⟩,⟨powerIntervalFromScaled (456302923333670491/500000000000000000:ℚ) (8751138406920,8752814873761), powerIntervalFromScaled (187075643231189509/200000000000000000:ℚ) (9071490524190,9072759966565)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (699739262695,708289015824), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (23714601907/68526592000:ℚ) (978933483883,989376558949), powerIntervalFromScaled (37147071451/102789888000:ℚ) (1076374678098,1087385983171)⟩,⟨powerIntervalFromScaled (58692397353590209/62500000000000000:ℚ) (9123883604136,9125084919173), powerIntervalFromScaled (959699176933827123/1000000000000000000:ℚ) (9417599651126,9418411124104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1498406433442,1511450321432), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1613367934420,1626863354712)⟩,⟨powerIntervalFromScaled (55320663781458959/62500000000000000:ℚ) (8369486574192,8371625939317), powerIntervalFromScaled (907751881977927123/1000000000000000000:ℚ) (8683324633267,8685085124619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1654578067/4282912000:ℚ) (1245708319969,1257612611716), powerIntervalFromScaled (862020773/2141456000:ℚ) (1363109616535,1375570000846)⟩,⟨powerIntervalFromScaled (56891247243121459/62500000000000000:ℚ) (8718343720913,8720060916405), powerIntervalFromScaled (933021693325227123/1000000000000000000:ℚ) (9038172246465,9039484787421)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (17/64:ℚ) (548465096317,555784339438)⟩ ![
    ⟨⟨powerIntervalFromScaled (37147071451/102789888000:ℚ) (1076374678098,1087385983171), powerIntervalFromScaled (77444480083/205579776000:ℚ) (1178859574727,1190424823260)⟩,⟨powerIntervalFromScaled (58603449056370377/62500000000000000:ℚ) (9103720605190,9104948189618), powerIntervalFromScaled (958202671743628227/1000000000000000000:ℚ) (9396185613599,9397025957876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1613367934420,1626863354712), powerIntervalFromScaled (46170587387/102789888000:ℚ) (1732961303082,1746886606141)⟩,⟨powerIntervalFromScaled (55125562913364127/62500000000000000:ℚ) (8326464672513,8328654673330), powerIntervalFromScaled (904503346111428227/1000000000000000000:ℚ) (8638032755242,8639848942720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1363109616535,1375570000846), powerIntervalFromScaled (71740201/171316480:ℚ) (1486277653753,1499271597605)⟩,⟨powerIntervalFromScaled (56673156716714127/62500000000000000:ℚ) (8669634220006,8671411582480), powerIntervalFromScaled (929529177899928227/1000000000000000000:ℚ) (8988863432080,8990239432628)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (548465096317,555784339438), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (77444480083/205579776000:ℚ) (1178859574727,1190424823260), powerIntervalFromScaled (1679058693/4282912000:ℚ) (1286428138097,1298530825172)⟩,⟨powerIntervalFromScaled (467580836654358089/500000000000000000:ℚ) (9068427271612,9069700683767), powerIntervalFromScaled (955644080865385881/1000000000000000000:ℚ) (9359609336549,9360498832548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46170587387/102789888000:ℚ) (1732961303082,1746886606141), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1857215368432,1871547255358)⟩,⟨powerIntervalFromScaled (438930015145058089/500000000000000000:ℚ) (8269391765445,8271648447349), powerIntervalFromScaled (900233908029885881/1000000000000000000:ℚ) (8578620616772,8580509347592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71740201/171316480:ℚ) (1486277653753,1499271597605), powerIntervalFromScaled (232871063/535364000:ℚ) (1615255883624,1628758398196)⟩,⟨powerIntervalFromScaled (451069458003158089/500000000000000000:ℚ) (8605114167845,8606970622198), powerIntervalFromScaled (924902272962785881/1000000000000000000:ℚ) (8923669615379,8925128923418)⟩⟩]))

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB8T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB8T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB8T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676)⟩ ![
    ⟨⟨powerIntervalFromScaled (1679058693/4282912000:ℚ) (1286428138097,1298530825172), powerIntervalFromScaled (43447745813/102789888000:ℚ) (1516969730339,1530089188216)⟩,⟨powerIntervalFromScaled (919765074625931759/1000000000000000000:ℚ) (8851460765465,8853011547654), powerIntervalFromScaled (191723954020155327/200000000000000000:ℚ) (9402152484876,9402984791394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1857215368432,1871547255358), powerIntervalFromScaled (25310114221/51394944000:ℚ) (2119817242026,2134885970222)⟩,⟨powerIntervalFromScaled (859285396425331759/1000000000000000000:ℚ) (8015400796683,8017947321836), powerIntervalFromScaled (180308209413455327/200000000000000000:ℚ) (8596796648673,8598663248678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1615255883624,1628758398196), powerIntervalFromScaled (1000947731/2141456000:ℚ) (1890810103374,1905245268683)⟩,⟨powerIntervalFromScaled (882249466579231759/1000000000000000000:ℚ) (8329776198629,8331962313168), powerIntervalFromScaled (185147399109615327/200000000000000000:ℚ) (8935419951769,8936864295033)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (358497602085,363987755676), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (43447745813/102789888000:ℚ) (1516969730339,1530089188216), powerIntervalFromScaled (23299041497/51394944000:ℚ) (1768294802225,1782339753585)⟩,⟨powerIntervalFromScaled (227102372355418289/250000000000000000:ℚ) (8692502217336,8694251381530), powerIntervalFromScaled (947148560179629659/1000000000000000000:ℚ) (9238484183879,9239534981860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25310114221/51394944000:ℚ) (2119817242026,2134885970222), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2401390088138,2417083485569)⟩,⟨powerIntervalFromScaled (211233779055818289/250000000000000000:ℚ) (7820888496631,7823649203389), powerIntervalFromScaled (886863809010929659/1000000000000000000:ℚ) (8393403359881,8395514438275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1000947731/2141456000:ℚ) (1890810103374,1905245268683), powerIntervalFromScaled (107041121/214145600:ℚ) (2190094578157,2205334416376)⟩,⟨powerIntervalFromScaled (216527505785643289/250000000000000000:ℚ) (8108431564925,8110873248228), powerIntervalFromScaled (909764522876129659/1000000000000000000:ℚ) (8711422704243,8713148472556)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (23299041497/51394944000:ℚ) (1768294802225,1782339753585), powerIntervalFromScaled (13224689339/25697472000:ℚ) (2334394327776,2349953498963)⟩,⟨powerIntervalFromScaled (86336326970105459/100000000000000000:ℚ) (8070948257704,8073432368298), powerIntervalFromScaled (938991286712874121/1000000000000000000:ℚ) (9122649611549,9123852536133)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2401390088138,2417083485569), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3022265536330,3038823870605)⟩,⟨powerIntervalFromScaled (79447623253685459/100000000000000000:ℚ) (7149019212712,7152465207898), powerIntervalFromScaled (875681758121574121/1000000000000000000:ℚ) (8239477129931,8241768537158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2190094578157,2205334416376), powerIntervalFromScaled (151167271/267682000:ℚ) (2861057220312,2877452463131)⟩,⟨powerIntervalFromScaled (81061337328425459/100000000000000000:ℚ) (7361820361704,7365058721407), powerIntervalFromScaled (896811309119674121/1000000000000000000:ℚ) (8531086043370,8533032390052)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (13224689339/25697472000:ℚ) (2334394327776,2349953498963), powerIntervalFromScaled (409375663/642436800:ℚ) (3727336713008,3744171307835)⟩,⟨powerIntervalFromScaled (23161069947946177/31250000000000000:ℚ) (6460016700702,6464071165852), powerIntervalFromScaled (447125283611312769/500000000000000000:ℚ) (8495575688046,8497564828474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3022265536330,3038823870605), powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030)⟩,⟨powerIntervalFromScaled (10373572684605901/15625000000000000:ℚ) (5501823372939,5506545782609), powerIntervalFromScaled (412731723183612769/500000000000000000:ℚ) (7559374290297,7562411986963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2861057220312,2877452463131), powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030)⟩,⟨powerIntervalFromScaled (10373572684605901/15625000000000000:ℚ) (5501823372939,5506545782609), powerIntervalFromScaled (420792138984512769/500000000000000000:ℚ) (7775686113286,7778495605955)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB8T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB8T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB8T21Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (409375663/642436800:ℚ) (3727336713008,3744171307835), powerIntervalFromScaled (11337850441/12848736000:ℚ) (7603577842130,7613095772538)⟩,⟨powerIntervalFromScaled (1831902113731/5000000000000:ℚ) (2311538790136,2316405405220), powerIntervalFromScaled (809872335251668241/1000000000000000000:ℚ) (7352005334854,7355253467422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8437433549077,8443982108598)⟩,⟨powerIntervalFromScaled (1416458945701/5000000000000:ℚ) (1588419368468,1592621301592), powerIntervalFromScaled (732587035729768241/1000000000000000000:ℚ) (6351379302684,6355520358295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4500189708227,4516627173030), powerIntervalFromScaled (510724979/535364000:ℚ) (9019616613098,9023867264983)⟩,⟨powerIntervalFromScaled (2253032735017/10000000000000:ℚ) (1137291675699,1140847377050), powerIntervalFromScaled (732587035729768241/1000000000000000000:ℚ) (6351379302684,6355520358295)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (11337850441/12848736000:ℚ) (7603577842130,7613095772538), powerIntervalFromScaled (2414697937/2141456000:ℚ) (12992567123536,13008179039579)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (77023256407363229/125000000000000000:ℚ) (4934571142495,4939578395333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8437433549077,8443982108598), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66600060070525729/125000000000000000:ℚ) (3991494442494,3996761787140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (510724979/535364000:ℚ) (9019616613098,9023867264983), powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (59322771770263229/125000000000000000:ℚ) (3371556348027,3376823937486)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB8T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/2141456000:ℚ) (12992567123536,13008179039579), powerIntervalFromScaled (17638524803/12848736000:ℚ) (19951338740735,20014652807263)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (626640404258702759/1000000000000000000:ℚ) (5057170141688,5062123410867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13722426038102,13742359821131), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20407623847694,20474509532685)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (672626076800902759/1000000000000000000:ℚ) (5607519732971,5612179516546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15247155526995,15276685784948), powerIntervalFromScaled (157715779/107072800:ℚ) (23263081840577,23353351086527)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (960510232185102759/1000000000000000000:ℚ) (9429211739402,9430007527272)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (17638524803/12848736000:ℚ) (19951338740735,20014652807263), powerIntervalFromScaled (12809128929/8565824000:ℚ) (24041191147863,24138122443708)⟩,⟨powerIntervalFromScaled (24560893175793181/1000000000000000000:ℚ) (44856361630,45205973460), powerIntervalFromScaled (685538053532301391/1000000000000000000:ℚ) (5765230686067,5769791724702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20407623847694,20474509532685), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24292727903141,24391837923762)⟩,⟨powerIntervalFromScaled (70189403871693181/1000000000000000000:ℚ) (207509661400,208667547550), powerIntervalFromScaled (710909601537701391/1000000000000000000:ℚ) (6079100521067,6083446780744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23263081840577,23353351086527), powerIntervalFromScaled (429021187/267682000:ℚ) (27963650543560,28095868522916)⟩,⟨powerIntervalFromScaled (355735203159993181/1000000000000000000:ℚ) (2214224885499,2219023663168), powerIntervalFromScaled (1081312661453101391/1000000000000000000:ℚ) (11206091382619,11207926488204)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (12809128929/8565824000:ℚ) (24041191147863,24138122443708), powerIntervalFromScaled (16001022151/10278988800:ℚ) (26241592503247,26357982210336)⟩,⟨powerIntervalFromScaled (29674264125212663/100000000000000000:ℚ) (1699622280722,1703952814914), powerIntervalFromScaled (166587500599082311/250000000000000000:ℚ) (5531360277512,5536065477283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24292727903141,24391837923762), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26373273328993,26490855328218)⟩,⟨powerIntervalFromScaled (32189631677992663/100000000000000000:ℚ) (1913804899943,1918354195219), powerIntervalFromScaled (169909328546132311/250000000000000000:ℚ) (5692986547791,5697593598268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (27963650543560,28095868522916), powerIntervalFromScaled (1785548227/1070728000:ℚ) (30490285188197,30646607819512)⟩,⟨powerIntervalFromScaled (68898858082182663/100000000000000000:ℚ) (5807608820534,5812142263218), powerIntervalFromScaled (273803140828482311/250000000000000000:ℚ) (11416532671412,11418707727009)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (16001022151/10278988800:ℚ) (26241592503247,26357982210336), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (184389625162237231/500000000000000000:ℚ) (2333648828949,2338530027130), powerIntervalFromScaled (380845187124748209/500000000000000000:ℚ) (6722772368921,6726606649514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26373273328993,26490855328218), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (190973666449537231/500000000000000000:ℚ) (2456190004128,2461146646031), powerIntervalFromScaled (380845187124748209/500000000000000000:ℚ) (6722772368921,6726606649514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (30490285188197,30646607819512), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (396824259409737231/500000000000000000:ℚ) (7138157144497,7141613496594), powerIntervalFromScaled (612538883190498209/500000000000000000:ℚ) (13440673647631,13446389987666)⟩⟩])))

private theorem firstRRChecked : firstRR.check smallRowParametersB8T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB8T21Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB8T21Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (963258959775,973606579121), powerIntervalFromScaled (380041987/755808000:ℚ) (2218758373212,2234065018836)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (430779913184001391/1000000000000000000:ℚ) (2927404340802,2932572772271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (396372211692,402257875176), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1363814134157,1376277711349)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (487468587992301391/1000000000000000000:ℚ) (3505927170913,3511207654456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (963258959775,973606579121), powerIntervalFromScaled (221487453/428291200:ℚ) (2359423232668,2375033565409)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (430779913184001391/1000000000000000000:ℚ) (2927404340802,2932572772271)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (380041987/755808000:ℚ) (2218758373212,2234065018836), powerIntervalFromScaled (4989435291/8565824000:ℚ) (3061738692182,3078330888064)⟩,⟨powerIntervalFromScaled (108771229838060057/500000000000000000:ℚ) (1080600468381,1084058517991), powerIntervalFromScaled (502942271488797333/1000000000000000000:ℚ) (3669440533775,3674726757199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1363814134157,1376277711349), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2091461892492,2106458581406)⟩,⟨powerIntervalFromScaled (157364845170960057/500000000000000000:ℚ) (1851969856980,1856459713958), powerIntervalFromScaled (588436695394297333/1000000000000000000:ℚ) (4613785824458,4618913353621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2359423232668,2375033565409), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3314324630844,3331079680869)⟩,⟨powerIntervalFromScaled (96133790197810057/500000000000000000:ℚ) (902448864111,905571043549), powerIntervalFromScaled (488875785543197333/1000000000000000000:ℚ) (3520700189777,3525981634451)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (4989435291/8565824000:ℚ) (3061738692182,3078330888064), powerIntervalFromScaled (31983490061/51394944000:ℚ) (3538929794549,3555755517551)⟩,⟨powerIntervalFromScaled (183672293888158537/500000000000000000:ℚ) (2320417561144,2325290068741), powerIntervalFromScaled (50165750803513311/100000000000000000:ℚ) (3655775180189,3661061331175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2091461892492,2106458581406), powerIntervalFromScaled (13692872393/25697472000:ℚ) (2519202676286,2535111512005)⟩,⟨powerIntervalFromScaled (234704494165458537/500000000000000000:ℚ) (3318080410102,3323340745416), powerIntervalFromScaled (59868518800413311/100000000000000000:ℚ) (4731468974890,4736555984069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3314324630844,3331079680869), powerIntervalFromScaled (5545143123/8565824000:ℚ) (3858375692398,3875190678098)⟩,⟨powerIntervalFromScaled (167700535860808537/500000000000000000:ℚ) (2032045639462,2036700672151), powerIntervalFromScaled (47639891416893311/100000000000000000:ℚ) (3390399922479,3395669776882)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (31983490061/51394944000:ℚ) (3538929794549,3555755517551), powerIntervalFromScaled (4253796047/6424368000:ℚ) (4053893119428,4070641274482)⟩,⟨powerIntervalFromScaled (398921593444295661/1000000000000000000:ℚ) (2617028410423,2622070805320), powerIntervalFromScaled (526662144077502759/1000000000000000000:ℚ) (3924592190746,3929866631544)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/25697472000:ℚ) (2519202676286,2535111512005), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868)⟩,⟨powerIntervalFromScaled (505282468705695661/1000000000000000000:ℚ) (3694373138166,3699659305654), powerIntervalFromScaled (628634855903802759/1000000000000000000:ℚ) (5080666472264,5085608905032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5545143123/8565824000:ℚ) (3858375692398,3875190678098), powerIntervalFromScaled (739617643/1070728000:ℚ) (4447628910713,4464113865602)⟩,⟨powerIntervalFromScaled (359574334332295661/1000000000000000000:ℚ) (2249168678282,2253992508656), powerIntervalFromScaled (494717554292602759/1000000000000000000:ℚ) (3582236520091,3587521014869)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (4253796047/6424368000:ℚ) (4053893119428,4070641274482), powerIntervalFromScaled (70107615067/102789888000:ℚ) (4325680246577,4342264412553)⟩,⟨powerIntervalFromScaled (55576215409099271/125000000000000000:ℚ) (3065500653912,3070709647734), powerIntervalFromScaled (126934878852639257/250000000000000000:ℚ) (3720607725789,3725893573580)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2990503143943,3007032521868), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3242694058690,3259412163280)⟩,⟨powerIntervalFromScaled (69111868525011771/125000000000000000:ℚ) (4212973996871,4218206506544), powerIntervalFromScaled (153519628239764257/250000000000000000:ℚ) (4909970717054,4914988278932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4447628910713,4464113865602), powerIntervalFromScaled (12205680309/17131648000:ℚ) (4759382810256,4775545741585)⟩,⟨powerIntervalFromScaled (50160198796199271/125000000000000000:ℚ) (2639643130146,2644696422904), powerIntervalFromScaled (117091484070514257/250000000000000000:ℚ) (3307330851526,3312589579863)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (70107615067/102789888000:ℚ) (4325680246577,4342264412553), powerIntervalFromScaled (12025748897/17131648000:ℚ) (4607076732405,4623409017815)⟩,⟨powerIntervalFromScaled (224578025907449461/500000000000000000:ℚ) (3111332714577,3116553175225), powerIntervalFromScaled (255324728868415701/500000000000000000:ℚ) (3751753407383,3757038530923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3242694058690,3259412163280), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3506016809074,3522836349372)⟩,⟨powerIntervalFromScaled (279606659329599461/500000000000000000:ℚ) (4283387566010,4288605455691), powerIntervalFromScaled (309474038262765701/500000000000000000:ℚ) (4966869595965,4971863046700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12205680309/17131648000:ℚ) (4759382810256,4775545741585), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5082645421504,5098376091723)⟩,⟨powerIntervalFromScaled (200829672212049461/500000000000000000:ℚ) (2643268643284,2648323657199), powerIntervalFromScaled (233639600684465701/500000000000000000:ℚ) (3296142778080,3301399780597)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (27/64:ℚ) (1510610504881,1523704192721)⟩ ![
    ⟨⟨powerIntervalFromScaled (12025748897/17131648000:ℚ) (4607076732405,4623409017815), powerIntervalFromScaled (146355865079/205579776000:ℚ) (4751394998667,4767567370578)⟩,⟨powerIntervalFromScaled (92985885950367449/200000000000000000:ℚ) (3271992384973,3277245475991), powerIntervalFromScaled (496632290734574511/1000000000000000000:ℚ) (3602478903583,3607764068614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3506016809074,3522836349372), powerIntervalFromScaled (3812355067/6046464000:ℚ) (3641876354734,3658712450455)⟩,⟨powerIntervalFromScaled (115162984352827449/200000000000000000:ℚ) (4470138193796,4475309331427), powerIntervalFromScaled (606738283067674511/1000000000000000000:ℚ) (4824593809830,4829645771569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5082645421504,5098376091723), powerIntervalFromScaled (25526754681/34263296000:ℚ) (5248613121129,5264085046730)⟩,⟨powerIntervalFromScaled (83055532427327449/200000000000000000:ℚ) (2775009798439,2780122584815), powerIntervalFromScaled (449075421824674511/1000000000000000000:ℚ) (3110518013011,3115738278334)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1510610504881,1523704192721), powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684)⟩ ![
    ⟨⟨powerIntervalFromScaled (146355865079/205579776000:ℚ) (4751394998667,4767567370578), powerIntervalFromScaled (74201371697/102789888000:ℚ) (4898135269234,4914124545670)⟩,⟨powerIntervalFromScaled (464450947324045551/1000000000000000000:ℚ) (3267081504969,3272333769342), powerIntervalFromScaled (30982123284492401/62500000000000000:ℚ) (3592766068473,3598050932338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3812355067/6046464000:ℚ) (3641876354734,3658712450455), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3780547068088,3797376195641)⟩,⟨powerIntervalFromScaled (576125782326945551/1000000000000000000:ℚ) (4473658885981,4478829033160), powerIntervalFromScaled (37916614809073651/62500000000000000:ℚ) (4823753512013,4828805801608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25526754681/34263296000:ℚ) (5248613121129,5264085046730), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5417482553393,5432666654962)⟩,⟨powerIntervalFromScaled (412596736394845551/1000000000000000000:ℚ) (2748916013203,2754018084077), powerIntervalFromScaled (27874510019104901/62500000000000000:ℚ) (3079414521792,3084627100123)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1390776965136,1403361491684), powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646)⟩ ![
    ⟨⟨powerIntervalFromScaled (74201371697/102789888000:ℚ) (4898135269234,4914124545670), powerIntervalFromScaled (50149873903/68526592000:ℚ) (5047303944040,5063086547739)⟩,⟨powerIntervalFromScaled (115781418292596751/250000000000000000:ℚ) (3253491738146,3258741659651), powerIntervalFromScaled (493948832757856399/1000000000000000000:ℚ) (3574119777731,3579403957669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3780547068088,3797376195641), powerIntervalFromScaled (13408164853/20557977600:ℚ) (3922038078427,3938836160631)⟩,⟨powerIntervalFromScaled (143887677970296751/250000000000000000:ℚ) (4467146535356,4472318511481), powerIntervalFromScaled (605707652872456399/1000000000000000000:ℚ) (4812643929363,4817700533783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5417482553393,5432666654962), powerIntervalFromScaled (26270350723/34263296000:ℚ) (5589261701691,5604128403305)⟩,⟨powerIntervalFromScaled (102255371903446751/250000000000000000:ℚ) (2714238557416,2719325836653), powerIntervalFromScaled (442014104341956399/1000000000000000000:ℚ) (3039430025573,3044632058515)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1276305015729,1288358940646), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (50149873903/68526592000:ℚ) (5047303944040,5063086547739), powerIntervalFromScaled (19062062503/25697472000:ℚ) (5198907351910,5214459313895)⟩,⟨powerIntervalFromScaled (230478559616395613/500000000000000000:ℚ) (3231293186000,3236539104987), powerIntervalFromScaled (7677198767826827/15625000000000000:ℚ) (3546624559524,3551907475895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (3922038078427,3938836160631), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4066358390767,4083100802957)⟩,⟨powerIntervalFromScaled (287046485163295613/500000000000000000:ℚ) (4450651802429,4455828349959), powerIntervalFromScaled (18870853365694279/31250000000000000:ℚ) (4791328815097,4796393594907)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26270350723/34263296000:ℚ) (5589261701691,5604128403305), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5763958457116,5778477691017)⟩,⟨powerIntervalFromScaled (202277640760295613/500000000000000000:ℚ) (2671114451599,2676182447467), powerIntervalFromScaled (13660779542994279/31250000000000000:ℚ) (2990713114706,2995901277158)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081)⟩ ![
    ⟨⟨powerIntervalFromScaled (19062062503/25697472000:ℚ) (5198907351910,5214459313895), powerIntervalFromScaled (154543378339/205579776000:ℚ) (5352951752299,5368248715375)⟩,⟨powerIntervalFromScaled (91589787139298207/200000000000000000:ℚ) (3200578965580,3205818985144), powerIntervalFromScaled (121973410645005681/250000000000000000:ℚ) (3510387412904,3515668196032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4066358390767,4083100802957), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4213516889563,4230178465530)⟩,⟨powerIntervalFromScaled (114351192136198207/200000000000000000:ℚ) (4424247995617,4429431677979), powerIntervalFromScaled (150287134673580681/250000000000000000:ℚ) (4759894186546,4764970774523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5763958457116,5778477691017), powerIntervalFromScaled (5402789353/6852659200:ℚ) (5941580620804,5955721831972)⟩,⟨powerIntervalFromScaled (79840324807358207/200000000000000000:ℚ) (2619708608590,2624752309671), powerIntervalFromScaled (107847133014855681/250000000000000000:ℚ) (2933439434032,2938609830551)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1063285319804,1074222734081), powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439)⟩ ![
    ⟨⟨powerIntervalFromScaled (154543378339/205579776000:ℚ) (5352951752299,5368248715375), powerIntervalFromScaled (26098376109/34263296000:ℚ) (5509443336971,5524460559143)⟩,⟨powerIntervalFromScaled (454104920586119711/1000000000000000000:ℚ) (3161465255552,3166697149020), powerIntervalFromScaled (483611768238357037/1000000000000000000:ℚ) (3465537875316,3470815273732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4213516889563,4230178465530), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4363522342262,4380077380038)⟩,⟨powerIntervalFromScaled (568543238496619711/1000000000000000000:ℚ) (4388031041440,4393224142129), powerIntervalFromScaled (597555254511957037/1000000000000000000:ℚ) (4718448318177,4723540019198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5402789353/6852659200:ℚ) (5941580620804,5955721831972), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6122135906197,6135868056819)⟩,⟨powerIntervalFromScaled (392964170818519711/1000000000000000000:ℚ) (2560214355031,2565228127574), powerIntervalFromScaled (424748881387857037/1000000000000000000:ℚ) (2867812175519,2872960238150)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (964653907827,975010069439), powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709)⟩ ![
    ⟨⟨powerIntervalFromScaled (26098376109/34263296000:ℚ) (5509443336971,5524460559143), powerIntervalFromScaled (158637134969/205579776000:ℚ) (5668388231612,5683100589430)⟩,⟨powerIntervalFromScaled (449429030536433409/1000000000000000000:ℚ) (3114091444268,3119312564044), powerIntervalFromScaled (478499448177451489/1000000000000000000:ℚ) (3412228183289,3417500473418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4363522342262,4380077380038), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4516383402686,4532805670180)⟩,⟨powerIntervalFromScaled (564458522461433409/1000000000000000000:ℚ) (4342119536992,4347323959856), powerIntervalFromScaled (593091547648351489/1000000000000000000:ℚ) (4667121811465,4672231503664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6122135906197,6135868056819), powerIntervalFromScaled (27757542807/34263296000:ℚ) (6305631941216,6318923515052)⟩,⟨powerIntervalFromScaled (385846737974233409/1000000000000000000:ℚ) (2492854130434,2497831617265), powerIntervalFromScaled (417230191254851489/1000000000000000000:ℚ) (2794062728896,2799183116594)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (871216541119,880979330709), powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922)⟩ ![
    ⟨⟨powerIntervalFromScaled (158637134969/205579776000:ℚ) (5668388231612,5683100589430), powerIntervalFromScaled (40171003321/51394944000:ℚ) (5829792497385,5844174489221)⟩,⟨powerIntervalFromScaled (443925392933176779/1000000000000000000:ℚ) (3058620383722,3063827571549), powerIntervalFromScaled (472561225645316351/1000000000000000000:ℚ) (3350633530305,3355898427665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4516383402686,4532805670180), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4672108614277,4688371354763)⟩,⟨powerIntervalFromScaled (559505706378976779/1000000000000000000:ℚ) (4286654886175,4291872056905), powerIntervalFromScaled (587761708537916351/1000000000000000000:ℚ) (4606067743556,4611197780787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27757542807/34263296000:ℚ) (6305631941216,6318923515052), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6492076270349,6504895277008)⟩,⟨powerIntervalFromScaled (377853314154476779/1000000000000000000:ℚ) (2417880383584,2422814404761), powerIntervalFromScaled (408836854684916351/1000000000000000000:ℚ) (2712451507400,2717538007198)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (782927499521,792087294922), powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472)⟩ ![
    ⟨⟨powerIntervalFromScaled (40171003321/51394944000:ℚ) (5829792497385,5844174489221), powerIntervalFromScaled (82388884957/102789888000:ℚ) (6160003073314,6173646331550)⟩,⟨powerIntervalFromScaled (210501237341970491/500000000000000000:ℚ) (2830988839183,2836123428615), powerIntervalFromScaled (474613275583627123/1000000000000000000:ℚ) (3371878659967,3377146289435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4672108614277,4688371354763), powerIntervalFromScaled (37424291353/51394944000:ℚ) (4992185131255,5008046475652)⟩,⟨powerIntervalFromScaled (268781230136870491/500000000000000000:ℚ) (4043639964211,4048900660013), powerIntervalFromScaled (590381663894427123/1000000000000000000:ℚ) (4636048112561,4641168303655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6492076270349,6504895277008), powerIntervalFromScaled (2887293687/3426329600:ℚ) (6873839583752,6885615609083)⟩,⟨powerIntervalFromScaled (174902773465320491/500000000000000000:ℚ) (2160592582673,2165351363107), powerIntervalFromScaled (408384898287227123/1000000000000000000:ℚ) (2708078613314,2713163198695)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (621602343533,629537663472), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (82388884957/102789888000:ℚ) (6160003073314,6173646331550), powerIntervalFromScaled (3518156803/4282912000:ℚ) (6500122319282,6512920378170)⟩,⟨powerIntervalFromScaled (25337851838182877/62500000000000000:ℚ) (2679308360439,2684380096770), powerIntervalFromScaled (457529731006685881/1000000000000000000:ℚ) (3196306121498,3201545286908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (4992185131255,5008046475652), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5323818147507,5339164904658)⟩,⟨powerIntervalFromScaled (32673823547632877/62500000000000000:ℚ) (3882477130485,3887755200221), powerIntervalFromScaled (574311525212585881/1000000000000000000:ℚ) (4453123586063,4458299454136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2887293687/3426329600:ℚ) (6873839583752,6885615609083), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7267484608312,7278084103744)⟩,⟨powerIntervalFromScaled (20555578553345377/62500000000000000:ℚ) (1974753293982,1979358364330), powerIntervalFromScaled (386146079962885881/1000000000000000000:ℚ) (2495675744156,2500654802928)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/4282912000:ℚ) (6500122319282,6512920378170), powerIntervalFromScaled (44264759951/51394944000:ℚ) (7210271171649,7221047824057)⟩,⟨powerIntervalFromScaled (350669211041831759/1000000000000000000:ℚ) (2168378457944,2173143162426), powerIntervalFromScaled (448833301285329659/1000000000000000000:ℚ) (3108071981879,3113291658926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5323818147507,5339164904658), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6022010871713,6035972905585)⟩,⟨powerIntervalFromScaled (469176702889031759/1000000000000000000:ℚ) (3315685557299,3320945538936), powerIntervalFromScaled (566463718462829659/1000000000000000000:ℚ) (4364638618836,4369837574924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7267484608312,7278084103744), powerIntervalFromScaled (7775931249/8565824000:ℚ) (8090648825395,8098480081716)⟩,⟨powerIntervalFromScaled (262925985275931759/1000000000000000000:ℚ) (1424630023347,1428621904119), powerIntervalFromScaled (372097072382329659/1000000000000000000:ℚ) (2364338096991,2369239038624)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (255783653189,260101449890), powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544)⟩ ![
    ⟨⟨powerIntervalFromScaled (44264759951/51394944000:ℚ) (7210271171649,7221047824057), powerIntervalFromScaled (23155819133/25697472000:ℚ) (7960598974059,7968893978473)⟩,⟨powerIntervalFromScaled (30146922175005459/100000000000000000:ℚ) (1739256410500,1743630214600), powerIntervalFromScaled (394793649770474121/1000000000000000000:ℚ) (2577619775499,2582642507331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6022010871713,6035972905585), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6767186630561,6779263988814)⟩,⟨powerIntervalFromScaled (42043222071595459/100000000000000000:ℚ) (2825396963918,2830529447399), powerIntervalFromScaled (513619679764074121/1000000000000000000:ℚ) (3783628344741,3788912342692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7775931249/8565824000:ℚ) (8090648825395,8098480081716), powerIntervalFromScaled (814772927/856582400:ℚ) (8962015703256,8966501513318)⟩,⟨powerIntervalFromScaled (20170846826555459/100000000000000000:ℚ) (967810315556,971061120015), powerIntervalFromScaled (306755884395874121/1000000000000000000:ℚ) (1783925866015,1788346882432)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (105252623191,107464204544), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (23155819133/25697472000:ℚ) (7960598974059,7968893978473), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745)⟩,⟨powerIntervalFromScaled (4908388979477427/31250000000000000:ℚ) (671927497566,674537781183), powerIntervalFromScaled (165815051297162769/500000000000000000:ℚ) (1998805031162,2003431363052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6767186630561,6779263988814), powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728)⟩,⟨powerIntervalFromScaled (1073689384941319/3906250000000000:ℚ) (1519965009259,1524082259190), powerIntervalFromScaled (225485668472062769/500000000000000000:ℚ) (3129692464887,3134917246171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (814772927/856582400:ℚ) (8962015703256,8966501513318), powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192)⟩,⟨powerIntervalFromScaled (119004964447569/3906250000000000:ℚ) (61419004214,61869781240), powerIntervalFromScaled (115744214837312769/500000000000000000:ℚ) (1183120454158,1186752114954)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9583165916705,9585029217745), powerIntervalFromScaled (14648227039/12848736000:ℚ) (13307477845322,13324931907384)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (224289414881968241/1000000000000000000:ℚ) (1129833999047,1133377091066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8400380110101,8407068865728), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12239023791606,12250372290700)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (342567995542368241/1000000000000000000:ℚ) (2095694054206,2100401872499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10847014748427,10851060982192), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15196313775478,15225512285644)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (987153071411/2500000000000:ℚ) (2578263421106,2583286481004)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (480273494151,486977862289), powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485)⟩ ![
    ⟨⟨powerIntervalFromScaled (14648227039/12848736000:ℚ) (13307477845322,13324931907384), powerIntervalFromScaled (31343332393/25697472000:ℚ) (15418260949467,15448913423358)⟩,⟨powerIntervalFromScaled (14028318353238207/200000000000000000:ℚ) (207303499980,208460533301), powerIntervalFromScaled (363041380673885881/1000000000000000000:ℚ) (2280873209062,2285719094441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12239023791606,12250372290700), powerIntervalFromScaled (894817157/755808000:ℚ) (14449198035868,14473613514701)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (265511389808185881/1000000000000000000:ℚ) (1445110702704,1449130269719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15196313775478,15225512285644), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17670613104088,17716821103936)⟩,⟨powerIntervalFromScaled (51805036956358207/200000000000000000:ℚ) (1393903839309,1397853387773), powerIntervalFromScaled (589832148731685881/1000000000000000000:ℚ) (4629754896518,4634877177564)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1167154842688,1178658964485), powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395)⟩ ![
    ⟨⟨powerIntervalFromScaled (31343332393/25697472000:ℚ) (15418260949467,15448913423358), powerIntervalFromScaled (64733543101/51394944000:ℚ) (16536956292590,16575157672820)⟩,⟨powerIntervalFromScaled (45626452351267449/200000000000000000:ℚ) (1158182339694,1161772989652), powerIntervalFromScaled (6221982544170577/15625000000000000:ℚ) (2610191762765,2615230807978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14449198035868,14473613514701), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15629054792571,15661101827909)⟩,⟨powerIntervalFromScaled (26245194079287449/200000000000000000:ℚ) (516941878172,519145513153), powerIntervalFromScaled (9587540572994279/31250000000000000:ℚ) (1784311130037,1788732546598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17670613104088,17716821103936), powerIntervalFromScaled (11493911459/8565824000:ℚ) (18983800755995,19039702323206)⟩,⟨powerIntervalFromScaled (90673495443687449/200000000000000000:ℚ) (3153978913459,3159209172616), powerIntervalFromScaled (5036416780199351/7812500000000000:ℚ) (5270709467982,5275558583266)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1635844226742,1649423451395), powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662)⟩ ![
    ⟨⟨powerIntervalFromScaled (64733543101/51394944000:ℚ) (16536956292590,16575157672820), powerIntervalFromScaled (131513964517/102789888000:ℚ) (17112238316794,17154459331474)⟩,⟨powerIntervalFromScaled (154906291427699461/500000000000000000:ℚ) (1809915297544,1814363040389), powerIntervalFromScaled (201641707770965701/500000000000000000:ℚ) (2658873557204,2663935897888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15629054792571,15661101827909), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16237819329180,16273966899160)⟩,⟨powerIntervalFromScaled (109511216426749461/500000000000000000:ℚ) (1091340903713,1094817775757), powerIntervalFromScaled (157617086155265701/500000000000000000:ℚ) (1856301693535,1860795809975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (18983800755995,19039702323206), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19659537383505,19720592567210)⟩,⟨powerIntervalFromScaled (277248514597949461/500000000000000000:ℚ) (4230793255623,4236022224052), powerIntervalFromScaled (329948369557765701/500000000000000000:ℚ) (5453393044216,5458143179152)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1902660949788,1917131892662), powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728)⟩ ![
    ⟨⟨powerIntervalFromScaled (131513964517/102789888000:ℚ) (17112238316794,17154459331474), powerIntervalFromScaled (2782517559/2141456000:ℚ) (17698183461991,17744590456872)⟩,⟨powerIntervalFromScaled (41834999525936771/125000000000000000:ℚ) (2025676128307,2030325722317), powerIntervalFromScaled (108051968260139257/250000000000000000:ℚ) (2941570227251,2946743242996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16237819329180,16273966899160), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198)⟩,⟨powerIntervalFromScaled (30904762180761771/125000000000000000:ℚ) (1302350732096,1306168283593), powerIntervalFromScaled (86928112243289257/250000000000000000:ℚ) (2141760025515,2146504309812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19659537383505,19720592567210), powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814)⟩,⟨powerIntervalFromScaled (73676237859824271/125000000000000000:ℚ) (4624921034420,4630044912436), powerIntervalFromScaled (174799763033689257/250000000000000000:ℚ) (5933580084593,5938028889288)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2191514303289,2206757490728), powerIntervalFromScaled (33/64:ℚ) (2344290271583,2359869817094)⟩ ![
    ⟨⟨powerIntervalFromScaled (2782517559/2141456000:ℚ) (17698183461991,17744590456872), powerIntervalFromScaled (269168563979/205579776000:ℚ) (17995163996126,18043727030511)⟩,⟨powerIntervalFromScaled (188004093397613357/500000000000000000:ℚ) (2400676700237,2405600280199), powerIntervalFromScaled (429547826583502759/1000000000000000000:ℚ) (2915198885238,2920363287903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16859194466423,16899636216198), powerIntervalFromScaled (131733679919/102789888000:ℚ) (17174623270565,17217285607866)⟩,⟨powerIntervalFromScaled (146054643619213357/500000000000000000:ℚ) (1661049934577,1665337082505), powerIntervalFromScaled (346903684319002759/1000000000000000000:ℚ) (2134497101296,2139235731575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20348085305289,20414502247814), powerIntervalFromScaled (47834635941/34263296000:ℚ) (20697174915956,20766351621870)⟩,⟨powerIntervalFromScaled (320499185562513357/500000000000000000:ℚ) (5227080463574,5231951884968), powerIntervalFromScaled (701810285719402759/1000000000000000000:ℚ) (5965932291928,5970358737069)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2344290271583,2359869817094), powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391)⟩ ![
    ⟨⟨powerIntervalFromScaled (269168563979/205579776000:ℚ) (17995163996126,18043727030511), powerIntervalFromScaled (135607721147/102789888000:ℚ) (18294821413177,18345582874439)⟩,⟨powerIntervalFromScaled (387811303086004321/1000000000000000000:ℚ) (2511390534673,2516378264562), powerIntervalFromScaled (442505017807756673/1000000000000000000:ℚ) (3044355433277,3049558805832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131733679919/102789888000:ℚ) (17174623270565,17217285607866), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17493219368479,17538151757389)⟩,⟨powerIntervalFromScaled (305757230529904321/1000000000000000000:ℚ) (1775460515944,1779872709829), powerIntervalFromScaled (361761906102756673/1000000000000000000:ℚ) (2269156763474,2273994572641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47834635941/34263296000:ℚ) (20697174915956,20766351621870), powerIntervalFromScaled (1417836293/1007744000:ℚ) (21049480988807,21121470486914)⟩,⟨powerIntervalFromScaled (658012395069004321/1000000000000000000:ℚ) (5430692463384,5435455381759), powerIntervalFromScaled (720093779055256673/1000000000000000000:ℚ) (6193999931326,6198261686397)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2502676325199,2518556487391), powerIntervalFromScaled (35/64:ℚ) (2666704379162,2682847539836)⟩ ![
    ⟨⟨powerIntervalFromScaled (135607721147/102789888000:ℚ) (18294821413177,18345582874439), powerIntervalFromScaled (91087440203/68526592000:ℚ) (18597159365918,18650161905564)⟩,⟨powerIntervalFromScaled (99812526774483529/250000000000000000:ℚ) (2620172731967,2625216658837), powerIntervalFromScaled (455101884040033969/1000000000000000000:ℚ) (3171595049578,3176829113914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17493219368479,17538151757389), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17814987570707,17862239822079)⟩,⟨powerIntervalFromScaled (79772475657033529/250000000000000000:ℚ) (1889514572323,1894040866455), powerIntervalFromScaled (376309675691533969/1000000000000000000:ℚ) (2403485095124,2408410391615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (21049480988807,21121470486914), powerIntervalFromScaled (48578231983/34263296000:ℚ) (21405008009637,21479863656203)⟩,⟨powerIntervalFromScaled (168679016165233529/250000000000000000:ℚ) (5632954087570,5637598372223), powerIntervalFromScaled (738072059103933969/1000000000000000000:ℚ) (6420866065237,6424952040201)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2666704379162,2682847539836), powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531)⟩ ![
    ⟨⟨powerIntervalFromScaled (91087440203/68526592000:ℚ) (18597159365918,18650161905564), powerIntervalFromScaled (68827299731/51394944000:ℚ) (18902181484590,18957468016926)⟩,⟨powerIntervalFromScaled (410321657484295661/1000000000000000000:ℚ) (2726833289946,2731926014631), powerIntervalFromScaled (233667607779440211/500000000000000000:ℚ) (3296719159790,3301976252547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17814987570707,17862239822079), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18139932654785,18189554924292)⟩,⟨powerIntervalFromScaled (332104477963195661/1000000000000000000:ℚ) (2002977101962,2007607079456), powerIntervalFromScaled (195271953147740211/500000000000000000:ℚ) (2537245347691,2542247036751)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (21405008009637,21479863656203), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21763760435961,21841535913017)⟩,⟨powerIntervalFromScaled (691106521856195661/1000000000000000000:ℚ) (5833668900376,5838185152615), powerIntervalFromScaled (377871002583990211/500000000000000000:ℚ) (6646325661340,6650225548781)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2836405596810,2852772296531), powerIntervalFromScaled (73/128:ℚ) (2923393184544,2939856290440)⟩ ![
    ⟨⟨powerIntervalFromScaled (68827299731/51394944000:ℚ) (18902181484590,18957468016926), powerIntervalFromScaled (184221758721/137053184000:ℚ) (19055700234513,19112144937821)⟩,⟨powerIntervalFromScaled (10775087361059291/25000000000000000:ℚ) (2929620928820,2934790084093), powerIntervalFromScaled (46366587103543311/100000000000000000:ℚ) (3259028941675,3264279827612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18139932654785,18189554924292), powerIntervalFromScaled (271275118279/205579776000:ℚ) (18303598011596,18354424205778)⟩,⟨powerIntervalFromScaled (8869465286546791/25000000000000000:ℚ) (2205544799055,2210337231212), powerIntervalFromScaled (38789379783113311/100000000000000000:ℚ) (2512169847616,2517158003830)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21763760435961,21841535913017), powerIntervalFromScaled (98271858029/68526592000:ℚ) (21944347561519,22023603185926)⟩,⟨powerIntervalFromScaled (17929034739486791/25000000000000000:ℚ) (6157240541229,6161529667020), powerIntervalFromScaled (75481169584593311/100000000000000000:ℚ) (6634394481468,6638304494850)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (2923393184544,2939856290440), powerIntervalFromScaled (37/64:ℚ) (3011810428243,3028359400294)⟩ ![
    ⟨⟨powerIntervalFromScaled (184221758721/137053184000:ℚ) (19055700234513,19112144937821), powerIntervalFromScaled (16315063367/12092928000:ℚ) (19209891377202,19267505078010)⟩,⟨powerIntervalFromScaled (218187481119772957/500000000000000000:ℚ) (2983031976264,2988217848219), powerIntervalFromScaled (14668511930411177/31250000000000000:ℚ) (3317909179167,3323169489275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (271275118279/205579776000:ℚ) (18303598011596,18354424205778), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18468059365742,18520102151954)⟩,⟨powerIntervalFromScaled (180582369973922957/500000000000000000:ℚ) (2263694873183,2268528887757), powerIntervalFromScaled (12332877786486177/31250000000000000:ℚ) (2576271663401,2581293707350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98271858029/68526592000:ℚ) (21944347561519,22023603185926), powerIntervalFromScaled (1972873121/1370531840:ℚ) (22125742697403,22206492011072)⟩,⟨powerIntervalFromScaled (362619847470072957/500000000000000000:ℚ) (6258673343070,6262886184204), powerIntervalFromScaled (23852846096229927/31250000000000000:ℚ) (6743391005077,6747207376534)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3011810428243,3028359400294), powerIntervalFromScaled (75/128:ℚ) (3101661028549,3118285105878)⟩ ![
    ⟨⟨powerIntervalFromScaled (16315063367/12092928000:ℚ) (19209891377202,19267505078010), powerIntervalFromScaled (556759032793/411159552000:ℚ) (19364755360234,19423548917552)⟩,⟨powerIntervalFromScaled (220826622307721909/500000000000000000:ℚ) (3035811066066,3041012107418), powerIntervalFromScaled (475026041572665133/1000000000000000000:ℚ) (3376157176297,3381425332686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18468059365742,18520102151954), powerIntervalFromScaled (54701181281/41115955200:ℚ) (18633317305351,18686589393517)⟩,⟨powerIntervalFromScaled (183735021734721909/500000000000000000:ℚ) (2321573640147,2326446911395), powerIntervalFromScaled (401330089169165133/1000000000000000000:ℚ) (2640108512202,2645162026293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (22125742697403,22206492011072), powerIntervalFromScaled (99015454071/68526592000:ℚ) (22307946393020,22390202978118)⟩,⟨powerIntervalFromScaled (366619188317771909/500000000000000000:ℚ) (6359618337525,6363752918998), powerIntervalFromScaled (771691447629265133/1000000000000000000:ℚ) (6851921061651,6855641680438)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3101661028549,3118285105878), powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629)⟩ ![
    ⟨⟨powerIntervalFromScaled (556759032793/411159552000:ℚ) (19364755360234,19423548917552), powerIntervalFromScaled (46567159259/34263296000:ℚ) (19520292629834,19580276935073)⟩,⟨powerIntervalFromScaled (446837998240356299/1000000000000000000:ℚ) (3087937424277,3093152153668), powerIntervalFromScaled (480566480978857819/1000000000000000000:ℚ) (3433751260527,3439025755979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54701181281/41115955200:ℚ) (18633317305351,18686589393517), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18799372416582,18853886559073)⟩,⟨powerIntervalFromScaled (373694192752056299/1000000000000000000:ℚ) (2379156063337,2384066332512), powerIntervalFromScaled (407927443378857819/1000000000000000000:ℚ) (2703654778547,2708737416889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99015454071/68526592000:ℚ) (22307946393020,22390202978118), powerIntervalFromScaled (24846813023/17131648000:ℚ) (22490959196085,22574736674928)⟩,⟨powerIntervalFromScaled (741157101518956299/1000000000000000000:ℚ) (6460053104393,6464107540085), powerIntervalFromScaled (780012454964357819/1000000000000000000:ℚ) (6959961380435,6963584228939)⟩⟩]))

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3192948645810,3209636848629), powerIntervalFromScaled (77/128:ℚ) (3285676901055,3302418032559)⟩ ![
    ⟨⟨powerIntervalFromScaled (46567159259/34263296000:ℚ) (19520292629834,19580276935073), powerIntervalFromScaled (560852789423/411159552000:ℚ) (19676503630882,19737689607773)⟩,⟨powerIntervalFromScaled (451928883869754129/1000000000000000000:ℚ) (3139390746352,3144617747456), powerIntervalFromScaled (48601333493795211/100000000000000000:ℚ) (3490670219141,3495949616232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18799372416582,18853886559073), powerIntervalFromScaled (275736694531/205579776000:ℚ) (18966225283635,19021994275156)⟩,⟨powerIntervalFromScaled (379836862544554129/1000000000000000000:ℚ) (2436417709797,2441362784784), powerIntervalFromScaled (41444380167625211/100000000000000000:ℚ) (2766885425920,2771994913937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (22490959196085,22574736674928), powerIntervalFromScaled (99759050113/68526592000:ℚ) (22674781652626,22760093687581)⟩,⟨powerIntervalFromScaled (748995540494854129/1000000000000000000:ℚ) (6559955569996,6563928061990), powerIntervalFromScaled (78825374291875211/100000000000000000:ℚ) (7067489033468,7071012186565)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3285676901055,3302418032559), powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145)⟩ ![
    ⟨⟨powerIntervalFromScaled (560852789423/411159552000:ℚ) (19676503630882,19737689607773), powerIntervalFromScaled (281449833869/205579776000:ℚ) (19833388806927,19895787411443)⟩,⟨powerIntervalFromScaled (91385113248924699/200000000000000000:ℚ) (3190151186371,3195389106968), powerIntervalFromScaled (98273248537845741/200000000000000000:ℚ) (3546893288983,3552176219180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (275736694531/205579776000:ℚ) (18966225283635,19021994275156), powerIntervalFromScaled (138426044297/102789888000:ℚ) (19133876488768,19190913166241)⟩,⟨powerIntervalFromScaled (77179546303984699/200000000000000000:ℚ) (2493334727410,2498312482309), powerIntervalFromScaled (84175763633805741/200000000000000000:ℚ) (2829775975820,2834910109824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99759050113/68526592000:ℚ) (22674781652626,22760093687581), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22859414307001,22946274600383)⟩,⟨powerIntervalFromScaled (151350673683804699/200000000000000000:ℚ) (6659303999892,6663192837783), powerIntervalFromScaled (159282992316645741/200000000000000000:ℚ) (7174481428525,7177903052924)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3379849376918,3396632025145), powerIntervalFromScaled (79/128:ℚ) (3475469618542,3492282158191)⟩ ![
    ⟨⟨powerIntervalFromScaled (281449833869/205579776000:ℚ) (19833388806927,19895787411443), powerIntervalFromScaled (188315515351/137053184000:ℚ) (19990948600190,20054570820466)⟩,⟨powerIntervalFromScaled (461827713995659121/1000000000000000000:ℚ) (3240199346920,3245446897959), powerIntervalFromScaled (248312423830467029/500000000000000000:ℚ) (3602400146805,3607685309545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (19133876488768,19190913166241), powerIntervalFromScaled (277967482657/205579776000:ℚ) (19302326612311,19360643854760)⟩,⟨powerIntervalFromScaled (391876482179759121/1000000000000000000:ℚ) (2549883823711,2554892198383), powerIntervalFromScaled (213616075545167029/500000000000000000:ℚ) (2892302488296,2897459135022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22859414307001,22946274600383), powerIntervalFromScaled (20100529231/13705318400:ℚ) (23044857701905,23133279995879)⟩,⟨powerIntervalFromScaled (764430264003059121/1000000000000000000:ℚ) (6758076991952,6761880552142), powerIntervalFromScaled (402247882601117029/500000000000000000:ℚ) (7280916302419,7284234655985)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3475469618542,3492282158191), powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654)⟩ ![
    ⟨⟨powerIntervalFromScaled (188315515351/137053184000:ℚ) (19990948600190,20054570820466), powerIntervalFromScaled (35437089023/25697472000:ℚ) (20149183451577,20214040307831)⟩,⟨powerIntervalFromScaled (233317499775208537/500000000000000000:ℚ) (3289516269593,3294772224229), powerIntervalFromScaled (250894398684868601/500000000000000000:ℚ) (3657170900195,3662457061939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (277967482657/205579776000:ℚ) (19302326612311,19360643854760), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19471576232680,19531186961120)⟩,⟨powerIntervalFromScaled (198886400381258537/500000000000000000:ℚ) (2606042246197,2611079245773), powerIntervalFromScaled (216751731349318601/500000000000000000:ℚ) (2954441543793,2959618639895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20100529231/13705318400:ℚ) (23044857701905,23133279995879), powerIntervalFromScaled (6304652761/4282912000:ℚ) (23231112378385,23321110454863)⟩,⟨powerIntervalFromScaled (386012954860958537/500000000000000000:ℚ) (6856253469753,6859970214740), powerIntervalFromScaled (406247906036468601/500000000000000000:ℚ) (7386771714581,7389985145655)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3572541134443,3589371728654), powerIntervalFromScaled (81/128:ℚ) (3671067397343,3687903999442)⟩ ![
    ⟨⟨powerIntervalFromScaled (35437089023/25697472000:ℚ) (20149183451577,20214040307831), powerIntervalFromScaled (569040302683/411159552000:ℚ) (20308093800684,20374196345140)⟩,⟨powerIntervalFromScaled (235673549522312551/500000000000000000:ℚ) (3338083426074,3343346618684), powerIntervalFromScaled (506857743323997333/1000000000000000000:ℚ) (3711186079044,3716472072313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19471576232680,19531186961120), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19641625926391,19702543103711)⟩,⟨powerIntervalFromScaled (201793188577462551/500000000000000000:ℚ) (2661787763998,2666851458348), powerIntervalFromScaled (439692419181097333/1000000000000000000:ℚ) (3016170226210,3021365777736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (23231112378385,23321110454863), powerIntervalFromScaled (101246242197/68526592000:ℚ) (23418178875847,23509766556394)⟩,⟨powerIntervalFromScaled (389769995862712551/500000000000000000:ℚ) (6953812676293,6957441153945), powerIntervalFromScaled (820414764449397333/1000000000000000000:ℚ) (7492026040961,7495132987670)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3671067397343,3687903999442), powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191)⟩ ![
    ⟨⟨powerIntervalFromScaled (569040302683/411159552000:ℚ) (20308093800684,20374196345140), powerIntervalFromScaled (95181196833/68526592000:ℚ) (20467680085809,20535039402620)⟩,⟨powerIntervalFromScaled (475963692235061121/1000000000000000000:ℚ) (3385882709748,3391152034932), powerIntervalFromScaled (511831340931027233/1000000000000000000:ℚ) (3764426627516,3769711349914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19641625926391,19702543103711), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19812476268072,19874712898928)⟩,⟨powerIntervalFromScaled (409316904805761121/1000000000000000000:ℚ) (2717098650786,2722187173965), powerIntervalFromScaled (445798690561827233/1000000000000000000:ℚ) (3077466107097,3082678188921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101246242197/68526592000:ℚ) (23418178875847,23509766556394), powerIntervalFromScaled (50809020109/34263296000:ℚ) (23606057732071,23699248877802)⟩,⟨powerIntervalFromScaled (786972199751361121/1000000000000000000:ℚ) (7050734167973,7054273010791), powerIntervalFromScaled (828252288449227233/1000000000000000000:ℚ) (7596657968200,7599656957745)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3771051844978,3787882200191), powerIntervalFromScaled (83/128:ℚ) (3872497880873,3889309527998)⟩ ![
    ⟨⟨powerIntervalFromScaled (95181196833/68526592000:ℚ) (20467680085809,20535039402620), powerIntervalFromScaled (573134059313/411159552000:ℚ) (20627942743960,20696569949129)⟩,⟨powerIntervalFromScaled (240242231209046769/500000000000000000:ℚ) (3432896427830,3438170839396), powerIntervalFromScaled (258354624703287959/500000000000000000:ℚ) (3816873896484,3822156309697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19812476268072,19874712898928), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19984127830482,20047696961177)⟩,⟨powerIntervalFromScaled (207482040322196769/500000000000000000:ℚ) (2771953668846,2777065218499), powerIntervalFromScaled (225910975305687959/500000000000000000:ℚ) (3138307230846,3143533986083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (23606057732071,23699248877802), powerIntervalFromScaled (101989838239/68526592000:ℚ) (23794749483220,23889557994705)⟩,⟨powerIntervalFromScaled (397161113522146769/500000000000000000:ℚ) (7146997808895,7150445733271), powerIntervalFromScaled (418004026982087959/500000000000000000:ℚ) (7700646488068,7703536136012)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3872497880873,3889309527998), powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151)⟩ ![
    ⟨⟨powerIntervalFromScaled (573134059313/411159552000:ℚ) (20627942743960,20696569949129), powerIntervalFromScaled (143795234407/102789888000:ℚ) (20788882210860,20858788452164)⟩,⟨powerIntervalFromScaled (484909096348159881/1000000000000000000:ℚ) (3479107293954,3484385803880), powerIntervalFromScaled (521491131688232663/1000000000000000000:ℚ) (3868509636416,3873788765196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19984127830482,20047696961177), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20156581184517,20221495902899)⟩,⟨powerIntervalFromScaled (420527605000359881/1000000000000000000:ℚ) (2826332054175,2831464890925), powerIntervalFromScaled (457761876761732663/1000000000000000000:ℚ) (3198672100860,3203911740249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101989838239/68526592000:ℚ) (23794749483220,23889557994705), powerIntervalFromScaled (5118081813/3426329600:ℚ) (23984254663850,24080694481014)⟩,⟨powerIntervalFromScaled (801589770274159881/1000000000000000000:ℚ) (7242583765371,7245939570832), powerIntervalFromScaled (843681734573232663/1000000000000000000:ℚ) (7803970892142,7806749901685)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3975408875099,3992189148151), powerIntervalFromScaled (85/128:ℚ) (4079788164994,4096524194815)⟩ ![
    ⟨⟨powerIntervalFromScaled (143795234407/102789888000:ℚ) (20788882210860,20858788452164), powerIntervalFromScaled (192409271981/137053184000:ℚ) (20950498920960,21021695377874)⟩,⟨powerIntervalFromScaled (97847456832181453/200000000000000000:ℚ) (3524498421213,3529780098598), powerIntervalFromScaled (526176654351360869/1000000000000000000:ℚ) (3919315990669,3924590921800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20156581184517,20221495902899), powerIntervalFromScaled (56931969407/41115955200:ℚ) (20329836899229,20396110334576)⟩,⟨powerIntervalFromScaled (85201436305321453/200000000000000000:ℚ) (2880213502556,2885365949359), powerIntervalFromScaled (463618150021560869/1000000000000000000:ℚ) (3258539666564,3263790467828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (23984254663850,24080694481014), powerIntervalFromScaled (6043143193/4030976000:ℚ) (24174573806922,24272658908951)⟩,⟨powerIntervalFromScaled (161754905891981453/200000000000000000:ℚ) (7337472500722,7340735069167), powerIntervalFromScaled (851273007459060869/1000000000000000000:ℚ) (7906610766732,7909277927973)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4079788164994,4096524194815), powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707)⟩ ![
    ⟨⟨powerIntervalFromScaled (192409271981/137053184000:ℚ) (20950498920960,21021695377874), powerIntervalFromScaled (289637347129/205579776000:ℚ) (21112793307444,21185291191066)⟩,⟨powerIntervalFromScaled (493468719298373317/1000000000000000000:ℚ) (3569053315609,3574337285610), powerIntervalFromScaled (265382743764195807/500000000000000000:ℚ) (3969275489178,3974545370433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (20329836899229,20396110334576), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20503895541838,20571540864748)⟩,⟨powerIntervalFromScaled (431402517125273317/1000000000000000000:ℚ) (2933578156530,2938748598008), powerIntervalFromScaled (234695227448295807/500000000000000000:ℚ) (3317889311240,3323149618422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6043143193/4030976000:ℚ) (24174573806922,24272658908951), powerIntervalFromScaled (51552616151/34263296000:ℚ) (24365707443811,24465451849057)⟩,⟨powerIntervalFromScaled (815876207894573317/1000000000000000000:ℚ) (7431644770277,7434813065209), powerIntervalFromScaled (429390776663745807/500000000000000000:ℚ) (8008545988028,8011100177225)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4185639055866,4202317771707), powerIntervalFromScaled (87/128:ℚ) (4292964821674,4309572952744)⟩ ![
    ⟨⟨powerIntervalFromScaled (289637347129/205579776000:ℚ) (21112793307444,21185291191066), powerIntervalFromScaled (581321572573/411159552000:ℚ) (21275765802239,21349576355212)⟩,⟨powerIntervalFromScaled (62200387304551483/125000000000000000:ℚ) (3612755869904,3618041312651), powerIntervalFromScaled (267628652415123523/500000000000000000:ℚ) (4018371042512,4023635081586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20503895541838,20571540864748), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20678757677743,20747788100027)⟩,⟨powerIntervalFromScaled (54589165234476483/125000000000000000:ℚ) (2986406593172,2991593474924), powerIntervalFromScaled (237539239655873523/500000000000000000:ℚ) (3376700840600,3381969063386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (24365707443811,24465451849057), powerIntervalFromScaled (103477030323/68526592000:ℚ) (24557656104318,24659073870200)⟩,⟨powerIntervalFromScaled (102861814009138983/125000000000000000:ℚ) (7525081616618,7528154682356), powerIntervalFromScaled (433103528164523523/500000000000000000:ℚ) (8109756717455,8112196896265)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4292964821674,4309572952744), powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671)⟩ ![
    ⟨⟨powerIntervalFromScaled (581321572573/411159552000:ℚ) (21275765802239,21349576355212), powerIntervalFromScaled (24307018787/17131648000:ℚ) (21439416836022,21514551332460)⟩,⟨powerIntervalFromScaled (501640121414874001/1000000000000000000:ℚ) (3655590357831,3660876507335), powerIntervalFromScaled (269825891635322347/500000000000000000:ℚ) (4066585936276,4071843399707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20678757677743,20747788100027), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20854423870536,20924852645111)⟩,⟨powerIntervalFromScaled (441939308965274001/1000000000000000000:ℚ) (3038679812641,3043881640535), powerIntervalFromScaled (240340957267872347/500000000000000000:ℚ) (3434954472057,3440229085064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103477030323/68526592000:ℚ) (24557656104318,24659073870200), powerIntervalFromScaled (12981103543/8565824000:ℚ) (24750420316680,24853525539591)⟩,⟨powerIntervalFromScaled (829829151622774001/1000000000000000000:ℚ) (7617764365016,7620741325913), powerIntervalFromScaled (436774601991872347/500000000000000000:ℚ) (8210223397231,8212548611952)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4401768705684,4418292782671), powerIntervalFromScaled (89/128:ℚ) (4512053921102,4528480277668)⟩ ![
    ⟨⟨powerIntervalFromScaled (24307018787/17131648000:ℚ) (21439416836022,21514551332460), powerIntervalFromScaled (585415329203/411159552000:ℚ) (21603746838227,21680216583644)⟩,⟨powerIntervalFromScaled (126394872792464327/250000000000000000:ℚ) (3697541428659,3702827571702), powerIntervalFromScaled (135987150798280251/250000000000000000:ℚ) (4113903825841,4119154037923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20854423870536,20924852645111), powerIntervalFromScaled (289121423287/205579776000:ℚ) (21030894682018,21102735102796)⟩,⟨powerIntervalFromScaled (111770048655314327/250000000000000000:ℚ) (3090379227432,3095594566870), powerIntervalFromScaled (121550113777080251/250000000000000000:ℚ) (3492630824621,3497910366681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (24750420316680,24853525539591), powerIntervalFromScaled (20844125273/13705318400:ℚ) (24944000607581,25048807422794)⟩,⟨powerIntervalFromScaled (209169959808914327/250000000000000000:ℚ) (7709674619080,7712554678725), powerIntervalFromScaled (220201921777030251/250000000000000000:ℚ) (8309926746124,8312136126921)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4512053921102,4528480277668), powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939)⟩ ![
    ⟨⟨powerIntervalFromScaled (585415329203/411159552000:ℚ) (21603746838227,21680216583644), powerIntervalFromScaled (293731103759/205579776000:ℚ) (21768756237055,21846572568287)⟩,⟨powerIntervalFromScaled (509420913667984909/1000000000000000000:ℚ) (3738594102086,3743879577100), powerIntervalFromScaled (274073724099974281/500000000000000000:ℚ) (4160308731387,4165551073062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (21030894682018,21102735102796), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21208170672205,21281436073989)⟩,⟨powerIntervalFromScaled (452135698047084909/1000000000000000000:ℚ) (3141486652277,3146714127449), powerIntervalFromScaled (245816899385074281/500000000000000000:ℚ) (3549710909414,3554993982828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20844125273/13705318400:ℚ) (24944000607581,25048807422794), powerIntervalFromScaled (52296212193/34263296000:ℚ) (25138397502158,25244920083731)⟩,⟨powerIntervalFromScaled (843446290603384909/1000000000000000000:ℚ) (7800794256588,7803576697000), powerIntervalFromScaled (443991099872174281/500000000000000000:ℚ) (8408847755377,8410940515504)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4623823651692,4640138425939), powerIntervalFromScaled (91/128:ℚ) (4737081052374,4753270188278)⟩ ![
    ⟨⟨powerIntervalFromScaled (293731103759/205579776000:ℚ) (21768756237055,21846572568287), powerIntervalFromScaled (11559001683/8061952000:ℚ) (21934445459483,22013619744615)⟩,⟨powerIntervalFromScaled (256582048921789109/500000000000000000:ℚ) (3778733763453,3784017959383), powerIntervalFromScaled (138062001270961213/250000000000000000:ℚ) (4205785033238,4211018940977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21208170672205,21281436073989), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21386252399346,21460956157725)⟩,⟨powerIntervalFromScaled (228552770679289109/500000000000000000:ℚ) (3191984294655,3197222587773), powerIntervalFromScaled (124245411598711213/250000000000000000:ℚ) (3606176120727,3611461390511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (25138397502158,25244920083731), powerIntervalFromScaled (104964222407/68526592000:ℚ) (25333611524017,25441864084701)⟩,⟨powerIntervalFromScaled (425064112176939109/500000000000000000:ℚ) (7891105425498,7893789606318), powerIntervalFromScaled (223768109773111213/250000000000000000:ℚ) (8506967684825,8508943119837)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4737081052374,4753270188278), powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628)⟩ ![
    ⟨⟨powerIntervalFromScaled (11559001683/8061952000:ℚ) (21934445459483,22013619744615), powerIntervalFromScaled (147888991037/102789888000:ℚ) (22100814931268,22181358569560)⟩,⟨powerIntervalFromScaled (129202188884129767/250000000000000000:ℚ) (3817946159235,3823228514395), powerIntervalFromScaled (278124981880418197/500000000000000000:ℚ) (4250317467470,4255542432141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21386252399346,21460956157725), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21565140419934,21641295951173)⟩,⟨powerIntervalFromScaled (115497362380704767/250000000000000000:ℚ) (3241854745864,3247102596378), powerIntervalFromScaled (251121850961068197/500000000000000000:ℚ) (3662008227585,3667294420693)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104964222407/68526592000:ℚ) (25333611524017,25441864084701), powerIntervalFromScaled (26334005107/17131648000:ℚ) (25529643195239,25639639986383)⟩,⟨powerIntervalFromScaled (214181340497479767/250000000000000000:ℚ) (7980590540131,7983175897802), powerIntervalFromScaled (451039052721568197/500000000000000000:ℚ) (8604268059154,8606125546111)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4851829249797,4867878498628), powerIntervalFromScaled (93/128:ℚ) (4968071342901,4983966264607)⟩ ![
    ⟨⟨powerIntervalFromScaled (147888991037/102789888000:ℚ) (22100814931268,22181358569560), powerIntervalFromScaled (593602842463/411159552000:ℚ) (22267865076956,22349789498774)⟩,⟨powerIntervalFromScaled (520354601433333217/1000000000000000000:ℚ) (3856217392835,3861497393744), powerIntervalFromScaled (560153017207042107/1000000000000000000:ℚ) (4293891121799,4299106687525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21565140419934,21641295951173), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21744835288718,21822456049657)⟩,⟨powerIntervalFromScaled (466787150299933217/1000000000000000000:ℚ) (3291080972635,3296337176432), powerIntervalFromScaled (507419672295342107/1000000000000000000:ℚ) (3717189365823,3722475270360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (25529643195239,25639639986383), powerIntervalFromScaled (105707818449/68526592000:ℚ) (25726493036389,25838248347853)⟩,⟨powerIntervalFromScaled (863237427830433217/1000000000000000000:ℚ) (8069232277525,8071718324466), powerIntervalFromScaled (908998902114942107/1000000000000000000:ℚ) (8700730664341,8702469661006)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4968071342901,4983966264607), powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034)⟩ ![
    ⟨⟨powerIntervalFromScaled (593602842463/411159552000:ℚ) (22267865076956,22349789498774), powerIntervalFromScaled (99274953463/68526592000:ℚ) (22435596319890,22518912986630)⟩,⟨powerIntervalFromScaled (261900676504386927/500000000000000000:ℚ) (3893533920629,3898811100841), powerIntervalFromScaled (563956861395397131/1000000000000000000:ℚ) (4336491431704,4341697194704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21744835288718,21822456049657), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21925337558712,22004437046664)⟩,⟨powerIntervalFromScaled (235749187092486927/500000000000000000:ℚ) (3339646309209,3344909717802), powerIntervalFromScaled (512509267398797131/1000000000000000000:ℚ) (3771702030589,3776986495008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105707818449/68526592000:ℚ) (25726493036389,25838248347853), powerIntervalFromScaled (10607961647/6852659200:ℚ) (25924161566531,26037689726589)⟩,⟨powerIntervalFromScaled (434832074476036927/500000000000000000:ℚ) (8157013573925,8159399897699), powerIntervalFromScaled (915834535391297131/1000000000000000000:ℚ) (8796337544231,8797957588260)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5085810403461,5101536368034), powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428)⟩ ![
    ⟨⟨powerIntervalFromScaled (99274953463/68526592000:ℚ) (22435596319890,22518912986630), powerIntervalFromScaled (597696599093/411159552000:ℚ) (22604009082221,22688729486236)⟩,⟨powerIntervalFromScaled (131787182617587467/250000000000000000:ℚ) (3929882548272,3935156487195), powerIntervalFromScaled (567661195235706491/1000000000000000000:ℚ) (4378104176802,4383299784224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21925337558712,22004437046664), powerIntervalFromScaled (59162757533/41115955200:ℚ) (22106647781213,22187239533854)⟩,⟨powerIntervalFromScaled (119030713588137467/250000000000000000:ℚ) (3387534449897,3392803969596), powerIntervalFromScaled (517512199997506491/1000000000000000000:ℚ) (3825529069278,3830811001559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (25924161566531,26037689726589), powerIntervalFromScaled (106451414491/68526592000:ℚ) (26122649303232,26237964678482)⟩,⟨powerIntervalFromScaled (219001313783612467/250000000000000000:ℚ) (8243917621449,8246203883924), powerIntervalFromScaled (922584714460306491/1000000000000000000:ℚ) (8891070997252,8892571705374)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5205049476613,5220591665428), powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494)⟩ ![
    ⟨⟨powerIntervalFromScaled (597696599093/411159552000:ℚ) (22604009082221,22688729486236), powerIntervalFromScaled (18741983669/12848736000:ℚ) (22773103784907,22859239449440)⟩,⟨powerIntervalFromScaled (265198228352310057/500000000000000000:ℚ) (3965250427260,3970520748958), powerIntervalFromScaled (571265720515828603/1000000000000000000:ℚ) (4418715477445,4423900626184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (22106647781213,22187239533854), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22288766505808,22370864101080)⟩,⟨powerIntervalFromScaled (240330163301910057/500000000000000000:ℚ) (3434729442069,3440004033137), powerIntervalFromScaled (522428185679828603/1000000000000000000:ℚ) (3878653674867,3883932041687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (106451414491/68526592000:ℚ) (26122649303232,26237964678482), powerIntervalFromScaled (3338225391/2141456000:ℚ) (26321956762572,26439073757848)⟩,⟨powerIntervalFromScaled (441130239402860057/500000000000000000:ℚ) (8329927864873,8332113801378), powerIntervalFromScaled (929249151356628603/1000000000000000000:ℚ) (8984913573280,8986294640475)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5325791581361,5341134988494), powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239)⟩ ![
    ⟨⟨powerIntervalFromScaled (18741983669/12848736000:ℚ) (22773103784907,22859239449440), powerIntervalFromScaled (301918617019/205579776000:ℚ) (23113340689296,23202341567785)⟩,⟨powerIntervalFromScaled (519614153830575209/1000000000000000000:ℚ) (3848215637503,3853496175913), powerIntervalFromScaled (591959965940001391/1000000000000000000:ℚ) (4654138251390,4659252366588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22288766505808,22370864101080), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22655431651160,22740581826065)⟩,⟨powerIntervalFromScaled (471180425920675209/1000000000000000000:ℚ) (3336361726693,3341624680155), powerIntervalFromScaled (545783991768001391/1000000000000000000:ℚ) (4134168082829,4139414949969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (26321956762572,26439073757848), powerIntervalFromScaled (53783404277/34263296000:ℚ) (26723032906131,26843796508447)⟩,⟨powerIntervalFromScaled (874499451597075209/1000000000000000000:ℚ) (8223254564986,8225564738485), powerIntervalFromScaled (956105460006201391/1000000000000000000:ℚ) (9366201655537,9367082307804)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5571796833990,5586696917239), powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334)⟩ ![
    ⟨⟨powerIntervalFromScaled (301918617019/205579776000:ℚ) (23113340689296,23202341567785), powerIntervalFromScaled (50660915889/34263296000:ℚ) (23456310377263,23548222931554)⟩,⟨powerIntervalFromScaled (262635547077467077/500000000000000000:ℚ) (3909480520177,3914756338115), powerIntervalFromScaled (59880633598318169/100000000000000000:ℚ) (4732865679088,4737952181925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22655431651160,22740581826065), powerIntervalFromScaled (15069537899/10278988800:ℚ) (23025337357741,23113594904672)⟩,⟨powerIntervalFromScaled (239740095170667077/500000000000000000:ℚ) (3422434901727,3427708261899), powerIntervalFromScaled (55534353329498169/100000000000000000:ℚ) (4240218101728,4245445153552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53783404277/34263296000:ℚ) (26723032906131,26843796508447), powerIntervalFromScaled (27077601149/17131648000:ℚ) (27127394096512,27251862381772)⟩,⟨powerIntervalFromScaled (443120157919217077/500000000000000000:ℚ) (8384797119988,8386918388379), powerIntervalFromScaled (96917028100498169/100000000000000000:ℚ) (9553479954753,9554106607591)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5823849809301,5838244329334), powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756)⟩ ![
    ⟨⟨powerIntervalFromScaled (50660915889/34263296000:ℚ) (23456310377263,23548222931554), powerIntervalFromScaled (306012373649/205579776000:ℚ) (23802016174475,23896887110975)⟩,⟨powerIntervalFromScaled (132630969178551909/250000000000000000:ℚ) (3966640066900,3971910237200), powerIntervalFromScaled (605248991952435531/1000000000000000000:ℚ) (4807328876473,4812387532181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (23025337357741,23113594904672), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23398487961930,23489907991756)⟩,⟨powerIntervalFromScaled (121856643690501909/250000000000000000:ℚ) (3505486408684,3510766862180), powerIntervalFromScaled (564551080030535531/1000000000000000000:ℚ) (4343158185591,4348362359992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (27127394096512,27251862381772), powerIntervalFromScaled (3207470607/2015488000:ℚ) (27535044409845,27663275756621)⟩,⟨powerIntervalFromScaled (224408062159776909/250000000000000000:ℚ) (8542480042771,8544412613510), powerIntervalFromScaled (981887856517035531/1000000000000000000:ℚ) (9736896498966,9737269286277)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6081973767461,6095799031756), powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688)⟩ ![
    ⟨⟨powerIntervalFromScaled (306012373649/205579776000:ℚ) (23802016174475,23896887110975), powerIntervalFromScaled (77014812991/51394944000:ℚ) (24150461388284,24248337656856)⟩,⟨powerIntervalFromScaled (33460650933366933/62500000000000000:ℚ) (4019609783498,4024873663983), powerIntervalFromScaled (611285665902790491/1000000000000000000:ℚ) (4877430597281,4882461523482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23398487961930,23489907991756), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23774887773863,23869525714345)⟩,⟨powerIntervalFromScaled (30938599604960683/62500000000000000:ℚ) (3585406133039,3590690743590), powerIntervalFromScaled (573404471651690491/1000000000000000000:ℚ) (4442867931547,4448046605867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3207470607/2015488000:ℚ) (27535044409845,27663275756621), powerIntervalFromScaled (2744939917/1713164800:ℚ) (27945987899380,28078040987509)⟩,⟨powerIntervalFromScaled (56792077404429433/62500000000000000:ℚ) (8696183961398,8697928577604), powerIntervalFromScaled (994255998968090491/1000000000000000000:ℚ) (9916321861534,9916441512838)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6346191594778,6359382476688), powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086)⟩ ![
    ⟨⟨powerIntervalFromScaled (77014812991/51394944000:ℚ) (24150461388284,24248337656856), powerIntervalFromScaled (103368710093/68526592000:ℚ) (24501649307954,24602578100820)⟩,⟨powerIntervalFromScaled (269904329500247933/500000000000000000:ℚ) (4068310469943,4073567682918), powerIntervalFromScaled (308457065065239859/500000000000000000:ℚ) (4943078687635,4948082334299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23774887773863,23869525714345), powerIntervalFromScaled (154041561179/102789888000:ℚ) (24154541077787,24252452672013)⟩,⟨powerIntervalFromScaled (251125648779197933/500000000000000000:ℚ) (3662089014515,3667375208069), powerIntervalFromScaled (290950793624889859/500000000000000000:ℚ) (4539231781326,4544382757776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (27945987899380,28078040987509), powerIntervalFromScaled (55270596361/34263296000:ℚ) (28360228595763,28496162404966)⟩,⟨powerIntervalFromScaled (459680655055047933/500000000000000000:ℚ) (8845793245261,8847351171397), powerIntervalFromScaled (503136280272539859/500000000000000000:ℚ) (10091498132644,10091630306095)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6616525816868,6629015774086), powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560)⟩ ![
    ⟨⟨powerIntervalFromScaled (103368710093/68526592000:ℚ) (24501649307954,24602578100820), powerIntervalFromScaled (9180970841/6046464000:ℚ) (24855583204871,24959611955529)⟩,⟨powerIntervalFromScaled (13595914863616059/25000000000000000:ℚ) (4112668168824,4117918580243), powerIntervalFromScaled (155533048927628127/250000000000000000:ℚ) (5004186029839,5009163158916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (24154541077787,24252452672013), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24537452132401,24638693437239)⟩,⟨powerIntervalFromScaled (12728144288198559/25000000000000000:ℚ) (3735434912607,3740720462110), powerIntervalFromScaled (147510085970378127/250000000000000000:ℚ) (4632138894862,4637260385636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55270596361/34263296000:ℚ) (28360228595763,28496162404966), powerIntervalFromScaled (27821197191/17131648000:ℚ) (28777770507320,28917644315832)⟩,⟨powerIntervalFromScaled (23242363083138559/25000000000000000:ℚ) (8991195935471,8992568942851), powerIntervalFromScaled (254483857935203127/250000000000000000:ℚ) (10262317598625,10262699717889)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6892998611118,6904719703560), powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451)⟩ ![
    ⟨⟨powerIntervalFromScaled (9180970841/6046464000:ℚ) (24855583204871,24959611955529), powerIntervalFromScaled (13176948551/8565824000:ℚ) (25571701927921,25682073854416)⟩,⟨powerIntervalFromScaled (514985339589393181/1000000000000000000:ℚ) (3798312352868,3803595702365), powerIntervalFromScaled (331600412532217129/500000000000000000:ℚ) (5493268970411,5497996321924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24537452132401,24638693437239), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25313064402768,25421134546922)⟩,⟨powerIntervalFromScaled (483172232342393181/1000000000000000000:ℚ) (3460944327838,3466221332713), powerIntervalFromScaled (318553447157517129/500000000000000000:ℚ) (5180854973407,5185749458090)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (28777770507320,28917644315832), powerIntervalFromScaled (7048248803/4282912000:ℚ) (29622773899280,29770706728409)⟩,⟨powerIntervalFromScaled (907204069834293181/1000000000000000000:ℚ) (8675681682913,8677451596730), powerIntervalFromScaled (536032056231867129/500000000000000000:ℚ) (11066752340880,11068365481690)⟩⟩])

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7464446954724,7474420992451), powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011)⟩ ![
    ⟨⟨powerIntervalFromScaled (13176948551/8565824000:ℚ) (25571701927921,25682073854416), powerIntervalFromScaled (160170260927/102789888000:ℚ) (26298843379122,26415751084183)⟩,⟨powerIntervalFromScaled (519587008375256541/1000000000000000000:ℚ) (3847922385505,3853202943159), powerIntervalFromScaled (168031722445257311/250000000000000000:ℚ) (5601450174771,5606113632511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25313064402768,25421134546922), powerIntervalFromScaled (4694662691/3023232000:ℚ) (26101758156196,26216885094616)⟩,⟨powerIntervalFromScaled (493723255859956541/1000000000000000000:ℚ) (3571739065572,3577023148147), powerIntervalFromScaled (163060072706082311/250000000000000000:ℚ) (5361341917294,5366143043302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (29622773899280,29770706728409), powerIntervalFromScaled (28564793233/17131648000:ℚ) (30481029705650,30637262216921)⟩,⟨powerIntervalFromScaled (924694205511156541/1000000000000000000:ℚ) (8920741420338,8922204454160), powerIntervalFromScaled (273569500763707311/250000000000000000:ℚ) (11402345198232,11404497158373)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8060707513787,8068646387011), powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730)⟩ ![
    ⟨⟨powerIntervalFromScaled (160170260927/102789888000:ℚ) (26298843379122,26415751084183), powerIntervalFromScaled (81108569621/51394944000:ℚ) (27037033107497,27160671086226)⟩,⟨powerIntervalFromScaled (52250786437802663/100000000000000000:ℚ) (3879516618544,3884794918786), powerIntervalFromScaled (679379183000353797/1000000000000000000:ℚ) (5689832732849,5694441762123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (26101758156196,26216885094616), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26903566575949,27025980719967)⟩,⟨powerIntervalFromScaled (50279934208542663/100000000000000000:ℚ) (3667919476343,3673205695323), powerIntervalFromScaled (665910146374453797/1000000000000000000:ℚ) (5526034966865,5530743286228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28564793233/17131648000:ℚ) (30481029705650,30637262216921), powerIntervalFromScaled (14468295627/8565824000:ℚ) (31352569216585,31517344411850)⟩,⟨powerIntervalFromScaled (94072649703082663/100000000000000000:ℚ) (9147251370108,9148422160488), powerIntervalFromScaled (1115046515562753797/1000000000000000000:ℚ) (11718929866566,11721603176375)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8681946300478,8687551308730), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (81108569621/51394944000:ℚ) (27037033107497,27160671086226), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (224161655374737231/500000000000000000:ℚ) (3102921764973,3108140194339), powerIntervalFromScaled (380845187124748209/500000000000000000:ℚ) (6722772368921,6726606649514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26903566575949,27025980719967), powerIntervalFromScaled (649651937/401523000:ℚ) (28546658266167,28684347766081)⟩,⟨powerIntervalFromScaled (217488328797337231/500000000000000000:ℚ) (2969098771298,2974280415849), powerIntervalFromScaled (380845187124748209/500000000000000000:ℚ) (6722772368921,6726606649514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (31352569216585,31517344411850), powerIntervalFromScaled (927505853/535364000:ℚ) (33135622859417,33318221687396)⟩,⟨powerIntervalFromScaled (439938460829137231/500000000000000000:ℚ) (8297120504606,8299344859980), powerIntervalFromScaled (612538883190498209/500000000000000000:ℚ) (13440673647631,13446389987666)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB8T21Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB8T21Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB8T21Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB8T21Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB8T21Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB8T21Pack4Fast.wy smallRowParametersB8T21Pack4Fast.wz smallRowParametersB8T21Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(2414697937/3212184000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7267741273129/8000000000000:ℚ)):ℝ)*|u|^p+(((2823765273129/8000000000000:ℚ)):ℝ)*|v|^p+(((9023/62500:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(2414697937/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7337175273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3610151273129/8000000000000:ℚ)):ℝ)*|v|^p+(((32907/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((159/50:ℚ)):ℝ)≤p → p≤(((319/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(409375663/642436800:ℚ),(371798021/535364000:ℚ),(371798021/535364000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7533409273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3501953273129/8000000000000:ℚ)):ℝ)*|v|^p+(((30431/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB8T19Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB8T20Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB8T21Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
