-- Prove2me | solution 1 for Hlawka310.small_row_band_5_packet_4_5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T13:52:14.626854+00:00
-- url     : https://prove2.me/submissions/03407d69-eef8-48bb-a320-e74a5101da9e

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

def smallRowParametersB5T4Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)],![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(5462652273129/8000000000000:ℚ),(4525716273129/8000000000000:ℚ),(149181/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (559686231/4282912000:ℚ) (123311567627,125846680398)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (132843300531299853/250000000000000000:ℚ) (3959848357021,3965243448410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (421586171940,427811667216)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130475014578749853/250000000000000000:ℚ) (3856848877664,3862253238656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (20742336927,21344188104), powerIntervalFromScaled (2414697937/12848736000:ℚ) (270299470694,274855967927)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (131008619281349853/250000000000000000:ℚ) (3879980685135,3885383312537)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (123311567627,125846680398), powerIntervalFromScaled (6508454567/25697472000:ℚ) (514930893418,522051170052)⟩,⟨powerIntervalFromScaled (467949683056594543/1000000000000000000:ℚ) (3287028099804,3292407499158), powerIntervalFromScaled (706766177526080397/1000000000000000000:ℚ) (6014111277624,6018607422889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (421586171940,427811667216), powerIntervalFromScaled (296642737/856582400:ℚ) (1012146731767,1022936867860)⟩,⟨powerIntervalFromScaled (417861113275794543/1000000000000000000:ℚ) (2784631623926,2789868856986), powerIntervalFromScaled (676938717094780397/1000000000000000000:ℚ) (5645924939547,5650670464485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/12848736000:ℚ) (270299470694,274855967927), powerIntervalFromScaled (1595946611/5139494400:ℚ) (799708288437,809115680128)⟩,⟨powerIntervalFromScaled (439243232048994543/1000000000000000000:ℚ) (2995859170080,3001171150390), powerIntervalFromScaled (692067387219380397/1000000000000000000:ℚ) (5831748621712,5836372553523)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (6508454567/25697472000:ℚ) (514930893418,522051170052), powerIntervalFromScaled (1077816421/3426329600:ℚ) (822367277101,831933599034)⟩,⟨powerIntervalFromScaled (63397905397301787/100000000000000000:ℚ) (5128811383774,5133847017958), powerIntervalFromScaled (750769307818095433/1000000000000000000:ℚ) (6570562656516,6574619672559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1012146731767,1022936867860), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1412045017502,1424900139821)⟩,⟨powerIntervalFromScaled (57468239989431787/100000000000000000:ℚ) (4441543247391,4446844294673), powerIntervalFromScaled (701047723983195433/1000000000000000000:ℚ) (5942952700378,5947499688453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/5139494400:ℚ) (799708288437,809115680128), powerIntervalFromScaled (19109803291/51394944000:ℚ) (1180117824415,1191851127810)⟩,⟨powerIntervalFromScaled (59798730109541787/100000000000000000:ℚ) (4707905722583,4713121223677), powerIntervalFromScaled (722291568316195433/1000000000000000000:ℚ) (6208653885567,6213004761073)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (1077816421/3426329600:ℚ) (822367277101,831933599034), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1208008488140,1219887164904)⟩,⟨powerIntervalFromScaled (339197945019029061/500000000000000000:ℚ) (5663739955268,5668474207723), powerIntervalFromScaled (396562783365713229/500000000000000000:ℚ) (7120725626256,7124280339912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1412045017502,1424900139821), powerIntervalFromScaled (296642737/642436800:ℚ) (1884131229997,1898747062942)⟩,⟨powerIntervalFromScaled (305254950117129061/500000000000000000:ℚ) (4853051523996,4858211005722), powerIntervalFromScaled (367078896345663229/500000000000000000:ℚ) (6358664105215,6362896835981)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19109803291/51394944000:ℚ) (1180117824415,1191851127810), powerIntervalFromScaled (927505853/2141456000:ℚ) (1640862566348,1654649957005)⟩,⟨powerIntervalFromScaled (317459805413979061/500000000000000000:ℚ) (5139963280507,5144993439890), powerIntervalFromScaled (378675256000013229/500000000000000000:ℚ) (6655121022482,6659105099616)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB5T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1208008488140,1219887164904), powerIntervalFromScaled (13928501391/34263296000:ℚ) (1430877808115,1443815818332)⟩,⟨powerIntervalFromScaled (729225634621181199/1000000000000000000:ℚ) (6296174801743,6300457386397), powerIntervalFromScaled (787395028568941439/1000000000000000000:ℚ) (7045473546841,7049100763220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1884131229997,1898747062942), powerIntervalFromScaled (296642737/604646400:ℚ) (2147739753761,2163088723805)⟩,⟨powerIntervalFromScaled (657298344073881199/1000000000000000000:ℚ) (5407554784457,5412443089353), powerIntervalFromScaled (719782754383241439/1000000000000000000:ℚ) (6177083907353,6181458972962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1640862566348,1654649957005), powerIntervalFromScaled (381364945/822319104:ℚ) (1901992689376,1916663354269)⟩,⟨powerIntervalFromScaled (681940881027481199/1000000000000000000:ℚ) (5707154403869,5711860841590), powerIntervalFromScaled (744109620748141439/1000000000000000000:ℚ) (6485346153141,6489475058993)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (13928501391/34263296000:ℚ) (1430877808115,1443815818332), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1674124557465,1688034592187)⟩,⟨powerIntervalFromScaled (737723026195039571/1000000000000000000:ℚ) (6403956607632,6408152639863), powerIntervalFromScaled (198874378682211877/250000000000000000:ℚ) (7151947671147,7155471960012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2147739753761,2163088723805), powerIntervalFromScaled (889928211/1713164800:ℚ) (2429968236175,2445935713814)⟩,⟨powerIntervalFromScaled (661932914032339571/1000000000000000000:ℚ) (5463508713401,5468364864439), powerIntervalFromScaled (180952830041061877/250000000000000000:ℚ) (6227802707275,6232138795294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381364945/822319104:ℚ) (1901992689376,1916663354269), powerIntervalFromScaled (25410477653/51394944000:ℚ) (2183934717425,2199372182874)⟩,⟨powerIntervalFromScaled (686589267126339571/1000000000000000000:ℚ) (5764241013833,5768910139668), powerIntervalFromScaled (187096506650686877/250000000000000000:ℚ) (6540025927219,6544108892157)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1674124557465,1688034592187), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1937987282889,1952766086655)⟩,⟨powerIntervalFromScaled (185434729818849551/250000000000000000:ℚ) (6455096310133,6459250340830), powerIntervalFromScaled (159828988684207413/200000000000000000:ℚ) (7200043439714,7203520469648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2429968236175,2445935713814), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2730987823007,2747447449580)⟩,⟨powerIntervalFromScaled (165567695745724551/250000000000000000:ℚ) (5467595007166,5472448776935), powerIntervalFromScaled (144712115110007413/200000000000000000:ℚ) (6224642044289,6228980579064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25410477653/51394944000:ℚ) (2183934717425,2199372182874), powerIntervalFromScaled (1058260637/2015488000:ℚ) (2486902961284,2502976172074)⟩,⟨powerIntervalFromScaled (171679477683374551/250000000000000000:ℚ) (5765823443247,5770491522937), powerIntervalFromScaled (149632785485007413/200000000000000000:ℚ) (6537182495077,6541267865609)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1937987282889,1952766086655), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2222690853061,2238219990644)⟩,⟨powerIntervalFromScaled (370638691179687971/500000000000000000:ℚ) (6449212382262,6453371275865), powerIntervalFromScaled (39917098766511061/50000000000000000:ℚ) (7189446549622,7192934032695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2730987823007,2747447449580), powerIntervalFromScaled (296642737/513949440:ℚ) (3050961843885,3067775982541)⟩,⟨powerIntervalFromScaled (329160891584837971/500000000000000000:ℚ) (5419895196865,5424776483150), powerIntervalFromScaled (35952096065921061/50000000000000000:ℚ) (6167771316320,6172153472382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1058260637/2015488000:ℚ) (2486902961284,2502976172074), powerIntervalFromScaled (14280407417/25697472000:ℚ) (2811100835759,2827664778669)⟩,⟨powerIntervalFromScaled (341166451778437971/500000000000000000:ℚ) (5711961846020,5716665173814), powerIntervalFromScaled (37172520374536061/50000000000000000:ℚ) (6476930171693,6481066088517)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB5T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2222690853061,2238219990644), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2528448068549,2544594609230)⟩,⟨powerIntervalFromScaled (736345194077706601/1000000000000000000:ℚ) (6386440617094,6390650897735), powerIntervalFromScaled (793096548673319341/1000000000000000000:ℚ) (7120343928992,7123899013356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3050961843885,3067775982541), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3390046554405,3407066701876)⟩,⟨powerIntervalFromScaled (650097984813106601/1000000000000000000:ℚ) (5320987324568,5325923696439), powerIntervalFromScaled (710269449590919341/1000000000000000000:ℚ) (6057837459671,6062301748257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14280407417/25697472000:ℚ) (2811100835759,2827664778669), powerIntervalFromScaled (60271966849/102789888000:ℚ) (3156722004871,3173618272233)⟩,⟨powerIntervalFromScaled (673442827777406601/1000000000000000000:ℚ) (5603257838649,5608030025100), powerIntervalFromScaled (734255550403519341/1000000000000000000:ℚ) (6359904651700,6364136383601)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2528448068549,2544594609230), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2855460996574,2872078129195)⟩,⟨powerIntervalFromScaled (726951948904031053/1000000000000000000:ℚ) (6267433781590,6271738990544), powerIntervalFromScaled (31336800929723221/40000000000000000:ℚ) (6993424030610,6997100705161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3390046554405,3407066701876), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3748391774763,3765458939082)⟩,⟨powerIntervalFromScaled (637613867915331053/1000000000000000000:ℚ) (5171950791809,5176965050636), powerIntervalFromScaled (27890406986299221/40000000000000000:ℚ) (5895969938267,5900549810587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60271966849/102789888000:ℚ) (3156722004871,3173618272233), powerIntervalFromScaled (2114076801/3426329600:ℚ) (3523951351173,3541008653119)⟩,⟨powerIntervalFromScaled (660058896511631053/1000000000000000000:ℚ) (5440861372096,5445730639290), powerIntervalFromScaled (28823705184435221/40000000000000000:ℚ) (6187269489959,6191636776826)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2855460996574,2872078129195), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3574015139525,3591080232161)⟩,⟨powerIntervalFromScaled (84510898210357743/125000000000000000:ℚ) (5635522590598,5640274659476), powerIntervalFromScaled (196420998675395163/250000000000000000:ℚ) (7023053908326,7026702497622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3748391774763,3765458939082), powerIntervalFromScaled (296642737/428291200:ℚ) (4523434100985,4540078081716)⟩,⟨powerIntervalFromScaled (72648425090920243/125000000000000000:ℚ) (4515395694454,4520675316293), powerIntervalFromScaled (174097729220670163/250000000000000000:ℚ) (5885203919839,5889791250248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2114076801/3426329600:ℚ) (3523951351173,3541008653119), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4323935052193,4340751326313)⟩,⟨powerIntervalFromScaled (75140009533457743/125000000000000000:ℚ) (4744085460968,4749287605767), powerIntervalFromScaled (179708739810420163/250000000000000000:ℚ) (6165170510992,6169554643576)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB5T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB5T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3574015139525,3591080232161), powerIntervalFromScaled (927505853/1070728000:ℚ) (7333258562902,7343796317001)⟩,⟨powerIntervalFromScaled (84015577936703061/250000000000000000:ℚ) (2023717815637,2028475295334), powerIntervalFromScaled (385144243023862769/500000000000000000:ℚ) (6822351013596,6826186213916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4523434100985,4540078081716), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (56931308239928061/250000000000000000:ℚ) (1144280830422,1147932414584), powerIntervalFromScaled (337673294950862769/500000000000000000:ℚ) (5626480389804,5631238124066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4323935052193,4340751326313), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (56931308239928061/250000000000000000:ℚ) (1144280830422,1147932414584), powerIntervalFromScaled (347648247390462769/500000000000000000:ℚ) (5871658060326,5876254733440)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB5T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB5T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T4Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7333258562902,7343796317001), powerIntervalFromScaled (14280407417/12848736000:ℚ) (12549962062604,12563227230478)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (112903050065721939/250000000000000000:ℚ) (3120265555240,3125611208284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (296642737/256974720:ℚ) (13615642309474,13635201707694)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (5005348887/4282912000:ℚ) (13981207686349,14003017742945)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (14280407417/12848736000:ℚ) (12549962062604,12563227230478), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19265460630053,19324308078707)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (187070225557420163/250000000000000000:ℚ) (6538680019993,6542764123819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13615642309474,13635201707694), powerIntervalFromScaled (296642737/214145600:ℚ) (20150128161099,20215898963799)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (209359997684720163/250000000000000000:ℚ) (7711133216405,7714079512894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (13981207686349,14003017742945), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21056072770349,21129122142503)⟩,⟨powerIntervalFromScaled (16347985089281199/1000000000000000000:ℚ) (24127780013,24342453036), powerIntervalFromScaled (232190577152320163/250000000000000000:ℚ) (8973801963487,8975230125729)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB5T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19265460630053,19324308078707), powerIntervalFromScaled (24291105191/17131648000:ℚ) (21185732493461,21259838720037)⟩,⟨powerIntervalFromScaled (235775334766879061/500000000000000000:ℚ) (3324153684090,3329538880788), powerIntervalFromScaled (372983083222613229/500000000000000000:ℚ) (6509066759403,6513175818459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20150128161099,20215898963799), powerIntervalFromScaled (296642737/205579776:ℚ) (21998580684656,22079396318858)⟩,⟨powerIntervalFromScaled (280008711319179061/500000000000000000:ℚ) (4276475369266,4281817735468), powerIntervalFromScaled (413960963163663229/500000000000000000:ℚ) (7583067329051,7586151417056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21056072770349,21129122142503), powerIntervalFromScaled (75815872549/51394944000:ℚ) (23067760927227,23157615519590)⟩,⟨powerIntervalFromScaled (325305941781679061/500000000000000000:ℚ) (5327151044263,5332084061713), powerIntervalFromScaled (467871923200263229/500000000000000000:ℚ) (9072805936013,9074103524216)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (24291105191/17131648000:ℚ) (21185732493461,21259838720037), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23203896576726,23294918987084)⟩,⟨powerIntervalFromScaled (58036566322251787/100000000000000000:ℚ) (4506045040920,4511327474227), powerIntervalFromScaled (876374295868295433/1000000000000000000:ℚ) (8242019651576,8244362002889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21998580684656,22079396318858), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23934058113536,24031407503945)⟩,⟨powerIntervalFromScaled (66165048234201787/100000000000000000:ℚ) (5460093639678,5464951777392), powerIntervalFromScaled (950023147554395433/1000000000000000000:ℚ) (9276368555325,9277392706345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75815872549/51394944000:ℚ) (23067760927227,23157615519590), powerIntervalFromScaled (2632206991/1713164800:ℚ) (25177924443613,25286291192787)⟩,⟨powerIntervalFromScaled (76856850659911787/100000000000000000:ℚ) (6800043542608,6803898953370), powerIntervalFromScaled (1075511516438595433/1000000000000000000:ℚ) (11123761514763,11125505341240)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB5T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23203896576726,23294918987084), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25320576464382,25430225439720)⟩,⟨powerIntervalFromScaled (172205227981080457/250000000000000000:ℚ) (5791711747064,5796362621543), powerIntervalFromScaled (1006739878260780397/1000000000000000000:ℚ) (10098755572057,10098901645545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23934058113536,24031407503945), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25957074045866,26072489838102)⟩,⟨powerIntervalFromScaled (190459266401330457/250000000000000000:ℚ) (6712962751333,6716896025029), powerIntervalFromScaled (1070966318098980397/1000000000000000000:ℚ) (11055055083324,11056687308486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2632206991/1713164800:ℚ) (25177924443613,25286291192787), powerIntervalFromScaled (82116546911/51394944000:ℚ) (27387166676437,27515804030067)⟩,⟨powerIntervalFromScaled (221555924653255457/250000000000000000:ℚ) (8378088080425,8380267422250), powerIntervalFromScaled (1215297737295480397/1000000000000000000:ℚ) (13301102434630,13306688383230)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25320576464382,25430225439720), powerIntervalFromScaled (9499901003/6046464000:ℚ) (26416048754163,26535668529111)⟩,⟨powerIntervalFromScaled (424978141407652347/500000000000000000:ℚ) (7880572929040,7883332127727), powerIntervalFromScaled (51194128756146021/50000000000000000:ℚ) (10351316621902,10351842712350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25957074045866,26072489838102), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27001564898343,27126601966269)⟩,⟨powerIntervalFromScaled (456803020481852347/500000000000000000:ℚ) (8760064769663,8761769334503), powerIntervalFromScaled (54148795941936021/50000000000000000:ℚ) (11236887213708,11238816153976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82116546911/51394944000:ℚ) (27387166676437,27515804030067), powerIntervalFromScaled (55794477001/34263296000:ℚ) (28529125315527,28668573082923)⟩,⟨powerIntervalFromScaled (528307652010402347/500000000000000000:ℚ) (10839007931621,10840293347295), powerIntervalFromScaled (61858651525206021/50000000000000000:ℚ) (13652818488345,13659076845641)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (9499901003/6046464000:ℚ) (26416048754163,26535668529111), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27536374138809,27666411471553)⟩,⟨powerIntervalFromScaled (906379675478094543/1000000000000000000:ℚ) (8658734398732,8660567339382), powerIntervalFromScaled (1086367661104163229/1000000000000000000:ℚ) (11288409835826,11290423642914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27001564898343,27126601966269), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28068125547417,28203182908394)⟩,⟨powerIntervalFromScaled (964931289896094543/1000000000000000000:ℚ) (9490419460080,9491149015734), powerIntervalFromScaled (1140044804788263229/1000000000000000000:ℚ) (12113639932811,12117059246656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55794477001/34263296000:ℚ) (28529125315527,28668573082923), powerIntervalFromScaled (21316721023/12848736000:ℚ) (29696070848279,29846787298993)⟩,⟨powerIntervalFromScaled (1117687331614494543/1000000000000000000:ℚ) (11767680022923,11770499679605), powerIntervalFromScaled (1304405243848163229/1000000000000000000:ℚ) (14751774523543,14760218460719)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB5T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB5T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27536374138809,27666411471553), powerIntervalFromScaled (167798991413/102789888000:ℚ) (28681624747558,28822532595456)⟩,⟨powerIntervalFromScaled (60167534987907539/62500000000000000:ℚ) (9458004254164,9458778881687), powerIntervalFromScaled (287193329465149853/250000000000000000:ℚ) (12249563355827,12253222277346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28068125547417,28203182908394), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29156815726234,29302297537605)⟩,⟨powerIntervalFromScaled (63490981291707539/62500000000000000:ℚ) (10232812000527,10233158637667), powerIntervalFromScaled (299187453018874853/250000000000000000:ℚ) (13005170142564,13010200940297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21316721023/12848736000:ℚ) (29696070848279,29846787298993), powerIntervalFromScaled (34736821073/20557977600:ℚ) (30888073262400,31050522708055)⟩,⟨powerIntervalFromScaled (73665639422095039/62500000000000000:ℚ) (12718430803075,12722933166021), powerIntervalFromScaled (342893082280124853/250000000000000000:ℚ) (15876175738903,15886980880657)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (167798991413/102789888000:ℚ) (28681624747558,28822532595456), powerIntervalFromScaled (85474664297/51394944000:ℚ) (29851871545821,30004108980123)⟩,⟨powerIntervalFromScaled (509425063744499/500000000000000:ℚ) (10276969664085,10277382934606), powerIntervalFromScaled (242217873140468707/200000000000000000:ℚ) (13233773168255,13239231950199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29156815726234,29302297537605), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30267694267968,30424009761031)⟩,⟨powerIntervalFromScaled (533184612678299/500000000000000:ℚ) (10985701385617,10987221596560), powerIntervalFromScaled (250615888758628707/200000000000000000:ℚ) (13910382470014,13917141732273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34736821073/20557977600:ℚ) (30888073262400,31050522708055), powerIntervalFromScaled (29472407091/17131648000:ℚ) (32105201455003,32279854168971)⟩,⟨powerIntervalFromScaled (619747489486599/500000000000000:ℚ) (13690321518172,13696652368013), powerIntervalFromScaled (287732776917428707/200000000000000000:ℚ) (17025060590718,17038399721719)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB5T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931)⟩ ![
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (29851871545821,30004108980123), powerIntervalFromScaled (345048994369/205579776000:ℚ) (30446390384393,30604466651560)⟩,⟨powerIntervalFromScaled (1105708262062178061/1000000000000000000:ℚ) (11583625686008,11586132402640), powerIntervalFromScaled (606315567709269913/500000000000000000:ℚ) (13258427218151,13263932506400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30267694267968,30424009761031), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30831472321376,30993359685061)⟩,⟨powerIntervalFromScaled (1147290534276878061/1000000000000000000:ℚ) (12226439111002,12230057111116), powerIntervalFromScaled (625760219384319913/500000000000000000:ℚ) (13885071068603,13891780792031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29472407091/17131648000:ℚ) (32105201455003,32279854168971), powerIntervalFromScaled (356819222273/205579776000:ℚ) (32723208959352,32904141501687)⟩,⟨powerIntervalFromScaled (1331041252980378061/1000000000000000000:ℚ) (15194541089072,15203900245629), powerIntervalFromScaled (721299310215619913/500000000000000000:ℚ) (17093224261211,17106717407289)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (345048994369/205579776000:ℚ) (30446390384393,30604466651560), powerIntervalFromScaled (2321328877/1370531840:ℚ) (31047184375297,31211216498583)⟩,⟨powerIntervalFromScaled (1134331873715246507/1000000000000000000:ℚ) (12024936478100,12028200635369), powerIntervalFromScaled (310764807178970571/250000000000000000:ℚ) (13747952918664,13754395463913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30831472321376,30993359685061), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31400819134821,31568382550760)⟩,⟨powerIntervalFromScaled (1172840067413546507/1000000000000000000:ℚ) (12626814245645,12631149766846), powerIntervalFromScaled (319693958483395571/250000000000000000:ℚ) (14329673058750,14337262736019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (356819222273/205579776000:ℚ) (32723208959352,32904141501687), powerIntervalFromScaled (179984779727/102789888000:ℚ) (33347523268935,33534855408489)⟩,⟨powerIntervalFromScaled (1362013731211146507/1000000000000000000:ℚ) (15714571534974,15725029883115), powerIntervalFromScaled (368855779926620571/250000000000000000:ℚ) (17665206029485,17680007209963)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (31047184375297,31211216498583), powerIntervalFromScaled (351349668731/205579776000:ℚ) (31654262079402,31824367823499)⟩,⟨powerIntervalFromScaled (1162919415591663649/1000000000000000000:ℚ) (12470867595478,12474921382333), powerIntervalFromScaled (50938325910053217/40000000000000000:ℚ) (14242580844322,14249996526741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31400819134821,31568382550760), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31975741822013,32149086088370)⟩,⟨powerIntervalFromScaled (1198282891544063649/1000000000000000000:ℚ) (13029550462738,13034626624159), powerIntervalFromScaled (52237198969537217/40000000000000000:ℚ) (14777007912894,14785503487467)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179984779727/102789888000:ℚ) (33347523268935,33534855408489), powerIntervalFromScaled (24207993109/13705318400:ℚ) (33978152705037,34172004934371)⟩,⟨powerIntervalFromScaled (1392953304955463649/1000000000000000000:ℚ) (16239544869900,16251138606365), powerIntervalFromScaled (60328874353541217/40000000000000000:ℚ) (18242654069700,18258803502686)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (351349668731/205579776000:ℚ) (31654262079402,31824367823499), powerIntervalFromScaled (44312500739/25697472000:ℚ) (32267631991992,32443929858184)⟩,⟨powerIntervalFromScaled (238293982948637127/200000000000000000:ℚ) (12921315449807,12926190737113), powerIntervalFromScaled (1303826810849043287/1000000000000000000:ℚ) (14742205369710,14750629741293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31975741822013,32149086088370), powerIntervalFromScaled (296642737/171316480:ℚ) (32556247445604,32735477973299)⟩,⟨powerIntervalFromScaled (244723577800857127/200000000000000000:ℚ) (13434533328470,13440372774217), powerIntervalFromScaled (1332981622360543287/1000000000000000000:ℚ) (15226957154921,15236384071462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24207993109/13705318400:ℚ) (33978152705037,34172004934371), powerIntervalFromScaled (45783779227/25697472000:ℚ) (34615105527269,34815599058075)⟩,⟨powerIntervalFromScaled (284771795461337127/200000000000000000:ℚ) (16769360632622,16782125613390), powerIntervalFromScaled (1540993730838143287/1000000000000000000:ℚ) (18825465332390,18843002886134)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB5T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB5T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (32267631991992,32443929858184), powerIntervalFromScaled (119216781031/68526592000:ℚ) (32887302543846,33069911765240)⟩,⟨powerIntervalFromScaled (243996483943502979/200000000000000000:ℚ) (13376179194149,13381907534866), powerIntervalFromScaled (1334164160356472417/1000000000000000000:ℚ) (15246723508550,15256191793084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32556247445604,32735477973299), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33142343017974,33327565826966)⟩,⟨powerIntervalFromScaled (249768793015742979/200000000000000000:ℚ) (13841650916428,13848275817597), powerIntervalFromScaled (1359929566529072417/1000000000000000000:ℚ) (15679404761906,15689787968008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45783779227/25697472000:ℚ) (34615105527269,34815599058075), powerIntervalFromScaled (369420570997/205579776000:ℚ) (35258389934555,35465646693144)⟩,⟨powerIntervalFromScaled (290945954649042979/200000000000000000:ℚ) (17303920695167,17317892435966), powerIntervalFromScaled (1573737653146872417/1000000000000000000:ℚ) (19413539046267,19432504239389)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (119216781031/68526592000:ℚ) (32887302543846,33069911765240), powerIntervalFromScaled (180400340137/102789888000:ℚ) (33513282102297,33702322639124)⟩,⟨powerIntervalFromScaled (624227999873334473/500000000000000000:ℚ) (13835360567598,13841973197070), powerIntervalFromScaled (1364469161730161819/1000000000000000000:ℚ) (15756034769671,15766581862814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33142343017974,33327565826966), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33734035502006,33925357217621)⟩,⟨powerIntervalFromScaled (636980023579734473/500000000000000000:ℚ) (14250793689745,14258225746512), powerIntervalFromScaled (1386772619579861819/1000000000000000000:ℚ) (16134237052567,16145601000564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (369420570997/205579776000:ℚ) (35258389934555,35465646693144), powerIntervalFromScaled (62095151363/34263296000:ℚ) (35908014066090,36122156688951)⟩,⟨powerIntervalFromScaled (742782369408784473/500000000000000000:ℚ) (17843129145064,17858342821940), powerIntervalFromScaled (1606452566712861819/1000000000000000000:ℚ) (20006776606709,20027208608478)⟩⟩])

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB5T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (33513282102297,33702322639124), powerIntervalFromScaled (72790203491/41115955200:ℚ) (34145578972264,34341171507248)⟩,⟨powerIntervalFromScaled (127688974397801849/100000000000000000:ℚ) (14298763752661,14306291588988), powerIntervalFromScaled (43585650083418561/31250000000000000:ℚ) (16270041024389,16281701493820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33734035502006,33925357217621), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34331331811839,34528859661158)⟩,⟨powerIntervalFromScaled (129896508394891849/100000000000000000:ℚ) (14661854391927,14670114835689), powerIntervalFromScaled (44172175564387311/31250000000000000:ℚ) (16591342583722,16603711232561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62095151363/34263296000:ℚ) (35908014066090,36122156688951), powerIntervalFromScaled (22101249727/12092928000:ℚ) (36563986002286,36785137831700)⟩,⟨powerIntervalFromScaled (151636294035731849/100000000000000000:ℚ) (18386892176251,18403382626199), powerIntervalFromScaled (51223044847331061/31250000000000000:ℚ) (20605081472224,20627019102904)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700)⟩ ![
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (34145578972264,34341171507248), powerIntervalFromScaled (731052372091/411159552000:ℚ) (34464098977533,34663012992147)⟩,⟨powerIntervalFromScaled (13227852598508617/10000000000000000:ℚ) (15056860085430,15065932583796), powerIntervalFromScaled (696316329202563199/500000000000000000:ℚ) (16234076296372,16245658075203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34331331811839,34528859661158), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34632083548954,34832754862349)⟩,⟨powerIntervalFromScaled (13413605438083617/10000000000000000:ℚ) (15367187231160,15376908443388), powerIntervalFromScaled (704803422712663199/500000000000000000:ℚ) (16524367764841,16536588031575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22101249727/12092928000:ℚ) (36563986002286,36785137831700), powerIntervalFromScaled (251530942633/137053184000:ℚ) (36894354906411,37119057811836)⟩,⟨powerIntervalFromScaled (15646259628530617/10000000000000000:ℚ) (19249320726678,19267884574801), powerIntervalFromScaled (819118570187013199/500000000000000000:ℚ) (20588526754267,20610422376821)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (731052372091/411159552000:ℚ) (34464098977533,34663012992147), powerIntervalFromScaled (30591779553/17131648000:ℚ) (34784201397251,34986467331049)⟩,⟨powerIntervalFromScaled (1337134761273392653/1000000000000000000:ℚ) (15296413461902,15305985906837), powerIntervalFromScaled (140757672108666927/100000000000000000:ℚ) (16489563058469,16501706373706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34632083548954,34832754862349), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34934238813609,35138080621894)⟩,⟨powerIntervalFromScaled (1353933218415492653/1000000000000000000:ℚ) (15578365660616,15588533621276), powerIntervalFromScaled (142273805017116927/100000000000000000:ℚ) (16750050685707,16762772540291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (251530942633/137053184000:ℚ) (36894354906411,37119057811836), powerIntervalFromScaled (18943579127/10278988800:ℚ) (37226313765682,37454598845409)⟩,⟨powerIntervalFromScaled (1580160354161192653/1000000000000000000:ℚ) (19529559138731,19548809118318), powerIntervalFromScaled (165438987252266927/100000000000000000:ℚ) (20886183807119,20908837727321)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB5T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB5T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042)⟩ ![
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (34784201397251,34986467331049), powerIntervalFromScaled (737353046453/411159552000:ℚ) (35105887252422,35311535633998)⟩,⟨powerIntervalFromScaled (675736982366942851/500000000000000000:ℚ) (15536986792072,15547066881208), powerIntervalFromScaled (1422511723069023361/1000000000000000000:ℚ) (16746152656578,16758865809418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34934238813609,35138080621894), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35237798456686,35444837864900)⟩,⟨powerIntervalFromScaled (683238853184842851/500000000000000000:ℚ) (15789977435360,15800597296831), powerIntervalFromScaled (1435841946159223361/1000000000000000000:ℚ) (16976227649359,16989456690290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18943579127/10278988800:ℚ) (37226313765682,37454598845409), powerIntervalFromScaled (760893502261/411159552000:ℚ) (37559863574020,37791762013361)⟩,⟨powerIntervalFromScaled (797842600788492851/500000000000000000:ℚ) (19810902586946,19830847372189), powerIntervalFromScaled (1670534361005323361/1000000000000000000:ℚ) (21185036438739,21208458000004)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (737353046453/411159552000:ℚ) (35105887252422,35311535633998), powerIntervalFromScaled (370251691817/205579776000:ℚ) (35429157560332,35638219007044)⟩,⟨powerIntervalFromScaled (273160552479762583/200000000000000000:ℚ) (15778568887994,15789164279116), powerIntervalFromScaled (57497501862943029/40000000000000000:ℚ) (17003833663489,17017124914610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35237798456686,35444837864900), powerIntervalFromScaled (1483213685/822319104:ℚ) (35542763326160,35753027513345)⟩,⟨powerIntervalFromScaled (275798776565042583/200000000000000000:ℚ) (16002009870225,16013086726553), powerIntervalFromScaled (57956735888147029/40000000000000000:ℚ) (17202885561180,17216627326591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (760893502261/411159552000:ℚ) (37559863574020,37791762013361), powerIntervalFromScaled (127340639907/68526592000:ℚ) (37895005321842,38130548392866)⟩,⟨powerIntervalFromScaled (322240078911722583/200000000000000000:ℚ) (20093340019318,20113988241927), powerIntervalFromScaled (67466819406231029/40000000000000000:ℚ) (21485073334505,21509271837142)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528)⟩ ![
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (35429157560332,35638219007044), powerIntervalFromScaled (49576914721/27410636800:ℚ) (35754013334580,35966518552273)⟩,⟨powerIntervalFromScaled (10782195683847281/7812500000000000:ℚ) (16021148685926,16032266997008), powerIntervalFromScaled (1452354075018626617/1000000000000000000:ℚ) (17262594774414,17276472343999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35542763326160,35753027513345), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35849134267111,36062650486106)⟩,⟨powerIntervalFromScaled (5435475094200203/3906250000000000:ℚ) (16214450400540,16225989287585), powerIntervalFromScaled (1461967268401926617/1000000000000000000:ℚ) (17430011446203,17444271413995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127340639907/68526592000:ℚ) (37895005321842,38130548392866), powerIntervalFromScaled (767194176623/411159552000:ℚ) (38231739996083,38470959057357)⟩,⟨powerIntervalFromScaled (25417278495053937/15625000000000000:ℚ) (20376860493542,20398220742794), powerIntervalFromScaled (1702798125527026617/1000000000000000000:ℚ) (21786283288478,21811267989721)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (49576914721/27410636800:ℚ) (35754013334580,35966518552273), powerIntervalFromScaled (186701014499/102789888000:ℚ) (36080455585105,36296435367843)⟩,⟨powerIntervalFromScaled (1394428714477657883/1000000000000000000:ℚ) (16264715243269,16276364052522), powerIntervalFromScaled (1467261192998631389/1000000000000000000:ℚ) (17522424804024,17536896871787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35849134267111,36062650486106), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36156912121755,36373707698974)⟩,⟨powerIntervalFromScaled (1403940807730757883/1000000000000000000:ℚ) (16427286579674,16439292475252), powerIntervalFromScaled (1474988426111731389/1000000000000000000:ℚ) (17657592446715,17672376034685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (767194176623/411159552000:ℚ) (38231739996083,38470959057357), powerIntervalFromScaled (192586128451/102789888000:ℚ) (38570068580227,38812995076557)⟩,⟨powerIntervalFromScaled (1642201380627957883/1000000000000000000:ℚ) (20661453174569,20683533997357), powerIntervalFromScaled (1718917163870031389/1000000000000000000:ℚ) (22088655201020,22114435315065)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB5T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977)⟩ ![
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (36080455585105,36296435367843), powerIntervalFromScaled (749954395177/411159552000:ℚ) (36408485318218,36627970548007)⟩,⟨powerIntervalFromScaled (1408725658637249687/1000000000000000000:ℚ) (16509257735633,16521444581538), powerIntervalFromScaled (741079393131522269/500000000000000000:ℚ) (17783312683590,17798387388802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36156912121755,36373707698974), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36466097729457,36686200064682)⟩,⟨powerIntervalFromScaled (1416371312302249687/1000000000000000000:ℚ) (16640506076694,16652983900729), powerIntervalFromScaled (743990868965272269/500000000000000000:ℚ) (17885615819966,17900928385938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192586128451/102789888000:ℚ) (38570068580227,38812995076557), powerIntervalFromScaled (51566323399/27410636800:ℚ) (38909992054330,39156657516506)⟩,⟨powerIntervalFromScaled (1657686958149449687/1000000000000000000:ℚ) (20947107332263,20969917233148), powerIntervalFromScaled (867513741556472269/500000000000000000:ℚ) (22392178076498,22418762774532)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (749954395177/411159552000:ℚ) (36408485318218,36627970548007), powerIntervalFromScaled (7383379729/4030976000:ℚ) (36738103536626,36961125183151)⟩,⟨powerIntervalFromScaled (355752944113889691/250000000000000000:ℚ) (16754765453988,16767497835349), powerIntervalFromScaled (374261685424222323/250000000000000000:ℚ) (18045247458231,18060932899753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36466097729457,36686200064682), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36776691926760,37000128492925)⟩,⟨powerIntervalFromScaled (357193254394864691/250000000000000000:ℚ) (16854096674070,16867051288737), powerIntervalFromScaled (375236768168572323/250000000000000000:ℚ) (18114068935925,18129915777888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51566323399/27410636800:ℚ) (38909992054330,39156657516506), powerIntervalFromScaled (388322594083/205579776000:ℚ) (39251511395049,39501947439587)⟩,⟨powerIntervalFromScaled (418290612516689691/250000000000000000:ℚ) (21233812339114,21257359780379), powerIntervalFromScaled (437782241835122323/250000000000000000:ℚ) (22696841021049,22724239431291)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885)⟩ ![
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (36738103536626,36961125183151), powerIntervalFromScaled (756255069539/411159552000:ℚ) (37069311239462,37295900359819)⟩,⟨powerIntervalFromScaled (287457393080106087/200000000000000000:ℚ) (17001227801931,17014513177912), powerIntervalFromScaled (1511924947300816579/1000000000000000000:ℚ) (18308218284257,18324522520567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36776691926760,37000128492925), powerIntervalFromScaled (296642737/161239040:ℚ) (37088695547396,37315493890383)⟩,⟨powerIntervalFromScaled (288229160882786087/200000000000000000:ℚ) (17068046265480,17081482475360), powerIntervalFromScaled (1513884300357216579/1000000000000000000:ℚ) (18342939275132,18359325631370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (388322594083/205579776000:ℚ) (39251511395049,39501947439587), powerIntervalFromScaled (779795525347/411159552000:ℚ) (39594627575663,39848865904554)⟩,⟨powerIntervalFromScaled (337725550248566087/200000000000000000:ℚ) (21521557668049,21545851069747), powerIntervalFromScaled (1767221501774316579/1000000000000000000:ℚ) (23002633240429,23030854448163)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756255069539/411159552000:ℚ) (37069311239462,37295900359819), powerIntervalFromScaled (296642737/160609200:ℚ) (37402109422315,37632297160741)⟩,⟨powerIntervalFromScaled (725775561972987231/500000000000000000:ℚ) (17248634293040,17262480083217), powerIntervalFromScaled (381698323043091537/250000000000000000:ℚ) (18572214426611,18589145475838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37088695547396,37315493890383), powerIntervalFromScaled (296642737/160609200:ℚ) (37402109422315,37632297160741)⟩,⟨powerIntervalFromScaled (726744777369687231/500000000000000000:ℚ) (17282342853657,17296265405882), powerIntervalFromScaled (381698323043091537/250000000000000000:ℚ) (18572214426611,18589145475838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (779795525347/411159552000:ℚ) (39594627575663,39848865904554), powerIntervalFromScaled (2038921517/1070728000:ℚ) (39939341566102,40197413966560)⟩,⟨powerIntervalFromScaled (852041378783037231/500000000000000000:ℚ) (21810332890281,21835380630291), powerIntervalFromScaled (445826243188566537/250000000000000000:ℚ) (23309544037942,23338597085557)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB5T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB5T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB5T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB5T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB5T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T4Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T4Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (4253796047/12848736000:ℚ) (918373019195,928581342929)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (128157499952374853/250000000000000000:ℚ) (3756895739554,3762305231703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (421586171940,427811667216)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (130475014578749853/250000000000000000:ℚ) (3856848877664,3862253238656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (20742336927,21344188104), powerIntervalFromScaled (1851033307/6424368000:ℚ) (680300919764,688819161694)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (129956456155574853/250000000000000000:ℚ) (3834411444292,3839817292046)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (918373019195,928581342929), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1692250917338,1706226491188)⟩,⟨powerIntervalFromScaled (349532150942994543/1000000000000000000:ℚ) (2143658310165,2148515931606), powerIntervalFromScaled (627260032369280397/1000000000000000000:ℚ) (5049370111601,5054443710608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (421586171940,427811667216), powerIntervalFromScaled (296642737/856582400:ℚ) (1012146731767,1022936867860)⟩,⟨powerIntervalFromScaled (417861113275794543/1000000000000000000:ℚ) (2784631623926,2789868856986), powerIntervalFromScaled (676938717094780397/1000000000000000000:ℚ) (5645924939547,5650670464485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/6424368000:ℚ) (680300919764,688819161694), powerIntervalFromScaled (5185280299/12848736000:ℚ) (1408541208034,1421380780794)⟩,⟨powerIntervalFromScaled (378016721982394543/1000000000000000000:ℚ) (2404387744214,2409429691874), powerIntervalFromScaled (651067242312380397/1000000000000000000:ℚ) (5332614525705,5337544561058)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1692250917338,1706226491188), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2175081590333,2190497669175)⟩,⟨powerIntervalFromScaled (49812264695891787/100000000000000000:ℚ) (3602155587467,3607565275322), powerIntervalFromScaled (633037305426095433/1000000000000000000:ℚ) (5117653064698,5122694141184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1012146731767,1022936867860), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1412045017502,1424900139821)⟩,⟨powerIntervalFromScaled (57468239989431787/100000000000000000:ℚ) (4441543247391,4446844294673), powerIntervalFromScaled (701047723983195433/1000000000000000000:ℚ) (5942952700378,5947499688453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/12848736000:ℚ) (1408541208034,1421380780794), powerIntervalFromScaled (11853774283/25697472000:ℚ) (1880040061618,1894643224889)⟩,⟨powerIntervalFromScaled (52770809138751787/100000000000000000:ℚ) (3919896216765,3925295376824), powerIntervalFromScaled (661408276356495433/1000000000000000000:ℚ) (5457165502311,5462025340933)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2175081590333,2190497669175), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2723498425201,2739947747736)⟩,⟨powerIntervalFromScaled (263194915877429061/500000000000000000:ℚ) (3905557794256,3910958268915), powerIntervalFromScaled (328927067704113229/500000000000000000:ℚ) (5414255290991,5419139790100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1412045017502,1424900139821), powerIntervalFromScaled (296642737/642436800:ℚ) (1884131229997,1898747062942)⟩,⟨powerIntervalFromScaled (305254950117129061/500000000000000000:ℚ) (4853051523996,4858211005722), powerIntervalFromScaled (367078896345663229/500000000000000000:ℚ) (6358664105215,6362896835981)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11853774283/25697472000:ℚ) (1880040061618,1894643224889), powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650)⟩,⟨powerIntervalFromScaled (278130488181729061/500000000000000000:ℚ) (4234513493127,4239864884564), powerIntervalFromScaled (343679144139863229/500000000000000000:ℚ) (5773702701076,5778365562297)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2723498425201,2739947747736), powerIntervalFromScaled (59073026407/102789888000:ℚ) (3022650047394,3039439341981)⟩,⟨powerIntervalFromScaled (569663282256281199/1000000000000000000:ℚ) (4384825223115,4390141501532), powerIntervalFromScaled (635846034862841439/1000000000000000000:ℚ) (5150955122799,5155979851174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1884131229997,1898747062942), powerIntervalFromScaled (296642737/604646400:ℚ) (2147739753761,2163088723805)⟩,⟨powerIntervalFromScaled (657298344073881199/1000000000000000000:ℚ) (5407554784457,5412443089353), powerIntervalFromScaled (719782754383241439/1000000000000000000:ℚ) (6177083907353,6181458972962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2425277808491,2441236301650), powerIntervalFromScaled (28157189621/51394944000:ℚ) (2725993663904,2742446430023)⟩,⟨powerIntervalFromScaled (599362573452081199/1000000000000000000:ℚ) (4723777615572,4728987307426), powerIntervalFromScaled (665668096533841439/1000000000000000000:ℚ) (5508737044046,5513566589096)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (3022650047394,3039439341981), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3338604645242,3355604058073)⟩,⟨powerIntervalFromScaled (570966079606439571/1000000000000000000:ℚ) (4399525104977,4404837538798), powerIntervalFromScaled (159080072700236877/250000000000000000:ℚ) (5156584961925,5161606895280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2147739753761,2163088723805), powerIntervalFromScaled (889928211/1713164800:ℚ) (2429968236175,2445935713814)⟩,⟨powerIntervalFromScaled (661932914032339571/1000000000000000000:ℚ) (5463508713401,5468364864439), powerIntervalFromScaled (180952830041061877/250000000000000000:ℚ) (6227802707275,6232138795294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28157189621/51394944000:ℚ) (2725993663904,2742446430023), powerIntervalFromScaled (14820201653/25697472000:ℚ) (3045661382633,3062470963011)⟩,⟨powerIntervalFromScaled (600279389112639571/1000000000000000000:ℚ) (4734367918028,4739573690151), powerIntervalFromScaled (166496482287486877/250000000000000000:ℚ) (5512591056131,5517418308738)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3338604645242,3355604058073), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3671486455873,3688557441995)⟩,⟨powerIntervalFromScaled (142039945935349551/250000000000000000:ℚ) (4367880191407,4373200811756), powerIntervalFromScaled (126539386928667413/200000000000000000:ℚ) (5113622075906,5118665109663)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2429968236175,2445935713814), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2730987823007,2747447449580)⟩,⟨powerIntervalFromScaled (165567695745724551/250000000000000000:ℚ) (5467595007166,5472448776935), powerIntervalFromScaled (144712115110007413/200000000000000000:ℚ) (6224642044289,6228980579064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14820201653/25697472000:ℚ) (3045661382633,3062470963011), powerIntervalFromScaled (10374538997/17131648000:ℚ) (3384437328817,3401455391990)⟩,⟨powerIntervalFromScaled (149217497185474551/250000000000000000:ℚ) (4695023414686,4700243573022), powerIntervalFromScaled (132398252180847413/200000000000000000:ℚ) (5464214309607,5469070049783)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3671486455873,3688557441995), powerIntervalFromScaled (16855144771/25697472000:ℚ) (4021415104510,4038410700343)⟩,⟨powerIntervalFromScaled (280629155694737971/500000000000000000:ℚ) (4290365714036,4295704959100), powerIntervalFromScaled (31249602901591061/50000000000000000:ℚ) (5022644094015,5027730054003)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2730987823007,2747447449580), powerIntervalFromScaled (296642737/513949440:ℚ) (3050961843885,3067775982541)⟩,⟨powerIntervalFromScaled (329160891584837971/500000000000000000:ℚ) (5419895196865,5424776483150), powerIntervalFromScaled (35952096065921061/50000000000000000:ℚ) (6167771316320,6172153472382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10374538997/17131648000:ℚ) (3384437328817,3401455391990), powerIntervalFromScaled (8151707669/12848736000:ℚ) (3742471421629,3759539141603)⟩,⟨powerIntervalFromScaled (294572733631737971/500000000000000000:ℚ) (4606269076296,4611519902211), powerIntervalFromScaled (32684848536871061/50000000000000000:ℚ) (5364201265360,5369113899007)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (4021415104510,4038410700343), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4388505963791,4405271040178)⟩,⟨powerIntervalFromScaled (550277550982906601/1000000000000000000:ℚ) (4167946789921,4173311242704), powerIntervalFromScaled (613224123528419341/1000000000000000000:ℚ) (4884695299492,4889841714754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3050961843885,3067775982541), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3390046554405,3407066701876)⟩,⟨powerIntervalFromScaled (650097984813106601/1000000000000000000:ℚ) (5320987324568,5325923696439), powerIntervalFromScaled (710269449590919341/1000000000000000000:ℚ) (6057837459671,6062301748257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/12848736000:ℚ) (3742471421629,3759539141603), powerIntervalFromScaled (34090044361/51394944000:ℚ) (4119907690273,4136856094900)⟩,⟨powerIntervalFromScaled (577119045510706601/1000000000000000000:ℚ) (4469161624929,4474454869414), powerIntervalFromScaled (641118491816519341/1000000000000000000:ℚ) (5213653511769,5218646604591)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4388505963791,4405271040178), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4772870471602,4789241969510)⟩,⟨powerIntervalFromScaled (535235564872531053/1000000000000000000:ℚ) (4002089592948,4007479738414), powerIntervalFromScaled (23896569348755221/40000000000000000:ℚ) (4701297011614,4706514908383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3390046554405,3407066701876), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3748391774763,3765458939082)⟩,⟨powerIntervalFromScaled (637613867915331053/1000000000000000000:ℚ) (5171950791809,5176965050636), powerIntervalFromScaled (27890406986299221/40000000000000000:ℚ) (5895969938267,5900549810587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34090044361/51394944000:ℚ) (4119907690273,4136856094900), powerIntervalFromScaled (5928876341/8565824000:ℚ) (4516884758474,4533535051549)⟩,⟨powerIntervalFromScaled (560806256668631053/1000000000000000000:ℚ) (4285303817499,4290644207627), powerIntervalFromScaled (24970962442827221/40000000000000000:ℚ) (5014192540635,5019282366103)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4772870471602,4789241969510), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5593848176014,5608912707222)⟩,⟨powerIntervalFromScaled (59287992272095243/125000000000000000:ℚ) (3352628577417,3358017807238), powerIntervalFromScaled (148485761799695163/250000000000000000:ℚ) (4661329756461,4666561849901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3748391774763,3765458939082), powerIntervalFromScaled (296642737/428291200:ℚ) (4523434100985,4540078081716)⟩,⟨powerIntervalFromScaled (72648425090920243/125000000000000000:ℚ) (4515395694454,4520675316293), powerIntervalFromScaled (174097729220670163/250000000000000000:ℚ) (5885203919839,5889791250248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/8565824000:ℚ) (4516884758474,4533535051549), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5369991264922,5385471123467)⟩,⟨powerIntervalFromScaled (62081012069032743/125000000000000000:ℚ) (3586543583311,3591952755180), powerIntervalFromScaled (154885404627895163/250000000000000000:ℚ) (4958600091950,4963714820489)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5593848176014,5608912707222), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883)⟩,⟨powerIntervalFromScaled (27844953489653061/250000000000000000:ℚ) (401292154097,403193196886), powerIntervalFromScaled (284152591199412769/500000000000000000:ℚ) (4369517982718,4374838187617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4523434100985,4540078081716), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (56931308239928061/250000000000000000:ℚ) (1144280830422,1147932414584), powerIntervalFromScaled (337673294950862769/500000000000000000:ℚ) (5626480389804,5631238124066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5369991264922,5385471123467), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883)⟩,⟨powerIntervalFromScaled (27844953489653061/250000000000000000:ℚ) (401292154097,403193196886), powerIntervalFromScaled (295345436754012769/500000000000000000:ℚ) (4623982652428,4629227556869)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14727903995837,14754448996486)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1738774498243/5000000000000:ℚ) (2127707782648,2132552667999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (296642737/256974720:ℚ) (13615642309474,13635201707694)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15109053785832,15138084632858)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1930592316429/5000000000000:ℚ) (2480262105243,2485349669216)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14727903995837,14754448996486), powerIntervalFromScaled (15788353/12092928:ℚ) (17741140106101,17788510285957)⟩,⟨powerIntervalFromScaled (208215054584406601/1000000000000000000:ℚ) (1003554640461,1006951335598), powerIntervalFromScaled (148675280738670163/250000000000000000:ℚ) (4670048995554,4675278034644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13615642309474,13635201707694), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16712153148514,16752119673603)⟩,⟨powerIntervalFromScaled (96988885948106601/1000000000000000000:ℚ) (327664856829,329315196652), powerIntervalFromScaled (122765515429820163/250000000000000000:ℚ) (3527596365997,3533002685406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15109053785832,15138084632858), powerIntervalFromScaled (17050989779/12848736000:ℚ) (18374340267253,18426406446542)⟩,⟨powerIntervalFromScaled (246330033583906601/1000000000000000000:ℚ) (1283814236855,1287693320513), powerIntervalFromScaled (164622684753295163/250000000000000000:ℚ) (5421933289374,5426813412520)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17741140106101,17788510285957), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21056072770349,21129122142503)⟩,⟨powerIntervalFromScaled (392341227064481199/1000000000000000000:ℚ) (2539045201796,2544165754348), powerIntervalFromScaled (42483645893471061/50000000000000000:ℚ) (7876723948220,7879487456815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16712153148514,16752119673603), powerIntervalFromScaled (296642737/214145600:ℚ) (20150128161099,20215898963799)⟩,⟨powerIntervalFromScaled (289442531305781199/1000000000000000000:ℚ) (1626021299759,1630368052858), powerIntervalFromScaled (37917529999951061/50000000000000000:ℚ) (6668000630971,6671973459373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17050989779/12848736000:ℚ) (18374340267253,18426406446542), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21983359845503,22064048533314)⟩,⟨powerIntervalFromScaled (455661243179681199/1000000000000000000:ℚ) (3161338279737,3166693434120), powerIntervalFromScaled (47158277847526061/50000000000000000:ℚ) (9178429286385,9179585822515)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21056072770349,21129122142503), powerIntervalFromScaled (75448052927/51394944000:ℚ) (22827819216927,22915624696491)⟩,⟨powerIntervalFromScaled (325305941781679061/500000000000000000:ℚ) (5327151044263,5332084061713), powerIntervalFromScaled (455772382045313229/500000000000000000:ℚ) (8731122755321,8732864163305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20150128161099,20215898963799), powerIntervalFromScaled (296642737/205579776:ℚ) (21998580684656,22079396318858)⟩,⟨powerIntervalFromScaled (280008711319179061/500000000000000000:ℚ) (4276475369266,4281817735468), powerIntervalFromScaled (413960963163663229/500000000000000000:ℚ) (7583067329051,7586151417056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21983359845503,22064048533314), powerIntervalFromScaled (2267742389/1511616000:ℚ) (23918134925317,24015345212028)⟩,⟨powerIntervalFromScaled (371670295539379061/500000000000000000:ℚ) (6475528515064,6479665597985), powerIntervalFromScaled (510758407822163229/500000000000000000:ℚ) (10316344907925,10316817831145)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358)⟩ ![
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (22827819216927,22915624696491), powerIntervalFromScaled (153678623413/102789888000:ℚ) (23742453598843,23838132456398)⟩,⟨powerIntervalFromScaled (393719713196312349/500000000000000000:ℚ) (7046055592415,7049682252526), powerIntervalFromScaled (930695642799695433/1000000000000000000:ℚ) (9001183703125,9002575911864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21998580684656,22079396318858), powerIntervalFromScaled (296642737/201548800:ℚ) (22955408784649,23044302419764)⟩,⟨powerIntervalFromScaled (352257786582762349/500000000000000000:ℚ) (5986073406706,5990589733473), powerIntervalFromScaled (851312639136295433/1000000000000000000:ℚ) (7899004747788,7901743269161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267742389/1511616000:ℚ) (23918134925317,24015345212028), powerIntervalFromScaled (78586454911/51394944000:ℚ) (24918316430881,25024359443671)⟩,⟨powerIntervalFromScaled (448235498615812349/500000000000000000:ℚ) (8520401851464,8522407231857), powerIntervalFromScaled (1049318341526995433/1000000000000000000:ℚ) (10729674645981,10730786965988)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (23742453598843,23838132456398), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24676332598512,24780221054479)⟩,⟨powerIntervalFromScaled (83603777376071787/100000000000000000:ℚ) (7692223603944,7695190443840), powerIntervalFromScaled (984591184477819423/1000000000000000000:ℚ) (9775054159286,9775381026339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (22955408784649,23044302419764), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23934058113536,24031407503945)⟩,⟨powerIntervalFromScaled (75733329234131787/100000000000000000:ℚ) (6654899328772,6658883599208), powerIntervalFromScaled (909709829424419423/1000000000000000000:ℚ) (8705384366203,8707158420833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78586454911/51394944000:ℚ) (24918316430881,25024359443671), powerIntervalFromScaled (6672472383/4282912000:ℚ) (25940444443296,26055708627604)⟩,⟨powerIntervalFromScaled (95362405696451787/100000000000000000:ℚ) (9327928268199,9328882114815), powerIntervalFromScaled (1112139941790319423/1000000000000000000:ℚ) (11682332122029,11685006133355)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24676332598512,24780221054479), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25629508087230,25741946791796)⟩,⟨powerIntervalFromScaled (884023138507216649/1000000000000000000:ℚ) (8347626255296,8349842373991), powerIntervalFromScaled (1037912013468380397/1000000000000000000:ℚ) (10559473623606,10560319757289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23934058113536,24031407503945), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24934592326351,25040780652187)⟩,⟨powerIntervalFromScaled (809795690009616649/1000000000000000000:ℚ) (7341070525129,7344406273857), powerIntervalFromScaled (967795399507480397/1000000000000000000:ℚ) (9531719480808,9532391375327)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6672472383/4282912000:ℚ) (25940444443296,26055708627604), powerIntervalFromScaled (81552882281/51394944000:ℚ) (26984580604588,27109459685319)⟩,⟨powerIntervalFromScaled (1010434322985616649/1000000000000000000:ℚ) (10153018299012,10153245241650), powerIntervalFromScaled (1174663302820680397/1000000000000000000:ℚ) (12655541047833,12659928777892)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25629508087230,25741946791796), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26602031157946,26723365134456)⟩,⟨powerIntervalFromScaled (232845515743680457/250000000000000000:ℚ) (9010911814899,9012291220719), powerIntervalFromScaled (1090642750230507861/1000000000000000000:ℚ) (11353457184213,11355578630687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24934592326351,25040780652187), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25957074045866,26072489838102)⟩,⟨powerIntervalFromScaled (215472621721705457/250000000000000000:ℚ) (8043217303648,8045791875293), powerIntervalFromScaled (1025555220595107861/1000000000000000000:ℚ) (10376065004600,10376628825099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81552882281/51394944000:ℚ) (26984580604588,27109459685319), powerIntervalFromScaled (41518047983/25697472000:ℚ) (28050785593625,28185678504867)⟩,⟨powerIntervalFromScaled (266722328677630457/250000000000000000:ℚ) (10993540743766,10995073583894), powerIntervalFromScaled (1236874087271607861/1000000000000000000:ℚ) (13647992462576,13654241502292)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724)⟩ ![
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26602031157946,26723365134456), powerIntervalFromScaled (326834869739/205579776000:ℚ) (27095563796443,27221476144228)⟩,⟨powerIntervalFromScaled (250922725528024561/250000000000000000:ℚ) (10054042633772,10054122393293), powerIntervalFromScaled (54623166831731021/50000000000000000:ℚ) (11381194087244,11383361599613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25957074045866,26072489838102), powerIntervalFromScaled (32334058333/20557977600:ℚ) (26476564516830,26596741393625)⟩,⟨powerIntervalFromScaled (234798797726024561/250000000000000000:ℚ) (9121876060642,9123108342572), powerIntervalFromScaled (51499493078716021/50000000000000000:ℚ) (10441770181486,10442434594184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41518047983/25697472000:ℚ) (28050785593625,28185678504867), powerIntervalFromScaled (167555405617/102789888000:ℚ) (28592182605281,28732233641247)⟩,⟨powerIntervalFromScaled (287141586419999561/250000000000000000:ℚ) (12246334761631,12249987965857), powerIntervalFromScaled (62176954316826021/50000000000000000:ℚ) (13755717727090,13762175348581)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (27095563796443,27221476144228), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27593952150243,27724530740271)⟩,⟨powerIntervalFromScaled (513727508010702347/500000000000000000:ℚ) (10404196960714,10404803775339), powerIntervalFromScaled (1117800204665972187/1000000000000000000:ℚ) (11769418641326,11772241274451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (26476564516830,26596741393625), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27001564898343,27126601966269)⟩,⟨powerIntervalFromScaled (482777544030052347/500000000000000000:ℚ) (9499409683497,9500126709847), powerIntervalFromScaled (1058007327265772187/1000000000000000000:ℚ) (10859904975194,10861223660494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167555405617/102789888000:ℚ) (28592182605281,28732233641247), powerIntervalFromScaled (28173103217/17131648000:ℚ) (29139119158284,29284429975187)⟩,⟨powerIntervalFromScaled (588558448452602347/500000000000000000:ℚ) (12694232338700,12698690539270), powerIntervalFromScaled (1273790128157572187/1000000000000000000:ℚ) (14248013047509,14255439559593)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594)⟩ ![
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27593952150243,27724530740271), powerIntervalFromScaled (332399904857/205579776000:ℚ) (28097202397978,28232535632675)⟩,⟨powerIntervalFromScaled (525528443544114107/500000000000000000:ℚ) (10755692122962,10756845485359), powerIntervalFromScaled (1142980077216363229/1000000000000000000:ℚ) (12159295435452,12162794981869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27001564898343,27126601966269), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27532082743540,27662079758002)⟩,⟨powerIntervalFromScaled (495909080949114107/500000000000000000:ℚ) (9880354981380,9880529771877), powerIntervalFromScaled (1085934489749063229/1000000000000000000:ℚ) (11281825546433,11283828488683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28173103217/17131648000:ℚ) (29139119158284,29284429975187), powerIntervalFromScaled (170521832987/102789888000:ℚ) (29691602580661,29842275467040)⟩,⟨powerIntervalFromScaled (602786793946164107/500000000000000000:ℚ) (13145690772949,13150983954326), powerIntervalFromScaled (1303954060652863229/1000000000000000000:ℚ) (14744310324700,14752738999399)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (28097202397978,28232535632675), powerIntervalFromScaled (20948901401/12848736000:ℚ) (28605320674104,28745497484116)⟩,⟨powerIntervalFromScaled (1074495039859594543/1000000000000000000:ℚ) (11108384491457,11110103286229), powerIntervalFromScaled (73000082714581339/62500000000000000:ℚ) (12550675501369,12554873112773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27532082743540,27662079758002), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28068125547417,28203182908394)⟩,⟨powerIntervalFromScaled (1017983074415794543/1000000000000000000:ℚ) (10264177376650,10264571314934), powerIntervalFromScaled (69610616616318839/62500000000000000:ℚ) (11707388488225,11710105162964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170521832987/102789888000:ℚ) (29691602580661,29842275467040), powerIntervalFromScaled (10750315417/6424368000:ℚ) (30249640145988,30405778018703)⟩,⟨powerIntervalFromScaled (1233935058127894543/1000000000000000000:ℚ) (13600574656090,13606732280511), powerIntervalFromScaled (83376836055750089/62500000000000000:ℚ) (15244470166895,15253933733616)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045)⟩ ![
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (28605320674104,28745497484116), powerIntervalFromScaled (13518597599/8223191040:ℚ) (29118313069583,29263422910585)⟩,⟨powerIntervalFromScaled (219553606398326679/200000000000000000:ℚ) (11462133899342,11464436406713), powerIntervalFromScaled (298215587343374853/250000000000000000:ℚ) (12943413260204,12948329450741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28068125547417,28203182908394), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28609700747788,28749919495648)⟩,⟨powerIntervalFromScaled (208809703864586679/200000000000000000:ℚ) (10650933278434,10651921952086), powerIntervalFromScaled (285378001969949853/250000000000000000:ℚ) (12136454153434,12139913528132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/6424368000:ℚ) (30249640145988,30405778018703), powerIntervalFromScaled (57829420119/34263296000:ℚ) (30813239074257,30974945474544)⟩,⟨powerIntervalFromScaled (252439995836006679/200000000000000000:ℚ) (14058751849531,14065802858560), powerIntervalFromScaled (341003651442349853/250000000000000000:ℚ) (15748356375541,15758887022232)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (29118313069583,29263422910585), powerIntervalFromScaled (170373728767/102789888000:ℚ) (29636185632544,29786318482095)⟩,⟨powerIntervalFromScaled (70054653305245039/62500000000000000:ℚ) (11816803473985,11819707373603), powerIntervalFromScaled (304390399114708821/250000000000000000:ℚ) (13337366363367,13343021013067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28609700747788,28749919495648), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29156815726234,29302297537605)⟩,⟨powerIntervalFromScaled (66875826294026289/62500000000000000:ℚ) (11040664903472,11042273833963), powerIntervalFromScaled (292289875502458821/250000000000000000:ℚ) (12568886437929,12573116972913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57829420119/34263296000:ℚ) (30813239074257,30974945474544), powerIntervalFromScaled (87485737021/51394944000:ℚ) (31382406532734,31549785622316)⟩,⟨powerIntervalFromScaled (80647940834457539/62500000000000000:ℚ) (14520093312661,14528066128866), powerIntervalFromScaled (348477077620233821/250000000000000000:ℚ) (16255835782780,16267465157205)⟩⟩])

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (101/128:ℚ) (5994605846654,6008824488230)⟩ ![
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (29636185632544,29786318482095), powerIntervalFromScaled (684277432627/411159552000:ℚ) (29896953855320,30049632112968)⟩,⟨powerIntervalFromScaled (115831943454119113/100000000000000000:ℚ) (12398767091388,12402691590849), powerIntervalFromScaled (243128335797368707/200000000000000000:ℚ) (13306609897169,13312206270138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29156815726234,29302297537605), powerIntervalFromScaled (67931186773/41115955200:ℚ) (29432452923828,29580604593409)⟩,⟨powerIntervalFromScaled (111038244391019113/100000000000000000:ℚ) (11655333642306,11657961772079), powerIntervalFromScaled (233747785406188707/200000000000000000:ℚ) (12562272446395,12566491019431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87485737021/51394944000:ℚ) (31382406532734,31549785622316), powerIntervalFromScaled (117142053923/68526592000:ℚ) (31669080686357,31839335374086)⟩,⟨powerIntervalFromScaled (133294152456019113/100000000000000000:ℚ) (15226287054609,15235712569394), powerIntervalFromScaled (278922401019728707/200000000000000000:ℚ) (16267843028573,16279498685437)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5994605846654,6008824488230), powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292)⟩ ![
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (29896953855320,30049632112968), powerIntervalFromScaled (343529975093/205579776000:ℚ) (30158944368939,30314190723375)⟩,⟨powerIntervalFromScaled (292472436167825863/250000000000000000:ℚ) (12580372901786,12584624223178), powerIntervalFromScaled (613861682808087537/500000000000000000:ℚ) (13500528270199,13506493819230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67931186773/41115955200:ℚ) (29432452923828,29580604593409), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29709477809015,29860324992723)⟩,⟨powerIntervalFromScaled (280859912880525863/250000000000000000:ℚ) (11856388167939,11859360171389), powerIntervalFromScaled (591168396275487537/500000000000000000:ℚ) (12776670296094,12781279224618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117142053923/68526592000:ℚ) (31669080686357,31839335374086), powerIntervalFromScaled (176454687727/102789888000:ℚ) (31957149636786,32130306194041)⟩,⟨powerIntervalFromScaled (336775606943750863/250000000000000000:ℚ) (15463518303424,15473442776809), powerIntervalFromScaled (704667456341387537/500000000000000000:ℚ) (16519704368891,16531914318807)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292), powerIntervalFromScaled (103/128:ℚ) (6253956712887,6267561416853)⟩ ![
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (30158944368939,30314190723375), powerIntervalFromScaled (137968493549/82231910400:ℚ) (30422157917657,30579995121943)⟩,⟨powerIntervalFromScaled (1181417803476804043/1000000000000000000:ℚ) (12762144431020,12766726743665), powerIntervalFromScaled (1239763588709010457/1000000000000000000:ℚ) (13694662077950,13701001327789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29709477809015,29860324992723), powerIntervalFromScaled (22841490749/13705318400:ℚ) (29987891289082,30141459721233)⟩,⟨powerIntervalFromScaled (1136471147484404043/1000000000000000000:ℚ) (12058128357400,12061450460009), powerIntervalFromScaled (1195910048638010457/1000000000000000000:ℚ) (12991821644399,12996827633549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176454687727/102789888000:ℚ) (31957149636786,32130306194041), powerIntervalFromScaled (354392589139/205579776000:ℚ) (32246614265465,32422699040118)⟩,⟨powerIntervalFromScaled (1361238330261504043/1000000000000000000:ℚ) (15701485035987,15711915408186), powerIntervalFromScaled (1424033980526510457/1000000000000000000:ℚ) (16772376007088,16785147725254)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6253956712887,6267561416853), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (30422157917657,30579995121943), powerIntervalFromScaled (86578123163/51394944000:ℚ) (30686595243174,30847046114553)⟩,⟨powerIntervalFromScaled (596451722249449/500000000000000:ℚ) (12944065617602,12948983016503), powerIntervalFromScaled (1251762166899745897/1000000000000000000:ℚ) (13888994717178,13895712115418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (29987891289082,30141459721233), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30267694267968,30424009761031)⟩,⟨powerIntervalFromScaled (574738390820699/500000000000000:ℚ) (12260538819887,12264217186473), powerIntervalFromScaled (1209458531547545897/1000000000000000000:ℚ) (13207710720717,13213120413266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354392589139/205579776000:ℚ) (32246614265465,32422699040118), powerIntervalFromScaled (14828158451/8565824000:ℚ) (32537475450696,32716514866880)⟩,⟨powerIntervalFromScaled (687674539639849/500000000000000:ℚ) (15940172112893,15951115259380), powerIntervalFromScaled (1438709042132445897/1000000000000000000:ℚ) (17025842391568,17039183286760)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264)⟩ ![
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (30686595243174,30847046114553), powerIntervalFromScaled (695407502863/411159552000:ℚ) (30952257084651,31115344504361)⟩,⟨powerIntervalFromScaled (150543312875370373/125000000000000000:ℚ) (13126120572619,13131377078722), powerIntervalFromScaled (631859460349319913/500000000000000000:ℚ) (14083509756026,14090609673353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30267694267968,30424009761031), powerIntervalFromScaled (69117757721/41115955200:ℚ) (30548887646291,30707976090643)⟩,⟨powerIntervalFromScaled (145307050685295373/125000000000000000:ℚ) (12463604348347,12467645083173), powerIntervalFromScaled (611491039663419913/500000000000000000:ℚ) (13424321935556,13430141912000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14828158451/8565824000:ℚ) (32537475450696,32716514866880), powerIntervalFromScaled (357359016509/205579776000:ℚ) (32829734067661,33011754625536)⟩,⟨powerIntervalFromScaled (173679315469395373/125000000000000000:ℚ) (16179564554393,16191027286033), powerIntervalFromScaled (726679966408069913/500000000000000000:ℚ) (17280088128927,17294005543603)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264), powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931)⟩ ![
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (30952257084651,31115344504361), powerIntervalFromScaled (349095010211/205579776000:ℚ) (31219144178731,31384891091815)⟩,⟨powerIntervalFromScaled (1215746815945178061/1000000000000000000:ℚ) (13308293576102,13313893136561), powerIntervalFromScaled (15945420905696691/12500000000000000:ℚ) (14278190930492,14285677660922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (30548887646291,30707976090643), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30831472321376,30993359685061)⟩,⟨powerIntervalFromScaled (1175409872109178061/1000000000000000000:ℚ) (12667309914672,12671719061562), powerIntervalFromScaled (15456006647254191/12500000000000000:ℚ) (13641639875886,13647876654538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357359016509/205579776000:ℚ) (32829734067661,33011754625536), powerIntervalFromScaled (10554183241/6046464000:ℚ) (33123390988449,33308419263975)⟩,⟨powerIntervalFromScaled (1403494514246178061/1000000000000000000:ℚ) (16419647536692,16431636599865), powerIntervalFromScaled (18349831120896691/12500000000000000:ℚ) (17535097980365,17549599190767)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931), powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343)⟩ ![
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (31219144178731,31384891091815), powerIntervalFromScaled (700972537981/411159552000:ℚ) (31487257259553,31655686674679)⟩,⟨powerIntervalFromScaled (1227104221940680233/1000000000000000000:ℚ) (13490569073541,13496515561980), powerIntervalFromScaled (321876561581370571/250000000000000000:ℚ) (14473022141009,14480899902138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30831472321376,30993359685061), powerIntervalFromScaled (13942208639/8223191040:ℚ) (31115449187281,31280161515767)⟩,⟨powerIntervalFromScaled (1188337036205180233/1000000000000000000:ℚ) (12871640665103,12876424207553), powerIntervalFromScaled (312488432608570571/250000000000000000:ℚ) (13859649300669,13866309337754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10554183241/6046464000:ℚ) (33123390988449,33308419263975), powerIntervalFromScaled (120108481293/68526592000:ℚ) (33418447082076,33606509726783)⟩,⟨powerIntervalFromScaled (1417528902912480233/1000000000000000000:ℚ) (16660406388387,16672928465119), powerIntervalFromScaled (370647137883970571/250000000000000000:ℚ) (17790856858175,17805949074441)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (31487257259553,31655686674679), powerIntervalFromScaled (35187752777/20557977600:ℚ) (31756597058774,31927732048051)⟩,⟨powerIntervalFromScaled (1238418561231246507/1000000000000000000:ℚ) (13672931672500,13679228889282), powerIntervalFromScaled (1299336468232790079/1000000000000000000:ℚ) (14667987449165,14676260382418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (31115449187281,31280161515767), powerIntervalFromScaled (17501921483/10278988800:ℚ) (31400819134821,31568382550760)⟩,⟨powerIntervalFromScaled (1201237754004046507/1000000000000000000:ℚ) (13076581915794,13081745777094), powerIntervalFromScaled (1263401518503690079/1000000000000000000:ℚ) (14078335136578,14085424826331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120108481293/68526592000:ℚ) (33418447082076,33606509726783), powerIntervalFromScaled (90452164391/51394944000:ℚ) (33714903214510,33906026955276)⟩,⟨powerIntervalFromScaled (1431537543483546507/1000000000000000000:ℚ) (16901826587014,16914888295108), powerIntervalFromScaled (1497165958955290079/1000000000000000000:ℚ) (18047349822413,18063040188683)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825)⟩ ![
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (31756597058774,31927732048051), powerIntervalFromScaled (706537573099/411159552000:ℚ) (32027164305589,32201028004381)⟩,⟨powerIntervalFromScaled (49987587026236743/40000000000000000:ℚ) (13855366139389,13862017811885), powerIntervalFromScaled (52444966633581217/40000000000000000:ℚ) (14863071074527,14871743245401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (31400819134821,31568382550760), powerIntervalFromScaled (23434776223/13705318400:ℚ) (31687583051595,31858023754588)⟩,⟨powerIntervalFromScaled (48564475330424743/40000000000000000:ℚ) (13282119148574,13287669191928), powerIntervalFromScaled (51072949634409217/40000000000000000:ℚ) (14297682473887,14305208148658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90452164391/51394944000:ℚ) (33714903214510,33906026955276), powerIntervalFromScaled (363291871249/205579776000:ℚ) (34012760248697,34206971887518)⟩,⟨powerIntervalFromScaled (57820811649180743/40000000000000000:ℚ) (17143893755748,17157501648918), powerIntervalFromScaled (60468742166129217/40000000000000000:ℚ) (18304562077640,18320857672168)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (32027164305589,32201028004381), powerIntervalFromScaled (354660045329/205579776000:ℚ) (32298959726742,32475575333492)⟩,⟨powerIntervalFromScaled (1260917408620863649/1000000000000000000:ℚ) (14037857396320,14044867179183), powerIntervalFromScaled (82679323032015191/62500000000000000:ℚ) (15058257391575,15067332789899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (31687583051595,31858023754588), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31975741822013,32149086088370)⟩,⟨powerIntervalFromScaled (1226959283221463649/1000000000000000000:ℚ) (13488238006866,13494180035515), powerIntervalFromScaled (80638765250002691/62500000000000000:ℚ) (14517676562509,14525644492865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363291871249/205579776000:ℚ) (34012760248697,34206971887518), powerIntervalFromScaled (60795847489/34263296000:ℚ) (34312019044577,34509345458349)⟩,⟨powerIntervalFromScaled (1459477002931663649/1000000000000000000:ℚ) (17386593660203,17400754228206), powerIntervalFromScaled (95390386312371441/62500000000000000:ℚ) (18562478969803,18579386805073)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600)⟩ ![
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (32298959726742,32475575333492), powerIntervalFromScaled (712102608217/411159552000:ℚ) (32571984046553,32751374822599)⟩,⟨powerIntervalFromScaled (3180254012675349/2500000000000000:ℚ) (14220390518083,14227761993519), powerIntervalFromScaled (1334571307290543287/1000000000000000000:ℚ) (15253530926747,15263013466932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31975741822013,32149086088370), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32265296327316,32441570509825)⟩,⟨powerIntervalFromScaled (3099449536493099/2500000000000000:ℚ) (13694924291765,13701264049114), powerIntervalFromScaled (1303590876013143287/1000000000000000000:ℚ) (14738302808191,14746719203021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60795847489/34263296000:ℚ) (34312019044577,34509345458349), powerIntervalFromScaled (366258298619/205579776000:ℚ) (34612680459115,34813148599409)⟩,⟨powerIntervalFromScaled (3683518842134099/2500000000000000:ℚ) (17629912205331,17644631874108), powerIntervalFromScaled (1540748684971543287/1000000000000000000:ℚ) (18821085983214,18838613006055)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (32571984046553,32751374822599), powerIntervalFromScaled (44680320361/25697472000:ℚ) (32846237986928,33028427256326)⟩,⟨powerIntervalFromScaled (256648422291657127/200000000000000000:ℚ) (14402950729235,14410687407277), powerIntervalFromScaled (1346230414856457311/1000000000000000000:ℚ) (15448876355579,15458769876879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32265296327316,32441570509825), powerIntervalFromScaled (296642737/171316480:ℚ) (32556247445604,32735477973299)⟩,⟨powerIntervalFromScaled (250514667906917127/200000000000000000:ℚ) (13902163958262,13908907128007), powerIntervalFromScaled (1316935486553757311/1000000000000000000:ℚ) (14959546768856,14968417775485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366258298619/205579776000:ℚ) (34612680459115,34813148599409), powerIntervalFromScaled (22983844519/12848736000:ℚ) (34914745346317,35118382239160)⟩,⟨powerIntervalFromScaled (297462350542897127/200000000000000000:ℚ) (17873835432463,17889120564272), powerIntervalFromScaled (1555225913139857311/1000000000000000000:ℚ) (19080368737640,19098521829339)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543)⟩ ![
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (32846237986928,33028427256326), powerIntervalFromScaled (143533528667/82231910400:ℚ) (33121722267379,33306733416726)⟩,⟨powerIntervalFromScaled (1294338775722453433/1000000000000000000:ℚ) (14585523401272,14593628720059), powerIntervalFromScaled (1357846325505072417/1000000000000000000:ℚ) (15644278499960,15654586766725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32556247445604,32735477973299), powerIntervalFromScaled (71490899617/41115955200:ℚ) (32848596051860,33030809429788)⟩,⟨powerIntervalFromScaled (1265339721590053433/1000000000000000000:ℚ) (14109943111620,14117095317877), powerIntervalFromScaled (1330253926811272417/1000000000000000000:ℚ) (15181394151078,15190725855376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/12848736000:ℚ) (34914745346317,35118382239160), powerIntervalFromScaled (123074908663/68526592000:ℚ) (35218214557254,35425047302913)⟩,⟨powerIntervalFromScaled (1501189511661353433/1000000000000000000:ℚ) (18118349516415,18134206409974), powerIntervalFromScaled (1569677714123772417/1000000000000000000:ℚ) (19340312985489,19359098961917)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (33121722267379,33306733416726), powerIntervalFromScaled (360225080447/205579776000:ℚ) (33398437605043,33586294083302)⟩,⟨powerIntervalFromScaled (261078289451242979/200000000000000000:ℚ) (14768094049912,14776571375965), powerIntervalFromScaled (342354718778709033/250000000000000000:ℚ) (15839722325448,15850449027388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (32848596051860,33030809429788), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33142343017974,33327565826966)⟩,⟨powerIntervalFromScaled (255615765140862979/200000000000000000:ℚ) (14318248003886,14325814811325), powerIntervalFromScaled (335886512370309033/250000000000000000:ℚ) (15403830806682,15413629233178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123074908663/68526592000:ℚ) (35218214557254,35425047302913), powerIntervalFromScaled (185353969837/102789888000:ℚ) (35523088940086,35733144712848)⟩,⟨powerIntervalFromScaled (303008135248742979/200000000000000000:ℚ) (18363440762721,18379875653344), powerIntervalFromScaled (396025984517359033/250000000000000000:ℚ) (19600904609078,19620330220805)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876)⟩ ![
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (33398437605043,33586294083302), powerIntervalFromScaled (723232678453/411159552000:ℚ) (33676384714697,33867110033018)⟩,⟨powerIntervalFromScaled (329099994220761089/250000000000000000:ℚ) (14950648332455,14959500960959), powerIntervalFromScaled (1380947901119561819/1000000000000000000:ℚ) (16035192938696,16046341691145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33142343017974,33327565826966), powerIntervalFromScaled (24028061697/13705318400:ℚ) (33437489212765,33625748109209)⟩,⟨powerIntervalFromScaled (322697629544036089/250000000000000000:ℚ) (14527065030516,14535051944494), powerIntervalFromScaled (1356811708738661819/1000000000000000000:ℚ) (15626842729478,15637113841477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185353969837/102789888000:ℚ) (35523088940086,35733144712848), powerIntervalFromScaled (372191153359/205579776000:ℚ) (35829369340082,36042675388039)⟩,⟨powerIntervalFromScaled (382216277596836089/250000000000000000:ℚ) (18609095604934,18626114664678), powerIntervalFromScaled (1598504436621661819/1000000000000000000:ℚ) (19862129618012,19882201550432)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (33676384714697,33867110033018), powerIntervalFromScaled (10676694059/6046464000:ℚ) (33955564308775,34149182040325)⟩,⟨powerIntervalFromScaled (663682108415884473/500000000000000000:ℚ) (15133172045247,15142403200329), powerIntervalFromScaled (1392433242481032123/1000000000000000000:ℚ) (16230675584966,16242249929140)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (33437489212765,33625748109209), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33734035502006,33925357217621)⟩,⟨powerIntervalFromScaled (651737333319284473/500000000000000000:ℚ) (14736380727144,14744793193842), powerIntervalFromScaled (1370050760210632123/1000000000000000000:ℚ) (15850416052109,15861165751810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372191153359/205579776000:ℚ) (35829369340082,36042675388039), powerIntervalFromScaled (31139530587/17131648000:ℚ) (36137056599637,36353640244475)⟩,⟨powerIntervalFromScaled (771331339685134473/500000000000000000:ℚ) (18855300602041,18872909939844), powerIntervalFromScaled (1612879062896032123/1000000000000000000:ℚ) (20123974146633,20144699020087)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (33955564308775,34149182040325), powerIntervalFromScaled (728797713571/411159552000:ℚ) (34235977097385,34432510877173)⟩,⟨powerIntervalFromScaled (133828402071120403/100000000000000000:ℚ) (15315651121208,15325263956222), powerIntervalFromScaled (21935542807217093/15625000000000000:ℚ) (16426155645704,16438159048972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33734035502006,33925357217621), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34031982748447,34226394090060)⟩,⟨powerIntervalFromScaled (131613114003430403/100000000000000000:ℚ) (14946181766453,14955025173010), powerIntervalFromScaled (43226970654706061/31250000000000000:ℚ) (16074537043014,16085771171627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31139530587/17131648000:ℚ) (36137056599637,36353640244475), powerIntervalFromScaled (375157580729/205579776000:ℚ) (36446151558304,36666040195086)⟩,⟨powerIntervalFromScaled (155643324979740403/100000000000000000:ℚ) (19102042435930,19120248097760), powerIntervalFromScaled (50850864732912311/31250000000000000:ℚ) (20386424451564,20407808821464)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (34235977097385,34432510877173), powerIntervalFromScaled (73158023113/41115955200:ℚ) (34517623788325,34717097313032)⟩,⟨powerIntervalFromScaled (134915924348681849/100000000000000000:ℚ) (15498071627458,15508069225266), powerIntervalFromScaled (353818058649919749/250000000000000000:ℚ) (16621618636211,16634054492361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34031982748447,34226394090060), powerIntervalFromScaled (12162352217/6852659200:ℚ) (34331331811839,34528859661158)⟩,⟨powerIntervalFromScaled (132875980859301849/100000000000000000:ℚ) (15156454955170,15165734629824), powerIntervalFromScaled (349112117353069749/250000000000000000:ℚ) (16299192103484,16310916441355)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375157580729/205579776000:ℚ) (36446151558304,36666040195086), powerIntervalFromScaled (188320397207/102789888000:ℚ) (36756655052802,36979876149761)⟩,⟨powerIntervalFromScaled (157017668957871849/100000000000000000:ℚ) (19349307908992,19368115877985), powerIntervalFromScaled (410387529568144749/250000000000000000:ℚ) (20649466909316,20671517266274)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700)⟩ ![
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (34517623788325,34717097313032), powerIntervalFromScaled (734362748689/411159552000:ℚ) (34800505087101,35002942114908)⟩,⟨powerIntervalFromScaled (13599897414569617/10000000000000000:ℚ) (15680419763008,15690805136268), powerIntervalFromScaled (713312785340613199/500000000000000000:ℚ) (16817050203380,16829921832885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (34331331811839,34528859661158), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34632083548954,34832754862349)⟩,⟨powerIntervalFromScaled (13413605438083617/10000000000000000:ℚ) (15367187231160,15376908443388), powerIntervalFromScaled (704803422712663199/500000000000000000:ℚ) (16524367764841,16536588031575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188320397207/102789888000:ℚ) (36756655052802,36979876149761), powerIntervalFromScaled (126041336033/68526592000:ℚ) (37068567917047,37295149015374)⟩,⟨powerIntervalFromScaled (15838928679046617/10000000000000000:ℚ) (19597083941732,19616500138346), powerIntervalFromScaled (827923130363913199/500000000000000000:ℚ) (20913088013990,20935810783942)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (34800505087101,35002942114908), powerIntervalFromScaled (92143158281/51394944000:ℚ) (35084621696940,35290046047359)⟩,⟨powerIntervalFromScaled (1370775372230192653/1000000000000000000:ℚ) (15862681856529,15873457947978), powerIntervalFromScaled (143793459271766927/100000000000000000:ℚ) (17012436123501,17025746773794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34632083548954,34832754862349), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34934238813609,35138080621894)⟩,⟨powerIntervalFromScaled (1353933218415492653/1000000000000000000:ℚ) (15578365660616,15588533621276), powerIntervalFromScaled (142273805017116927/100000000000000000:ℚ) (16750050685707,16762772540291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126041336033/68526592000:ℚ) (37068567917047,37295149015374), powerIntervalFromScaled (47450902723/25697472000:ℚ) (37381890982166,37611859695803)⟩,⟨powerIntervalFromScaled (1597581655224792653/1000000000000000000:ℚ) (19845357570518,19865387852675), powerIntervalFromScaled (167011595756206927/100000000000000000:ℚ) (21177274375035,21200675919375)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042)⟩ ![
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (35084621696940,35290046047359), powerIntervalFromScaled (739927783807/411159552000:ℚ) (35369974318811,35578409872516)⟩,⟨powerIntervalFromScaled (690757997351392851/500000000000000000:ℚ) (16044844364186,16056014046927), powerIntervalFromScaled (1449199146920823361/1000000000000000000:ℚ) (17207762300153,17221515145894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34934238813609,35138080621894), powerIntervalFromScaled (24621347171/13705318400:ℚ) (35237798456686,35444837864900)⟩,⟨powerIntervalFromScaled (683238853184842851/500000000000000000:ℚ) (15789977435360,15800597296831), powerIntervalFromScaled (1435841946159223361/1000000000000000000:ℚ) (16976227649359,16989456690290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47450902723/25697472000:ℚ) (37381890982166,37611859695803), powerIntervalFromScaled (381090435469/205579776000:ℚ) (37696625076521,37930009091954)⟩,⟨powerIntervalFromScaled (805621461612692851/500000000000000000:ℚ) (20094115945358,20114766108592), powerIntervalFromScaled (1684359068864623361/1000000000000000000:ℚ) (21442012715092,21466099330797)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (35369974318811,35578409872516), powerIntervalFromScaled (371355150683/205579776000:ℚ) (35656563651433,35868034350095)⟩,⟨powerIntervalFromScaled (278442293807542583/200000000000000000:ℚ) (16226893867556,16238459945349), powerIntervalFromScaled (58416763235147029/40000000000000000:ℚ) (17403014762128,17417212905479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (35237798456686,35444837864900), powerIntervalFromScaled (1483213685/822319104:ℚ) (35542763326160,35753027513345)⟩,⟨powerIntervalFromScaled (275798776565042583/200000000000000000:ℚ) (16002009870225,16013086726553), powerIntervalFromScaled (57956735888147029/40000000000000000:ℚ) (17202885561180,17216627326591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381090435469/205579776000:ℚ) (37696625076521,37930009091954), powerIntervalFromScaled (63762274859/34263296000:ℚ) (38012771025726,38249598101778)⟩,⟨powerIntervalFromScaled (324975308961742583/200000000000000000:ℚ) (20343346327776,20364622105383), powerIntervalFromScaled (67943018241879029/40000000000000000:ℚ) (21707289867882,21732067787647)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528)⟩ ![
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (35656563651433,35868034350095), powerIntervalFromScaled (29819712757/16446382080:ℚ) (35944390391298,36158920237417)⟩,⟨powerIntervalFromScaled (43839426770079749/31250000000000000:ℚ) (16408817071582,16420782279131), powerIntervalFromScaled (1471594243533026617/1000000000000000000:ℚ) (17598179661454,17612826132354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (35542763326160,35753027513345), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35849134267111,36062650486106)⟩,⟨powerIntervalFromScaled (5435475094200203/3906250000000000:ℚ) (16214450400540,16225989287585), powerIntervalFromScaled (1461967268401926617/1000000000000000000:ℚ) (17430011446203,17444271413995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63762274859/34263296000:ℚ) (38012771025726,38249598101778), powerIntervalFromScaled (22591580167/12092928000:ℚ) (38330329652670,38570627620299)⟩,⟨powerIntervalFromScaled (25601287407372687/15625000000000000:ℚ) (20593036088730,20614943151919), powerIntervalFromScaled (1712764981821226617/1000000000000000000:ℚ) (21973092776189,21998568168556)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (29819712757/16446382080:ℚ) (35944390391298,36158920237417), powerIntervalFromScaled (187068834121/102789888000:ℚ) (36233455232684,36451068289424)⟩,⟨powerIntervalFromScaled (1413466420149457883/1000000000000000000:ℚ) (16590600802617,16602967805860), powerIntervalFromScaled (1482724485156731389/1000000000000000000:ℚ) (17793243271455,17808341027893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35849134267111,36062650486106), powerIntervalFromScaled (6229497477/3426329600:ℚ) (36156912121755,36373707698974)⟩,⟨powerIntervalFromScaled (1403940807730757883/1000000000000000000:ℚ) (16427286579674,16439292475252), powerIntervalFromScaled (1474988426111731389/1000000000000000000:ℚ) (17657592446715,17672376034685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22591580167/12092928000:ℚ) (38330329652670,38570627620299), powerIntervalFromScaled (96385019131/51394944000:ℚ) (38649301777532,38893098539627)⟩,⟨powerIntervalFromScaled (1652060346286657883/1000000000000000000:ℚ) (20843172706610,20865716664650), powerIntervalFromScaled (1726927510177031389/1000000000000000000:ℚ) (22239408489872,22265587459367)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977)⟩ ![
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (36233455232684,36451068289424), powerIntervalFromScaled (751057854043/411159552000:ℚ) (36523758867668,36744479258693)⟩,⟨powerIntervalFromScaled (1424025623395149687/1000000000000000000:ℚ) (16772232006519,16785003402920), powerIntervalFromScaled (746904828665822269/500000000000000000:ℚ) (17988191984876,18003743913170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (36156912121755,36373707698974), powerIntervalFromScaled (75050612461/41115955200:ℚ) (36466097729457,36686200064682)⟩,⟨powerIntervalFromScaled (1416371312302249687/1000000000000000000:ℚ) (16640506076694,16652983900729), powerIntervalFromScaled (743990868965272269/500000000000000000:ℚ) (17885615819966,17900928385938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96385019131/51394944000:ℚ) (38649301777532,38893098539627), powerIntervalFromScaled (129007763403/68526592000:ℚ) (38969688217806,39217011748986)⟩,⟨powerIntervalFromScaled (1665610277879949687/1000000000000000000:ℚ) (21093743765292,21116930165663), powerIntervalFromScaled (870531453180472269/500000000000000000:ℚ) (22506224163966,22533112751229)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (751057854043/411159552000:ℚ) (36523758867668,36744479258693), powerIntervalFromScaled (376920185801/205579776000:ℚ) (36815301986143,37039153895454)⟩,⟨powerIntervalFromScaled (358634782850139691/250000000000000000:ℚ) (16953697746793,16966876065632), powerIntervalFromScaled (376212403231797323/250000000000000000:ℚ) (18183012312062,18199021227136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (36466097729457,36686200064682), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36776691926760,37000128492925)⟩,⟨powerIntervalFromScaled (357193254394864691/250000000000000000:ℚ) (16854096674070,16867051288737), powerIntervalFromScaled (375236768168572323/250000000000000000:ℚ) (18114068935925,18129915777888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129007763403/68526592000:ℚ) (38969688217806,39217011748986), powerIntervalFromScaled (194253251947/102789888000:ℚ) (39291489788315,39542368134730)⟩,⟨powerIntervalFromScaled (419783016603589691/250000000000000000:ℚ) (21344736952245,21368571280794), powerIntervalFromScaled (438792759213697323/250000000000000000:ℚ) (22773527056813,22801131238738)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885)⟩ ![
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (36815301986143,37039153895454), powerIntervalFromScaled (756622889161/411159552000:ℚ) (37108085275836,37335092947609)⟩,⟨powerIntervalFromScaled (289001362070446087/200000000000000000:ℚ) (17134985202799,17148572905467), powerIntervalFromScaled (1515844206079816579/1000000000000000000:ℚ) (18377690879202,18394159524865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36776691926760,37000128492925), powerIntervalFromScaled (296642737/161239040:ℚ) (37088695547396,37315493890383)⟩,⟨powerIntervalFromScaled (288229160882786087/200000000000000000:ℚ) (17068046265480,17081482475360), powerIntervalFromScaled (1513884300357216579/1000000000000000000:ℚ) (18342939275132,18359325631370)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194253251947/102789888000:ℚ) (39291489788315,39542368134730), powerIntervalFromScaled (389989717579/205579776000:ℚ) (39614707301233,39869168580362)⟩,⟨powerIntervalFromScaled (338525118113886087/200000000000000000:ℚ) (21596140056704,21620627737793), powerIntervalFromScaled (1769251769355116579/1000000000000000000:ℚ) (23041304528262,23069630218130)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756622889161/411159552000:ℚ) (37108085275836,37335092947609), powerIntervalFromScaled (296642737/160609200:ℚ) (37402109422315,37632297160741)⟩,⟨powerIntervalFromScaled (727714263791687231/500000000000000000:ℚ) (17316081668016,17330081148306), powerIntervalFromScaled (381698323043091537/250000000000000000:ℚ) (18572214426611,18589145475838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (37088695547396,37315493890383), powerIntervalFromScaled (296642737/160609200:ℚ) (37402109422315,37632297160741)⟩,⟨powerIntervalFromScaled (726744777369687231/500000000000000000:ℚ) (17282342853657,17296265405882), powerIntervalFromScaled (381698323043091537/250000000000000000:ℚ) (18572214426611,18589145475838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (389989717579/205579776000:ℚ) (39614707301233,39869168580362), powerIntervalFromScaled (2038921517/1070728000:ℚ) (39939341566102,40197413966560)⟩,⟨powerIntervalFromScaled (853045365061537231/500000000000000000:ℚ) (21847940967884,21873087364544), powerIntervalFromScaled (445826243188566537/250000000000000000:ℚ) (23309544037942,23338597085557)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T4Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T4Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T4Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T4Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T4Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T4Pack4Fast.wy smallRowParametersB5T4Pack4Fast.wz smallRowParametersB5T4Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB5T5Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(6199785273129/8000000000000:ℚ),(3319873273129/8000000000000:ℚ),(26593/125000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (12240313/401523000:ℚ) (5316396053,5505243163)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (140986125754924853/250000000000000000:ℚ) (4320483518888,4325815769846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (559686231/4282912000:ℚ) (123311567627,125846680398)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (132843300531299853/250000000000000000:ℚ) (3959848357021,3965243448410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (232871063/1606092000:ℚ) (154349572374,157359142223)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (132843300531299853/250000000000000000:ℚ) (3959848357021,3965243448410)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (5316396053,5505243163), powerIntervalFromScaled (257351689/1606092000:ℚ) (191546519328,195086267037)⟩,⟨powerIntervalFromScaled (500646173358094543/1000000000000000000:ℚ) (3628923655748,3634333997102), powerIntervalFromScaled (718565694683480397/1000000000000000000:ℚ) (6161787297899,6166173999197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (123311567627,125846680398), powerIntervalFromScaled (6508454567/25697472000:ℚ) (514930893418,522051170052)⟩,⟨powerIntervalFromScaled (467949683056594543/1000000000000000000:ℚ) (3287028099804,3292407499158), powerIntervalFromScaled (706766177526080397/1000000000000000000:ℚ) (6014111277624,6018607422889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (154349572374,157359142223), powerIntervalFromScaled (882523/3212184:ℚ) (613874134886,621856357874)⟩,⟨powerIntervalFromScaled (457969164274394543/1000000000000000000:ℚ) (3184825559792,3190185794261), powerIntervalFromScaled (703662377051380397/1000000000000000000:ℚ) (5975455227610,5979979146978)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/1606092000:ℚ) (191546519328,195086267037), powerIntervalFromScaled (232871063/803046000:ℚ) (689811167926,698403601442)⟩,⟨powerIntervalFromScaled (64733205373221787/100000000000000000:ℚ) (5287851590165,5292805815126), powerIntervalFromScaled (428103821254363229/500000000000000000:ℚ) (7965637559404,7968300804627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6508454567/25697472000:ℚ) (514930893418,522051170052), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1208008488140,1219887164904)⟩,⟨powerIntervalFromScaled (59518369738601787/100000000000000000:ℚ) (4675602166162,4680829247506), powerIntervalFromScaled (411934602549863229/500000000000000000:ℚ) (7528744892133,7531886471906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (613874134886,621856357874), powerIntervalFromScaled (649651937/1606092000:ℚ) (1415553502340,1428424154457)⟩,⟨powerIntervalFromScaled (57432999843071787/100000000000000000:ℚ) (4437553422356,4442855576028), powerIntervalFromScaled (406987440476463229/500000000000000000:ℚ) (7396644145053,7399923123129)⟩⟩]))

private theorem firstLLChecked : firstLL.check smallRowParametersB5T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (689811167926,698403601442), powerIntervalFromScaled (2071358941/6424368000:ℚ) (867357021765,877230350802)⟩,⟨powerIntervalFromScaled (785884181374181199/1000000000000000000:ℚ) (7025675777893,7029321873149), powerIntervalFromScaled (839214760590341439/1000000000000000000:ℚ) (7735088016853,7738008191117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1208008488140,1219887164904), powerIntervalFromScaled (13928501391/34263296000:ℚ) (1430877808115,1443815818332)⟩,⟨powerIntervalFromScaled (729225634621181199/1000000000000000000:ℚ) (6296174801743,6300457386397), powerIntervalFromScaled (787395028568941439/1000000000000000000:ℚ) (7045473546841,7049100763220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1415553502340,1428424154457), powerIntervalFromScaled (561399637/1284873600:ℚ) (1672204233932,1686107272127)⟩,⟨powerIntervalFromScaled (704996489241681199/1000000000000000000:ℚ) (5992061130510,5996573163513), powerIntervalFromScaled (766640527148941439/1000000000000000000:ℚ) (6775065979927,6778943892684)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (2071358941/6424368000:ℚ) (867357021765,877230350802), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1066896923244,1078007781410)⟩,⟨powerIntervalFromScaled (798725707272739571/1000000000000000000:ℚ) (7194510099360,7197992590432), powerIntervalFromScaled (212962398340961877/250000000000000000:ℚ) (7906305310657,7909035624596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13928501391/34263296000:ℚ) (1430877808115,1443815818332), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1674124557465,1688034592187)⟩,⟨powerIntervalFromScaled (737723026195039571/1000000000000000000:ℚ) (6403956607632,6408152639863), powerIntervalFromScaled (198874378682211877/250000000000000000:ℚ) (7151947671147,7155471960012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1672204233932,1686107272127), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1951946113853,1966766015698)⟩,⟨powerIntervalFromScaled (709849883843939571/1000000000000000000:ℚ) (6052595340024,6057063472273), powerIntervalFromScaled (192841218036786877/250000000000000000:ℚ) (6836323120637,6840145607734)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB5T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1066896923244,1078007781410), powerIntervalFromScaled (497627963/1284873600:ℚ) (1288771253940,1301054223557)⟩,⟨powerIntervalFromScaled (201727526396299551/250000000000000000:ℚ) (7302776630112,7306151138388), powerIntervalFromScaled (171973541368627413/200000000000000000:ℚ) (8015575825078,8018182117432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1674124557465,1688034592187), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1937987282889,1952766086655)⟩,⟨powerIntervalFromScaled (185434729818849551/250000000000000000:ℚ) (6455096310133,6459250340830), powerIntervalFromScaled (159828988684207413/200000000000000000:ℚ) (7200043439714,7203520469648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1951946113853,1966766015698), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2255045436932,2270648700578)⟩,⟨powerIntervalFromScaled (177487664470774551/250000000000000000:ℚ) (6053854295065,6058321504823), powerIntervalFromScaled (154272557556447413/200000000000000000:ℚ) (6836296055620,6840118567384)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (25/64:ℚ) (1312809391618,1325208078172)⟩ ![
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1288771253940,1301054223557), powerIntervalFromScaled (5184670067/12848736000:ℚ) (1408183180519,1421021162108)⟩,⟨powerIntervalFromScaled (411498632606487971/500000000000000000:ℚ) (7517073678321,7520227535281), powerIntervalFromScaled (425384336161314879/500000000000000000:ℚ) (7891611023617,7894357847063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1937987282889,1952766086655), powerIntervalFromScaled (99322694251/205579776000:ℚ) (2077720396319,2092890092534)⟩,⟨powerIntervalFromScaled (377905186085187971/500000000000000000:ℚ) (6635301838591,6639303153786), powerIntervalFromScaled (392923534713864879/500000000000000000:ℚ) (7025189694690,7028836252438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2255045436932,2270648700578), powerIntervalFromScaled (1331189711/2569747200:ℚ) (2415433189687,2431372688616)⟩,⟨powerIntervalFromScaled (360981056281087971/500000000000000000:ℚ) (6204505223873,6208859291720), powerIntervalFromScaled (377070627011714879/500000000000000000:ℚ) (6613844106441,6617863986837)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1312809391618,1325208078172), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (5184670067/12848736000:ℚ) (1408183180519,1421021162108), powerIntervalFromScaled (674132563/1606092000:ℚ) (1533295126766,1546664104888)⟩,⟨powerIntervalFromScaled (205895299935955433/250000000000000000:ℚ) (7524889206127,7528034844714), powerIntervalFromScaled (42566119278361061/50000000000000000:ℚ) (7899137243601,7901875616108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99322694251/205579776000:ℚ) (2077720396319,2092890092534), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2222690853061,2238219990644)⟩,⟨powerIntervalFromScaled (188606402792055433/250000000000000000:ℚ) (6617498165584,6621514891706), powerIntervalFromScaled (39218433199361061/50000000000000000:ℚ) (7005834588854,7009499522206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1331189711/2569747200:ℚ) (2415433189687,2431372688616), powerIntervalFromScaled (429021187/803046000:ℚ) (2581753441237,2597989439562)⟩,⟨powerIntervalFromScaled (179612166569105433/250000000000000000:ℚ) (6160317061533,6164704878262), powerIntervalFromScaled (37529869232521061/50000000000000000:ℚ) (6568358312262,6572417208459)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB5T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB5T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (23/64:ℚ) (1096436240891,1107714659929)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1533295126766,1546664104888), powerIntervalFromScaled (5601450941/12848736000:ℚ) (1664143153238,1678016709683)⟩,⟨powerIntervalFromScaled (823002984032406601/1000000000000000000:ℚ) (7517150207948,7520303984491), powerIntervalFromScaled (850716468874362821/1000000000000000000:ℚ) (7890901577741,7893649197256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2222690853061,2238219990644), powerIntervalFromScaled (105623368613/205579776000:ℚ) (2372924888426,2388780225107)⟩,⟨powerIntervalFromScaled (751926632490006601/1000000000000000000:ℚ) (6585407614655,6589451940701), powerIntervalFromScaled (781776896244862821/1000000000000000000:ℚ) (6971944417419,6975641336635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2581753441237,2597989439562), powerIntervalFromScaled (7072729429/12848736000:ℚ) (2754035530452,2770526270207)⟩,⟨powerIntervalFromScaled (713752027980006601/1000000000000000000:ℚ) (6101404893178,6105836979720), powerIntervalFromScaled (745870637427262821/1000000000000000000:ℚ) (6507845538954,6511955622895)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1096436240891,1107714659929), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (5601450941/12848736000:ℚ) (1664143153238,1678016709683), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1800762167913,1815111545892)⟩,⟨powerIntervalFromScaled (821262970925266599/1000000000000000000:ℚ) (7493876650862,7497054830219), powerIntervalFromScaled (848951318655619341/1000000000000000000:ℚ) (7866925073658,7869699542108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (105623368613/205579776000:ℚ) (2372924888426,2388780225107), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2528448068549,2544594609230)⟩,⟨powerIntervalFromScaled (748314664591466599/1000000000000000000:ℚ) (6539112269885,6543196007992), powerIntervalFromScaled (778073145136819341/1000000000000000000:ℚ) (6923604510316,6927346634320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7072729429/12848736000:ℚ) (2754035530452,2770526270207), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2932308057124,2949009801110)⟩,⟨powerIntervalFromScaled (707873145403466599/1000000000000000000:ℚ) (6027917057018,6032403194368), powerIntervalFromScaled (739962080934219341/1000000000000000000:ℚ) (6432453540071,6436626241172)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1800762167913,1815111545892), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2091447489636,2106653183696)⟩,⟨powerIntervalFromScaled (803494443453931053/1000000000000000000:ℚ) (7257530462692,7260950387230), powerIntervalFromScaled (34247544532267221/40000000000000000:ℚ) (7965378182162,7968041721998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2528448068549,2544594609230), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2855460996574,2872078129195)⟩,⟨powerIntervalFromScaled (726951948904031053/1000000000000000000:ℚ) (6267433781590,6271738990544), powerIntervalFromScaled (31336800929723221/40000000000000000:ℚ) (6993424030610,6997100705161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2932308057124,2949009801110), powerIntervalFromScaled (384895037/642436800:ℚ) (3306935361051,3323920186797)⟩,⟨powerIntervalFromScaled (681767743143831053/1000000000000000000:ℚ) (5705031592280,5709739401351), powerIntervalFromScaled (29721360975423221/40000000000000000:ℚ) (6471616119336,6475756454786)⟩⟩])

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB5T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2091447489636,2106653183696), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2405610071844,2421530432517)⟩,⟨powerIntervalFromScaled (99130270705907743/125000000000000000:ℚ) (7119628603917,7123184382932), powerIntervalFromScaled (422864392604037381/500000000000000000:ℚ) (7823212342303,7826035484032)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2855460996574,2872078129195), powerIntervalFromScaled (20229175753/34263296000:ℚ) (3203922090656,3220849679952)⟩,⟨powerIntervalFromScaled (89138780112970243/125000000000000000:ℚ) (6093368619607,6097806680470), powerIntervalFromScaled (384663717257137381/500000000000000000:ℚ) (6809883686140,6813730195013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3306935361051,3323920186797), powerIntervalFromScaled (4057340807/6424368000:ℚ) (3705850797783,3722920988627)⟩,⟨powerIntervalFromScaled (82862888754532743/125000000000000000:ℚ) (5475245175725,5480094475336), powerIntervalFromScaled (362089999033287381/500000000000000000:ℚ) (6232450857045,6236783342525)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2405610071844,2421530432517), powerIntervalFromScaled (882523/1606092:ℚ) (2743494701221,2759971322826)⟩,⟨powerIntervalFromScaled (6223574667175887/8000000000000000:ℚ) (6921957822620,6925701477806), powerIntervalFromScaled (207667271793645163/250000000000000000:ℚ) (7619960544712,7623005261019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20229175753/34263296000:ℚ) (3203922090656,3220849679952), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3574015139525,3591080232161)⟩,⟨powerIntervalFromScaled (5558687539707887/8000000000000000:ℚ) (5865960684490,5870561273433), powerIntervalFromScaled (187709471323345163/250000000000000000:ℚ) (6571442000634,6575498266353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4057340807/6424368000:ℚ) (3705850797783,3722920988627), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4129260218291,4146203571240)⟩,⟨powerIntervalFromScaled (5114588868444687/8000000000000000:ℚ) (5192282298781,5197286299915), powerIntervalFromScaled (175161253645170163/250000000000000000:ℚ) (5937951658098,5942502172529)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB5T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB5T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB5T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2743494701221,2759971322826), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (109116902366928061/250000000000000000:ℚ) (2968163657388,2973467118712), powerIntervalFromScaled (426670264939062769/500000000000000000:ℚ) (7926587675285,7929295135482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3574015139525,3591080232161), powerIntervalFromScaled (927505853/1070728000:ℚ) (7333258562902,7343796317001)⟩,⟨powerIntervalFromScaled (84015577936703061/250000000000000000:ℚ) (2023717815637,2028475295334), powerIntervalFromScaled (385144243023862769/500000000000000000:ℚ) (6822351013596,6826186213916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4129260218291,4146203571240), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (56931308239928061/250000000000000000:ℚ) (1144280830422,1147932414584), powerIntervalFromScaled (357381989085562769/500000000000000000:ℚ) (6114083071519,6118505701257)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB5T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB5T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T5Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (429021187/401523000:ℚ) (11530599083563,11538239654277)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (138076541996346939/250000000000000000:ℚ) (4190477996874,4195838202373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7333258562902,7343796317001), powerIntervalFromScaled (14280407417/12848736000:ℚ) (12549962062604,12563227230478)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (112903050065721939/250000000000000000:ℚ) (3120265555240,3125611208284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14351958422744,14376096752234)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11530599083563,11538239654277), powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (165319456754895163/250000000000000000:ℚ) (5455588648077,5460449401712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14280407417/12848736000:ℚ) (12549962062604,12563227230478), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19265460630053,19324308078707)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (187070225557420163/250000000000000000:ℚ) (6538680019993,6542764123819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14351958422744,14376096752234), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21983359845503,22064048533314)⟩,⟨powerIntervalFromScaled (53423058728781199/1000000000000000000:ℚ) (136764908741,137630371517), powerIntervalFromScaled (255563736922595163/250000000000000000:ℚ) (10327252285629,10327741772526)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB5T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22485821832821,22570727118522)⟩,⟨powerIntervalFromScaled (30199277692641787/100000000000000000:ℚ) (1730352116312,1734819200865), powerIntervalFromScaled (438527503146863229/500000000000000000:ℚ) (8251400820187,8253732038115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19265460630053,19324308078707), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23203896576726,23294918987084)⟩,⟨powerIntervalFromScaled (38833847688171787/100000000000000000:ℚ) (2501183202320,2506282739376), powerIntervalFromScaled (474737096574963229/500000000000000000:ℚ) (9268516310979,9269551132102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21983359845503,22064048533314), powerIntervalFromScaled (252516587/160609200:ℚ) (26455556876097,26575540285078)⟩,⟨powerIntervalFromScaled (66012839842671787/100000000000000000:ℚ) (5441700763412,5446569546941), powerIntervalFromScaled (638768161474663229/500000000000000000:ℚ) (14309357531393,14316906551843)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22485821832821,22570727118522), powerIntervalFromScaled (978180511/642436800:ℚ) (24692523773120,24796556044410)⟩,⟨powerIntervalFromScaled (154253359383455457/250000000000000000:ℚ) (4928982059356,4934109682315), powerIntervalFromScaled (943372938729780397/1000000000000000000:ℚ) (9181386245569,9182538807134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23203896576726,23294918987084), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25320576464382,25430225439720)⟩,⟨powerIntervalFromScaled (172205227981080457/250000000000000000:ℚ) (5791711747064,5796362621543), powerIntervalFromScaled (1006739878260780397/1000000000000000000:ℚ) (10098755572057,10098901645545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26455556876097,26575540285078), powerIntervalFromScaled (5258722177/3212184000:ℚ) (28858356713282,29000961413825)⟩,⟨powerIntervalFromScaled (253496735465355457/250000000000000000:ℚ) (10205284643206,10205589883954), powerIntervalFromScaled (1363813475671280397/1000000000000000000:ℚ) (15744959248520,15755482620622)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (978180511/642436800:ℚ) (24692523773120,24796556044410), powerIntervalFromScaled (79676453/50190375:ℚ) (27010059188801,27135175289079)⟩,⟨powerIntervalFromScaled (734027177373794543/1000000000000000000:ℚ) (6357006715247,6361240779959), powerIntervalFromScaled (54191662555986021/50000000000000000:ℚ) (11249903566060,11251853913732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25320576464382,25430225439720), powerIntervalFromScaled (6860360593/4282912000:ℚ) (27536374138809,27666411471553)⟩,⟨powerIntervalFromScaled (796832446499994543/1000000000000000000:ℚ) (7169538490447,7173045549476), powerIntervalFromScaled (56847843468356021/50000000000000000:ℚ) (12065668602280,12069003887203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (28858356713282,29000961413825), powerIntervalFromScaled (2733556307/1606092000:ℚ) (31373202397905,31540489365017)⟩,⟨powerIntervalFromScaled (1150610471389994543/1000000000000000000:ℚ) (12278233227437,12281942973440), powerIntervalFromScaled (76218232935676021/50000000000000000:ℚ) (18529010943267,18545839032342)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB5T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (27010059188801,27135175289079), powerIntervalFromScaled (10406976421/6424368000:ℚ) (28210607908411,28347018454336)⟩,⟨powerIntervalFromScaled (56878066550357539/62500000000000000:ℚ) (8710140958828,8711908988587), powerIntervalFromScaled (275305475937149853/250000000000000000:ℚ) (11514931044786,11517322064063)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (27536374138809,27666411471553), powerIntervalFromScaled (167798991413/102789888000:ℚ) (28681624747558,28822532595456)⟩,⟨powerIntervalFromScaled (60167534987907539/62500000000000000:ℚ) (9458004254164,9458778881687), powerIntervalFromScaled (287193329465149853/250000000000000000:ℚ) (12249563355827,12253222277346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (31373202397905,31540489365017), powerIntervalFromScaled (2228523133/1284873600:ℚ) (32672848018691,32853266756380)⟩,⟨powerIntervalFromScaled (84147711607257539/62500000000000000:ℚ) (15451108782426,15461007021602), powerIntervalFromScaled (387961683488249853/250000000000000000:ℚ) (19019748273169,19037754521341)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406976421/6424368000:ℚ) (28210607908411,28347018454336), powerIntervalFromScaled (5307683429/3212184000:ℚ) (29439124107261,29587340545516)⟩,⟨powerIntervalFromScaled (485874221787149/500000000000000:ℚ) (9588815192570,9589406940477), powerIntervalFromScaled (233882504448328707/200000000000000000:ℚ) (12572865982510,12577103717300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167798991413/102789888000:ℚ) (28681624747558,28822532595456), powerIntervalFromScaled (85474664297/51394944000:ℚ) (29851871545821,30004108980123)⟩,⟨powerIntervalFromScaled (509425063744499/500000000000000:ℚ) (10276969664085,10277382934606), powerIntervalFromScaled (242217873140468707/200000000000000000:ℚ) (13233773168255,13239231950199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (32672848018691,32853266756380), powerIntervalFromScaled (5675503051/3212184000:ℚ) (34000749136281,34194836017420)⟩,⟨powerIntervalFromScaled (708986227301149/500000000000000:ℚ) (16668033545478,16680572592160), powerIntervalFromScaled (326032413886408707/200000000000000000:ℚ) (20440229903073,20461750095576)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (29439124107261,29587340545516), powerIntervalFromScaled (2164751459/1284873600:ℚ) (30695691087389,30856232051961)⟩,⟨powerIntervalFromScaled (1033605246002046507/1000000000000000000:ℚ) (10495433991882,10496181014248), powerIntervalFromScaled (618903837729319913/500000000000000000:ℚ) (13663065744631,13669343894584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (29851871545821,30004108980123), powerIntervalFromScaled (2321328877/1370531840:ℚ) (31047184375297,31211216498583)⟩,⟨powerIntervalFromScaled (1074879989858046507/1000000000000000000:ℚ) (11114207134342,11115935403897), powerIntervalFromScaled (636653060060419913/500000000000000000:ℚ) (14240093431475,14247504155997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (34000749136281,34194836017420), powerIntervalFromScaled (11559396539/6424368000:ℚ) (35356984397258,35565282638176)⟩,⟨powerIntervalFromScaled (1489767748904046507/1000000000000000000:ℚ) (17917031348823,17932417131218), powerIntervalFromScaled (854356367040069913/500000000000000000:ℚ) (21897080327889,21922355774960)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (2164751459/1284873600:ℚ) (30695691087389,30856232051961), powerIntervalFromScaled (2758036933/1606092000:ℚ) (31980390772074,32153781982769)⟩,⟨powerIntervalFromScaled (219122563108377127/200000000000000000:ℚ) (11429227403430,11431474925898), powerIntervalFromScaled (52255982547133217/40000000000000000:ℚ) (14784782089720,14793293586115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (31047184375297,31211216498583), powerIntervalFromScaled (44312500739/25697472000:ℚ) (32267631991992,32443929858184)⟩,⟨powerIntervalFromScaled (226152428866537127/200000000000000000:ℚ) (11969614892827,11972782771802), powerIntervalFromScaled (53416574048793217/40000000000000000:ℚ) (15267629515209,15277141593987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (35356984397258,35565282638176), powerIntervalFromScaled (367743343/200761500:ℚ) (36741631230233,36964690800189)⟩,⟨powerIntervalFromScaled (312348429305757127/200000000000000000:ℚ) (19197438284544,19215875762292), powerIntervalFromScaled (71499617816813217/40000000000000000:ℚ) (23389623617785,23418894694485)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB5T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (31980390772074,32153781982769), powerIntervalFromScaled (22272685901/12848736000:ℚ) (32633315614688,32813331280759)⟩,⟨powerIntervalFromScaled (238251659545142979/200000000000000000:ℚ) (12917958153191,12922827230986), powerIntervalFromScaled (1308506111908372417/1000000000000000000:ℚ) (14819672467144,14828255494615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (32267631991992,32443929858184), powerIntervalFromScaled (119216781031/68526592000:ℚ) (32887302543846,33069911765240)⟩,⟨powerIntervalFromScaled (243996483943502979/200000000000000000:ℚ) (13376179194149,13381907534866), powerIntervalFromScaled (1334164160356472417/1000000000000000000:ℚ) (15246723508550,15256191793084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (36741631230233,36964690800189), powerIntervalFromScaled (23743964389/12848736000:ℚ) (37444632859587,37675281418755)⟩,⟨powerIntervalFromScaled (333476468708322979/200000000000000000:ℚ) (21126583552819,21149854478220), powerIntervalFromScaled (1794701125707972417/1000000000000000000:ℚ) (23527787374607,23557435574141)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (22272685901/12848736000:ℚ) (32633315614688,32813331280759), powerIntervalFromScaled (11240538169/6424368000:ℚ) (33293303754552,33480077918822)⟩,⟨powerIntervalFromScaled (611528653415434473/500000000000000000:ℚ) (13425529995357,13431352274521), powerIntervalFromScaled (1342244689699961819/1000000000000000000:ℚ) (15382008055887,15391760482618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119216781031/68526592000:ℚ) (32887302543846,33069911765240), powerIntervalFromScaled (180400340137/102789888000:ℚ) (33513282102297,33702322639124)⟩,⟨powerIntervalFromScaled (624227999873334473/500000000000000000:ℚ) (13835360567598,13841973197070), powerIntervalFromScaled (1364469161730161819/1000000000000000000:ℚ) (15756034769671,15766581862814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (37444632859587,37675281418755), powerIntervalFromScaled (11976177413/6424368000:ℚ) (38154765886168,38393143419593)⟩,⟨powerIntervalFromScaled (852094515660384473/500000000000000000:ℚ) (21812322817706,21837375775465), powerIntervalFromScaled (1833551239777061819/1000000000000000000:ℚ) (24276606683671,24308319467306)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (33293303754552,33480077918822), powerIntervalFromScaled (907578671/513949440:ℚ) (33960365065569,34154032629491)⟩,⟨powerIntervalFromScaled (125489190920351849/100000000000000000:ℚ) (13939827287816,13946644264180), powerIntervalFromScaled (1343776284075873/976562500000000:ℚ) (15951666539701,15962634513493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (33513282102297,33702322639124), powerIntervalFromScaled (72790203491/41115955200:ℚ) (34145578972264,34341171507248)⟩,⟨powerIntervalFromScaled (127688974397801849/100000000000000000:ℚ) (14298763752661,14306291588988), powerIntervalFromScaled (43585650083418561/31250000000000000:ℚ) (16270041024389,16281701493820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (38154765886168,38393143419593), powerIntervalFromScaled (24160745263/12848736000:ℚ) (38872039663623,39118286976214)⟩,⟨powerIntervalFromScaled (174103812236511849/100000000000000000:ℚ) (22505755467796,22532642804414), powerIntervalFromScaled (58514135923937311/31250000000000000:ℚ) (25033805510414,25067640648932)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (907578671/513949440:ℚ) (33960365065569,34154032629491), powerIntervalFromScaled (5724464303/3212184000:ℚ) (34634509344144,34835206062052)⟩,⟨powerIntervalFromScaled (1286761370076992653/1000000000000000000:ℚ) (14460774028466,14468627092864), powerIntervalFromScaled (704925982697813199/500000000000000000:ℚ) (16528571703393,16540801272153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (34145578972264,34341171507248), powerIntervalFromScaled (30591779553/17131648000:ℚ) (34784201397251,34986467331049)⟩,⟨powerIntervalFromScaled (1305282760746492653/1000000000000000000:ℚ) (14766295244067,14774768888555), powerIntervalFromScaled (712489046147663199/500000000000000000:ℚ) (16788646384148,16801454469803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (38872039663623,39118286976214), powerIntervalFromScaled (243691357/128487360:ℚ) (39596463476677,39850722188050)⟩,⟨powerIntervalFromScaled (1777928829882392653/1000000000000000000:ℚ) (23206811279541,23235585216045), powerIntervalFromScaled (955701788997713199/500000000000000000:ℚ) (25799312491518,25835327637707)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB5T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (34634509344144,34835206062052), powerIntervalFromScaled (23106247649/12848736000:ℚ) (35315746310499,35523608783944)⟩,⟨powerIntervalFromScaled (263732994314202583/200000000000000000:ℚ) (14988296649351,14997227087040), powerIntervalFromScaled (1443719038063623361/1000000000000000000:ℚ) (17112649653841,17126186764874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (34784201397251,34986467331049), powerIntervalFromScaled (370251691817/205579776000:ℚ) (35429157560332,35638219007044)⟩,⟨powerIntervalFromScaled (266726835376342583/200000000000000000:ℚ) (15237863727800,15247313465474), powerIntervalFromScaled (1455180060373623361/1000000000000000000:ℚ) (17311757087439,17325746701807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (39596463476677,39850722188050), powerIntervalFromScaled (24577526137/12848736000:ℚ) (40328046542233,40590459081620)⟩,⟨powerIntervalFromScaled (362972076964862583/200000000000000000:ℚ) (23915421819342,23946134451177), powerIntervalFromScaled (1950404067831223361/1000000000000000000:ℚ) (26573058018460,26611310706759)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (23106247649/12848736000:ℚ) (35315746310499,35523608783944), powerIntervalFromScaled (11657319043/6424368000:ℚ) (36004085609951,36219251282127)⟩,⟨powerIntervalFromScaled (1350602012069557883/1000000000000000000:ℚ) (15522323871580,15532372861749), powerIntervalFromScaled (1477627348004026617/1000000000000000000:ℚ) (17703828686834,17718719186214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (35429157560332,35638219007044), powerIntervalFromScaled (186701014499/102789888000:ℚ) (36080455585105,36296435367843)⟩,⟨powerIntervalFromScaled (1361943137052857883/1000000000000000000:ℚ) (15713379969410,15723835769591), powerIntervalFromScaled (1485345756575626617/1000000000000000000:ℚ) (17839281395072,17854486123552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (40328046542233,40590459081620), powerIntervalFromScaled (12392958287/6424368000:ℚ) (41066798010439,41337507611677)⟩,⟨powerIntervalFromScaled (1851832035242957883/1000000000000000000:ℚ) (24631520356453,24664223653420), powerIntervalFromScaled (1989452980959026617/1000000000000000000:ℚ) (27354974154355,27395521800534)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (36004085609951,36219251282127), powerIntervalFromScaled (23523028523/12848736000:ℚ) (36699536814154,36922143964407)⟩,⟨powerIntervalFromScaled (345642951407214691/250000000000000000:ℚ) (16062786572206,16073995187567), powerIntervalFromScaled (755788063951522269/500000000000000000:ℚ) (18302039164494,18318328796512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (36080455585105,36296435367843), powerIntervalFromScaled (7383379729/4030976000:ℚ) (36738103536626,36961125183151)⟩,⟨powerIntervalFromScaled (347552200786064691/250000000000000000:ℚ) (16192756710646,16204248227579), powerIntervalFromScaled (757737124888722269/500000000000000000:ℚ) (18371129493040,18387582594359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (41066798010439,41337507611677), powerIntervalFromScaled (24994307011/12848736000:ℚ) (41812726965731,42091877662325)⟩,⟨powerIntervalFromScaled (472210761419414691/250000000000000000:ℚ) (25355041781815,25389787588037), powerIntervalFromScaled (1014274748847422269/500000000000000000:ℚ) (28144994556315,28187894457202)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (23523028523/12848736000:ℚ) (36699536814154,36922143964407), powerIntervalFromScaled (296642737/160609200:ℚ) (37402109422315,37632297160741)⟩,⟨powerIntervalFromScaled (707286840707587231/500000000000000000:ℚ) (16609617661853,16622026868290), powerIntervalFromScaled (1545564627393016579/1000000000000000000:ℚ) (18907213402262,18924947808933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (36738103536626,36961125183151), powerIntervalFromScaled (296642737/160609200:ℚ) (37402109422315,37632297160741)⟩,⟨powerIntervalFromScaled (709215176831187231/500000000000000000:ℚ) (16675908573647,16688465147179), powerIntervalFromScaled (1545564627393016579/1000000000000000000:ℚ) (18907213402262,18924947808933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (41812726965731,42091877662325), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42565842427854,42853579048101)⟩,⟨powerIntervalFromScaled (962946348286437231/500000000000000000:ℚ) (26085922532332,26122762566247), powerIntervalFromScaled (2067692816129016579/1000000000000000000:ℚ) (28943054402883,28988363736114)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB5T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB5T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB5T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB5T5Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T5Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T5Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (414292685498,420444447047), powerIntervalFromScaled (461763727/1070728000:ℚ) (1625697787187,1639428225970)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (120117697441299853/250000000000000000:ℚ) (3416686444854,3422083452823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (4253796047/12848736000:ℚ) (918373019195,928581342929)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (128157499952374853/250000000000000000:ℚ) (3756895739554,3762305231703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (92700585055,94731438102), powerIntervalFromScaled (739617643/2141456000:ℚ) (1006291746996,1017046781540)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (128157499952374853/250000000000000000:ℚ) (3756895739554,3762305231703)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1625697787187,1639428225970), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2562400244070,2578604359384)⟩,⟨powerIntervalFromScaled (262294364123394543/1000000000000000000:ℚ) (1407531886952,1411593901663), powerIntervalFromScaled (556527555570080397/1000000000000000000:ℚ) (4237487018766,4242837790696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (918373019195,928581342929), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1692250917338,1706226491188)⟩,⟨powerIntervalFromScaled (349532150942994543/1000000000000000000:ℚ) (2143658310165,2148515931606), powerIntervalFromScaled (627260032369280397/1000000000000000000:ℚ) (5049370111601,5054443710608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (1006291746996,1017046781540), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1875953668803,1890544135918)⟩,⟨powerIntervalFromScaled (331100386469994543/1000000000000000000:ℚ) (1980090881451,1984809373778), powerIntervalFromScaled (618468159589180397/1000000000000000000:ℚ) (4946017473262,4951137711576)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2562400244070,2578604359384), powerIntervalFromScaled (499341369/856582400:ℚ) (3117147446973,3134014934702)⟩,⟨powerIntervalFromScaled (40377092040621787/100000000000000000:ℚ) (2648146651377,2653323160516), powerIntervalFromScaled (546022372752895433/1000000000000000000:ℚ) (4120811364301,4126184122418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1692250917338,1706226491188), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2175081590333,2190497669175)⟩,⟨powerIntervalFromScaled (49812264695891787/100000000000000000:ℚ) (3602155587467,3607565275322), powerIntervalFromScaled (633037305426095433/1000000000000000000:ℚ) (5117653064698,5122694141184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1875953668803,1890544135918), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2420592247309,2436541723298)⟩,⟨powerIntervalFromScaled (47351824154661787/100000000000000000:ℚ) (3344494874466,3349882988649), powerIntervalFromScaled (614667030279595433/1000000000000000000:ℚ) (4901543987570,4906683322619)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209)⟩ ![
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3117147446973,3134014934702), powerIntervalFromScaled (919405471/1511616000:ℚ) (3416502192309,3433531592006)⟩,⟨powerIntervalFromScaled (228515723663929061/500000000000000000:ℚ) (3175275934171,3180634133966), powerIntervalFromScaled (132086104376421557/250000000000000000:ℚ) (3926823363748,3932221861068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2175081590333,2190497669175), powerIntervalFromScaled (53507991289/102789888000:ℚ) (2441020521180,2457009003471)⟩,⟨powerIntervalFromScaled (277341853090679061/500000000000000000:ℚ) (4216933589319,4222288580605), powerIntervalFromScaled (155637750792421557/250000000000000000:ℚ) (4993928843376,4999027851529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2420592247309,2436541723298), powerIntervalFromScaled (1654901131/3023232000:ℚ) (2721004413621,2737450283674)⟩,⟨powerIntervalFromScaled (263319789080529061/500000000000000000:ℚ) (3908272950531,3913673182183), powerIntervalFromScaled (149499984368021557/250000000000000000:ℚ) (4708051480646,4713266928749)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (919405471/1511616000:ℚ) (3416502192309,3433531592006), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3730645791026,3747714491036)⟩,⟨powerIntervalFromScaled (463462617177320279/1000000000000000000:ℚ) (3240952860683,3246324207184), powerIntervalFromScaled (266856037605313229/500000000000000000:ℚ) (3985410757437,3990802934450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53507991289/102789888000:ℚ) (2441020521180,2457009003471), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2723498425201,2739947747736)⟩,⟨powerIntervalFromScaled (564239291507320279/1000000000000000000:ℚ) (4323792782657,4329124246271), powerIntervalFromScaled (315630121161763229/500000000000000000:ℚ) (5096618539088,5101669777596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1654901131/3023232000:ℚ) (2721004413621,2737450283674), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3040365870688,3057170854360)⟩,⟨powerIntervalFromScaled (532516980844920279/1000000000000000000:ℚ) (3972342609390,3977736306507), powerIntervalFromScaled (301630926539713229/500000000000000000:ℚ) (4768870925118,4774063685825)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3730645791026,3747714491036), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4059674942352,4076653517633)⟩,⟨powerIntervalFromScaled (465941864691081199/1000000000000000000:ℚ) (3266385382051,3271761291742), powerIntervalFromScaled (535131298280341439/1000000000000000000:ℚ) (4000947400090,4006337687941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2723498425201,2739947747736), powerIntervalFromScaled (59073026407/102789888000:ℚ) (3022650047394,3039439341981)⟩,⟨powerIntervalFromScaled (569663282256281199/1000000000000000000:ℚ) (4384825223115,4390141501532), powerIntervalFromScaled (635846034862841439/1000000000000000000:ℚ) (5150955122799,5155979851174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3040365870688,3057170854360), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3378833091353,3395849029083)⟩,⟨powerIntervalFromScaled (534022313546081199/1000000000000000000:ℚ) (3988805386415,3994197158249), powerIntervalFromScaled (604159290314141439/1000000000000000000:ℚ) (4779268595999,4784457363608)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (29/64:ℚ) (1808968196782,1823344584204)⟩ ![
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4059674942352,4076653517633), powerIntervalFromScaled (34508045699/51394944000:ℚ) (4229800940129,4246683841784)⟩,⟨powerIntervalFromScaled (481858101235339571/1000000000000000000:ℚ) (3431150017513,3436548536216), powerIntervalFromScaled (258863485590945321/500000000000000000:ℚ) (3811750041548,3817157195046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (3022650047394,3039439341981), powerIntervalFromScaled (120928570373/205579776000:ℚ) (3178519096924,3195430232186)⟩,⟨powerIntervalFromScaled (586983462195139571/1000000000000000000:ℚ) (4581524243400,4586783173625), powerIntervalFromScaled (310714730338845321/500000000000000000:ℚ) (4980753158768,4985858072833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3378833091353,3395849029083), powerIntervalFromScaled (63682706879/102789888000:ℚ) (3555278480159,3572341039767)⟩,⟨powerIntervalFromScaled (549292381437039571/1000000000000000000:ℚ) (4157018743595,4162385191993), powerIntervalFromScaled (292905578140895321/500000000000000000:ℚ) (4568124535150,4573387772096)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1808968196782,1823344584204), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (34508045699/51394944000:ℚ) (4229800940129,4246683841784), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4403683155063,4420435557260)⟩,⟨powerIntervalFromScaled (120007424714474781/250000000000000000:ℚ) (3412091867283,3417488376528), powerIntervalFromScaled (128901300381861877/250000000000000000:ℚ) (3788884603098,3794292873412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120928570373/205579776000:ℚ) (3178519096924,3195430232186), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3338604645242,3355604058073)⟩,⟨powerIntervalFromScaled (146628212194149781/250000000000000000:ℚ) (4576143534109,4581404200644), powerIntervalFromScaled (155183346461986877/250000000000000000:ℚ) (4972581352983,4977689904287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63682706879/102789888000:ℚ) (3555278480159,3572341039767), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3736556093913,3753624325770)⟩,⟨powerIntervalFromScaled (136677705501724781/250000000000000000:ℚ) (4128425903393,4133797373236), powerIntervalFromScaled (145764361881111877/250000000000000000:ℚ) (4536698110444,4541971221124)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (27/64:ℚ) (1550233033006,1563670161470)⟩ ![
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4403683155063,4420435557260), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4581332813646,4597919090347)⟩,⟨powerIntervalFromScaled (119305904726549551/250000000000000000:ℚ) (3382908639716,3388301768390), powerIntervalFromScaled (256251727797323193/500000000000000000:ℚ) (3755537067694,3760946602900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3338604645242,3355604058073), powerIntervalFromScaled (7440800323/12092928000:ℚ) (3502922068722,3519975118629)⟩,⟨powerIntervalFromScaled (146254504019499551/250000000000000000:ℚ) (4559065841835,4564331957574), powerIntervalFromScaled (309505653288373193/500000000000000000:ℚ) (4952382737616,4957500194528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3736556093913,3753624325770), powerIntervalFromScaled (22216378083/34263296000:ℚ) (3922683767597,3939715463802)⟩,⟨powerIntervalFromScaled (135760995390174551/250000000000000000:ℚ) (4087920572861,4093298657611), powerIntervalFromScaled (289608080854823193/500000000000000000:ℚ) (4492975049585,4498261364869)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1550233033006,1563670161470), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4581332813646,4597919090347), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4762760969430,4779144704825)⟩,⟨powerIntervalFromScaled (47344200907868957/100000000000000000:ℚ) (3343706033178,3349094037616), powerIntervalFromScaled (101684823560587413/200000000000000000:ℚ) (3711821994118,3717232527679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7440800323/12092928000:ℚ) (3502922068722,3519975118629), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3671486455873,3688557441995)⟩,⟨powerIntervalFromScaled (58250073536168957/100000000000000000:ℚ) (4530353062986,4535628128451), powerIntervalFromScaled (123253038459067413/200000000000000000:ℚ) (4920227059425,4925358443940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22216378083/34263296000:ℚ) (3922683767597,3939715463802), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4113678998354,4130630712863)⟩,⟨powerIntervalFromScaled (53829340827488957/100000000000000000:ℚ) (4035632849432,4041018600340), powerIntervalFromScaled (114857804481567413/200000000000000000:ℚ) (4437089573184,4442391855142)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (25/64:ℚ) (1312809391618,1325208078172)⟩ ![
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4762760969430,4779144704825), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4947978508755,4964122507372)⟩,⟨powerIntervalFromScaled (234343565343287971/500000000000000000:ℚ) (3294620282122,3300000916943), powerIntervalFromScaled (251684850386814879/500000000000000000:ℚ) (3657883707459,3663294429069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3671486455873,3688557441995), powerIntervalFromScaled (132058640609/205579776000:ℚ) (3844312618891,3861364796383)⟩,⟨powerIntervalFromScaled (289481450892737971/500000000000000000:ℚ) (4490097069828,4495384232414), powerIntervalFromScaled (306248576064664879/500000000000000000:ℚ) (4876213502160,4881363449381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4113678998354,4130630712863), powerIntervalFromScaled (69615561619/102789888000:ℚ) (4309558959199,4326386027211)⟩,⟨powerIntervalFromScaled (266230389351337971/500000000000000000:ℚ) (3971728384316,3977122151327), powerIntervalFromScaled (284138948940614879/500000000000000000:ℚ) (4369210631146,4374530914078)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1312809391618,1325208078172), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4947978508755,4964122507372), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5136996156198,5152862452714)⟩,⟨powerIntervalFromScaled (115740341240305433/250000000000000000:ℚ) (3235818609221,3241188999001), powerIntervalFromScaled (24867142637181061/50000000000000000:ℚ) (3593896727546,3599306154857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132058640609/205579776000:ℚ) (3844312618891,3861364796383), powerIntervalFromScaled (16855144771/25697472000:ℚ) (4021415104510,4038410700343)⟩,⟨powerIntervalFromScaled (143601635049580433/250000000000000000:ℚ) (4438419917502,4443721831341), powerIntervalFromScaled (30385472086501061/50000000000000000:ℚ) (4820470891557,4825643509858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69615561619/102789888000:ℚ) (4309558959199,4326386027211), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4510340511883,4526997068519)⟩,⟨powerIntervalFromScaled (131386975845180433/250000000000000000:ℚ) (3896409056058,3901810329098), powerIntervalFromScaled (28059240384961061/50000000000000000:ℚ) (4289542525075,4294881956953)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5136996156198,5152862452714), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5526473895694,5541667859981)⟩,⟨powerIntervalFromScaled (436637869002606601/1000000000000000000:ℚ) (2969860176488,2975164170540), powerIntervalFromScaled (501666018359619341/1000000000000000000:ℚ) (3639759401670,3645169924926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (4021415104510,4038410700343), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4388505963791,4405271040178)⟩,⟨powerIntervalFromScaled (550277550982906601/1000000000000000000:ℚ) (4167946789921,4173311242704), powerIntervalFromScaled (613224123528419341/1000000000000000000:ℚ) (4884695299492,4889841714754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4510340511883,4526997068519), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4926674355372,4942847583741)⟩,⟨powerIntervalFromScaled (496519896626606601/1000000000000000000:ℚ) (3585187266541,3590596388873), powerIntervalFromScaled (564331582791119341/1000000000000000000:ℚ) (4324828999977,4330160216288)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5526473895694,5541667859981), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5931276939658,5945637705167)⟩,⟨powerIntervalFromScaled (419595991306831053/1000000000000000000:ℚ) (2801586540237,2806830619833), powerIntervalFromScaled (19344697621143221/40000000000000000:ℚ) (3449520078758,3454920387085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4388505963791,4405271040178), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4772870471602,4789241969510)⟩,⟨powerIntervalFromScaled (535235564872531053/1000000000000000000:ℚ) (4002089592948,4007479738414), powerIntervalFromScaled (23896569348755221/40000000000000000:ℚ) (4701297011614,4706514908383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4926674355372,4942847583741), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5362809640061,5378302118328)⟩,⟨powerIntervalFromScaled (476329549990731053/1000000000000000000:ℚ) (3373627055587,3379019031675), powerIntervalFromScaled (21743895782431221/40000000000000000:ℚ) (4094025658932,4099402784269)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5931276939658,5945637705167), powerIntervalFromScaled (536919011/642436800:ℚ) (6787178672169,6799367239437)⟩,⟨powerIntervalFromScaled (44407310619407743/125000000000000000:ℚ) (2195307548440,2200205219201), powerIntervalFromScaled (119525600098295163/250000000000000000:ℚ) (3392039405767,3397433631772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4772870471602,4789241969510), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5593848176014,5608912707222)⟩,⟨powerIntervalFromScaled (59287992272095243/125000000000000000:ℚ) (3352628577417,3358017807238), powerIntervalFromScaled (148485761799695163/250000000000000000:ℚ) (4661329756461,4666561849901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5362809640061,5378302118328), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6294979900730,6308482890206)⟩,⟨powerIntervalFromScaled (50543364984795243/125000000000000000:ℚ) (2653683277442,2658862447671), powerIntervalFromScaled (133737282588220163/250000000000000000:ℚ) (3998952082112,4004342617551)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6787178672169,6799367239437), powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (224486066391662769/500000000000000000:ℚ) (3093577214889,3098916268763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5593848176014,5608912707222), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883)⟩,⟨powerIntervalFromScaled (27844953489653061/250000000000000000:ℚ) (401292154097,403193196886), powerIntervalFromScaled (284152591199412769/500000000000000000:ℚ) (4369517982718,4374838187617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6294979900730,6308482890206), powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (249096004963612769/500000000000000000:ℚ) (3602890507367,3608300217057)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15887003065191,15921246205310)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (464434620531/1000000000000:ℚ) (3250916306238,3256289475242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9588756906759,9590621294883), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14727903995837,14754448996486)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1738774498243/5000000000000:ℚ) (2127707782648,2132552667999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16685879442258,16725660735963)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5448760735963/10000000000000:ℚ) (4108142718348,4113517573987)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15887003065191,15921246205310), powerIntervalFromScaled (574496653/428291200:ℚ) (18803078370230,18858382478406)⟩,⟨powerIntervalFromScaled (324124961519806601/1000000000000000000:ℚ) (1919273587431,1923935363484), powerIntervalFromScaled (175422085549895163/250000000000000000:ℚ) (5950910964266,5955452328035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14727903995837,14754448996486), powerIntervalFromScaled (15788353/12092928:ℚ) (17741140106101,17788510285957)⟩,⟨powerIntervalFromScaled (208215054584406601/1000000000000000000:ℚ) (1003554640461,1006951335598), powerIntervalFromScaled (148675280738670163/250000000000000000:ℚ) (4670048995554,4675278034644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16685879442258,16725660735963), powerIntervalFromScaled (5928876341/4282912000:ℚ) (20121088374985,20186628979197)⟩,⟨powerIntervalFromScaled (404012599226506601/1000000000000000000:ℚ) (2650469271173,2655646898712), powerIntervalFromScaled (208628248069670163/250000000000000000:ℚ) (7671677882274,7674666965683)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18803078370230,18858382478406), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20360007987592,20427448324340)⟩,⟨powerIntervalFromScaled (140485841240974551/250000000000000000:ℚ) (4298040237002,4303377729259), powerIntervalFromScaled (38975276802656061/50000000000000000:ℚ) (6942286851998,6946011563881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17741140106101,17788510285957), powerIntervalFromScaled (69883017809/51394944000:ℚ) (19360661687166,19420245181728)⟩,⟨powerIntervalFromScaled (113937384637749551/250000000000000000:ℚ) (3162235829384,3167591182600), powerIntervalFromScaled (33939261089596061/50000000000000000:ℚ) (5668502838894,5673234063672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (20121088374985,20186628979197), powerIntervalFromScaled (37056471731/25697472000:ℚ) (21968144641191,22048706479006)⟩,⟨powerIntervalFromScaled (173436091359849551/250000000000000000:ℚ) (5852464077209,5857073909975), powerIntervalFromScaled (47081567575986061/50000000000000000:ℚ) (9156563169038,9157749052849)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20360007987592,20427448324340), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21983359845503,22064048533314)⟩,⟨powerIntervalFromScaled (654228015213581199/1000000000000000000:ℚ) (5370587040330,5375496122686), powerIntervalFromScaled (222402537217936877/250000000000000000:ℚ) (8425034649761,8427156994360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69883017809/51394944000:ℚ) (19360661687166,19420245181728), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21056072770349,21129122142503)⟩,⟨powerIntervalFromScaled (554293385170981199/1000000000000000000:ℚ) (4212586742958,4217942607763), powerIntervalFromScaled (199029377447661877/250000000000000000:ℚ) (7160115836553,7163632132763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (21968144641191,22048706479006), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23902217405198,23999288687437)⟩,⟨powerIntervalFromScaled (815041680573481199/1000000000000000000:ℚ) (7410851426601,7414115792798), powerIntervalFromScaled (270783541071011877/250000000000000000:ℚ) (11239289398767,11241222288128)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21983359845503,22064048533314), powerIntervalFromScaled (443741869/302323200:ℚ) (22820055942563,22907795320333)⟩,⟨powerIntervalFromScaled (781190050831220279/1000000000000000000:ℚ) (6964278024728,6967982146051), powerIntervalFromScaled (455380913237413229/500000000000000000:ℚ) (8720137641145,8721892996321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21056072770349,21129122142503), powerIntervalFromScaled (29622717659/20557977600:ℚ) (21932376776837,22012640610711)⟩,⟨powerIntervalFromScaled (688461343315820279/1000000000000000000:ℚ) (5787282787158,5791936617169), powerIntervalFromScaled (410623177756313229/500000000000000000:ℚ) (7493654521750,7496832933504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23902217405198,23999288687437), powerIntervalFromScaled (4621328501/3023232000:ℚ) (24902046219734,25007944020091)⟩,⟨powerIntervalFromScaled (973075806800720279/1000000000000000000:ℚ) (9608011198454,9608575888243), powerIntervalFromScaled (560388348225313229/500000000000000000:ℚ) (11815295780864,11818197090420)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22820055942563,22907795320333), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23673490458949,23768569823378)⟩,⟨powerIntervalFromScaled (413505100392379061/500000000000000000:ℚ) (7570835807483,7573932890618), powerIntervalFromScaled (240384036135196557/250000000000000000:ℚ) (9441535796332,9442333260068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29622717659/20557977600:ℚ) (21932376776837,22012640610711), powerIntervalFromScaled (75448052927/51394944000:ℚ) (22827819216927,22915624696491)⟩,⟨powerIntervalFromScaled (369121142106079061/500000000000000000:ℚ) (6410561738408,6414752379407), powerIntervalFromScaled (219060407963021557/250000000000000000:ℚ) (8240191745151,8242536263963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4621328501/3023232000:ℚ) (24902046219734,25007944020091), powerIntervalFromScaled (13340966367/8565824000:ℚ) (25923820541014,26038933219373)⟩,⟨powerIntervalFromScaled (517604614250929061/500000000000000000:ℚ) (10519270058470,10520053903754), powerIntervalFromScaled (297143121035071557/250000000000000000:ℚ) (12875371812528,12880162236266)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358)⟩ ![
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23673490458949,23768569823378), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24543706328317,24646418633818)⟩,⟨powerIntervalFromScaled (436003275297412349/500000000000000000:ℚ) (8181906526700,8184319846286), powerIntervalFromScaled (1011524260541695433/1000000000000000000:ℚ) (10169044494438,10169295403207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (22827819216927,22915624696491), powerIntervalFromScaled (153678623413/102789888000:ℚ) (23742453598843,23838132456398)⟩,⟨powerIntervalFromScaled (393719713196312349/500000000000000000:ℚ) (7046055592415,7049682252526), powerIntervalFromScaled (930695642799695433/1000000000000000000:ℚ) (9001183703125,9002575911864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (25923820541014,26038933219373), powerIntervalFromScaled (81529011887/51394944000:ℚ) (26967602026836,27092323223700)⟩,⟨powerIntervalFromScaled (548519779400662349/500000000000000000:ℚ) (11451008001250,11453291902266), powerIntervalFromScaled (1256114719529895433/1000000000000000000:ℚ) (13959703857504,13966559845341)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358), powerIntervalFromScaled (39/64:ℚ) (3430447738199,3447481632681)⟩ ![
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24543706328317,24646418633818), powerIntervalFromScaled (5245625161/3426329600:ℚ) (24985120518840,25091760283614)⟩,⟨powerIntervalFromScaled (937911576595896311/1000000000000000000:ℚ) (9103616225254,9104872854143), powerIntervalFromScaled (1015745107391319423/1000000000000000000:ℚ) (10231182276446,10231526459720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (23742453598843,23838132456398), powerIntervalFromScaled (62027952877/41115955200:ℚ) (24206984260959,24306725611960)⟩,⟨powerIntervalFromScaled (857786303648496311/1000000000000000000:ℚ) (7987164810323,7989803560651), powerIntervalFromScaled (937241640225919423/1000000000000000000:ℚ) (9094090774473,9095360082900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (26967602026836,27092323223700), powerIntervalFromScaled (54847079153/34263296000:ℚ) (27497764460113,27627439162322)⟩,⟨powerIntervalFromScaled (1180301146447796311/1000000000000000000:ℚ) (12744501195455,12749051213026), powerIntervalFromScaled (1269312995262119423/1000000000000000000:ℚ) (14174808842603,14182089671704)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3430447738199,3447481632681), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (24985120518840,25091760283614), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25430745870735,25541387684934)⟩,⟨powerIntervalFromScaled (96030446576041787/100000000000000000:ℚ) (9423821775134,9424643755196), powerIntervalFromScaled (1039600607504436969/1000000000000000000:ℚ) (10584615853353,10585501055266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62027952877/41115955200:ℚ) (24206984260959,24306725611960), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24676332598512,24780221054479)⟩,⟨powerIntervalFromScaled (88249083997231787/100000000000000000:ℚ) (8326435829122,8328677435029), powerIntervalFromScaled (963483944458936969/1000000000000000000:ℚ) (9469570627162,9470329190851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54847079153/34263296000:ℚ) (27497764460113,27627439162322), powerIntervalFromScaled (20753056393/12848736000:ℚ) (28033451371312,28168179937478)⟩,⟨powerIntervalFromScaled (121156885988771787/100000000000000000:ℚ) (13241439082731,13246912318066), powerIntervalFromScaled (1302279832758836969/1000000000000000000:ℚ) (14716623002824,14724995112358)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25430745870735,25541387684934), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25880587581219,25995306479898)⟩,⟨powerIntervalFromScaled (245621024329510821/250000000000000000:ℚ) (9744420311946,9744791108912), powerIntervalFromScaled (1063247982278580397/1000000000000000000:ℚ) (10938691780469,10940136432276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24676332598512,24780221054479), powerIntervalFromScaled (18570870559/12092928000:ℚ) (25150505070487,25258625794851)⟩,⟨powerIntervalFromScaled (226760692523935821/250000000000000000:ℚ) (8668016915228,8669838167942), powerIntervalFromScaled (989579913773880397/1000000000000000000:ℚ) (9847704263237,9847926385241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (28033451371312,28168179937478), powerIntervalFromScaled (167507664829/102789888000:ℚ) (28574670201901,28714553631293)⟩,⟨powerIntervalFromScaled (310688661843935821/250000000000000000:ℚ) (13743025060444,13749458041061), powerIntervalFromScaled (1335172697418080397/1000000000000000000:ℚ) (15263587812697,15273091421557)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25880587581219,25995306479898), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26334650811453,26453522271948)⟩,⟨powerIntervalFromScaled (1004448636777916649/1000000000000000000:ℚ) (10065148874990,10065245078918), powerIntervalFromScaled (271671301281594163/250000000000000000:ℚ) (11293237339300,11295259115924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18570870559/12092928000:ℚ) (25150505070487,25258625794851), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25629508087230,25741946791796)⟩,⟨powerIntervalFromScaled (931440385704716649/1000000000000000000:ℚ) (9011738532402,9013116849490), powerIntervalFromScaled (253881914277794163/250000000000000000:ℚ) (10227978126271,10228317486189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167507664829/102789888000:ℚ) (28574670201901,28714553631293), powerIntervalFromScaled (28165146419/17131648000:ℚ) (29121428337053,29266568265462)⟩,⟨powerIntervalFromScaled (1273856898846116649/1000000000000000000:ℚ) (14249105697034,14256534387797), powerIntervalFromScaled (341997451119444163/250000000000000000:ℚ) (15815545830433,15826220578050)⟩⟩])

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (85/128:ℚ) (4130202498755,4147145337302)⟩ ![
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26334650811453,26453522271948), powerIntervalFromScaled (9524489317/6046464000:ℚ) (26563267099617,26684243282521)⟩,⟨powerIntervalFromScaled (519052824301545381/500000000000000000:ℚ) (10562355782890,10563206390654), powerIntervalFromScaled (1086730565037007861/1000000000000000000:ℚ) (11293926982438,11295949897815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25629508087230,25741946791796), powerIntervalFromScaled (639757151683/411159552000:ℚ) (25870823040018,25985453047026)⟩,⟨powerIntervalFromScaled (483795688090395381/500000000000000000:ℚ) (9528775612863,9529451626179), powerIntervalFromScaled (1016851541487507861/1000000000000000000:ℚ) (10247490604416,10247859360284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (29121428337053,29266568265462), powerIntervalFromScaled (19968527689/12092928000:ℚ) (29396886936540,29544693425679)⟩,⟨powerIntervalFromScaled (658391700581545381/500000000000000000:ℚ) (14957019431862,14965885217935), powerIntervalFromScaled (1372775579352807861/1000000000000000000:ℚ) (15896555760477,15907404809429)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4130202498755,4147145337302), powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442)⟩ ![
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (26563267099617,26684243282521), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26792940687092,26916040626423)⟩,⟨powerIntervalFromScaled (524528961590129051/500000000000000000:ℚ) (10725779181521,10726885364460), powerIntervalFromScaled (219631051412039481/200000000000000000:ℚ) (11468049340685,11470361747206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (639757151683/411159552000:ℚ) (25870823040018,25985453047026), powerIntervalFromScaled (321269834621/205579776000:ℚ) (26113348011241,26230190952704)⟩,⟨powerIntervalFromScaled (489906758610179051/500000000000000000:ℚ) (9705638023968,9706064233182), powerIntervalFromScaled (205914057937659481/200000000000000000:ℚ) (10435548039243,10436202899886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19968527689/12092928000:ℚ) (29396886936540,29544693425679), powerIntervalFromScaled (170474092199/102789888000:ℚ) (29673733106563,29824231802238)⟩,⟨powerIntervalFromScaled (666209953436279051/500000000000000000:ℚ) (15217570813979,15226978099575), powerIntervalFromScaled (277794874928339481/200000000000000000:ℚ) (16171726155377,16183171791138)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4235874849634,4252753742442), powerIntervalFromScaled (87/128:ℚ) (4342982218355,4359783851005)⟩ ![
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26792940687092,26916040626423), powerIntervalFromScaled (54405207421/34263296000:ℚ) (27023672209125,27148914993458)⟩,⟨powerIntervalFromScaled (211991120723043431/200000000000000000:ℚ) (10889173865920,10890539249078), powerIntervalFromScaled (554763064213711727/500000000000000000:ℚ) (11642186186940,11644792007134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (26113348011241,26230190952704), powerIntervalFromScaled (645322186801/411159552000:ℚ) (26357083788861,26476161364371)⟩,⟨powerIntervalFromScaled (198399267206023431/200000000000000000:ℚ) (9882955592287,9883126606042), powerIntervalFromScaled (521125382759361727/500000000000000000:ℚ) (10624113367140,10625060121511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (29673733106563,29824231802238), powerIntervalFromScaled (114143799361/68526592000:ℚ) (29951967754841,30105184381288)⟩,⟨powerIntervalFromScaled (269606969112463431/200000000000000000:ℚ) (15479179363125,15489136965563), powerIntervalFromScaled (702576533605211727/500000000000000000:ℚ) (16448042057679,16460093713794)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4342982218355,4359783851005), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (27023672209125,27148914993458), powerIntervalFromScaled (819326371/513949440:ℚ) (27255462298805,27382867071123)⟩,⟨powerIntervalFromScaled (267699618791055457/250000000000000000:ℚ) (11052520504871,11054148625081), powerIntervalFromScaled (224168589066125001/200000000000000000:ℚ) (11816317527743,11819220592525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (645322186801/411159552000:ℚ) (26357083788861,26476161364371), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26602031157946,26723365134456)⟩,⟨powerIntervalFromScaled (251034908284455457/250000000000000000:ℚ) (10060619289440,10060708784475), powerIntervalFromScaled (210978550332785001/200000000000000000:ℚ) (10813166627347,10814410983917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114143799361/68526592000:ℚ) (29951967754841,30105184381288), powerIntervalFromScaled (42989326471/25697472000:ℚ) (30231591785743,30387552145382)⟩,⟨powerIntervalFromScaled (340907007433955457/250000000000000000:ℚ) (15741827235608,15752343901793), powerIntervalFromScaled (284262290551305001/200000000000000000:ℚ) (16725485213912,16738152252267)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (89/128:ℚ) (4561512611403,4578119024790)⟩ ![
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27255462298805,27382867071123), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27488311587085,27617897544617)⟩,⟨powerIntervalFromScaled (108158632557395649/100000000000000000:ℚ) (11215799999427,11217694305699), powerIntervalFromScaled (56605273833676021/50000000000000000:ℚ) (11990423600399,11993627649433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26602031157946,26723365134456), powerIntervalFromScaled (650887221919/411159552000:ℚ) (26848190900691,26971803112312)⟩,⟨powerIntervalFromScaled (101624321148805649/100000000000000000:ℚ) (10238523083677,10238878322983), powerIntervalFromScaled (53374801672151021/50000000000000000:ℚ) (11002688111125,11004235698057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (30231591785743,30387552145382), powerIntervalFromScaled (345397825453/205579776000:ℚ) (30512606100313,30671336073505)⟩,⟨powerIntervalFromScaled (137919927426775649/100000000000000000:ℚ) (16005496797131,16016581203643), powerIntervalFromScaled (71872466478116021/50000000000000000:ℚ) (17004037577695,17017329288583)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4561512611403,4578119024790), powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724)⟩ ![
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27488311587085,27617897544617), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27722220702793,27854007096861)⟩,⟨powerIntervalFromScaled (273079736256499561/250000000000000000:ℚ) (11378993477877,11381157331796), powerIntervalFromScaled (1143313494010795093/1000000000000000000:ℚ) (12164484868063,12167993550132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (650887221919/411159552000:ℚ) (26848190900691,26971803112312), powerIntervalFromScaled (326834869739/205579776000:ℚ) (27095563796443,27221476144228)⟩,⟨powerIntervalFromScaled (257076719096649561/250000000000000000:ℚ) (10416819037615,10417445179047), powerIntervalFromScaled (1080060398747495093/1000000000000000000:ℚ) (11192658354940,11194514720260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (345397825453/205579776000:ℚ) (30512606100313,30671336073505), powerIntervalFromScaled (57813506523/34263296000:ℚ) (30795011596299,30956537141102)⟩,⟨powerIntervalFromScaled (348687099087199561/250000000000000000:ℚ) (16270170617310,16281831370502), powerIntervalFromScaled (1453566498434895093/1000000000000000000:ℚ) (17283681304408,17297606906593)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4672940873477,4689428953724), powerIntervalFromScaled (91/128:ℚ) (4785814629929,4802170314495)⟩ ![
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27722220702793,27854007096861), powerIntervalFromScaled (165814230011/102789888000:ℚ) (27957190272652,28091196408516)⟩,⟨powerIntervalFromScaled (220599225216802669/200000000000000000:ℚ) (11542082290935,11544518967057), powerIntervalFromScaled (1154466771490472187/1000000000000000000:ℚ) (12338482015042,12342298888419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (27095563796443,27221476144228), powerIntervalFromScaled (656452257037/411159552000:ℚ) (27344150621722,27472385073465)⟩,⟨powerIntervalFromScaled (208066087089802669/200000000000000000:ℚ) (10595488441989,10596390565977), powerIntervalFromScaled (1092585637985372187/1000000000000000000:ℚ) (11383058133984,11385228745769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (30795011596299,30956537141102), powerIntervalFromScaled (348364252823/205579776000:ℚ) (31078809168177,31243156320103)⟩,⟨powerIntervalFromScaled (282055043086922669/200000000000000000:ℚ) (16535831464469,16548077100567), powerIntervalFromScaled (1469662762649172187/1000000000000000000:ℚ) (17564398746098,17578967386882)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4785814629929,4802170314495), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (27957190272652,28091196408516), powerIntervalFromScaled (41615970487/25697472000:ℚ) (28193220921293,28329466157996)⟩,⟨powerIntervalFromScaled (556808831821152347/500000000000000000:ℚ) (11705048007101,11707760693358), powerIntervalFromScaled (1165565085797136599/1000000000000000000:ℚ) (12512395942260,12516524475088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (656452257037/411159552000:ℚ) (27344150621722,27472385073465), powerIntervalFromScaled (164808693649/102789888000:ℚ) (27593952150243,27724530740271)⟩,⟨powerIntervalFromScaled (526156849274652347/500000000000000000:ℚ) (10774512822981,10775695932748), powerIntervalFromScaled (1105071544024636599/1000000000000000000:ℚ) (11573868455954,11576358702518)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348364252823/205579776000:ℚ) (31078809168177,31243156320103), powerIntervalFromScaled (87461866627/51394944000:ℚ) (31363999707179,31531194578957)⟩,⟨powerIntervalFromScaled (712889776597402347/500000000000000000:ℚ) (16802462300599,16815301285804), powerIntervalFromScaled (1485737927893236599/1000000000000000000:ℚ) (17846172446576,17861393201876)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (93/128:ℚ) (5015908834064,5031956807754)⟩ ![
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (28193220921293,28329466157996), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28430313271268,28568817021489)⟩,⟨powerIntervalFromScaled (562091677437844587/500000000000000000:ℚ) (11867872408203,11870864206310), powerIntervalFromScaled (1176608216097763229/1000000000000000000:ℚ) (12686207762909,12690651333581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (27593952150243,27724530740271), powerIntervalFromScaled (132403458431/82231910400:ℚ) (27844969152938,27977913981907)⟩,⟨powerIntervalFromScaled (532128238885344587/500000000000000000:ℚ) (10953873936082,10955342957860), powerIntervalFromScaled (1117517912139563229/1000000000000000000:ℚ) (11765070555100,11767885745191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (31363999707179,31531194578957), powerIntervalFromScaled (117110226731/68526592000:ℚ) (31650584101318,31820652882654)⟩,⟨powerIntervalFromScaled (720630616732144587/500000000000000000:ℚ) (17070046276533,17083487007131), powerIntervalFromScaled (1501791802214263229/1000000000000000000:ℚ) (18128985136700,18144867011121)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5015908834064,5031956807754), powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594)⟩ ![
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28430313271268,28568817021489), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28668467943071,28809249672965)⟩,⟨powerIntervalFromScaled (567346499595364107/500000000000000000:ℚ) (12030537485102,12033811410968), powerIntervalFromScaled (74224746499246049/62500000000000000:ℚ) (12859898798240,12864660695786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132403458431/82231910400:ℚ) (27844969152938,27977913981907), powerIntervalFromScaled (332399904857/205579776000:ℚ) (28097202397978,28232535632675)⟩,⟨powerIntervalFromScaled (538079293678864107/500000000000000000:ℚ) (11133553760207,11135313543464), powerIntervalFromScaled (70620283747433549/62500000000000000:ℚ) (11956645886536,11959791249533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117110226731/68526592000:ℚ) (31650584101318,31820652882654), powerIntervalFromScaled (176406946939/102789888000:ℚ) (31938563235410,32111532192752)⟩,⟨powerIntervalFromScaled (728360041097864107/500000000000000000:ℚ) (17338566727295,17352617529764), powerIntervalFromScaled (94864012247914799/62500000000000000:ℚ) (18412819729831,18429371656751)⟩⟩])

private theorem secondRRLRRRLChecked : secondRRLRRRL.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5133134327504,5149006623594), powerIntervalFromScaled (95/128:ℚ) (5251815407755,5267497238841)⟩ ![
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28668467943071,28809249672965), powerIntervalFromScaled (168412837759/102789888000:ℚ) (28907685555145,29050764784202)⟩,⟨powerIntervalFromScaled (1145146398180239271/1000000000000000000:ℚ) (12193025433586,12196584417729), powerIntervalFromScaled (74908003340118839/62500000000000000:ℚ) (13033450573549,13038533998027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (28097202397978,28232535632675), powerIntervalFromScaled (667582327273/411159552000:ℚ) (28350652650796,28488396523931)⟩,⟨powerIntervalFromScaled (1088019843670939271/1000000000000000000:ℚ) (11313534492082,11315589809750), powerIntervalFromScaled (71393201713425089/62500000000000000:ℚ) (12148576120768,12152056806886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (31938563235410,32111532192752), powerIntervalFromScaled (354297107563/205579776000:ℚ) (32227937991105,32403833467407)⟩,⟨powerIntervalFromScaled (1472155927414139271/1000000000000000000:ℚ) (17608007167644,17622676298765), powerIntervalFromScaled (95864682610150089/62500000000000000:ℚ) (18697659317481,18714890159130)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5251815407755,5267497238841), powerIntervalFromScaled (191/256:ℚ) (5311702564611,5327283562311)⟩ ![
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (28907685555145,29050764784202), powerIntervalFromScaled (67495065491/41115955200:ℚ) (29027693156492,29171928471563)⟩,⟨powerIntervalFromScaled (1162326115476250841/1000000000000000000:ℚ) (12461560728334,12465597791907), powerIntervalFromScaled (239452175087835281/200000000000000000:ℚ) (13013295896681,13018341806264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (667582327273/411159552000:ℚ) (28350652650796,28488396523931), powerIntervalFromScaled (267589434421/164463820800:ℚ) (28477834393575,28616791943743)⟩,⟨powerIntervalFromScaled (1106622825041350841/1000000000000000000:ℚ) (11597645234960,11600175637607), powerIntervalFromScaled (228349444531435281/200000000000000000:ℚ) (12140112880248,12143578685410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354297107563/205579776000:ℚ) (32227937991105,32403833467407), powerIntervalFromScaled (710077428811/411159552000:ℚ) (32373149001708,32550517639943)⟩,⟨powerIntervalFromScaled (1494351359072250841/1000000000000000000:ℚ) (17997735805444,18013310048278), powerIntervalFromScaled (307023958455435281/200000000000000000:ℚ) (18720577781501,18737863528869)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (191/256:ℚ) (5311702564611,5327283562311), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (67495065491/41115955200:ℚ) (29027693156492,29171928471563), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29147966723904,29293363024793)⟩,⟨powerIntervalFromScaled (1167544115710994543/1000000000000000000:ℚ) (12543488771887,12547673401110), powerIntervalFromScaled (1202650915970682141/1000000000000000000:ℚ) (13099093640198,13104299567595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (267589434421/164463820800:ℚ) (28477834393575,28616791943743), powerIntervalFromScaled (20948901401/12848736000:ℚ) (28605320674104,28745497484116)⟩,⟨powerIntervalFromScaled (1112558239419294543/1000000000000000000:ℚ) (11688760873730,11691445823726), powerIntervalFromScaled (1147864361902982141/1000000000000000000:ℚ) (12235386403546,12239020229433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (710077428811/411159552000:ℚ) (32373149001708,32550517639943), powerIntervalFromScaled (3706045013/2141456000:ℚ) (32518709246905,32697557661398)⟩,⟨powerIntervalFromScaled (1502089700232594543/1000000000000000000:ℚ) (18134246334740,18150140570026), powerIntervalFromScaled (1543070379631182141/1000000000000000000:ℚ) (18862591203783,18880218093466)⟩⟩]))

private theorem secondRRLRRRRChecked : secondRRLRRRR.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split secondRRLRRRL secondRRLRRRR

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRRLChecked secondRRLRRRRChecked

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (193/256:ℚ) (5432571643218,5447939661890)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29147966723904,29293363024793), powerIntervalFromScaled (338774631329/205579776000:ℚ) (29268506334116,29415068527251)⟩,⟨powerIntervalFromScaled (117274796465872659/100000000000000000:ℚ) (12625363627671,12629696515035), powerIntervalFromScaled (302006727760024853/250000000000000000:ℚ) (13184845322500,13190212009841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (28605320674104,28745497484116), powerIntervalFromScaled (1343512207223/822319104000:ℚ) (28733111587303,28874513248153)⟩,⟨powerIntervalFromScaled (111848335967872659/100000000000000000:ℚ) (11779943223097,11782783881954), powerIntervalFromScaled (288492845782574853/250000000000000000:ℚ) (12330737106732,12334540184673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (32518709246905,32697557661398), powerIntervalFromScaled (713043856181/411159552000:ℚ) (32664618836023,32844953650595)⟩,⟨powerIntervalFromScaled (150982221695882659/100000000000000000:ℚ) (18270979723346,18287195993304), powerIntervalFromScaled (387753855843624853/250000000000000000:ℚ) (19004844414811,19022814604358)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (193/256:ℚ) (5432571643218,5447939661890), powerIntervalFromScaled (97/128:ℚ) (5493554173516,5508810002598)⟩ ![
    ⟨⟨powerIntervalFromScaled (338774631329/205579776000:ℚ) (29268506334116,29415068527251), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29389312063741,29537045062165)⟩,⟨powerIntervalFromScaled (588968819114313069/500000000000000000:ℚ) (12707183137648,12711664965069), powerIntervalFromScaled (606694417291224679/500000000000000000:ℚ) (13270548714574,13276076893073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1343512207223/822319104000:ℚ) (28733111587303,28874513248153), powerIntervalFromScaled (673147362391/411159552000:ℚ) (28861207227920,29003839338777)⟩,⟨powerIntervalFromScaled (562199081773663069/500000000000000000:ℚ) (11871190130773,11874187650479), powerIntervalFromScaled (580034131121824679/500000000000000000:ℚ) (12426162780463,12430136332017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713043856181/411159552000:ℚ) (32664618836023,32844953650595), powerIntervalFromScaled (357263534933/205579776000:ℚ) (32810877878194,32992705726150)⟩,⟨powerIntervalFromScaled (758774444209663069/500000000000000000:ℚ) (18407933970808,18424474308956), powerIntervalFromScaled (779477450490474679/500000000000000000:ℚ) (19147335369004,19165651007136)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5493554173516,5508810002598), powerIntervalFromScaled (195/256:ℚ) (5554902434637,5570042244912)⟩ ![
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29389312063741,29537045062165), powerIntervalFromScaled (113357978401/68526592000:ℚ) (29510383989264,29659292712627)⟩,⟨powerIntervalFromScaled (73944569528601167/62500000000000000:ℚ) (12788945155695,12793576594544), powerIntervalFromScaled (304684165167368549/250000000000000000:ℚ) (13356201599301,13361891989282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (28861207227920,29003839338777), powerIntervalFromScaled (1349077242341/822319104000:ℚ) (28989607690541,29133475858733)⟩,⟨powerIntervalFromScaled (70643914304719917/62500000000000000:ℚ) (11962499456858,11965654979891), powerIntervalFromScaled (291538743820018549/250000000000000000:ℚ) (12521661227727,12525806464696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (32810877878194,32992705726150), powerIntervalFromScaled (238670094517/137053184000:ℚ) (32957486482356,33140814006472)⟩,⟨powerIntervalFromScaled (95329355868932417/62500000000000000:ℚ) (18545107086936,18561973518097), powerIntervalFromScaled (391722197513493549/250000000000000000:ℚ) (19290062030994,19308725257610)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (195/256:ℚ) (5554902434637,5570042244912), powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045)⟩ ![
    ⟨⟨powerIntervalFromScaled (113357978401/68526592000:ℚ) (29510383989264,29659292712627), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29631722187049,29781811561595)⟩,⟨powerIntervalFromScaled (237654872701526679/200000000000000000:ℚ) (12870647547473,12875429258603), powerIntervalFromScaled (1224070363507920147/1000000000000000000:ℚ) (13441801771352,13447655082271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1349077242341/822319104000:ℚ) (28989607690541,29133475858733), powerIntervalFromScaled (13518597599/8223191040:ℚ) (29118313069583,29263422910585)⟩,⟨powerIntervalFromScaled (227239346727066679/200000000000000000:ℚ) (12053869073693,12057183733036), powerIntervalFromScaled (1172231498406920147/1000000000000000000:ℚ) (12617230263687,12621548388132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (238670094517/137053184000:ℚ) (32957486482356,33140814006472), powerIntervalFromScaled (179373374309/102789888000:ℚ) (33104444757257,33289278609764)⟩,⟨powerIntervalFromScaled (306596922563366679/200000000000000000:ℚ) (18682497091674,18699691631987), powerIntervalFromScaled (1574817068324820147/1000000000000000000:ℚ) (19433022375497,19452035321684)⟩⟩]))

private theorem secondRRRLLLLChecked : secondRRRLLLL.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5616616727564,5631636668045), powerIntervalFromScaled (197/256:ℚ) (5678697351988,5693593549992)⟩ ![
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29631722187049,29781811561595), powerIntervalFromScaled (341373239077/205579776000:ℚ) (29753326733331,29904601691897)⟩,⟨powerIntervalFromScaled (149177670958231519/125000000000000000:ℚ) (12952288190347,12957220824117), powerIntervalFromScaled (307347479359758821/250000000000000000:ℚ) (13527347037092,13533363967565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (29118313069583,29263422910585), powerIntervalFromScaled (1354642277459/822319104000:ℚ) (29247323459298,29393680596724)⟩,⟨powerIntervalFromScaled (142760056989906519/125000000000000000:ℚ) (12145296865721,12148771784877), powerIntervalFromScaled (294574451980433821/250000000000000000:ℚ) (12712867715562,12717359919818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (33104444757257,33289278609764), powerIntervalFromScaled (718976710921/411159552000:ℚ) (33251752811453,33438099654022)⟩,⟨powerIntervalFromScaled (192586703085831519/125000000000000000:ℚ) (18820102015008,18837626671933), powerIntervalFromScaled (395684928412883821/250000000000000000:ℚ) (19576214387211,19595579175246)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (197/256:ℚ) (5678697351988,5693593549992), powerIntervalFromScaled (99/128:ℚ) (5741144606316,5755913167546)⟩ ![
    ⟨⟨powerIntervalFromScaled (341373239077/205579776000:ℚ) (29753326733331,29904601691897), powerIntervalFromScaled (57003815169/34263296000:ℚ) (29875197704228,30027663186225)⟩,⟨powerIntervalFromScaled (599277050671052563/500000000000000000:ℚ) (13033864973257,13038949169561), powerIntervalFromScaled (308673824234041307/250000000000000000:ℚ) (13612835214457,13619016452286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1354642277459/822319104000:ℚ) (29247323459298,29393680596724), powerIntervalFromScaled (39924258677/24185856000:ℚ) (29376638953775,29524249019361)⟩,⟨powerIntervalFromScaled (573976886969402563/500000000000000000:ℚ) (12236780729343,12240417022352), powerIntervalFromScaled (296088470062441307/250000000000000000:ℚ) (12808571422471,12813238889156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (718976710921/411159552000:ℚ) (33251752811453,33438099654022), powerIntervalFromScaled (120076654101/68526592000:ℚ) (33399410753309,33587277257039)⟩,⟨powerIntervalFromScaled (774198354577152563/500000000000000000:ℚ) (18957919896836,18975776669162), powerIntervalFromScaled (397664176004391307/250000000000000000:ℚ) (19719636060699,19739354804057)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5741144606316,5755913167546), powerIntervalFromScaled (199/256:ℚ) (5803958787689,5818595796310)⟩ ![
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (29875197704228,30027663186225), powerIntervalFromScaled (342672542951/205579776000:ℚ) (29997335175730,30150996127141)⟩,⟨powerIntervalFromScaled (120367254106871761/100000000000000000:ℚ) (13115375796632,13120612184925), powerIntervalFromScaled (309996619151112749/250000000000000000:ℚ) (13698264132876,13704610355074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (29376638953775,29524249019361), powerIntervalFromScaled (1360207312577/822319104000:ℚ) (29506259646937,29655128280531)⟩,⟨powerIntervalFromScaled (115381666602341761/100000000000000000:ℚ) (12328318572785,12332117344238), powerIntervalFromScaled (297599922985862749/250000000000000000:ℚ) (12904339235309,12909183137345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (33399410753309,33587277257039), powerIntervalFromScaled (721943138291/411159552000:ℚ) (33547418691000,33736811536403)⟩,⟨powerIntervalFromScaled (155609384597681761/100000000000000000:ℚ) (19095948786857,19114139664711), powerIntervalFromScaled (399642004382662749/250000000000000000:ℚ) (19863285400283,19883360203643)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (199/256:ℚ) (5803958787689,5818595796310), powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704)⟩ ![
    ⟨⟨powerIntervalFromScaled (342672542951/205579776000:ℚ) (29997335175730,30150996127141), powerIntervalFromScaled (42915274361/25697472000:ℚ) (30119739223706,30274600597075)⟩,⟨powerIntervalFromScaled (75548541468663789/62500000000000000:ℚ) (13196818572279,13202207771604), powerIntervalFromScaled (1245263431178599159/1000000000000000000:ℚ) (13783631633150,13790143505965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1360207312577/822319104000:ℚ) (29506259646937,29655128280531), powerIntervalFromScaled (170373728767/102789888000:ℚ) (29636185632544,29786318482095)⟩,⟨powerIntervalFromScaled (72479319413707539/62500000000000000:ℚ) (12419908315965,12423870661021), powerIntervalFromScaled (1196435219680599159/1000000000000000000:ℚ) (13000169016609,13005190517232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (721943138291/411159552000:ℚ) (33547418691000,33736811536403), powerIntervalFromScaled (90428293997/51394944000:ℚ) (33695776732513,33886702609499)⟩,⟨powerIntervalFromScaled (97736563439101289/62500000000000000:ℚ) (19234186744473,19252713709325), powerIntervalFromScaled (1606473632420999159/1000000000000000000:ℚ) (20007160419929,20027593379180)⟩⟩]))

private theorem secondRRRLLLRChecked : secondRRRLLLR.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRRLLL : SmallRowFastTree := .split secondRRRLLLL secondRRRLLLR

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLLChecked secondRRRLLLRChecked

private def secondRRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5867140191985,5881641710704), powerIntervalFromScaled (201/256:ℚ) (5930689113841,5945051183980)⟩ ![
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (30119739223706,30274600597075), powerIntervalFromScaled (4586291291/2741063680:ℚ) (30242409923904,30398476678325)⟩,⟨powerIntervalFromScaled (60693322270217969/50000000000000000:ℚ) (13278191223288,13283733842305), powerIntervalFromScaled (250105227104508707/200000000000000000:ℚ) (13868935567370,13875613746315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (29636185632544,29786318482095), powerIntervalFromScaled (273154469539/164463820800:ℚ) (29766417004193,29917819725736)⟩,⟨powerIntervalFromScaled (58275554314407969/50000000000000000:ℚ) (12511547890356,12515674894758), powerIntervalFromScaled (240492088052728707/200000000000000000:ℚ) (13096058640422,13101258893196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (33695776732513,33886702609499), powerIntervalFromScaled (241636521887/137053184000:ℚ) (33844484985645,34036950593511)⟩,⟨powerIntervalFromScaled (78573509814252969/50000000000000000:ℚ) (19372631838669,19391496863345), powerIntervalFromScaled (322874705408228707/200000000000000000:ℚ) (20151259143155,20172052345404)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (201/256:ℚ) (5930689113841,5945051183980), powerIntervalFromScaled (101/128:ℚ) (5994605846654,6008824488230)⟩ ![
    ⟨⟨powerIntervalFromScaled (4586291291/2741063680:ℚ) (30242409923904,30398476678325), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30365347351948,30522624453058)⟩,⟨powerIntervalFromScaled (121894186367719113/100000000000000000:ℚ) (13359491683935,13365188320945), powerIntervalFromScaled (1255774564627064271/1000000000000000000:ℚ) (13954173798807,13961018928680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273154469539/164463820800:ℚ) (29766417004193,29917819725736), powerIntervalFromScaled (684277432627/411159552000:ℚ) (29896953855320,30049632112968)⟩,⟨powerIntervalFromScaled (117134257170609113/100000000000000000:ℚ) (12603235238865,12607527978953), powerIntervalFromScaled (1208475330618064271/1000000000000000000:ℚ) (13192005992180,13197386141014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (241636521887/137053184000:ℚ) (33844484985645,34036950593511), powerIntervalFromScaled (363196389673/205579776000:ℚ) (33993543558008,34187555605419)⟩,⟨powerIntervalFromScaled (157914936985129113/100000000000000000:ℚ) (19511282147916,19530487196603), powerIntervalFromScaled (1622267679863164271/1000000000000000000:ℚ) (20295579602907,20316735126481)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5994605846654,6008824488230), powerIntervalFromScaled (203/256:ℚ) (6058890682602,6072961894399)⟩ ![
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30365347351948,30522624453058), powerIntervalFromScaled (345271150699/205579776000:ℚ) (30488551583342,30647044003313)⟩,⟨powerIntervalFromScaled (1224002895325319169/1000000000000000000:ℚ) (13440717899582,13446569142555), powerIntervalFromScaled (630504346804987537/500000000000000000:ℚ) (14039344201834,14046356916750)⟩⟩,
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (29896953855320,30049632112968), powerIntervalFromScaled (1371337382813/822319104000:ℚ) (30027796279198,30181755745126)⟩,⟨powerIntervalFromScaled (1177163545662519169/1000000000000000000:ℚ) (12694968315702,12699427858432), powerIntervalFromScaled (607239933895637537/500000000000000000:ℚ) (13288008968580,13293570147741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (33993543558008,34187555605419), powerIntervalFromScaled (727875993031/411159552000:ℚ) (34142952557023,34338517762003)⟩,⟨powerIntervalFromScaled (1586822515931319169/1000000000000000000:ℚ) (19650135760067,19669682788319), powerIntervalFromScaled (815078034739487537/500000000000000000:ℚ) (20440119841477,20461639755935)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (203/256:ℚ) (6058890682602,6072961894399), powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292)⟩ ![
    ⟨⟨powerIntervalFromScaled (345271150699/205579776000:ℚ) (30488551583342,30647044003313), powerIntervalFromScaled (1695690209/1007744000:ℚ) (30612022693470,30771735410998)⟩,⟨powerIntervalFromScaled (307262379368375863/250000000000000000:ℚ) (13521867826587,13527874253192), powerIntervalFromScaled (633114248856727531/500000000000000000:ℚ) (14124444661813,14131625585227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1371337382813/822319104000:ℚ) (30027796279198,30181755745126), powerIntervalFromScaled (343529975093/205579776000:ℚ) (30158944368939,30314190723375)⟩,⟨powerIntervalFromScaled (295743496764775863/250000000000000000:ℚ) (12786745086258,12791372489218), powerIntervalFromScaled (610237014475577531/500000000000000000:ℚ) (13384065477450,13389808811578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (727875993031/411159552000:ℚ) (34142952557023,34338517762003), powerIntervalFromScaled (3575290229/2015488000:ℚ) (34292712089928,34489837179843)⟩,⟨powerIntervalFromScaled (398622403710400863/250000000000000000:ℚ) (19789190772248,19809081726999), powerIntervalFromScaled (819019337298977531/500000000000000000:ℚ) (20584877910384,20606764276522)⟩⟩]))

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6123543912647,6137463672292), powerIntervalFromScaled (205/256:ℚ) (6188565826552,6202330090589)⟩ ![
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (30612022693470,30771735410998), powerIntervalFromScaled (346570454573/205579776000:ℚ) (30735760757593,30896698757891)⟩,⟨powerIntervalFromScaled (1234081707361369059/1000000000000000000:ℚ) (13602939432212,13609101609841), powerIntervalFromScaled (1271433952303810457/1000000000000000000:ℚ) (14209473075022,14216822819754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (30158944368939,30314190723375), powerIntervalFromScaled (1376902417931/822319104000:ℚ) (30290398217494,30446937148707)⟩,⟨powerIntervalFromScaled (1188773874908269059/1000000000000000000:ℚ) (12878563526979,12883359838403), powerIntervalFromScaled (1226457791385410457/1000000000000000000:ℚ) (13480173437646,13486100041770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (34292712089928,34489837179843), powerIntervalFromScaled (730842420401/411159552000:ℚ) (34442822263774,34641513975321)⟩,⟨powerIntervalFromScaled (1602150647007169059/1000000000000000000:ℚ) (19928445290768,19948682110336), powerIntervalFromScaled (1645915474046810457/1000000000000000000:ℚ) (20729851870296,20752106740150)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6188565826552,6202330090589), powerIntervalFromScaled (103/128:ℚ) (6253956712887,6267561416853)⟩ ![
    ⟨⟨powerIntervalFromScaled (346570454573/205579776000:ℚ) (30735760757593,30896698757891), powerIntervalFromScaled (34722010651/20557977600:ℚ) (30859765850856,31021934125641)⟩,⟨powerIntervalFromScaled (1239099442342204043/1000000000000000000:ℚ) (13683930694521,13690249180317), powerIntervalFromScaled (159578129108707189/125000000000000000:ℚ) (14294427348548,14301946516812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1376902417931/822319104000:ℚ) (30290398217494,30446937148707), powerIntervalFromScaled (137968493549/82231910400:ℚ) (30422157917657,30579995121943)⟩,⟨powerIntervalFromScaled (1194563188332304043/1000000000000000000:ℚ) (12970421625251,12975387884036), powerIntervalFromScaled (154053891562482189/125000000000000000:ℚ) (13576330778920,13582441758471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (730842420401/411159552000:ℚ) (34442822263774,34641513975321), powerIntervalFromScaled (366162817043/205579776000:ℚ) (34593283185428,34793548264619)⟩,⟨powerIntervalFromScaled (1609805592960304043/1000000000000000000:ℚ) (20067897431008,20088482045107), powerIntervalFromScaled (206723305845932189/125000000000000000:ℚ) (20875039790912,20897665207770)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6253956712887,6267561416853), powerIntervalFromScaled (207/256:ℚ) (6319716859045,6333157917537)⟩ ![
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (30859765850856,31021934125641), powerIntervalFromScaled (115956586149/68526592000:ℚ) (30984038048279,31147441595769)⟩,⟨powerIntervalFromScaled (1244102699882870047/1000000000000000000:ℚ) (13764839602311,13771314943198), powerIntervalFromScaled (1281801715021345897/1000000000000000000:ℚ) (14379305400215,14386994583645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (30422157917657,30579995121943), powerIntervalFromScaled (1382467453049/822319104000:ℚ) (30554223562058,30713364743732)⟩,⟨powerIntervalFromScaled (1200341906562970047/1000000000000000000:ℚ) (13062317379289,13067454615013), powerIntervalFromScaled (1238394029817645897/1000000000000000000:ℚ) (13672535441815,13678831892641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (34593283185428,34793548264619), powerIntervalFromScaled (244602949257/137053184000:ℚ) (34744094961571,34945940163720)⟩,⟨powerIntervalFromScaled (1617454433340070047/1000000000000000000:ℚ) (20207545317344,20228479647089), powerIntervalFromScaled (1661651571816445897/1000000000000000000:ℚ) (21020439750879,21043437749286)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (207/256:ℚ) (6319716859045,6333157917537), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (115956586149/68526592000:ℚ) (30984038048279,31147441595769), powerIntervalFromScaled (21782463149/12848736000:ℚ) (31108577424767,31273221249669)⟩,⟨powerIntervalFromScaled (624545728780549/500000000000000:ℚ) (13845664155001,13852296887708), powerIntervalFromScaled (257392794897850879/200000000000000000:ℚ) (14464105158484,14471964938159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1382467453049/822319104000:ℚ) (30554223562058,30713364743732), powerIntervalFromScaled (86578123163/51394944000:ℚ) (30686595243174,30847046114553)⟩,⟨powerIntervalFromScaled (603055004469499/500000000000000:ℚ) (13154248798004,13159558030939), powerIntervalFromScaled (248869292195530879/200000000000000000:ℚ) (13768785377539,13775268385923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (244602949257/137053184000:ℚ) (34744094961571,34945940163720), powerIntervalFromScaled (45955753841/25697472000:ℚ) (34895257698704,35098689788412)⟩,⟨powerIntervalFromScaled (812548574445149/500000000000000:ℚ) (20347387083028,20368673040945), powerIntervalFromScaled (333902165672710879/200000000000000000:ℚ) (21166049837694,21189422443456)⟩⟩]))

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (209/256:ℚ) (6452346074553,6465447502511)⟩ ![
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (31108577424767,31273221249669), powerIntervalFromScaled (349169062321/205579776000:ℚ) (31233384055105,31399273168607)⟩,⟨powerIntervalFromScaled (1254065693066037041/1000000000000000000:ℚ) (13926402362564,13933193013654), powerIntervalFromScaled (646055893561619913/500000000000000000:ℚ) (14548824562378,14556855508850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (30686595243174,30847046114553), powerIntervalFromScaled (1388032488167/822319104000:ℚ) (30819273053319,30981039334716)⟩,⟨powerIntervalFromScaled (1211867474906737041/1000000000000000000:ℚ) (13246213900914,13251696142046), powerIntervalFromScaled (625144201867069913/500000000000000000:ℚ) (13865078547874,13871749190545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (34895257698704,35098689788412), powerIntervalFromScaled (736775275141/411159552000:ℚ) (35046771503141,35251797254284)⟩,⟨powerIntervalFromScaled (1632733720459737041/1000000000000000000:ℚ) (20487420870118,20509060360152), powerIntervalFromScaled (838682097845469913/500000000000000000:ℚ) (21311868147614,21335617377809)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6452346074553,6465447502511), powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264)⟩ ![
    ⟨⟨powerIntervalFromScaled (349169062321/205579776000:ℚ) (31233384055105,31399273168607), powerIntervalFromScaled (58303119043/34263296000:ℚ) (31358458013960,31525597433719)⟩,⟨powerIntervalFromScaled (157378173024507873/125000000000000000:ℚ) (14007052245428,14014001331329), powerIntervalFromScaled (1297245128890632743/1000000000000000000:ℚ) (14633461561385,14641664234704)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1388032488167/822319104000:ℚ) (30819273053319,30981039334716), powerIntervalFromScaled (695407502863/411159552000:ℚ) (30952257084651,31115344504361)⟩,⟨powerIntervalFromScaled (152201785502182873/125000000000000000:ℚ) (13338210718011,13343866969054), powerIntervalFromScaled (1256219835954832743/1000000000000000000:ℚ) (13961412925046,13968272269197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (736775275141/411159552000:ℚ) (35046771503141,35251797254284), powerIntervalFromScaled (123043081471/68526592000:ℚ) (35198636481016,35405262676734)⟩,⟨powerIntervalFromScaled (205045516124957873/125000000000000000:ℚ) (20627644829364,20649639746887), powerIntervalFromScaled (1685211653192132743/1000000000000000000:ℚ) (21457892785568,21482020648552)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6519215712880,6532141114264), powerIntervalFromScaled (211/256:ℚ) (6586455749002,6599200955382)⟩ ![
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (31358458013960,31525597433719), powerIntervalFromScaled (70093673239/41115955200:ℚ) (31483799375879,31652194126019)⟩,⟨powerIntervalFromScaled (631985254429263621/500000000000000000:ℚ) (14087611834407,14094719861433), powerIntervalFromScaled (16279549698451691/12500000000000000:ℚ) (14718014115391,14726389065134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (30952257084651,31115344504361), powerIntervalFromScaled (278719504657/164463820800:ℚ) (31085547429174,31249961723459)⟩,⟨powerIntervalFromScaled (611675207963813621/500000000000000000:ℚ) (13430237289667,13436068543080), powerIntervalFromScaled (15776759195251691/12500000000000000:ℚ) (14057786491628,14064835594931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (35198636481016,35405262676734), powerIntervalFromScaled (739741702511/411159552000:ℚ) (35350852738282,35559086170959)⟩,⟨powerIntervalFromScaled (823994177782063621/500000000000000000:ℚ) (20768057120135,20790409351956), powerIntervalFromScaled (21163164754626691/12500000000000000:ℚ) (21604121865054,21628630360466)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6586455749002,6599200955382), powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931)⟩ ![
    ⟨⟨powerIntervalFromScaled (70093673239/41115955200:ℚ) (31483799375879,31652194126019), powerIntervalFromScaled (87779504533/51394944000:ℚ) (31609408215293,31779063326391)⟩,⟨powerIntervalFromScaled (1268901045067978061/1000000000000000000:ℚ) (14168079170600,14175346634986), powerIntervalFromScaled (653734152139946731/500000000000000000:ℚ) (14802480194586,14811027959880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (278719504657/164463820800:ℚ) (31085547429174,31249961723459), powerIntervalFromScaled (349095010211/205579776000:ℚ) (31219144178731,31384891091815)⟩,⟨powerIntervalFromScaled (1229075850397478061/1000000000000000000:ℚ) (13522291666525,13528298905531), powerIntervalFromScaled (634025540411146731/500000000000000000:ℚ) (14154197240436,14161437151057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739741702511/411159552000:ℚ) (35350852738282,35559086170959), powerIntervalFromScaled (185306229049/102789888000:ℚ) (35503420380710,35713267851966)⟩,⟨powerIntervalFromScaled (1655606381308278061/1000000000000000000:ℚ) (20908655910324,20931367334697), powerIntervalFromScaled (850444378418696731/500000000000000000:ℚ) (21750553508071,21775444626841)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6654066464564,6666627286931), powerIntervalFromScaled (213/256:ℚ) (6722048140094,6734420368926)⟩ ![
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (31609408215293,31779063326391), powerIntervalFromScaled (117255890023/68526592000:ℚ) (31735284606517,31906205115594)⟩,⟨powerIntervalFromScaled (636908485472941953/500000000000000000:ℚ) (14248452305329,14255879693252), powerIntervalFromScaled (328139522604245571/250000000000000000:ℚ) (14886857779390,14895578888944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (31219144178731,31384891091815), powerIntervalFromScaled (1399162558403/822319104000:ℚ) (31353047425012,31520132709065)⟩,⟨powerIntervalFromScaled (617395283644841953/500000000000000000:ℚ) (13614371909388,13620556107987), powerIntervalFromScaled (318487712441020571/250000000000000000:ℚ) (14250643174425,14258074931039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (35503420380710,35713267851966), powerIntervalFromScaled (247569376627/137053184000:ℚ) (35656339513892,35867807834568)⟩,⟨powerIntervalFromScaled (831609093743791953/500000000000000000:ℚ) (21049439376259,21072511862890), powerIntervalFromScaled (427179590578595571/250000000000000000:ℚ) (21897185845022,21922461569379)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6722048140094,6734420368926), powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343)⟩ ![
    ⟨⟨powerIntervalFromScaled (117255890023/68526592000:ℚ) (31735284606517,31906205115594), powerIntervalFromScaled (176208661003/102789888000:ℚ) (31861428623746,32033619574264)⟩,⟨powerIntervalFromScaled (1278718264719280233/1000000000000000000:ℚ) (14328729300048,14336317087661), powerIntervalFromScaled (658816655358069857/500000000000000000:ℚ) (14971144860376,14980039832502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1399162558403/822319104000:ℚ) (31353047425012,31520132709065), powerIntervalFromScaled (700972537981/411159552000:ℚ) (31487257259553,31655686674679)⟩,⟨powerIntervalFromScaled (1240494546568780233/1000000000000000000:ℚ) (13706476089122,13712838212109), powerIntervalFromScaled (639920010378819857/500000000000000000:ℚ) (14347122306582,14354746938389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (247569376627/137053184000:ℚ) (35656339513892,35867807834568), powerIntervalFromScaled (372095671783/205579776000:ℚ) (35809610243240,36022706233383)⟩,⟨powerIntervalFromScaled (1670823755456780233/1000000000000000000:ℚ) (21190405702619,21213841112677), powerIntervalFromScaled (858270988314019857/500000000000000000:ℚ) (22044017014622,22069679318103)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6790401055009,6802580460343), powerIntervalFromScaled (215/256:ℚ) (6859125487627,6871107819126)⟩ ![
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (31861428623746,32033619574264), powerIntervalFromScaled (353066973943/205579776000:ℚ) (31987840341063,32161306782909)⟩,⟨powerIntervalFromScaled (641802452359790053/500000000000000000:ℚ) (14408908226264,14416656879719), powerIntervalFromScaled (1322693941718590079/1000000000000000000:ℚ) (15055339438185,15064408780831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (31487257259553,31655686674679), powerIntervalFromScaled (82631034913/48371712000:ℚ) (31621773773731,31791553087962)⟩,⟨powerIntervalFromScaled (623093884150140053/500000000000000000:ℚ) (13798602286556,13805143289540), powerIntervalFromScaled (1285718572223890079/1000000000000000000:ℚ) (14443632659836,14451451186577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (35809610243240,36022706233383), powerIntervalFromScaled (745674557251/411159552000:ℚ) (35963232673986,36177963162838)⟩,⟨powerIntervalFromScaled (839211533334490053/500000000000000000:ℚ) (21331553082350,21355353268474), powerIntervalFromScaled (1724359579711490079/1000000000000000000:ℚ) (22191045163831,22217096011282)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6859125487627,6871107819126), powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197)⟩ ![
    ⟨⟨powerIntervalFromScaled (353066973943/205579776000:ℚ) (31987840341063,32161306782909), powerIntervalFromScaled (2947638549/1713164800:ℚ) (32114519832430,32289266821913)⟩,⟨powerIntervalFromScaled (1288476869382246507/1000000000000000000:ℚ) (14488987165469,14496897140950), powerIntervalFromScaled (1327739960077090837/1000000000000000000:ℚ) (15139439523457,15148683734229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82631034913/48371712000:ℚ) (31621773773731,31791553087962), powerIntervalFromScaled (35187752777/20557977600:ℚ) (31756597058774,31927732048051)⟩,⟨powerIntervalFromScaled (1251870212649046507/1000000000000000000:ℚ) (13890748592372,13897469421790), powerIntervalFromScaled (1291586482690890837/1000000000000000000:ℚ) (14540172266948,14548185698921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (745674557251/411159552000:ℚ) (35963232673986,36177963162838), powerIntervalFromScaled (31131573789/17131648000:ℚ) (36117206911187,36333578737170)⟩,⟨powerIntervalFromScaled (1686016102674546507/1000000000000000000:ℚ) (21472879716576,21497046522884), powerIntervalFromScaled (1732171151602790837/1000000000000000000:ℚ) (22338268447762,22364709795353)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6928221715175,6940002702197), powerIntervalFromScaled (217/256:ℚ) (6997690013800,7009265365462)⟩ ![
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (32114519832430,32289266821913), powerIntervalFromScaled (354366277817/205579776000:ℚ) (32241467171697,32417499771537)⟩,⟨powerIntervalFromScaled (646667068622607861/500000000000000000:ℚ) (14568964209057,14577035952803), powerIntervalFromScaled (53310853702205217/40000000000000000:ℚ) (15223443136757,15232862702948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (31756597058774,31927732048051), powerIntervalFromScaled (1410292628639/822319104000:ℚ) (31891727205754,32064223653921)⟩,⟨powerIntervalFromScaled (628770929939807861/500000000000000000:ℚ) (13982913107028,13989814700163), powerIntervalFromScaled (51897749231741217/40000000000000000:ℚ) (14636739170430,14644948508503)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (36117206911187,36333578737170), powerIntervalFromScaled (748640984621/411159552000:ℚ) (36271533059719,36489553070424)⟩,⟨powerIntervalFromScaled (846801422560457861/500000000000000000:ℚ) (21614383814535,21638919076633), powerIntervalFromScaled (69599066897753217/40000000000000000:ℚ) (22485685029602,22512518824829)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (6997690013800,7009265365462), powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825)⟩ ![
    ⟨⟨powerIntervalFromScaled (354366277817/205579776000:ℚ) (32241467171697,32417499771537), powerIntervalFromScaled (177507964877/102789888000:ℚ) (32368682432598,32546005711918)⟩,⟨powerIntervalFromScaled (51927067477928743/40000000000000000:ℚ) (14648837458249,14657071406586), powerIntervalFromScaled (6688940330127939/5000000000000000:ℚ) (15307348308494,15316943707113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1410292628639/822319104000:ℚ) (31891727205754,32064223653921), powerIntervalFromScaled (706537573099/411159552000:ℚ) (32027164305589,32201028004381)⟩,⟨powerIntervalFromScaled (50528107614156743/40000000000000000:ℚ) (14075093940642,14082177225640), powerIntervalFromScaled (6516451476359439/5000000000000000:ℚ) (14733331422435,14741737658066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (748640984621/411159552000:ℚ) (36271533059719,36489553070424), powerIntervalFromScaled (375062099153/205579776000:ℚ) (36426211224284,36645886276455)⟩,⟨powerIntervalFromScaled (68047331030016743/40000000000000000:ℚ) (21756063593472,21780969138463), powerIntervalFromScaled (8738880612396439/5000000000000000:ℚ) (22633293080529,22660521262224)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7067530658576,7078896063825), powerIntervalFromScaled (219/256:ℚ) (7137743923516,7148895051191)⟩ ![
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (32368682432598,32546005711918), powerIntervalFromScaled (118555193897/68526592000:ℚ) (32496165688752,32674784723068)⟩,⟨powerIntervalFromScaled (1303004497232042121/1000000000000000000:ℚ) (14728605024026,14737001603393), powerIntervalFromScaled (83924381716865191/62500000000000000:ℚ) (15391153078853,15400924776650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (32027164305589,32201028004381), powerIntervalFromScaled (1415857663757/822319104000:ℚ) (32162908449047,32338145198077)⟩,⟨powerIntervalFromScaled (1268852684531142121/1000000000000000000:ℚ) (14167289212907,14174555108794), powerIntervalFromScaled (81820384685671441/62500000000000000:ℚ) (14829947084676,14838551199926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (36426211224284,36645886276455), powerIntervalFromScaled (250535803997/137053184000:ℚ) (36581241509406,36802578468928)⟩,⟨powerIntervalFromScaled (1708757376400642121/1000000000000000000:ℚ) (21897917278584,21923194925077), powerIntervalFromScaled (109723092628490191/62500000000000000:ℚ) (22781090779641,22808715277976)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7137743923516,7148895051191), powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479)⟩ ![
    ⟨⟨powerIntervalFromScaled (118555193897/68526592000:ℚ) (32496165688752,32674784723068), powerIntervalFromScaled (89078808407/51394944000:ℚ) (32623917013663,32803836884879)⟩,⟨powerIntervalFromScaled (1307817546937163649/1000000000000000000:ℚ) (14808265027050,14816824654028), powerIntervalFromScaled (336944360994231049/250000000000000000:ℚ) (15474855497726,15484803951220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1415857663757/822319104000:ℚ) (32162908449047,32338145198077), powerIntervalFromScaled (354660045329/205579776000:ℚ) (32298959726742,32475575333492)⟩,⟨powerIntervalFromScaled (1274491822966663649/1000000000000000000:ℚ) (14259497052997,14266946469697), powerIntervalFromScaled (328737822209556049/250000000000000000:ℚ) (14926584228326,14935387195877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250535803997/137053184000:ℚ) (36581241509406,36802578468928), powerIntervalFromScaled (188272656419/102789888000:ℚ) (36736624019434,36959629761321)⟩,⟨powerIntervalFromScaled (1716325129002563649/1000000000000000000:ℚ) (22039943102925,22065594661043), powerIntervalFromScaled (440839182905281049/250000000000000000:ℚ) (22929076313871,22957099050372)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7208330081577,7219262580479), powerIntervalFromScaled (221/256:ℚ) (7279289404673,7289998903626)⟩ ![
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (32623917013663,32803836884879), powerIntervalFromScaled (4199586889/2418585600:ℚ) (32751936480722,32933162277118)⟩,⟨powerIntervalFromScaled (656307907501649803/500000000000000000:ℚ) (14887815597597,14896538678937), powerIntervalFromScaled (1352750052742443287/1000000000000000000:ℚ) (15558453624638,15568579280144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (32298959726742,32475575333492), powerIntervalFromScaled (11371381591/6578552832:ℚ) (32435318229140,32613318508946)⟩,⟨powerIntervalFromScaled (640060043155599803/500000000000000000:ℚ) (14351715599479,14359349437830), powerIntervalFromScaled (1320765675925243287/1000000000000000000:ℚ) (15023240933938,15032243717106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (36736624019434,36959629761321), powerIntervalFromScaled (44386696433/24185856000:ℚ) (36892358858543,37117040266923)⟩,⟨powerIntervalFromScaled (861943257790199803/500000000000000000:ℚ) (22182139307342,22208166578731), powerIntervalFromScaled (1771137851722943287/1000000000000000000:ℚ) (23077247877920,23105670765469)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7279289404673,7289998903626), powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600)⟩ ![
    ⟨⟨powerIntervalFromScaled (4199586889/2418585600:ℚ) (32751936480722,32933162277118), powerIntervalFromScaled (59602422917/34263296000:ℚ) (32880224163205,33062760979432)⟩,⟨powerIntervalFromScaled (3293498201170349/2500000000000000:ℚ) (14967254875483,14976141808135), powerIntervalFromScaled (1357707911067630463/1000000000000000000:ℚ) (15641945528679,15652248822336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11371381591/6578552832:ℚ) (32435318229140,32613318508946), powerIntervalFromScaled (712102608217/411159552000:ℚ) (32571984046553,32751374822599)⟩,⟨powerIntervalFromScaled (3214343638274849/2500000000000000:ℚ) (14443943000223,14451762151994), powerIntervalFromScaled (1326569295384330463/1000000000000000000:ℚ) (15119915291350,15129118844103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44386696433/24185856000:ℚ) (36892358858543,37117040266923), powerIntervalFromScaled (126009508841/68526592000:ℚ) (37048446130732,37274810098835)⟩,⟨powerIntervalFromScaled (4328603795625599/2500000000000000:ℚ) (22324504140390,22350908918228), powerIntervalFromScaled (1778912823007930463/1000000000000000000:ℚ) (23225603674173,23254428617017)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7350622163681,7361104271600), powerIntervalFromScaled (223/256:ℚ) (7422328628449,7432578934404)⟩ ![
    ⟨⟨powerIntervalFromScaled (59602422917/34263296000:ℚ) (32880224163205,33062760979432), powerIntervalFromScaled (358264189439/205579776000:ℚ) (33008780134276,33192633071343)⟩,⟨powerIntervalFromScaled (330541980616673831/250000000000000000:ℚ) (15046581010001,15055632181142), powerIntervalFromScaled (1362650996358157311/1000000000000000000:ℚ) (15725329288434,15735810646231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (32571984046553,32751374822599), powerIntervalFromScaled (1426987733993/822319104000:ℚ) (32708957269145,32889744372446)⟩,⟨powerIntervalFromScaled (322835977700373831/250000000000000000:ℚ) (14536177412308,14544182760216), powerIntervalFromScaled (1332362126468457311/1000000000000000000:ℚ) (15216605399594,15226010666571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (37048446130732,37274810098835), powerIntervalFromScaled (757540266731/411159552000:ℚ) (37204885939828,37432939369974)⟩,⟨powerIntervalFromScaled (434747529804848831/250000000000000000:ℚ) (22467035858262,22493819927270), powerIntervalFromScaled (1786681626221257311/1000000000000000000:ℚ) (23374141912635,23403370806394)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7422328628449,7432578934404), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (358264189439/205579776000:ℚ) (33008780134276,33192633071343), powerIntervalFromScaled (11216057543/6424368000:ℚ) (33137604466986,33322778632256)⟩,⟨powerIntervalFromScaled (265384344046117127/200000000000000000:ℚ) (15125792159851,15135007946913), powerIntervalFromScaled (1367579286124034719/1000000000000000000:ℚ) (15808602991926,15819262829732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1426987733993/822319104000:ℚ) (32708957269145,32889744372446), powerIntervalFromScaled (44680320361/25697472000:ℚ) (32846237986928,33028427256326)⟩,⟨powerIntervalFromScaled (259387886743497127/200000000000000000:ℚ) (14628417001946,14636609419676), powerIntervalFromScaled (1338144148531034719/1000000000000000000:ℚ) (15313309366831,15322917283350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (757540266731/411159552000:ℚ) (37204885939828,37432939369974), powerIntervalFromScaled (23719483763/12848736000:ℚ) (37361678389484,37591428193069)⟩,⟨powerIntervalFromScaled (349306460157157127/200000000000000000:ℚ) (22609732724720,22636897861168), powerIntervalFromScaled (1794444242205334719/1000000000000000000:ℚ) (23522860810855,23552495542530)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (225/256:ℚ) (7566863749576,7576637139745)⟩ ![
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (33137604466986,33322778632256), powerIntervalFromScaled (119854497771/68526592000:ℚ) (33266697234273,33453197741452)⟩,⟨powerIntervalFromScaled (266332130617339219/200000000000000000:ℚ) (15204886493069,15214267263770), powerIntervalFromScaled (1372492757977672417/1000000000000000000:ℚ) (15891764736535,15902603460125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (32846237986928,33028427256326), powerIntervalFromScaled (1432552769111/822319104000:ℚ) (32983826289768,33167423571913)⟩,⟨powerIntervalFromScaled (260504801016179219/200000000000000000:ℚ) (14720659944385,14729040296604), powerIntervalFromScaled (1343915341023772417/1000000000000000000:ℚ) (15410025310238,15419836802323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (37361678389484,37591428193069), powerIntervalFromScaled (253502231367/137053184000:ℚ) (37518823583182,37750276680663)⟩,⟨powerIntervalFromScaled (350813609067299219/200000000000000000:ℚ) (22752593011012,22780140982728), powerIntervalFromScaled (1802200651898772417/1000000000000000000:ℚ) (23671758593848,23701801041828)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7566863749576,7576637139745), powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543)⟩ ![
    ⟨⟨powerIntervalFromScaled (119854497771/68526592000:ℚ) (33266697234273,33453197741452), powerIntervalFromScaled (1440852581/822319104:ℚ) (33396058508963,33583890478093)⟩,⟨powerIntervalFromScaled (1336384700456953433/1000000000000000000:ℚ) (15283862186972,15293408299339), powerIntervalFromScaled (172173923704170507/125000000000000000:ℚ) (15974812628940,15985830634024)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1432552769111/822319104000:ℚ) (32983826289768,33167423571913), powerIntervalFromScaled (143533528667/82231910400:ℚ) (33121722267379,33306733416726)⟩,⟨powerIntervalFromScaled (1308097606006453433/1000000000000000000:ℚ) (14812904423841,14821473566218), powerIntervalFromScaled (168709460437083007/125000000000000000:ℚ) (15506751355950,15516767340340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253502231367/137053184000:ℚ) (37518823583182,37750276680663), powerIntervalFromScaled (380994953893/205579776000:ℚ) (37676321624229,37909484945117)⟩,⟨powerIntervalFromScaled (1761597335347853433/1000000000000000000:ℚ) (22895614995816,22923547562199), powerIntervalFromScaled (226243854541970507/125000000000000000:ℚ) (23820833494034,23851285528104)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7639692940572,7649221177543), powerIntervalFromScaled (227/256:ℚ) (7712896906617,7722175500708)⟩ ![
    ⟨⟨powerIntervalFromScaled (1440852581/822319104:ℚ) (33396058508963,33583890478093), powerIntervalFromScaled (360862797187/205579776000:ℚ) (33525688363770,33714856921221)⟩,⟨powerIntervalFromScaled (335273460464239887/250000000000000000:ℚ) (15362717428080,15372429230484), powerIntervalFromScaled (345568789726684033/250000000000000000:ℚ) (16057744785063,16068942457311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (33121722267379,33306733416726), powerIntervalFromScaled (1438117804229/822319104000:ℚ) (33259926009331,33446356888123)⟩,⟨powerIntervalFromScaled (328415054424639887/250000000000000000:ℚ) (14905148633402,14913907412622), powerIntervalFromScaled (338856288899234033/250000000000000000:ℚ) (15603485638970,15613707023136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (37676321624229,37909484945117), powerIntervalFromScaled (763473121471/411159552000:ℚ) (37834172615766,38069053098606)⟩,⟨powerIntervalFromScaled (442280038345889887/250000000000000000:ℚ) (23038796965153,23067115877178), powerIntervalFromScaled (454423694161309033/250000000000000000:ℚ) (23970083751167,24000947232515)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7712896906617,7722175500708), powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545)⟩ ![
    ⟨⟨powerIntervalFromScaled (360862797187/205579776000:ℚ) (33525688363770,33714856921221), powerIntervalFromScaled (30126037427/17131648000:ℚ) (33655586871296,33846097149757)⟩,⟨powerIntervalFromScaled (269157611379062979/200000000000000000:ℚ) (15441450412062,15451328243242), powerIntervalFromScaled (1387144043713407527/1000000000000000000:ℚ) (16140559329992,16151937045065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1438117804229/822319104000:ℚ) (33259926009331,33446356888123), powerIntervalFromScaled (360225080447/205579776000:ℚ) (33398437605043,33586294083302)⟩,⟨powerIntervalFromScaled (263842364290282979/200000000000000000:ℚ) (14997390774956,15006340028742), powerIntervalFromScaled (1361163737067907527/1000000000000000000:ℚ) (15700226303087,15710653985250)⟩⟩,
    ⟨⟨powerIntervalFromScaled (763473121471/411159552000:ℚ) (37834172615766,38069053098606), powerIntervalFromScaled (63746361263/34263296000:ℚ) (37992376660758,38228981253122)⟩,⟨powerIntervalFromScaled (355327296418982979/200000000000000000:ℚ) (23182137212338,23210844212565), powerIntervalFromScaled (1825432454049907527/1000000000000000000:ℚ) (24119507612266,24150784393494)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7786475912549,7795500354545), powerIntervalFromScaled (229/256:ℚ) (7860430222225,7869195983442)⟩ ![
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (33655586871296,33846097149757), powerIntervalFromScaled (362162101061/205579776000:ℚ) (33785754104035,33977611242505)⟩,⟨powerIntervalFromScaled (675233662636414551/500000000000000000:ℚ) (15520059343666,15530103532760), powerIntervalFromScaled (1391998022068261819/1000000000000000000:ℚ) (16223254397929,16234812521506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (33398437605043,33586294083302), powerIntervalFromScaled (1443682839347/822319104000:ℚ) (33537257143790,33726545099305)⟩,⟨powerIntervalFromScaled (662376199323764551/500000000000000000:ℚ) (15089629059104,15098769616231), powerIntervalFromScaled (1366891407748261819/1000000000000000000:ℚ) (15796971500798,15807606369947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (37992376660758,38228981253122), powerIntervalFromScaled (766439548841/411159552000:ℚ) (38150933862005,38389269520475)⟩,⟨powerIntervalFromScaled (892073152109514551/500000000000000000:ℚ) (23325634037888,23354730860475), powerIntervalFromScaled (1833163849865261819/1000000000000000000:ℚ) (24269103331545,24300795256672)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7860430222225,7869195983442), powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876)⟩ ![
    ⟨⟨powerIntervalFromScaled (362162101061/205579776000:ℚ) (33785754104035,33977611242505), powerIntervalFromScaled (181405876499/102789888000:ℚ) (33916190134367,34109399278147)⟩,⟨powerIntervalFromScaled (338782906695561089/250000000000000000:ℚ) (15598542436672,15608753303246), powerIntervalFromScaled (55873482883384359/40000000000000000:ℚ) (16305828132125,16317567019928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1443682839347/822319104000:ℚ) (33537257143790,33726545099305), powerIntervalFromScaled (723232678453/411159552000:ℚ) (33676384714697,33867110033018)⟩,⟨powerIntervalFromScaled (332570482689436089/250000000000000000:ℚ) (15181861705096,15191194385410), powerIntervalFromScaled (54904325902868359/40000000000000000:ℚ) (15893719393242,15904562329148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (766439548841/411159552000:ℚ) (38150933862005,38389269520475), powerIntervalFromScaled (383961381263/205579776000:ℚ) (38309844322134,38549918012294)⟩,⟨powerIntervalFromScaled (447912400644811089/250000000000000000:ℚ) (23469285749486,23498774120195), powerIntervalFromScaled (73635557819972359/40000000000000000:ℚ) (24418869170356,24450978074830)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7934760098533,7943262630876), powerIntervalFromScaled (231/256:ℚ) (8009465803398,8017700539424)⟩ ![
    ⟨⟨powerIntervalFromScaled (181405876499/102789888000:ℚ) (33916190134367,34109399278147), powerIntervalFromScaled (24230760329/13705318400:ℚ) (34046895034563,34241461335250)⟩,⟨powerIntervalFromScaled (21246577207912421/15625000000000000:ℚ) (15676897913812,15687275767886), powerIntervalFromScaled (1401661171973532123/1000000000000000000:ℚ) (16388278684825,16400198682651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (33676384714697,33867110033018), powerIntervalFromScaled (289849574893/164463820800:ℚ) (33815820406747,34007988981167)⟩,⟨powerIntervalFromScaled (10435940619839023/7812500000000000:ℚ) (15274086940734,15283612555170), powerIntervalFromScaled (1378313936565232123/1000000000000000000:ℚ) (15990468150109,16001520023342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (38309844322134,38549918012294), powerIntervalFromScaled (256468658737/137053184000:ℚ) (38469108143606,38710926840024)⟩,⟨powerIntervalFromScaled (56223323752596717/31250000000000000:ℚ) (23613090661884,23642972298090), powerIntervalFromScaled (1848607722450932123/1000000000000000000:ℚ) (24568803397114,24601331107819)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (8009465803398,8017700539424), powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766)⟩ ![
    ⟨⟨powerIntervalFromScaled (24230760329/13705318400:ℚ) (34046895034563,34241461335250), powerIntervalFromScaled (45513882109/25697472000:ℚ) (34177868876784,34373797492261)⟩,⟨powerIntervalFromScaled (682207624409184473/500000000000000000:ℚ) (15755124006724,15765669148803), powerIntervalFromScaled (703235150021355469/500000000000000000:ℚ) (16470604217200,16482705660948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289849574893/164463820800:ℚ) (33815820406747,34007988981167), powerIntervalFromScaled (10676694059/6046464000:ℚ) (33955564308775,34149182040325)⟩,⟨powerIntervalFromScaled (670653893018384473/500000000000000000:ℚ) (15366303002319,15376022352918), powerIntervalFromScaled (692004377424555469/500000000000000000:ℚ) (16087215949577,16098477621523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (256468658737/137053184000:ℚ) (38469108143606,38710926840024), powerIntervalFromScaled (96361148737/51394944000:ℚ) (38628725428711,38872296114932)⟩,⟨powerIntervalFromScaled (903318279861334473/500000000000000000:ℚ) (23757047096866,23787323707568), powerIntervalFromScaled (928160081154905469/500000000000000000:ℚ) (24718904287241,24751852622504)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8084547597792,8092509950766), powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130)⟩ ![
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (34177868876784,34373797492261), powerIntervalFromScaled (60901726791/34263296000:ℚ) (34440623675398,34639292419206)⟩,⟨powerIntervalFromScaled (136051447751210403/100000000000000000:ℚ) (15689271633960,15699675911212), powerIntervalFromScaled (44517277933287311/31250000000000000:ℚ) (16781318097003,16794109799616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (33955564308775,34149182040325), powerIntervalFromScaled (728797713571/411159552000:ℚ) (34235977097385,34432510877173)⟩,⟨powerIntervalFromScaled (133828402071120403/100000000000000000:ℚ) (15315651121208,15325263956222), powerIntervalFromScaled (21935542807217093/15625000000000000:ℚ) (16426155645704,16438159048972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (38628725428711,38872296114932), powerIntervalFromScaled (128975936211/68526592000:ℚ) (38949020798154,39196116450443)⟩,⟨powerIntervalFromScaled (180560013270480403/100000000000000000:ℚ) (23737111188024,23767333023424), powerIntervalFromScaled (7344669128862867/3906250000000000:ℚ) (25186179514237,25220445861634)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8235840494316,8243244244130), powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790)⟩ ![
    ⟨⟨powerIntervalFromScaled (60901726791/34263296000:ℚ) (34440623675398,34639292419206), powerIntervalFromScaled (18335483231/10278988800:ℚ) (34704455105313,34905884684213)⟩,⟨powerIntervalFromScaled (136962390128811849/100000000000000000:ℚ) (15843191841829,15853926004090), powerIntervalFromScaled (358537742929444749/250000000000000000:ℚ) (16946987034984,16960150254376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (34235977097385,34432510877173), powerIntervalFromScaled (73158023113/41115955200:ℚ) (34517623788325,34717097313032)⟩,⟨powerIntervalFromScaled (134915924348681849/100000000000000000:ℚ) (15498071627458,15508069225266), powerIntervalFromScaled (353818058649919749/250000000000000000:ℚ) (16621618636211,16634054492361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (38949020798154,39196116450443), powerIntervalFromScaled (194205511159/102789888000:ℚ) (39270731245458,39521379905366)⟩,⟨powerIntervalFromScaled (182046361356371849/100000000000000000:ℚ) (24023519557590,24054530682575), powerIntervalFromScaled (473925123458269749/250000000000000000:ℚ) (25489822855557,25524952544017)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8388640857058,8395467426790), powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700)⟩ ![
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (34704455105313,34905884684213), powerIntervalFromScaled (10823793191/6046464000:ℚ) (34969363739897,35173574910649)⟩,⟨powerIntervalFromScaled (13786728731557617/10000000000000000:ℚ) (15996560576265,16007625635573), powerIntervalFromScaled (721844425127663199/500000000000000000:ℚ) (17112126177102,17125662102937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (34517623788325,34717097313032), powerIntervalFromScaled (734362748689/411159552000:ℚ) (34800505087101,35002942114908)⟩,⟨powerIntervalFromScaled (13599897414569617/10000000000000000:ℚ) (15680419763008,15690805136268), powerIntervalFromScaled (713312785340613199/500000000000000000:ℚ) (16817050203380,16829921832885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (39270731245458,39521379905366), powerIntervalFromScaled (22934955059/12092928000:ℚ) (39593857582967,39848087363389)⟩,⟨powerIntervalFromScaled (18353004871702617/10000000000000000:ℚ) (24310496981061,24342304018692), powerIntervalFromScaled (955570047764663199/500000000000000000:ℚ) (25794109813720,25830110029442)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8542950740170,8549181400700), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (10823793191/6046464000:ℚ) (34969363739897,35173574910649), powerIntervalFromScaled (7693922341/4282912000:ℚ) (35235350150794,35442363720028)⟩,⟨powerIntervalFromScaled (1387661237509792653/1000000000000000000:ℚ) (16149364163258,16160761057384), powerIntervalFromScaled (145316635998456927/100000000000000000:ℚ) (17276721175461,17290630919104)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (34800505087101,35002942114908), powerIntervalFromScaled (92143158281/51394944000:ℚ) (35084621696940,35290046047359)⟩,⟨powerIntervalFromScaled (1370775372230192653/1000000000000000000:ℚ) (15862681856529,15873457947978), powerIntervalFromScaled (143793459271766927/100000000000000000:ℚ) (17012436123501,17025746773794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (39593857582967,39848087363389), powerIntervalFromScaled (16307393737/8565824000:ℚ) (39918400620391,40176239705368)⟩,⟨powerIntervalFromScaled (1850110621816792653/1000000000000000000:ℚ) (24598030393508,24630639900547), powerIntervalFromScaled (192655395851856927/100000000000000000:ℚ) (26099026882523,26135904743372)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042)⟩ ![
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (35235350150794,35442363720028), powerIntervalFromScaled (185303788121/102789888000:ℚ) (35502414907934,35712251732024)⟩,⟨powerIntervalFromScaled (698294420044092851/500000000000000000:ℚ) (16301589064616,16313318657523), powerIntervalFromScaled (1462583332871623361/1000000000000000000:ℚ) (17440757818316,17455042413280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (35084621696940,35290046047359), powerIntervalFromScaled (739927783807/411159552000:ℚ) (35369974318811,35578409872516)⟩,⟨powerIntervalFromScaled (690757997351392851/500000000000000000:ℚ) (16044844364186,16056014046927), powerIntervalFromScaled (1449199146920823361/1000000000000000000:ℚ) (17207762300153,17221515145894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (39918400620391,40176239705368), powerIntervalFromScaled (392860663373/205579776000:ℚ) (40244361164829,40505837809351)⟩,⟨powerIntervalFromScaled (932446943523942851/500000000000000000:ℚ) (24886106835036,24919525302099), powerIntervalFromScaled (1941941940604323361/1000000000000000000:ℚ) (26404560660628,26442323216271)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8856107211475,8861089262042), powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965)⟩ ![
    ⟨⟨powerIntervalFromScaled (185303788121/102789888000:ℚ) (35502414907934,35712251732024), powerIntervalFromScaled (92976720029/51394944000:ℚ) (35770558579548,35983239564480)⟩,⟨powerIntervalFromScaled (281091105590002583/200000000000000000:ℚ) (16453221876286,16465284958606), powerIntervalFromScaled (58877584092687029/40000000000000000:ℚ) (17604222028406,17618882430811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (35369974318811,35578409872516), powerIntervalFromScaled (371355150683/205579776000:ℚ) (35656563651433,35868034350095)⟩,⟨powerIntervalFromScaled (278442293807542583/200000000000000000:ℚ) (16226893867556,16238459945349), powerIntervalFromScaled (58416763235147029/40000000000000000:ℚ) (17403014762128,17417212905479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (40244361164829,40505837809351), powerIntervalFromScaled (197171938529/102789888000:ℚ) (40571740020782,40836882550595)⟩,⟨powerIntervalFromScaled (375930030727902583/200000000000000000:ℚ) (25174713448983,25208947300688), powerIntervalFromScaled (78292156037147029/40000000000000000:ℚ) (26710697849771,26749352081809)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9014957836007,9019286885965), powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528)⟩ ![
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (35770558579548,35983239564480), powerIntervalFromScaled (12440206133/6852659200:ℚ) (36039781732172,36255327833425)⟩,⟨powerIntervalFromScaled (11048915230109781/7812500000000000:ℚ) (16604249326745,16616646616241), powerIntervalFromScaled (1481235003133826617/1000000000000000000:ℚ) (17767099861370,17782136950399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (35656563651433,35868034350095), powerIntervalFromScaled (29819712757/16446382080:ℚ) (35944390391298,36158920237417)⟩,⟨powerIntervalFromScaled (43839426770079749/31250000000000000:ℚ) (16408817071582,16420782279131), powerIntervalFromScaled (1471594243533026617/1000000000000000000:ℚ) (17598179661454,17612826132354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (40571740020782,40836882550595), powerIntervalFromScaled (131942363581/68526592000:ℚ) (40900537990174,41169374801584)⟩,⟨powerIntervalFromScaled (29599676462147687/15625000000000000:ℚ) (25463837480145,25498893075265), powerIntervalFromScaled (1972639699949726617/1000000000000000000:ℚ) (27017425253025,27056978075124)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9175326054019,9178982774528), powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493)⟩ ![
    ⟨⟨powerIntervalFromScaled (12440206133/6852659200:ℚ) (36039781732172,36255327833425), powerIntervalFromScaled (46813185983/25697472000:ℚ) (36310084930667,36528517153082)⟩,⟨powerIntervalFromScaled (1423005554236857883/1000000000000000000:ℚ) (16754658275403,16767390417441), powerIntervalFromScaled (1490469371522531389/1000000000000000000:ℚ) (17929377504180,17944792082537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29819712757/16446382080:ℚ) (35944390391298,36158920237417), powerIntervalFromScaled (187068834121/102789888000:ℚ) (36233455232684,36451068289424)⟩,⟨powerIntervalFromScaled (1413466420149457883/1000000000000000000:ℚ) (16590600802617,16602967805860), powerIntervalFromScaled (1482724485156731389/1000000000000000000:ℚ) (17793243271455,17808341027893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (40900537990174,41169374801584), powerIntervalFromScaled (99327576107/51394944000:ℚ) (41230755872368,41503315432053)⟩,⟨powerIntervalFromScaled (1909081180037057883/1000000000000000000:ℚ) (25753466273067,25789349904681), powerIntervalFromScaled (1987949199419631389/1000000000000000000:ℚ) (27324729773117,27365188031144)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9337213848998,9340178763493), powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977)⟩ ![
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (36310084930667,36528517153082), powerIntervalFromScaled (187902395869/102789888000:ℚ) (36581468738220,36802808135879)⟩,⟨powerIntervalFromScaled (1431688593193449687/1000000000000000000:ℚ) (16904435711097,16917503279119), powerIntervalFromScaled (749821272525122269/500000000000000000:ℚ) (18091041273631,18106834068000)⟩⟩,
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (36233455232684,36451068289424), powerIntervalFromScaled (751057854043/411159552000:ℚ) (36523758867668,36744479258693)⟩,⟨powerIntervalFromScaled (1424025623395149687/1000000000000000000:ℚ) (16772232006519,16785003402920), powerIntervalFromScaled (746904828665822269/500000000000000000:ℚ) (17988191984876,18003743913170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (41230755872368,41503315432053), powerIntervalFromScaled (398793518113/205579776000:ℚ) (41562394464187,41838705308999)⟩,⟨powerIntervalFromScaled (1923755687363549687/1000000000000000000:ℚ) (26043587270381,26080305166030), powerIntervalFromScaled (1001616131181122269/500000000000000000:ℚ) (27632598410777,27673968882935)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9500623190932,9502876675977), powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644)⟩ ![
    ⟨⟨powerIntervalFromScaled (187902395869/102789888000:ℚ) (36581468738220,36802808135879), powerIntervalFromScaled (31425341301/17131648000:ℚ) (36853933716363,37078201392464)⟩,⟨powerIntervalFromScaled (360077529613939691/250000000000000000:ℚ) (17053568750583,17066972246577), powerIntervalFromScaled (377188590657047323/250000000000000000:ℚ) (18252077614877,18268249276382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (751057854043/411159552000:ℚ) (36523758867668,36744479258693), powerIntervalFromScaled (376920185801/205579776000:ℚ) (36815301986143,37039153895454)⟩,⟨powerIntervalFromScaled (358634782850139691/250000000000000000:ℚ) (16953697746793,16966876065632), powerIntervalFromScaled (376212403231797323/250000000000000000:ℚ) (18183012312062,18199021227136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (41562394464187,41838705308999), powerIntervalFromScaled (66712788633/34263296000:ℚ) (41895454559929,42175545296710)⟩,⟨powerIntervalFromScaled (484600672763114691/250000000000000000:ℚ) (26334188011190,26371746333026), powerIntervalFromScaled (504622188263197323/250000000000000000:ℚ) (27941018263152,27983307660118)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9665556036509,9667078322644), powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885)⟩ ![
    ⟨⟨powerIntervalFromScaled (31425341301/17131648000:ℚ) (36853933716363,37078201392464), powerIntervalFromScaled (189201699743/102789888000:ℚ) (37127480424980,37354697531713)⟩,⟨powerIntervalFromScaled (289773996674846087/200000000000000000:ℚ) (17202044637114,17215784492086), powerIntervalFromScaled (1517804664490216579/1000000000000000000:ℚ) (18412473099995,18429024204664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (36815301986143,37039153895454), powerIntervalFromScaled (756622889161/411159552000:ℚ) (37108085275836,37335092947609)⟩,⟨powerIntervalFromScaled (289001362070446087/200000000000000000:ℚ) (17134985202799,17148572905467), powerIntervalFromScaled (1515844206079816579/1000000000000000000:ℚ) (18377690879202,18394159524865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (41895454559929,42175545296710), powerIntervalFromScaled (401759945483/205579776000:ℚ) (42229936951385,42513836256773)⟩,⟨powerIntervalFromScaled (390604413546166087/200000000000000000:ℚ) (26625256129496,26663660974438), powerIntervalFromScaled (2033718536996216579/1000000000000000000:ℚ) (28249976522243,28293191487299)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9832014329308,9832785501885), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (189201699743/102789888000:ℚ) (37127480424980,37354697531713), powerIntervalFromScaled (296642737/160609200:ℚ) (37402109422315,37632297160741)⟩,⟨powerIntervalFromScaled (728684021248887231/500000000000000000:ℚ) (17349850739016,17363927313470), powerIntervalFromScaled (381698323043091537/250000000000000000:ℚ) (18572214426611,18589145475838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (756622889161/411159552000:ℚ) (37108085275836,37335092947609), powerIntervalFromScaled (296642737/160609200:ℚ) (37402109422315,37632297160741)⟩,⟨powerIntervalFromScaled (727714263791687231/500000000000000000:ℚ) (17316081668016,17330081148306), powerIntervalFromScaled (381698323043091537/250000000000000000:ℚ) (18572214426611,18589145475838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (42229936951385,42513836256773), powerIntervalFromScaled (3150337181/1606092000:ℚ) (42565842427854,42853579048101)⟩,⟨powerIntervalFromScaled (983806847569137231/500000000000000000:ℚ) (26916779352662,26956036752547), powerIntervalFromScaled (512230370227091537/250000000000000000:ℚ) (28559460473415,28603607582591)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T5Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T5Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T5Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T5Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T5Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T5Pack4Fast.wy smallRowParametersB5T5Pack4Fast.wz smallRowParametersB5T5Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5462652273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4525716273129/8000000000000:ℚ)):ℝ)*|v|^p+(((149181/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6199785273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3319873273129/8000000000000:ℚ)):ℝ)*|v|^p+(((26593/125000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB5T4Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB5T5Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
