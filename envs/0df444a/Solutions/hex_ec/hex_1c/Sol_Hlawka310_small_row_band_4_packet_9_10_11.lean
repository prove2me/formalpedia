-- Prove2me | solution 1 for Hlawka310.small_row_band_4_packet_9_10_11
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T13:39:40.453661+00:00
-- url     : https://prove2.me/submissions/90c47c5d-7fb5-42a1-b485-e913e604e1b0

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

def smallRowParametersB4T9Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(157/50:ℚ), (63/20:ℚ)⟩ : RatInterval),⟨![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)],![(927505853/1070728000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(6254448273129/8000000000000:ℚ),(5470040273129/8000000000000:ℚ),(-63691/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (409375663/1284873600:ℚ) (855091268694,864927799153)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (441643947346759753/500000000000000000:ℚ) (8335207722669,8337456305353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/1606092000:ℚ) (1428424154454,1441411830537)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (436803608227359753/500000000000000000:ℚ) (8201511202637,8203920216204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (371798021/1070728000:ℚ) (1028845150948,1039785449921)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (441643947346759753/500000000000000000:ℚ) (8335207722669,8337456305353)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB4T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (409375663/1284873600:ℚ) (855091268694,864927799153), powerIntervalFromScaled (19157544079/51394944000:ℚ) (1198262003057,1210145509710)⟩,⟨powerIntervalFromScaled (375412689981986957/500000000000000000:ℚ) (6567189871308,6571281646544), powerIntervalFromScaled (851506401071836511/1000000000000000000:ℚ) (7898878769160,7901638936220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1428424154454,1441411830537), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1840073236737,1854618041758)⟩,⟨powerIntervalFromScaled (343189063379586957/500000000000000000:ℚ) (5756933443373,5761644100688), powerIntervalFromScaled (794173112495836511/1000000000000000000:ℚ) (7130936543961,7134509165490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1028845150948,1039785449921), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1431952825499,1444956003360)⟩,⟨powerIntervalFromScaled (363672165299486957/500000000000000000:ℚ) (6268052256069,6272390786951), powerIntervalFromScaled (834131012846436511/1000000000000000000:ℚ) (7663512178416,7666533620108)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (19157544079/51394944000:ℚ) (1198262003057,1210145509710), powerIntervalFromScaled (41097605717/102789888000:ℚ) (1393195862860,1406026528338)⟩,⟨powerIntervalFromScaled (397415038394375717/500000000000000000:ℚ) (7139593654280,7143157775401), powerIntervalFromScaled (845273181118414249/1000000000000000000:ℚ) (7814183049197,7817038446502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1840073236737,1854618041758), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2066899997724,2082111703910)⟩,⟨powerIntervalFromScaled (363610779615775717/500000000000000000:ℚ) (6266499910560,6270839667699), powerIntervalFromScaled (781092057750414249/1000000000000000000:ℚ) (6959260176801,6962998130054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1431952825499,1444956003360), powerIntervalFromScaled (437175413/1007744000:ℚ) (1660377509256,1674301964889)⟩,⟨powerIntervalFromScaled (384001266566825717/500000000000000000:ℚ) (6788812256634,6792708158131), powerIntervalFromScaled (821904098874214249/1000000000000000000:ℚ) (7499251931633,7502449396340)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (41097605717/102789888000:ℚ) (1393195862860,1406026528338), powerIntervalFromScaled (10970030819/25697472000:ℚ) (1603919284966,1617630529542)⟩,⟨powerIntervalFromScaled (100233139720924689/125000000000000000:ℚ) (7232506870613,7235978786159), powerIntervalFromScaled (212871267178761227/250000000000000000:ℚ) (7898588413897,7901348909730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2066899997724,2082111703910), powerIntervalFromScaled (649651937/1284873600:ℚ) (2307882602924,2323675666526)⟩,⟨powerIntervalFromScaled (91407575508624689/125000000000000000:ℚ) (6317634585324,6321933650645), powerIntervalFromScaled (196028663807161227/250000000000000000:ℚ) (6998810428977,7002510843684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1660377509256,1674301964889), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1906968989157,1921723361100)⟩,⟨powerIntervalFromScaled (96431979326449689/125000000000000000:ℚ) (6833649321240,6837504281224), powerIntervalFromScaled (206191726018861227/250000000000000000:ℚ) (7537610072003,7540766903921)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB4T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (10970030819/25697472000:ℚ) (1603919284966,1617630529542), powerIntervalFromScaled (9332528167/20557977600:ℚ) (1830588289634,1845102471650)⟩,⟨powerIntervalFromScaled (50309074399105591/62500000000000000:ℚ) (7273306262183,7276737129629), powerIntervalFromScaled (10672097916590867/12500000000000000:ℚ) (7929678453388,7932403655947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2307882602924,2323675666526), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2563130428366,2579411371391)⟩,⟨powerIntervalFromScaled (45719643775724341/62500000000000000:ℚ) (6320850819084,6325147304470), powerIntervalFromScaled (9792143769143367/12500000000000000:ℚ) (6989079753700,6992789434884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1906968989157,1921723361100), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2171903724099,2187384006976)⟩,⟨powerIntervalFromScaled (48169814803318091/62500000000000000:ℚ) (6824048997866,6827912760802), powerIntervalFromScaled (10293285786352117/12500000000000000:ℚ) (7520129762895,7523305147620)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (9332528167/20557977600:ℚ) (1830588289634,1845102471650), powerIntervalFromScaled (24722579197/51394944000:ℚ) (2073350692663,2088579602906)⟩,⟨powerIntervalFromScaled (804082983587411193/1000000000000000000:ℚ) (7261877895680,7265320295387), powerIntervalFromScaled (852136379935900251/1000000000000000000:ℚ) (7907454960085,7910205409080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2563130428366,2579411371391), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2832748292897,2849415985000)⟩,⟨powerIntervalFromScaled (727999345378011193/1000000000000000000:ℚ) (6276336461885,6280668439138), powerIntervalFromScaled (778882166062700251/1000000000000000000:ℚ) (6930389272258,6934154417989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2171903724099,2187384006976), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2455349042169,2471439143794)⟩,⟨powerIntervalFromScaled (765797029498611193/1000000000000000000:ℚ) (6760225613863,6764147389731), powerIntervalFromScaled (818004836489400251/1000000000000000000:ℚ) (7447106884631,7450359120724)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (24722579197/51394944000:ℚ) (2073350692663,2088579602906), powerIntervalFromScaled (52227675953/102789888000:ℚ) (2332346990491,2348192297486)⟩,⟨powerIntervalFromScaled (199823461001775363/250000000000000000:ℚ) (7198503181183,7202009047573), powerIntervalFromScaled (423304448206812091/500000000000000000:ℚ) (7832307987444,7835143119150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2832748292897,2849415985000), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3116836852353,3133782770264)⟩,⟨powerIntervalFromScaled (180183699182325363/250000000000000000:ℚ) (6184654436670,6189058037124), powerIntervalFromScaled (385334568195112091/500000000000000000:ℚ) (6823426702660,6827291035516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2455349042169,2471439143794), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2757464110796,2774036354744)⟩,⟨powerIntervalFromScaled (189177359570325363/250000000000000000:ℚ) (6642842991941,6646869129495), powerIntervalFromScaled (404204530731512091/500000000000000000:ℚ) (7319276765627,7322660976663)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (52227675953/102789888000:ℚ) (2332346990491,2348192297486), powerIntervalFromScaled (404486717/755808000:ℚ) (2607711106187,2624064759698)⟩,⟨powerIntervalFromScaled (790596054429711359/1000000000000000000:ℚ) (7083858803220,7087477377588), powerIntervalFromScaled (837207244398150551/1000000000000000000:ℚ) (7705017357614,7707993492985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3116836852353,3133782770264), powerIntervalFromScaled (649651937/1070728000:ℚ) (3415492943534,3432601410715)⟩,⟨powerIntervalFromScaled (709742389328011359/1000000000000000000:ℚ) (6046744980068,6051252518699), powerIntervalFromScaled (758758258211950551/1000000000000000000:ℚ) (6669249989107,6673252914620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2757464110796,2774036354744), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3078400756608,3095316338256)⟩,⟨powerIntervalFromScaled (743470896573911359/1000000000000000000:ℚ) (6473020023018,6477191697541), powerIntervalFromScaled (794695532367650551/1000000000000000000:ℚ) (7137820430307,7141386293820)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB4T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB4T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (404486717/755808000:ℚ) (2607711106187,2624064759698), powerIntervalFromScaled (6057522863/10278988800:ℚ) (3208049336150,3225058463821)⟩,⟨powerIntervalFromScaled (373568471988148207/500000000000000000:ℚ) (6519907466620,6524039610673), powerIntervalFromScaled (836076894255197189/1000000000000000000:ℚ) (7689758133290,7692750963910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3415492943534,3432601410715), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4056877750025,4073936768396)⟩,⟨powerIntervalFromScaled (331124556759398207/500000000000000000:ℚ) (5462437980360,5467332900723), powerIntervalFromScaled (755298710520497189/1000000000000000000:ℚ) (6624679696411,6628721709560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3078400756608,3095316338256), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3777313481165,3794456856548)⟩,⟨powerIntervalFromScaled (345098552351798207/500000000000000000:ℚ) (5803993717673,5808672832845), powerIntervalFromScaled (789007929213097189/1000000000000000000:ℚ) (7062989309280,7066628106543)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (6057522863/10278988800:ℚ) (3208049336150,3225058463821), powerIntervalFromScaled (16535065937/25697472000:ℚ) (3875327307189,3892451708994)⟩,⟨powerIntervalFromScaled (353541100381538609/500000000000000000:ℚ) (6013519714380,6018051601928), powerIntervalFromScaled (396993178511110807/500000000000000000:ℚ) (7128476194808,7132051229313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4056877750025,4073936768396), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4757611662764,4774077957238)⟩,⟨powerIntervalFromScaled (309459787969338609/500000000000000000:ℚ) (4946147143119,4951307542807), powerIntervalFromScaled (354551757817360807/500000000000000000:ℚ) (6038760246561,6043273661475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3777313481165,3794456856548), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4553179285493,4569871465870)⟩,⟨powerIntervalFromScaled (319670112537738609/500000000000000000:ℚ) (5187434238603,5192480019578), powerIntervalFromScaled (368529971260360807/500000000000000000:ℚ) (6391285730996,6395525111088)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (16535065937/25697472000:ℚ) (3875327307189,3892451708994), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5414198230170,5429671167653)⟩,⟨powerIntervalFromScaled (571553144568971281/1000000000000000000:ℚ) (4400800424806,4406154250651), powerIntervalFromScaled (370078634640662769/500000000000000000:ℚ) (6430732751438,6434939647054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4757611662764,4774077957238), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (479200633273471281/1000000000000000000:ℚ) (3398023992158,3403461305533), powerIntervalFromScaled (325964416861912769/500000000000000000:ℚ) (5337991135812,5342956927515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4553179285493,4569871465870), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (479200633273471281/1000000000000000000:ℚ) (3398023992158,3403461305533), powerIntervalFromScaled (336186035725462769/500000000000000000:ℚ) (5585389120188,5590209898448)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB4T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB4T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB4T9Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5414198230170,5429671167653), powerIntervalFromScaled (12441309307/12848736000:ℚ) (9330656792860,9333663905058)⟩,⟨powerIntervalFromScaled (971618047471/5000000000000:ℚ) (903776160009,906999877959), powerIntervalFromScaled (322158693312301793/500000000000000000:ℚ) (5246795936632,5251810941614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (649651937/642436800:ℚ) (10241880418326,10243024325292)⟩,⟨powerIntervalFromScaled (258468918677/2500000000000:ℚ) (358046550126,359816842415), powerIntervalFromScaled (275881437831351793/500000000000000000:ℚ) (4179035530324,4184440040736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10872370963368,10876621148523)⟩,⟨powerIntervalFromScaled (400278851477/10000000000000:ℚ) (88973582405,89598091490), powerIntervalFromScaled (275881437831351793/500000000000000000:ℚ) (4179035530324,4184440040736)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (12441309307/12848736000:ℚ) (9330656792860,9333663905058), powerIntervalFromScaled (7611913433/6424368000:ℚ) (14376055510883,14400460338171)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (225237194889513043/500000000000000000:ℚ) (3103371063945,3108754549606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10241880418326,10243024325292), powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (179676013616213043/500000000000000000:ℚ) (2227507684703,2232468098522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10872370963368,10876621148523), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16698392947222,16738448967131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (488906840160350551/1000000000000000000:ℚ) (3499489308915,3504936221606)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB4T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (7611913433/6424368000:ℚ) (14376055510883,14400460338171), powerIntervalFromScaled (33230171291/25697472000:ℚ) (17334617448168,17379236114307)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (178075413942709753/500000000000000000:ℚ) (2198452649914,2203391213209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17956367067406,18005550813366)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (209391148895659753/500000000000000000:ℚ) (2788350352643,2793630267012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16698392947222,16738448967131), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20113404146035,20179190350071)⟩,⟨powerIntervalFromScaled (129697719696388077/1000000000000000000:ℚ) (499361139837,501582910847), powerIntervalFromScaled (318073125730909753/500000000000000000:ℚ) (5149453788637,5154518733661)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (33230171291/25697472000:ℚ) (17334617448168,17379236114307), powerIntervalFromScaled (69242860141/51394944000:ℚ) (18924867469908,18981362918435)⟩,⟨powerIntervalFromScaled (12500182110721327/125000000000000000:ℚ) (340972665087,342683339814), powerIntervalFromScaled (359928705720256177/1000000000000000000:ℚ) (2232754689944,2237718989614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17956367067406,18005550813366), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19466773033455,19527462224838)⟩,⟨powerIntervalFromScaled (20272052351196327/125000000000000000:ℚ) (693143384716,695889249793), powerIntervalFromScaled (414538636360556177/1000000000000000000:ℚ) (2746989992575,2752252513240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20113404146035,20179190350071), powerIntervalFromScaled (37104212519/25697472000:ℚ) (21948266706171,22029039268578)⟩,⟨powerIntervalFromScaled (47235015834058827/125000000000000000:ℚ) (2398037365437,2403114930415), powerIntervalFromScaled (664696340734556177/1000000000000000000:ℚ) (5492081506483,5496958922534)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (69242860141/51394944000:ℚ) (18924867469908,18981362918435), powerIntervalFromScaled (720253777/513949440:ℚ) (20589671373856,20659274515740)⟩,⟨powerIntervalFromScaled (31102252155153547/200000000000000000:ℚ) (651749130208,654390698793), powerIntervalFromScaled (86871741165212027/200000000000000000:ℚ) (2941838801543,2947175420518)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19466773033455,19527462224838), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21042323698690,21115602643838)⟩,⟨powerIntervalFromScaled (41940363426093547/200000000000000000:ℚ) (1010633926278,1014070923657), powerIntervalFromScaled (95998303727172027/200000000000000000:ℚ) (3406256001576,3411694259282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (21948266706171,22029039268578), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23868689684551,23965921495329)⟩,⟨powerIntervalFromScaled (91570236880413547/200000000000000000:ℚ) (3178222624354,3183623562728), powerIntervalFromScaled (153004680756992027/200000000000000000:ℚ) (6750207366625,6754138167924)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB4T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (720253777/513949440:ℚ) (20589671373856,20659274515740), powerIntervalFromScaled (146833272959/102789888000:ℚ) (21450160460996,21526790596352)⟩,⟨powerIntervalFromScaled (266370919603616793/1000000000000000000:ℚ) (1435564475007,1439697905576), powerIntervalFromScaled (8349077193946657/20000000000000000:ℚ) (2775381724405,2780656283424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21042323698690,21115602643838), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21854632629315,21934622395595)⟩,⟨powerIntervalFromScaled (311636152087016793/1000000000000000000:ℚ) (1807318404851,1811904057754), powerIntervalFromScaled (9164740792432657/20000000000000000:ℚ) (3182153467556,3187555249737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23868689684551,23965921495329), powerIntervalFromScaled (78658066093/51394944000:ℚ) (24861134098756,24967161171300)⟩,⟨powerIntervalFromScaled (594272750673116793/1000000000000000000:ℚ) (4659847592593,4665121305685), powerIntervalFromScaled (15229818343842657/20000000000000000:ℚ) (6704522789183,6708494468229)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (146833272959/102789888000:ℚ) (21450160460996,21526790596352), powerIntervalFromScaled (4400464427/3023232000:ℚ) (22329441611728,22413420202346)⟩,⟨powerIntervalFromScaled (147101885046225307/500000000000000000:ℚ) (1660936449399,1665359034096), powerIntervalFromScaled (450385166160558931/1000000000000000000:ℚ) (3102469203772,3107852462971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21854632629315,21934622395595), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22683351654464,22770334414668)⟩,⟨powerIntervalFromScaled (167325493462175307/500000000000000000:ℚ) (2006498736339,2011278269390), powerIntervalFromScaled (486076587392758931/1000000000000000000:ℚ) (3469804705933,3475249266978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (24861134098756,24967161171300), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25875143983080,25990350352895)⟩,⟨powerIntervalFromScaled (317650566934225307/500000000000000000:ℚ) (5139419135752,5144489074890), powerIntervalFromScaled (808078181215458931/1000000000000000000:ℚ) (7314881529856,7318270220222)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (4400464427/3023232000:ℚ) (22329441611728,22413420202346), powerIntervalFromScaled (152398308077/102789888000:ℚ) (23227564282841,23319217234617)⟩,⟨powerIntervalFromScaled (80326551811307193/250000000000000000:ℚ) (1890198819008,1894868906969), powerIntervalFromScaled (482609376195236307/1000000000000000000:ℚ) (3433549432966,3438990611168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22683351654464,22770334414668), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23528520780574,23622782305921)⟩,⟨powerIntervalFromScaled (89174302879707193/250000000000000000:ℚ) (2203403186953,2208345513270), powerIntervalFromScaled (512965883325636307/1000000000000000000:ℚ) (3755050738856,3760502788811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25875143983080,25990350352895), powerIntervalFromScaled (81624493463/51394944000:ℚ) (26910775814884,27035550634872)⟩,⟨powerIntervalFromScaled (168969111095107193/250000000000000000:ℚ) (5628155059127,5632949104902), powerIntervalFromScaled (854242716220736307/1000000000000000000:ℚ) (7936150991552,7938868823809)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (152398308077/102789888000:ℚ) (23227564282841,23319217234617), powerIntervalFromScaled (38795206409/25697472000:ℚ) (24144577146249,24244234748529)⟩,⟨powerIntervalFromScaled (43458668638910593/125000000000000000:ℚ) (2122062556347,2126940935671), powerIntervalFromScaled (257058155064592407/500000000000000000:ℚ) (3767413902339,3772865532887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23528520780574,23622782305921), powerIntervalFromScaled (649651937/428291200:ℚ) (24390179425169,24492009039738)⟩,⟨powerIntervalFromScaled (47220624860573093/125000000000000000:ℚ) (2396965433993,2402042320099), powerIntervalFromScaled (269446869625042407/500000000000000000:ℚ) (4036800758378,4042228657883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (26910775814884,27035550634872), powerIntervalFromScaled (20776926787/12848736000:ℚ) (27968085179560,28102822650427)⟩,⟨powerIntervalFromScaled (89498812789448093/125000000000000000:ℚ) (6125011609934,6129460725992), powerIntervalFromScaled (449987550159492407/500000000000000000:ℚ) (8567278290456,8569240892720)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB4T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (38795206409/25697472000:ℚ) (24144577146249,24244234748529), powerIntervalFromScaled (31592668639/20557977600:ℚ) (25080528115450,25188524982265)⟩,⟨powerIntervalFromScaled (23330291816843429/62500000000000000:ℚ) (2355368795212,2360418785597), powerIntervalFromScaled (272448102514911971/500000000000000000:ℚ) (4102947169614,4108365099675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24390179425169,24492009039738), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25268366435287,25378056971781)⟩,⟨powerIntervalFromScaled (24865306060093429/62500000000000000:ℚ) (2586212234610,2591398244207), powerIntervalFromScaled (281924701990711971/500000000000000000:ℚ) (4314040445873,4319416118958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (27968085179560,28102822650427), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29047126800453,29192226103269)⟩,⟨powerIntervalFromScaled (47227217025037179/62500000000000000:ℚ) (6629014108294,6633052339646), powerIntervalFromScaled (472633158565111971/500000000000000000:ℚ) (9207270529076,9208397014263)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (31592668639/20557977600:ℚ) (25080528115450,25188524982265), powerIntervalFromScaled (318709203949/205579776000:ℚ) (25555620161517,25667913476702)⟩,⟨powerIntervalFromScaled (216421946688732757/500000000000000000:ℚ) (2926797312148,2932128908960), powerIntervalFromScaled (526517093032607253/1000000000000000000:ℚ) (3901497997206,3906941259865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25268366435287,25378056971781), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25713670065464,25827401959845)⟩,⟨powerIntervalFromScaled (225813862680582757/500000000000000000:ℚ) (3115036333078,3120422712998), powerIntervalFromScaled (542465941346907253/1000000000000000000:ℚ) (4076124731380,4081546895881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29047126800453,29192226103269), powerIntervalFromScaled (10039120903/6046464000:ℚ) (29594814079329,29745245529458)⟩,⟨powerIntervalFromScaled (414751880938882757/500000000000000000:ℚ) (7601214954494,7604303773889), powerIntervalFromScaled (934250298308207253/1000000000000000000:ℚ) (9050259319103,9051597205864)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (318709203949/205579776000:ℚ) (25555620161517,25667913476702), powerIntervalFromScaled (80372930377/51394944000:ℚ) (26035464370633,26152139383737)⟩,⟨powerIntervalFromScaled (222826587335548461/500000000000000000:ℚ) (3054758720912,3060129443117), powerIntervalFromScaled (540775472122356797/1000000000000000000:ℚ) (4057500359617,4062925310666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25713670065464,25827401959845), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26163120105046,26280967861816)⟩,⟨powerIntervalFromScaled (230729082532898461/500000000000000000:ℚ) (3215028504411,3220437062817), powerIntervalFromScaled (553658319930256797/1000000000000000000:ℚ) (4200116894291,4205517322015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (29594814079329,29745245529458), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30147954567263,30303819798096)⟩,⟨powerIntervalFromScaled (424786283226148461/500000000000000000:ℚ) (7872571114329,7875361005755), powerIntervalFromScaled (955943513558256797/1000000000000000000:ℚ) (9360270796914,9361187469946)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB4T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (80372930377/51394944000:ℚ) (26035464370633,26152139383737), powerIntervalFromScaled (324274239067/205579776000:ℚ) (26520066529655,26641209015072)⟩,⟨powerIntervalFromScaled (458272057156491253/1000000000000000000:ℚ) (3182510280112,3187912138531), powerIntervalFromScaled (6935572062845387/12500000000000000:ℚ) (4213341004194,4218738790861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26163120105046,26280967861816), powerIntervalFromScaled (649651937/411159552:ℚ) (26616721257152,26738759807500)⟩,⟨powerIntervalFromScaled (471037630597791253/1000000000000000000:ℚ) (3313430369536,3318856254073), powerIntervalFromScaled (7057510553380387/12500000000000000:ℚ) (4322478972294,4327852633064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30147954567263,30303819798096), powerIntervalFromScaled (57877160907/34263296000:ℚ) (30706554874640,30867956124051)⟩,⟨powerIntervalFromScaled (869521076819491253/1000000000000000000:ℚ) (8145285941345,8147761462993), powerIntervalFromScaled (12219005949069137/12500000000000000:ℚ) (9671899622303,9672377575210)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (324274239067/205579776000:ℚ) (26520066529655,26641209015072), powerIntervalFromScaled (163528378313/102789888000:ℚ) (27009432382525,27135128636147)⟩,⟨powerIntervalFromScaled (14709361792939573/31250000000000000:ℚ) (3309941776073,3315367121151), powerIntervalFromScaled (284363450385825611/500000000000000000:ℚ) (4368907227237,4374269381281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26616721257152,26738759807500), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27074478192393,27200782891659)⟩,⟨powerIntervalFromScaled (7505703908183849/15625000000000000:ℚ) (3410146146319,3415584840022), powerIntervalFromScaled (287646163161425611/500000000000000000:ℚ) (4443109162350,4448451412419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (30706554874640,30867956124051), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31270621563040,31437661669540)⟩,⟨powerIntervalFromScaled (13896068935508849/15625000000000000:ℚ) (8419257105807,8421403204841), powerIntervalFromScaled (499490102055475611/500000000000000000:ℚ) (9985040205724,9985062348544)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (163528378313/102789888000:ℚ) (27009432382525,27135128636147), powerIntervalFromScaled (65967854837/41115955200:ℚ) (27503567630950,27633904466865)⟩,⟨powerIntervalFromScaled (482934789164733199/1000000000000000000:ℚ) (3436946989467,3442388508673), powerIntervalFromScaled (58241782770649619/100000000000000000:ℚ) (4524089941534,4529408376027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27074478192393,27200782891659), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27536395549355,27667042174526)⟩,⟨powerIntervalFromScaled (489439370151533199/1000000000000000000:ℚ) (3505083650661,3510530964673), powerIntervalFromScaled (58573159847259619/100000000000000000:ℚ) (4561909049254,4567215623882)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31270621563040,31437661669540), powerIntervalFromScaled (176597910091/102789888000:ℚ) (31840161146018,32012943544962)⟩,⟨powerIntervalFromScaled (909053707216233199/1000000000000000000:ℚ) (8694384871685,8696186882324), powerIntervalFromScaled (102032173551619619/100000000000000000:ℚ) (10299139097159,10299589439821)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (65967854837/41115955200:ℚ) (27503567630950,27633904466865), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (247488381547387231/500000000000000000:ℚ) (3563423447503,3568874162362), powerIntervalFromScaled (595917512865297071/1000000000000000000:ℚ) (4678783472717,4684050478572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27536395549355,27667042174526), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (249129777467637231/500000000000000000:ℚ) (3598154145144,3603606211215), powerIntervalFromScaled (595917512865297071/1000000000000000000:ℚ) (4678783472717,4684050478572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (31840161146018,32012943544962), powerIntervalFromScaled (927505853/535364000:ℚ) (32415180089849,32593808809709)⟩,⟨powerIntervalFromScaled (464318057300787231/500000000000000000:ℚ) (8970571961921,8972015603422), powerIntervalFromScaled (1041544125604997071/1000000000000000000:ℚ) (10614507485909,10615446576807)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB4T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB4T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB4T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB4T9Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB4T9Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB4T9Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (51813019/171316480:ℚ) (764496452899,773693729655)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10213633125044657/20000000000000000:ℚ) (3730541488003,3735994190977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (321841982500,327027211729)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10403096001242657/20000000000000000:ℚ) (3832518833899,3837967268950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (1017471559/3212184000:ℚ) (844407354693,854170933291)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10213633125044657/20000000000000000:ℚ) (3730541488003,3735994190977)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (764496452899,773693729655), powerIntervalFromScaled (10186650787/25697472000:ℚ) (1367738858715,1380453479156)⟩,⟨powerIntervalFromScaled (76071833173873547/200000000000000000:ℚ) (2421156180271,2426248214467), powerIntervalFromScaled (640722768586856177/1000000000000000000:ℚ) (5203901999159,5208939342756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (321841982500,327027211729), powerIntervalFromScaled (649651937/2141456000:ℚ) (769553648850,778787883199)⟩,⟨powerIntervalFromScaled (88105145093013547/200000000000000000:ℚ) (3003327633322,3008683603716), powerIntervalFromScaled (684988215626756177/1000000000000000000:ℚ) (5739836239850,5744558215783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (844407354693,854170933291), powerIntervalFromScaled (536919011/1284873600:ℚ) (1531983217499,1545409309083)⟩,⟨powerIntervalFromScaled (72772716575333547/200000000000000000:ℚ) (2268661542750,2273651946174), powerIntervalFromScaled (632731678407456177/1000000000000000000:ℚ) (5108948571885,5114033497809)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (10186650787/25697472000:ℚ) (1367738858715,1380453479156), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2160887969683,2176341208353)⟩,⟨powerIntervalFromScaled (497604304138888077/1000000000000000000:ℚ) (3591213272634,3596665108526), powerIntervalFromScaled (368416665291609753/500000000000000000:ℚ) (6388402676291,6392644416464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/2141456000:ℚ) (769553648850,778787883199), powerIntervalFromScaled (649651937/1606092000:ℚ) (1428424154454,1441411830537)⟩,⟨powerIntervalFromScaled (571097241920488077/1000000000000000000:ℚ) (4395650722933,4401005916745), powerIntervalFromScaled (398325925784859753/500000000000000000:ℚ) (7163617480618,7167157931463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1531983217499,1545409309083), powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778)⟩,⟨powerIntervalFromScaled (469508444696388077/1000000000000000000:ℚ) (3297659026678,3303082429016), powerIntervalFromScaled (360204447352409753/500000000000000000:ℚ) (6180551479415,6184958238346)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2160887969683,2176341208353), powerIntervalFromScaled (5523479077/10278988800:ℚ) (2630655563378,2647045251190)⟩,⟨powerIntervalFromScaled (303567702907986957/500000000000000000:ℚ) (4808583148183,4813801146864), powerIntervalFromScaled (720926730972936511/1000000000000000000:ℚ) (6187071206601,6191472944727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1428424154454,1441411830537), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1840073236737,1854618041758)⟩,⟨powerIntervalFromScaled (343189063379586957/500000000000000000:ℚ) (5756933443373,5761644100688), powerIntervalFromScaled (794173112495836511/1000000000000000000:ℚ) (7130936543961,7134509165490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2981346246793,2998175219744)⟩,⟨powerIntervalFromScaled (286011204480286957/500000000000000000:ℚ) (4406103060873,4411455468801), powerIntervalFromScaled (692891897776536511/1000000000000000000:ℚ) (5837274292832,5841930760467)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (5523479077/10278988800:ℚ) (2630655563378,2647045251190), powerIntervalFromScaled (57649488707/102789888000:ℚ) (2884143694677,2900871180688)⟩,⟨powerIntervalFromScaled (322672805776875717/500000000000000000:ℚ) (5259086171464,5264094679974), powerIntervalFromScaled (702033825086314249/1000000000000000000:ℚ) (5950626994933,5955204227780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1840073236737,1854618041758), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2066899997724,2082111703910)⟩,⟨powerIntervalFromScaled (363610779615775717/500000000000000000:ℚ) (6266499910560,6270839667699), powerIntervalFromScaled (781092057750414249/1000000000000000000:ℚ) (6959260176801,6962998130054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2981346246793,2998175219744), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3273135551641,3290182383623)⟩,⟨powerIntervalFromScaled (303207245630125717/500000000000000000:ℚ) (4800207648812,4805428967846), powerIntervalFromScaled (666964756744814249/1000000000000000000:ℚ) (5519604660925,5524465612646)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (57649488707/102789888000:ℚ) (2884143694677,2900871180688), powerIntervalFromScaled (5005348887/8565824000:ℚ) (3150142473794,3167112893467)⟩,⟨powerIntervalFromScaled (80864610171862189/125000000000000000:ℚ) (5277885028748,5282883518177), powerIntervalFromScaled (175597571383336227/250000000000000000:ℚ) (5955060869746,5959634937911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2066899997724,2082111703910), powerIntervalFromScaled (649651937/1284873600:ℚ) (2307882602924,2323675666526)⟩,⟨powerIntervalFromScaled (91407575508624689/125000000000000000:ℚ) (6317634585324,6321933650645), powerIntervalFromScaled (196028663807161227/250000000000000000:ℚ) (6998810428977,7002510843684)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3273135551641,3290182383623), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3579542215500,3596687533759)⟩,⟨powerIntervalFromScaled (75494927168212189/125000000000000000:ℚ) (4771719803333,4776952253796), powerIntervalFromScaled (165872774959236227/250000000000000000:ℚ) (5477475908791,5482361979035)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (5005348887/8565824000:ℚ) (3150142473794,3167112893467), powerIntervalFromScaled (62478884581/102789888000:ℚ) (3428729157947,3445841935004)⟩,⟨powerIntervalFromScaled (40304452753143091/62500000000000000:ℚ) (5253414982380,5258426493903), powerIntervalFromScaled (8739318930555867/12500000000000000:ℚ) (5914739223690,5919341891174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2307882602924,2323675666526), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2563130428366,2579411371391)⟩,⟨powerIntervalFromScaled (45719643775724341/62500000000000000:ℚ) (6320850819084,6325147304470), powerIntervalFromScaled (9792143769143367/12500000000000000:ℚ) (6989079753700,6992789434884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3579542215500,3596687533759), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3900657806153,3917775418066)⟩,⟨powerIntervalFromScaled (37354868484005591/62500000000000000:ℚ) (4699077549560,4704337241125), powerIntervalFromScaled (8202569253423367/12500000000000000:ℚ) (5389450848750,5394387849794)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (62478884581/102789888000:ℚ) (3428729157947,3445841935004), powerIntervalFromScaled (32446791259/51394944000:ℚ) (3719978406690,3737127417334)⟩,⟨powerIntervalFromScaled (639228202144611193/1000000000000000000:ℚ) (5186100638563,5191147099432), powerIntervalFromScaled (692322293104600251/1000000000000000000:ℚ) (5830234650412,5834895932022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2563130428366,2579411371391), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2832748292897,2849415985000)⟩,⟨powerIntervalFromScaled (727999345378011193/1000000000000000000:ℚ) (6276336461885,6280668439138), powerIntervalFromScaled (778882166062700251/1000000000000000000:ℚ) (6930389272258,6934154417989)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3900657806153,3917775418066), powerIntervalFromScaled (574496653/856582400:ℚ) (4236570769918,4253527862066)⟩,⟨powerIntervalFromScaled (587588157671411193/1000000000000000000:ℚ) (4583141199143,4588440911749), powerIntervalFromScaled (645129428284000251/1000000000000000000:ℚ) (5256501401568,5261511279891)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (32446791259/51394944000:ℚ) (3719978406690,3737127417334), powerIntervalFromScaled (263954041/403097600:ℚ) (4023962464844,4041036191318)⟩,⟨powerIntervalFromScaled (157502363655975363/250000000000000000:ℚ) (5076729387929,5081829867989), powerIntervalFromScaled (340973062505462091/500000000000000000:ℚ) (5702472254523,5707218703296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2832748292897,2849415985000), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3116836852353,3133782770264)⟩,⟨powerIntervalFromScaled (180183699182325363/250000000000000000:ℚ) (6184654436670,6189058037124), powerIntervalFromScaled (385334568195112091/500000000000000000:ℚ) (6823426702660,6827291035516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4236570769918,4253527862066), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4587366654393,4604023978522)⟩,⟨powerIntervalFromScaled (143427668975875363/250000000000000000:ℚ) (4425197100561,4430544324570), powerIntervalFromScaled (315143444344062091/500000000000000000:ℚ) (5080010018173,5085108928287)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (263954041/403097600:ℚ) (4023962464844,4041036191318), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4340751326310,4357633000829)⟩,⟨powerIntervalFromScaled (617239230316611359/1000000000000000000:ℚ) (4926455969726,4931624965384), powerIntervalFromScaled (668045696962850551/1000000000000000000:ℚ) (5532735334680,5537588359994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3116836852353,3133782770264), powerIntervalFromScaled (649651937/1070728000:ℚ) (3415492943534,3432601410715)⟩,⟨powerIntervalFromScaled (709742389328011359/1000000000000000000:ℚ) (6046744980068,6051252518699), powerIntervalFromScaled (758758258211950551/1000000000000000000:ℚ) (6669249989107,6673252914620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4587366654393,4604023978522), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4953128307624,4969340354795)⟩,⟨powerIntervalFromScaled (556068494920011359/1000000000000000000:ℚ) (4226971894024,4232366894064), powerIntervalFromScaled (611705278007950551/1000000000000000000:ℚ) (4861783386253,4866979791624)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4340751326310,4357633000829), powerIntervalFromScaled (12425395711/17131648000:ℚ) (5013013049579,5029139985037)⟩,⟨powerIntervalFromScaled (283364395927348207/500000000000000000:ℚ) (4346403874998,4351771697977), powerIntervalFromScaled (662772872242897189/1000000000000000000:ℚ) (5468778027842,5473669224424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3415492943534,3432601410715), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4056877750025,4073936768396)⟩,⟨powerIntervalFromScaled (331124556759398207/500000000000000000:ℚ) (5462437980360,5467332900723), powerIntervalFromScaled (755298710520497189/1000000000000000000:ℚ) (6624679696411,6628721709560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4953128307624,4969340354795), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5729867870134,5744728601627)⟩,⟨powerIntervalFromScaled (247584965097848207/500000000000000000:ℚ) (3565464110331,3570914918401), powerIntervalFromScaled (601535174111497189/1000000000000000000:ℚ) (4743642753921,4748885928893)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (12425395711/17131648000:ℚ) (5013013049579,5029139985037), powerIntervalFromScaled (3969088507/5139494400:ℚ) (5737283762020,5752129122799)⟩,⟨powerIntervalFromScaled (260557229691288609/500000000000000000:ℚ) (3842898222072,3848345995554), powerIntervalFromScaled (306744992839660807/500000000000000000:ℚ) (4882610646264,4887798362811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4056877750025,4073936768396), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4757611662764,4774077957238)⟩,⟨powerIntervalFromScaled (309459787969338609/500000000000000000:ℚ) (4946147143119,4951307542807), powerIntervalFromScaled (354551757817360807/500000000000000000:ℚ) (6038760246561,6043273661475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5729867870134,5744728601627), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6567404623520,6580260784978)⟩,⟨powerIntervalFromScaled (219150646582338609/500000000000000000:ℚ) (2981102039900,2986451232869), powerIntervalFromScaled (270902251811910807/500000000000000000:ℚ) (4068834252532,4074257522866)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (3969088507/5139494400:ℚ) (5737283762020,5752129122799), powerIntervalFromScaled (927505853/1070728000:ℚ) (7343796316998,7354349213650)⟩,⟨powerIntervalFromScaled (379085339969271281/1000000000000000000:ℚ) (2409268018482,2414352653378), powerIntervalFromScaled (276980811899112769/500000000000000000:ℚ) (4203493411356,4208893170592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4757611662764,4774077957238), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (479200633273471281/1000000000000000000:ℚ) (3398023992158,3403461305533), powerIntervalFromScaled (325964416861912769/500000000000000000:ℚ) (5337991135812,5342956927515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6567404623520,6580260784978), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (271132542385171281/1000000000000000000:ℚ) (1473374865539,1477560263279), powerIntervalFromScaled (235474768824112769/500000000000000000:ℚ) (3312521167723,3317946912190)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7343796316998,7354349213650), powerIntervalFromScaled (796751069/755808000:ℚ) (11195149681543,11201057231854)⟩,⟨powerIntervalFromScaled (37921384073/5000000000000:ℚ) (7748539748,7831189729), powerIntervalFromScaled (225678788970901793/500000000000000000:ℚ) (3112302710755,3117688418254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (649651937/642436800:ℚ) (10241880418326,10243024325292)⟩,⟨powerIntervalFromScaled (258468918677/2500000000000:ℚ) (358046550126,359816842415), powerIntervalFromScaled (275881437831351793/500000000000000000:ℚ) (4179035530324,4184440040736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12884759568122,12900029227362)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (796751069/755808000:ℚ) (11195149681543,11201057231854), powerIntervalFromScaled (9834744761/8565824000:ℚ) (13439621733322,13458200212905)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (160881964737750551/1000000000000000000:ℚ) (685040753505,687766499337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10241880418326,10243024325292), powerIntervalFromScaled (7146171307/6424368000:ℚ) (12559144204522,12572524111411)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (15108532538544409/62500000000000000:ℚ) (1245043277450,1248891519602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12884759568122,12900029227362), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15488970219278,15520671269012)⟩,⟨powerIntervalFromScaled (1409462147680591/62500000000000000:ℚ) (38337894621,38655165682), powerIntervalFromScaled (367129070348450551/1000000000000000000:ℚ) (2298598197197,2303609719579)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (9834744761/8565824000:ℚ) (13439621733322,13458200212905), powerIntervalFromScaled (1595946611/1284873600:ℚ) (15903694309953,15938211989403)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (82311463485336227/250000000000000000:ℚ) (1959126675132,1963862868570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/6424368000:ℚ) (12559144204522,12572524111411), powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (62828833971336227/250000000000000000:ℚ) (1318097364448,1322059739815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15488970219278,15520671269012), powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503)⟩,⟨powerIntervalFromScaled (82678476431386957/500000000000000000:ℚ) (713180255979,715975273088), powerIntervalFromScaled (143906254512836227/250000000000000000:ℚ) (4446879801314,4452220990689)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (15903694309953,15938211989403), powerIntervalFromScaled (22084187459/17131648000:ℚ) (17218847690453,17262627820499)⟩,⟨powerIntervalFromScaled (133485411617376459/1000000000000000000:ℚ) (520904384541,523189272509), powerIntervalFromScaled (172244999252309753/500000000000000000:ℚ) (2093649651099,2098504612856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843), powerIntervalFromScaled (649651937/513949440:ℚ) (16510762436776,16549494467697)⟩,⟨powerIntervalFromScaled (56076402714276459/1000000000000000000:ℚ) (145914338697,146830887281), powerIntervalFromScaled (136588331612209753/500000000000000000:ℚ) (1489702278064,1493909669310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503), powerIntervalFromScaled (1041916289/755808000:ℚ) (19877495989653,19941411155327)⟩,⟨powerIntervalFromScaled (378103781140076459/1000000000000000000:ℚ) (2400120202958,2405199085001), powerIntervalFromScaled (306184165993709753/500000000000000000:ℚ) (4869517812303,4874711006377)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (22084187459/17131648000:ℚ) (17218847690453,17262627820499), powerIntervalFromScaled (34333630157/25697472000:ℚ) (18589801454270,18643740293835)⟩,⟨powerIntervalFromScaled (181743194019488077/1000000000000000000:ℚ) (819238899836,822280685684), powerIntervalFromScaled (409378635912296429/1000000000000000000:ℚ) (2696964662882,2702204911409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16510762436776,16549494467697), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17956367067406,18005550813366)⟩,⟨powerIntervalFromScaled (110934668651788077/1000000000000000000:ℚ) (397042550916,398944554961), powerIntervalFromScaled (345559687865396429/1000000000000000000:ℚ) (2103195525928,2108058418660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19877495989653,19941411155327), powerIntervalFromScaled (122414859/85658240:ℚ) (21470347734382,21547144703041)⟩,⟨powerIntervalFromScaled (447608023939488077/1000000000000000000:ℚ) (3074440012018,3079816038729), powerIntervalFromScaled (699719076832896429/1000000000000000000:ℚ) (5921860335247,5926457981377)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774)⟩ ![
    ⟨⟨powerIntervalFromScaled (34333630157/25697472000:ℚ) (18589801454270,18643740293835), powerIntervalFromScaled (9316614571/6852659200:ℚ) (19296291441715,19355653542633)⟩,⟨powerIntervalFromScaled (136722788486035397/500000000000000000:ℚ) (1491854487960,1496064758434), powerIntervalFromScaled (397357768140056177/1000000000000000000:ℚ) (2581567233917,2586750817187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17956367067406,18005550813366), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18703448162010,18758250983304)⟩,⟨powerIntervalFromScaled (105051069142835397/500000000000000000:ℚ) (1013466033518,1016908447178), powerIntervalFromScaled (337617512207156177/1000000000000000000:ℚ) (2032650914196,2037453660335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21470347734382,21547144703041), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22291339742314,22374996473508)⟩,⟨powerIntervalFromScaled (280750102491635397/500000000000000000:ℚ) (4287693305473,4293075103968), powerIntervalFromScaled (699292061227556177/1000000000000000000:ℚ) (5916558427923,5921159813827)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (9316614571/6852659200:ℚ) (19296291441715,19355653542633), powerIntervalFromScaled (71081958251/51394944000:ℚ) (20016836013936,20081854731117)⟩,⟨powerIntervalFromScaled (37021107030058827/125000000000000000:ℚ) (1677239867986,1681681531670), powerIntervalFromScaled (106143837942013739/250000000000000000:ℚ) (2845128399217,2850430713055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18703448162010,18758250983304), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19466773033455,19527462224838)⟩,⟨powerIntervalFromScaled (29610566033746327/125000000000000000:ℚ) (1208548613989,1212337480424), powerIntervalFromScaled (92284025285038739/250000000000000000:ℚ) (2317059741602,2322083999188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22291339742314,22374996473508), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23128763100145,23219563677560)⟩,⟨powerIntervalFromScaled (74459210787546327/125000000000000000:ℚ) (4675974793307,4681242801197), powerIntervalFromScaled (184586561603088739/250000000000000000:ℚ) (6407658490286,6411884431087)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (71081958251/51394944000:ℚ) (20016836013936,20081854731117), powerIntervalFromScaled (144578614439/102789888000:ℚ) (20751468920900,20822380623493)⟩,⟨powerIntervalFromScaled (317748313807314197/1000000000000000000:ℚ) (1859567203952,1864206726340), powerIntervalFromScaled (90133863320272027/200000000000000000:ℚ) (3105341648075,3110725627209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19466773033455,19527462224838), powerIntervalFromScaled (7146171307/5139494400:ℚ) (20246384247862,20313230899300)⟩,⟨powerIntervalFromScaled (262742015759214197/1000000000000000000:ℚ) (1406959651980,1411052788155), powerIntervalFromScaled (79950868836412027/200000000000000000:ℚ) (2604445322383,2609640736762)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23128763100145,23219563677560), powerIntervalFromScaled (12891137837/8565824000:ℚ) (23982657500167,24080889581626)⟩,⟨powerIntervalFromScaled (628941022428214197/1000000000000000000:ℚ) (5064101590155,5069208083938), powerIntervalFromScaled (155304042482932027/200000000000000000:ℚ) (6899574062350,6903368035440)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814)⟩ ![
    ⟨⟨powerIntervalFromScaled (144578614439/102789888000:ℚ) (20751468920900,20822380623493), powerIntervalFromScaled (58314385363/41115955200:ℚ) (21124078912512,21198026677892)⟩,⟨powerIntervalFromScaled (182506563295872017/500000000000000000:ℚ) (2279185831601,2284183725785), powerIntervalFromScaled (437701304166643001/1000000000000000000:ℚ) (2975116211087,2980463536859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (20246384247862,20313230899300), powerIntervalFromScaled (24037121669/17131648000:ℚ) (20642310351032,20712338563106)⟩,⟨powerIntervalFromScaled (157252329643972017/500000000000000000:ℚ) (1831780302240,1836391450768), powerIntervalFromScaled (389132492688043001/1000000000000000000:ℚ) (2503538473664,2508679428900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (23982657500167,24080889581626), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24415793586011,24517850395791)⟩,⟨powerIntervalFromScaled (344065992259222017/500000000000000000:ℚ) (5778530626126,5783226878354), powerIntervalFromScaled (769683675956543001/1000000000000000000:ℚ) (6810628180331,6814504215887)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (58314385363/41115955200:ℚ) (21124078912512,21198026677892), powerIntervalFromScaled (6124721349/4282912000:ℚ) (21500223423083,21577267456915)⟩,⟨powerIntervalFromScaled (75086481007233547/200000000000000000:ℚ) (2375280037856,2380343037221), powerIntervalFromScaled (449388417755766521/1000000000000000000:ℚ) (3092399884450,3097780588781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24037121669/17131648000:ℚ) (20642310351032,20712338563106), powerIntervalFromScaled (4547563559/3212184000:ℚ) (21042323698690,21115602643838)⟩,⟨powerIntervalFromScaled (65451109777633547/200000000000000000:ℚ) (1941774127925,1946494023070), powerIntervalFromScaled (403221936448066521/1000000000000000000:ℚ) (2637661060007,2642873122058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24415793586011,24517850395791), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24853062055628,24959016828232)⟩,⟨powerIntervalFromScaled (140920774477213547/200000000000000000:ℚ) (5982618358518,5987172648074), powerIntervalFromScaled (787563354887466521/1000000000000000000:ℚ) (7044023251578,7047680348133)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805)⟩ ![
    ⟨⟨powerIntervalFromScaled (6124721349/4282912000:ℚ) (21500223423083,21577267456915), powerIntervalFromScaled (296401322689/205579776000:ℚ) (21879906536167,21960107410507)⟩,⟨powerIntervalFromScaled (77111998742062991/200000000000000000:ℚ) (2469886490371,2475007955122), powerIntervalFromScaled (9215710822256657/20000000000000000:ℚ) (3208154770298,3213561953237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (21042323698690,21115602643838), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21446429426117,21523028736951)⟩,⟨powerIntervalFromScaled (67954004254202991/200000000000000000:ℚ) (2051694311220,2056513646331), powerIntervalFromScaled (8341553475144657/20000000000000000:ℚ) (2771712779299,2776985806961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24853062055628,24959016828232), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25294467710644,25404394114938)⟩,⟨powerIntervalFromScaled (144168771392962991/200000000000000000:ℚ) (6186027648728,6190430191176), powerIntervalFromScaled (16104284231118657/20000000000000000:ℚ) (7276873251485,7280300514072)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (296401322689/205579776000:ℚ) (21879906536167,21960107410507), powerIntervalFromScaled (8788706489/6046464000:ℚ) (22263132306572,22346550957654)⟩,⟨powerIntervalFromScaled (395394435834716793/1000000000000000000:ℚ) (2562872928844,2568046621633), powerIntervalFromScaled (235945530173485851/500000000000000000:ℚ) (3322242677062,3327669900074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21446429426117,21523028736951), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21854632629315,21934622395595)⟩,⟨powerIntervalFromScaled (352046724829716793/1000000000000000000:ℚ) (2161380821478,2166290677778), powerIntervalFromScaled (215349102070535851/500000000000000000:ℚ) (2905533540240,2910857841788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25294467710644,25404394114938), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25740015318697,25853987455264)⟩,⟨powerIntervalFromScaled (736850553282416793/1000000000000000000:ℚ) (6388621776344,6392863337229), powerIntervalFromScaled (411317355053985851/500000000000000000:ℚ) (7509035317747,7512222446432)⟩⟩])

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694)⟩ ![
    ⟨⟨powerIntervalFromScaled (8788706489/6046464000:ℚ) (22263132306572,22346550957654), powerIntervalFromScaled (100410239521/68526592000:ℚ) (22649904760799,22736602486845)⟩,⟨powerIntervalFromScaled (202467152105900657/500000000000000000:ℚ) (2654113038537,2659333116244), powerIntervalFromScaled (482703394610458931/1000000000000000000:ℚ) (3434530946104,3439972223329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21854632629315,21934622395595), powerIntervalFromScaled (14941994551/10278988800:ℚ) (22266938365647,22350389131305)⟩,⟨powerIntervalFromScaled (182042168243050657/500000000000000000:ℚ) (2270681379902,2275673226565), powerIntervalFromScaled (444082059056458931/1000000000000000000:ℚ) (3038970040663,3044336371741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25740015318697,25853987455264), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26189709613948,26307802012481)⟩,⟨powerIntervalFromScaled (376311302712150657/500000000000000000:ℚ) (6590268063266,6594339951584), powerIntervalFromScaled (839823347174058931/1000000000000000000:ℚ) (7740370506652,7743307790180)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694), powerIntervalFromScaled (103/128:ℚ) (6267561416850,6281195716154)⟩ ![
    ⟨⟨powerIntervalFromScaled (100410239521/68526592000:ℚ) (22649904760799,22736602486845), powerIntervalFromScaled (604876135063/411159552000:ℚ) (22844622244989,22932982607883)⟩,⟨powerIntervalFromScaled (214488158182464787/500000000000000000:ℚ) (2888505392792,2893823686066), powerIntervalFromScaled (473492619927941759/1000000000000000000:ℚ) (3338800095216,3344229739499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (22266938365647,22350389131305), powerIntervalFromScaled (50023199149/34263296000:ℚ) (22474631253753,22559839114199)⟩,⟨powerIntervalFromScaled (195339838424864787/500000000000000000:ℚ) (2518157472576,2523306685398), powerIntervalFromScaled (436178270559541759/1000000000000000000:ℚ) (2959938788950,2965281300265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26189709613948,26307802012481), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26416113239669,26536293851212)⟩,⟨powerIntervalFromScaled (391478400839914787/500000000000000000:ℚ) (6983651648473,6987366490108), powerIntervalFromScaled (833823744260841759/1000000000000000000:ℚ) (7659370367803,7662396312400)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6267561416850,6281195716154), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (604876135063/411159552000:ℚ) (22844622244989,22932982607883), powerIntervalFromScaled (607290833/411159552:ℚ) (23040227897458,23130266356527)⟩,⟨powerIntervalFromScaled (216824974245875307/500000000000000000:ℚ) (2934798064421,2940132346805), powerIntervalFromScaled (9571000044718847/20000000000000000:ℚ) (3391256591595,3396693106528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50023199149/34263296000:ℚ) (22474631253753,22559839114199), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22683351654464,22770334414668)⟩,⟨powerIntervalFromScaled (198325424684075307/500000000000000000:ℚ) (2574831165250,2580011207907), powerIntervalFromScaled (8851136161000847/20000000000000000:ℚ) (3023667218898,3029029177992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26416113239669,26536293851212), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26643555297587,26765842914317)⟩,⟨powerIntervalFromScaled (395399523979875307/500000000000000000:ℚ) (7086527746695,7090143728243), powerIntervalFromScaled (16842153160298847/20000000000000000:ℚ) (7771282047904,7774185164941)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (105/128:ℚ) (6532141114261,6545092142347)⟩ ![
    ⟨⟨powerIntervalFromScaled (607290833/411159552:ℚ) (23040227897458,23130266356527), powerIntervalFromScaled (203235176979/137053184000:ℚ) (23236722213743,23328454272962)⟩,⟨powerIntervalFromScaled (438249293945471157/1000000000000000000:ℚ) (2980583114716,2985932146519), powerIntervalFromScaled (483533080029736307/1000000000000000000:ℚ) (3443196388433,3448638521885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22683351654464,22770334414668), powerIntervalFromScaled (151368901321/102789888000:ℚ) (22893100189360,22981875710246)⟩,⟨powerIntervalFromScaled (402561669646071157/1000000000000000000:ℚ) (2631326099129,2636535034189), powerIntervalFromScaled (448875223758136307/1000000000000000000:ℚ) (3087219579818,3092598950847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26643555297587,26765842914317), powerIntervalFromScaled (6525565169/4111595520:ℚ) (26872036370281,26996449837294)⟩,⟨powerIntervalFromScaled (798582033958371157/1000000000000000000:ℚ) (7189098905888,7192614120026), powerIntervalFromScaled (850332636462936307/1000000000000000000:ℚ) (7882907681736,7885685909620)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6532141114261,6545092142347), powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247)⟩ ![
    ⟨⟨powerIntervalFromScaled (203235176979/137053184000:ℚ) (23236722213743,23328454272962), powerIntervalFromScaled (306060114437/205579776000:ℚ) (23434105687691,23527546895551)⟩,⟨powerIntervalFromScaled (442774183616866057/1000000000000000000:ℚ) (3025846641251,3031209229996), powerIntervalFromScaled (488441668241001291/1000000000000000000:ℚ) (3494604907472,3500051458939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151368901321/102789888000:ℚ) (22893100189360,22981875710246), powerIntervalFromScaled (25336425543/17131648000:ℚ) (23103877477721,23194463675989)⟩,⟨powerIntervalFromScaled (408411981178566057/1000000000000000000:ℚ) (2687625723174,2692861662287), powerIntervalFromScaled (455133346284801291/1000000000000000000:ℚ) (3150578932691,3155973733034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (26872036370281,26996449837294), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27101557038328,27228115253487)⟩,⟨powerIntervalFromScaled (806305599270666057/1000000000000000000:ℚ) (7291349825436,7294762431209), powerIntervalFromScaled (858498504034601291/1000000000000000000:ℚ) (7994231346281,7996882693494)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247), powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911)⟩ ![
    ⟨⟨powerIntervalFromScaled (306060114437/205579776000:ℚ) (23434105687691,23527546895551), powerIntervalFromScaled (614534926811/411159552000:ℚ) (23632378811466,23727544760847)⟩,⟨powerIntervalFromScaled (447224450011377441/1000000000000000000:ℚ) (3070575041915,3075950041707), powerIntervalFromScaled (30829723972819773/62500000000000000:ℚ) (3545467862952,3550917682917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (23103877477721,23194463675989), powerIntervalFromScaled (30533641039/20557977600:ℚ) (23315684136548,23408098984494)⟩,⟨powerIntervalFromScaled (414201629014377441/1000000000000000000:ℚ) (2743713834917,2748974938562), powerIntervalFromScaled (28833187870613523/62500000000000000:ℚ) (3213728670172,3219136970146)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27101557038328,27228115253487), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27332117880323,27460839794098)⟩,⟨powerIntervalFromScaled (813969585075077441/1000000000000000000:ℚ) (7393265415545,7396573637913), powerIntervalFromScaled (54162817930638523/62500000000000000:ℚ) (8105237327267,8107759871924)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (614534926811/411159552000:ℚ) (23632378811466,23727544760847), powerIntervalFromScaled (51412468729/34263296000:ℚ) (23831542075570,23928448403606)⟩,⟨powerIntervalFromScaled (112899981804757193/250000000000000000:ℚ) (3114755008342,3120141319224), powerIntervalFromScaled (24901732221425927/50000000000000000:ℚ) (3595771255452,3601223244738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30533641039/20557977600:ℚ) (23315684136548,23408098984494), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23528520780574,23622782305921)⟩,⟨powerIntervalFromScaled (104982614931807193/250000000000000000:ℚ) (2799574568759,2804859045958), powerIntervalFromScaled (23373401733000927/50000000000000000:ℚ) (3276652506039,3282072428594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27332117880323,27460839794098), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27563719472888,27694624088207)⟩,⟨powerIntervalFromScaled (205393458526182193/250000000000000000:ℚ) (7494830792912,7498032922302), powerIntervalFromScaled (43732610644430927/50000000000000000:ℚ) (8215910114976,8218302004391)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954)⟩ ![
    ⟨⟨powerIntervalFromScaled (51412468729/34263296000:ℚ) (23831542075570,23928448403606), powerIntervalFromScaled (123872864537/82231910400:ℚ) (24031595968847,24130258356802)⟩,⟨powerIntervalFromScaled (227950225442756687/500000000000000000:ℚ) (3158373519705,3163770087008), powerIntervalFromScaled (251359335478242407/500000000000000000:ℚ) (3645501366045,3650954475159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23528520780574,23622782305921), powerIntervalFromScaled (51322503023/34263296000:ℚ) (23742388022291,23838514308009)⟩,⟨powerIntervalFromScaled (212799160692956687/500000000000000000:ℚ) (2855192384948,2860498492972), powerIntervalFromScaled (236772133038592407/500000000000000000:ℚ) (3339334465244,3344764185641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27563719472888,27694624088207), powerIntervalFromScaled (165737736973/102789888000:ℚ) (27796362390690,27929468762783)⟩,⟨powerIntervalFromScaled (414559095308656687/500000000000000000:ℚ) (7596031276546,7599125668398), powerIntervalFromScaled (441319855777292407/500000000000000000:ℚ) (8326234400202,8328493850440)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954), powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129)⟩ ![
    ⟨⟨powerIntervalFromScaled (123872864537/82231910400:ℚ) (24031595968847,24130258356802), powerIntervalFromScaled (310889510311/205579776000:ℚ) (24232540978499,24332975151639)⟩,⟨powerIntervalFromScaled (460125858183612799/1000000000000000000:ℚ) (3201417836841,3206823650514), powerIntervalFromScaled (253663742471378441/500000000000000000:ℚ) (3694644750771,3700097979242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (23742388022291,23838514308009), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23957286471961,24055295656097)⟩,⟨powerIntervalFromScaled (431205063528012799/1000000000000000000:ℚ) (2910552059249,2915878103297), powerIntervalFromScaled (239779767694278441/500000000000000000:ℚ) (3401758874549,3407196620027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (27796362390690,27929468762783), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28030047206455,28165374442701)⟩,⟨powerIntervalFromScaled (836602500367912799/1000000000000000000:ℚ) (7696852383787,7699837458093), powerIntervalFromScaled (445283707024478441/500000000000000000:ℚ) (8436195070396,8438320365830)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129), powerIntervalFromScaled (111/128:ℚ) (7361104271597,7371601327175)⟩ ![
    ⟨⟨powerIntervalFromScaled (310889510311/205579776000:ℚ) (24232540978499,24332975151639), powerIntervalFromScaled (208064572853/137053184000:ℚ) (24434377590098,24536599317563)⟩,⟨powerIntervalFromScaled (18571039511428097/40000000000000000:ℚ) (3243875496679,3249289590624), powerIntervalFromScaled (127965227454650489/250000000000000000:ℚ) (3743188235382,3748640631084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23957286471961,24055295656097), powerIntervalFromScaled (155266812943/102789888000:ℚ) (24173216737634,24273127013142)⟩,⟨powerIntervalFromScaled (17470021485276097/40000000000000000:ℚ) (2965638673184,2970983006059), powerIntervalFromScaled (121378419844125489/250000000000000000:ℚ) (3463910353668,3469354403092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28030047206455,28165374442701), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28264774490982,28402341750760)⟩,⟨powerIntervalFromScaled (33761064423252097/40000000000000000:ℚ) (7797279826470,7800154067314), powerIntervalFromScaled (224608788284575489/250000000000000000:ℚ) (8545777205948,8547766698806)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7361104271597,7371601327175), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (208064572853/137053184000:ℚ) (24434377590098,24536599317563), powerIntervalFromScaled (39163026031/25697472000:ℚ) (24637106287596,24741131382275)⟩,⟨powerIntervalFromScaled (58543834979623093/125000000000000000:ℚ) (3285734306979,3291155758365), powerIntervalFromScaled (516318770623777907/1000000000000000000:ℚ) (3791118910358,3796569568829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (24173216737634,24273127013142), powerIntervalFromScaled (649651937/428291200:ℚ) (24390179425169,24492009039738)⟩,⟨powerIntervalFromScaled (55279324323823093/125000000000000000:ℚ) (3020437604860,3025798626615), powerIntervalFromScaled (491406536370077907/1000000000000000000:ℚ) (3525773806913,3531222490415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28264774490982,28402341750760), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28500544813155,28640371307692)⟩,⟨powerIntervalFromScaled (106423796240673093/125000000000000000:ℚ) (7897299507246,7900061462337), powerIntervalFromScaled (906242763165477907/1000000000000000000:ℚ) (8654966076612,8656818186526)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (113/128:ℚ) (7649221177540,7658761298142)⟩ ![
    ⟨⟨powerIntervalFromScaled (39163026031/25697472000:ℚ) (24637106287596,24741131382275), powerIntervalFromScaled (629023114433/411159552000:ℚ) (24840727553337,24946571871744)⟩,⟨powerIntervalFromScaled (236174887964712401/500000000000000000:ℚ) (3326982341334,3332410269912), powerIntervalFromScaled (260350446988861971/500000000000000000:ℚ) (3838424126178,3843872189931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (24390179425169,24492009039738), powerIntervalFromScaled (156566116817/102789888000:ℚ) (24608175138249,24711942394131)⟩,⟨powerIntervalFromScaled (223828544843362401/500000000000000000:ℚ) (3074934520306,3080310677888), powerIntervalFromScaled (248618973108211971/500000000000000000:ℚ) (3587334415283,3592786113888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28500544813155,28640371307692), powerIntervalFromScaled (56112114907/34263296000:ℚ) (28737358739960,28879463732183)⟩,⟨powerIntervalFromScaled (429346814242662401/500000000000000000:ℚ) (7996897516045,7999545796250), powerIntervalFromScaled (456995040010811971/500000000000000000:ℚ) (8763747138083,8765460351630)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7649221177540,7658761298142), powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770)⟩ ![
    ⟨⟨powerIntervalFromScaled (629023114433/411159552000:ℚ) (24840727553337,24946571871744), powerIntervalFromScaled (21047927079/13705318400:ℚ) (25045241868072,25152921310219)⟩,⟨powerIntervalFromScaled (47627311907577287/100000000000000000:ℚ) (3367607934436,3373041501840), powerIntervalFromScaled (26250355402594587/50000000000000000:ℚ) (3885091488830,3890536146658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (24608175138249,24711942394131), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24827204478396,24932927732244)⟩,⟨powerIntervalFromScaled (45301787756697287/100000000000000000:ℚ) (3129115365291,3134505152170), powerIntervalFromScaled (25150387512719587/50000000000000000:ℚ) (3648577628996,3654030774236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (28737358739960,28879463732183), powerIntervalFromScaled (84492998329/51394944000:ℚ) (28975216836496,29119619640884)⟩,⟨powerIntervalFromScaled (86593623773807287/100000000000000000:ℚ) (8096060126681,8098593405552), powerIntervalFromScaled (46083847055919587/50000000000000000:ℚ) (8872106028696,8873678898940)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770), powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148)⟩ ![
    ⟨⟨powerIntervalFromScaled (21047927079/13705318400:ℚ) (25045241868072,25152921310219), powerIntervalFromScaled (633852510307/411159552000:ℚ) (25250649710964,25360180220242)⟩,⟨powerIntervalFromScaled (120030138421451047/250000000000000000:ℚ) (3407599677595,3413038086641), powerIntervalFromScaled (264618621271426601/500000000000000000:ℚ) (3931108855551,3936549341818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24827204478396,24932927732244), powerIntervalFromScaled (52621806897/34263296000:ℚ) (25047268044991,25154965707687)⟩,⟨powerIntervalFromScaled (114579203679551047/250000000000000000:ℚ) (3182966357606,3188368313387), powerIntervalFromScaled (254357895643676601/500000000000000000:ℚ) (3709489160400,3714942233921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (28975216836496,29119619640884), powerIntervalFromScaled (33927129719/20557977600:ℚ) (29214119665989,29360839648427)⟩,⟨powerIntervalFromScaled (218279512632051047/250000000000000000:ℚ) (8194773793585,8197190806890), powerIntervalFromScaled (464651592680676601/500000000000000000:ℚ) (8980028566257,8981459712283)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7943262630873,7951774274148), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (633852510307/411159552000:ℚ) (25250649710964,25360180220242), powerIntervalFromScaled (159066802061/102789888000:ℚ) (25456951559605,25568349122657)⟩,⟨powerIntervalFromScaled (30243245346312179/62500000000000000:ℚ) (3446946414479,3452388908449), powerIntervalFromScaled (533391128644782663/1000000000000000000:ℚ) (3976464330755,3981899924691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (25047268044991,25154965707687), powerIntervalFromScaled (39628768157/25697472000:ℚ) (25268366435287,25378056971781)⟩,⟨powerIntervalFromScaled (28972109933980929/62500000000000000:ℚ) (3236473979751,3241886689779), powerIntervalFromScaled (514361913557182663/1000000000000000000:ℚ) (3770054977257,3775506510412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (29214119665989,29360839648427), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29454067789808,29603124367438)⟩,⟨powerIntervalFromScaled (55014932565218429/62500000000000000:ℚ) (8293025148666,8295324693908), powerIntervalFromScaled (936868653122882663/1000000000000000000:ℚ) (9087500744977,9088788851426)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669)⟩ ![
    ⟨⟨powerIntervalFromScaled (159066802061/102789888000:ℚ) (25456951559605,25568349122657), powerIntervalFromScaled (12523174631/8061952000:ℚ) (25664147890024,25777428536626)⟩,⟨powerIntervalFromScaled (487587081771976539/1000000000000000000:ℚ) (3485637237086,3491083099014), powerIntervalFromScaled (537468599025007253/1000000000000000000:ℚ) (4021146262208,4026576287187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (25268366435287,25378056971781), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25490500244428,25602202173571)⟩,⟨powerIntervalFromScaled (468728569340176539/1000000000000000000:ℚ) (3289624972022,3295047066979), powerIntervalFromScaled (519945962719507253/1000000000000000000:ℚ) (3830261296385,3835709869820)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29454067789808,29603124367438), powerIntervalFromScaled (170934952469/102789888000:ℚ) (29695061767474,29846474408552)⟩,⟨powerIntervalFromScaled (887298704792276539/1000000000000000000:ℚ) (8390800998294,8392981934234), powerIntervalFromScaled (944373186217607253/1000000000000000000:ℚ) (9194508732546,9195652549149)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8243244244127,8250654649669), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (12523174631/8061952000:ℚ) (25664147890024,25777428536626), powerIntervalFromScaled (320548302059/205579776000:ℚ) (25872239176699,25987418979638)⟩,⟨powerIntervalFromScaled (245602935417432757/500000000000000000:ℚ) (3523661481908,3529110033855), powerIntervalFromScaled (541469487797842337/1000000000000000000:ℚ) (4065143237345,4070567060164)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25490500244428,25602202173571), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25713670065464,25827401959845)⟩,⟨powerIntervalFromScaled (236920553137632757/500000000000000000:ℚ) (3342406325959,3347836481445), powerIntervalFromScaled (525467785818542337/1000000000000000000:ℚ) (3890094577603,3895538820835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (29695061767474,29846474408552), powerIntervalFromScaled (85792302203/51394944000:ℚ) (29937102156676,30090890380428)⟩,⟨powerIntervalFromScaled (447148629289932757/500000000000000000:ℚ) (8488088320382,8490149566557), powerIntervalFromScaled (951816627876842337/1000000000000000000:ℚ) (9301038867290,9302037208396)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457)⟩ ![
    ⟨⟨powerIntervalFromScaled (320548302059/205579776000:ℚ) (25872239176699,25987418979638), powerIntervalFromScaled (128702260411/82231910400:ℚ) (26081225892568,26198320967523)⟩,⟨powerIntervalFromScaled (494748142489119567/1000000000000000000:ℚ) (3561008726309,3566459328635), powerIntervalFromScaled (545393630500956797/1000000000000000000:ℚ) (4108444079813,4113861109961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25713670065464,25827401959845), powerIntervalFromScaled (160464028439/102789888000:ℚ) (25937876489367,26053656975152)⟩,⟨powerIntervalFromScaled (478891231365619567/1000000000000000000:ℚ) (3394805278140,3400242214251), powerIntervalFromScaled (530927231263856797/1000000000000000000:ℚ) (3949541518006,3954980108993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (29937102156676,30090890380428), powerIntervalFromScaled (57411418781/34263296000:ℚ) (30180189513284,30336372889761)⟩,⟨powerIntervalFromScaled (901234440486819567/1000000000000000000:ℚ) (8584874261592,8586814797833), powerIntervalFromScaled (959198822724756797/1000000000000000000:ℚ) (9407077655455,9407929399553)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8549181400697,8555416605457), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (128702260411/82231910400:ℚ) (26081225892568,26198320967523), powerIntervalFromScaled (26913583333/17131648000:ℚ) (26291108509038,26410135014461)⟩,⟨powerIntervalFromScaled (249106873888098461/500000000000000000:ℚ) (3597668785087,3603120835708), powerIntervalFromScaled (549240864070900007/1000000000000000000:ℚ) (4151037846152,4156447535074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (25937876489367,26053656975152), powerIntervalFromScaled (20139210047/12848736000:ℚ) (26163120105046,26280967861816)⟩,⟨powerIntervalFromScaled (241939403728048461/500000000000000000:ℚ) (3446809304294,3452251785189), powerIntervalFromScaled (536324148806400007/1000000000000000000:ℚ) (4008589046502,4014020711201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (30180189513284,30336372889761), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30424324391360,30582922541296)⟩,⟨powerIntervalFromScaled (454055054923898461/500000000000000000:ℚ) (8681146134646,8682965000591), powerIntervalFromScaled (966519616754400007/1000000000000000000:ℚ) (9512611768568,9513315857817)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286)⟩ ![
    ⟨⟨powerIntervalFromScaled (26913583333/17131648000:ℚ) (26291108509038,26410135014461), powerIntervalFromScaled (648340697929/411159552000:ℚ) (26501887496000,26622861632994)⟩,⟨powerIntervalFromScaled (250801269498556533/500000000000000000:ℚ) (3633631707193,3639084640845), powerIntervalFromScaled (6912637835247887/12500000000000000:ℚ) (4192913822654,4198315663013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (26163120105046,26280967861816), powerIntervalFromScaled (53921110771/34263296000:ℚ) (26389401499365,26509335259956)⟩,⟨powerIntervalFromScaled (244401849298956533/500000000000000000:ℚ) (3498406113706,3503852947162), powerIntervalFromScaled (6770729868950387/12500000000000000:ℚ) (4067224318628,4072647830552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30424324391360,30582922541296), powerIntervalFromScaled (173533560217/102789888000:ℚ) (30669507343172,30830539937844)⟩,⟨powerIntervalFromScaled (457462063614656533/500000000000000000:ℚ) (8776891415712,8778587710317), powerIntervalFromScaled (12172235716310387/12500000000000000:ℚ) (9617628040909,9618183480655)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8861089262039,8866074115286), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (648340697929/411159552000:ℚ) (26501887496000,26622861632994), powerIntervalFromScaled (325377697933/205579776000:ℚ) (26713563321834,26836501334039)⟩,⟨powerIntervalFromScaled (504914369693191253/1000000000000000000:ℚ) (3668887772657,3674341060143), powerIntervalFromScaled (556703958413024009/1000000000000000000:ℚ) (4234061522386,4239455047312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (26389401499365,26509335259956), powerIntervalFromScaled (649651937/411159552:ℚ) (26616721257152,26738759807500)⟩,⟨powerIntervalFromScaled (493665770029691253/1000000000000000000:ℚ) (3549583643919,3555033680886), powerIntervalFromScaled (546929805759124009/1000000000000000000:ℚ) (4125434711614,4130848891381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (30669507343172,30830539937844), powerIntervalFromScaled (29030535359/17131648000:ℚ) (30915738919205,31079225680293)⟩,⟨powerIntervalFromScaled (921676354410391253/1000000000000000000:ℚ) (8872097741916,8873670622967), powerIntervalFromScaled (980976393038424009/1000000000000000000:ℚ) (9722113467064,9722519325363)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379)⟩ ![
    ⟨⟨powerIntervalFromScaled (325377697933/205579776000:ℚ) (26713563321834,26836501334039), powerIntervalFromScaled (217723364601/137053184000:ℚ) (26926136453425,27051054626898)⟩,⟨powerIntervalFromScaled (508149094624572549/1000000000000000000:ℚ) (3703427489634,3708880637078), powerIntervalFromScaled (280159749923375611/500000000000000000:ℚ) (4274470682348,4279855464687)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26616721257152,26738759807500), powerIntervalFromScaled (163062636187/102789888000:ℚ) (26845079961224,26969242140202)⟩,⟨powerIntervalFromScaled (498464888156372549/1000000000000000000:ℚ) (3600330055678,3605782189824), powerIntervalFromScaled (276069125588575611/500000000000000000:ℚ) (4183207819690,4188611534558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (30915738919205,31079225680293), powerIntervalFromScaled (10284286123/6046464000:ℚ) (31163019668176,31328980367621)⟩,⟨powerIntervalFromScaled (928366654361672549/1000000000000000000:ℚ) (8966752908917,8968201592540), powerIntervalFromScaled (494056036959525611/500000000000000000:ℚ) (9826055199571,9826310606703)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9178982774525,9182640952379), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (217723364601/137053184000:ℚ) (26926136453425,27051054626898), powerIntervalFromScaled (32779239587/20557977600:ℚ) (27139607356166,27266522019269)⟩,⟨powerIntervalFromScaled (15978330304720823/31250000000000000:ℚ) (3737241591637,3742694139718), powerIntervalFromScaled (22554299737059611/40000000000000000:ℚ) (4314131260781,4319506912339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (26845079961224,26969242140202), powerIntervalFromScaled (13642690677/8565824000:ℚ) (27074478192393,27200782891659)⟩,⟨powerIntervalFromScaled (7862514383296349/15625000000000000:ℚ) (3650633728148,3656086895393), powerIntervalFromScaled (22291343226619611/40000000000000000:ℚ) (4240531449608,4245923613015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (31163019668176,31328980367621), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31411350137045,31579804596910)⟩,⟨powerIntervalFromScaled (14609295175408849/15625000000000000:ℚ) (9060844868588,9062168628750), powerIntervalFromScaled (39807430047623611/40000000000000000:ℚ) (9929440546643,9929544694628)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530)⟩ ![
    ⟨⟨powerIntervalFromScaled (32779239587/20557977600:ℚ) (27139607356166,27266522019269), powerIntervalFromScaled (657999489677/411159552000:ℚ) (27353976493978,27482904017258)⟩,⟨powerIntervalFromScaled (51438665221237743/100000000000000000:ℚ) (3770321034890,3775772558082), powerIntervalFromScaled (56731778274579619/100000000000000000:ℚ) (4353033434605,4358399605386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (27074478192393,27200782891659), powerIntervalFromScaled (164361940061/102789888000:ℚ) (27304916529485,27433382693324)⟩,⟨powerIntervalFromScaled (50787373583507743/100000000000000000:ℚ) (3700483254343,3705936432391), powerIntervalFromScaled (56236565035239619/100000000000000000:ℚ) (4297393616374,4302773187466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31411350137045,31579804596910), powerIntervalFromScaled (11742144531/6852659200:ℚ) (31660730871025,31831698963362)⟩,⟨powerIntervalFromScaled (94156093030027743/100000000000000000:ℚ) (9154361726768,9155559894787), powerIntervalFromScaled (100219727735619619/100000000000000000:ℚ) (10032209112085,10032256969980)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9502876675974,9505130695530), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (657999489677/411159552000:ℚ) (27353976493978,27482904017258), powerIntervalFromScaled (110069031269/68526592000:ℚ) (27569244329312,27700201125386)⟩,⟨powerIntervalFromScaled (517389200310033199/1000000000000000000:ℚ) (3802656995845,3808107101649), powerIntervalFromScaled (285350106332843997/500000000000000000:ℚ) (4391167596990,4396523974426)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (27304916529485,27433382693324), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27536395549355,27667042174526)⟩,⟨powerIntervalFromScaled (512483203860733199/1000000000000000000:ℚ) (3749867436787,3755319644654), powerIntervalFromScaled (283692158789843997/500000000000000000:ℚ) (4353782539194,4359148522345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11742144531/6852659200:ℚ) (31660730871025,31831698963362), powerIntervalFromScaled (88390909951/51394944000:ℚ) (31911162413597,32084664060304)⟩,⟨powerIntervalFromScaled (948064638014733199/1000000000000000000:ℚ) (9247291741095,9248363705137), powerIntervalFromScaled (504573253078743997/500000000000000000:ℚ) (10134291532899,10134492082631)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (110069031269/68526592000:ℚ) (27569244329312,27700201125386), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (250772216465487231/500000000000000000:ℚ) (3633014107923,3638467030874), powerIntervalFromScaled (595917512865297071/1000000000000000000:ℚ) (4678783472717,4684050478572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27536395549355,27667042174526), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (249129777467637231/500000000000000000:ℚ) (3598154145144,3603606211215), powerIntervalFromScaled (595917512865297071/1000000000000000000:ℚ) (4678783472717,4684050478572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (31911162413597,32084664060304), powerIntervalFromScaled (927505853/535364000:ℚ) (32415180089849,32593808809709)⟩,⟨powerIntervalFromScaled (467868120679737231/500000000000000000:ℚ) (9071388231078,9072697902757), powerIntervalFromScaled (1041544125604997071/1000000000000000000:ℚ) (10614507485909,10615446576807)⟩⟩])

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB4T9Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB4T9Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB4T9Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB4T9Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB4T9Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB4T9Pack4Fast.wy smallRowParametersB4T9Pack4Fast.wz smallRowParametersB4T9Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB4T10Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(157/50:ℚ), (63/20:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(2414697937/3212184000:ℚ),(649651937/803046000:ℚ)],![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)]⟩,(6978445273129/8000000000000:ℚ),(4622477273129/8000000000000:ℚ),(-10199/200000:ℚ)⟩

private def firstLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (747574441/3212184000:ℚ) (435247379462,441639210356)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (458137985980009753/500000000000000000:ℚ) (8795926210321,8797597952266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (409375663/1284873600:ℚ) (855091268694,864927799153)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (441643947346759753/500000000000000000:ℚ) (8335207722669,8337456305353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (371798021/1070728000:ℚ) (1028845150948,1039785449921)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (441643947346759753/500000000000000000:ℚ) (8335207722669,8337456305353)⟩⟩]

private theorem firstLLChecked : firstLL.check smallRowParametersB4T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (435247379462,441639210356), powerIntervalFromScaled (7463809213/25697472000:ℚ) (700810782875,709528874841)⟩,⟨powerIntervalFromScaled (400443521725436957/500000000000000000:ℚ) (7219566358914,7223051222805), powerIntervalFromScaled (893490789995036511/1000000000000000000:ℚ) (8476859353780,8478934499203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (409375663/1284873600:ℚ) (855091268694,864927799153), powerIntervalFromScaled (19157544079/51394944000:ℚ) (1198262003057,1210145509710)⟩,⟨powerIntervalFromScaled (375412689981986957/500000000000000000:ℚ) (6567189871308,6571281646544), powerIntervalFromScaled (851506401071836511/1000000000000000000:ℚ) (7898878769160,7901638936220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1028845150948,1039785449921), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1431952825499,1444956003360)⟩,⟨powerIntervalFromScaled (363672165299486957/500000000000000000:ℚ) (6268052256069,6272390786951), powerIntervalFromScaled (834131012846436511/1000000000000000000:ℚ) (7663512178416,7666533620108)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (700810782875,709528874841), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1034771638123,1045747018943)⟩,⟨powerIntervalFromScaled (415429013864125717/500000000000000000:ℚ) (7619430829597,7622500025451), powerIntervalFromScaled (230180894178386227/250000000000000000:ℚ) (8858643773546,8860234186712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19157544079/51394944000:ℚ) (1198262003057,1210145509710), powerIntervalFromScaled (10970030819/25697472000:ℚ) (1603919284966,1617630529542)⟩,⟨powerIntervalFromScaled (386834838334175717/500000000000000000:ℚ) (6862442861953,6866271300304), powerIntervalFromScaled (217744613673836227/250000000000000000:ℚ) (8165325320221,8167777203219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1431952825499,1444956003360), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1906968989157,1921723361100)⟩,⟨powerIntervalFromScaled (371630196756275717/500000000000000000:ℚ) (6470331037047,6474504963430), powerIntervalFromScaled (211902343112786227/250000000000000000:ℚ) (7845892665975,7848712567877)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB4T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1034771638123,1045747018943), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1228003795644,1240040842765)⟩,⟨powerIntervalFromScaled (54090709579636841/62500000000000000:ℚ) (8089409154580,8091950203217), powerIntervalFromScaled (11383532475144617/12500000000000000:ℚ) (8717253435309,8719026259910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10970030819/25697472000:ℚ) (1603919284966,1617630529542), powerIntervalFromScaled (9332528167/20557977600:ℚ) (1830588289634,1845102471650)⟩,⟨powerIntervalFromScaled (50309074399105591/62500000000000000:ℚ) (7273306262183,7276737129629), powerIntervalFromScaled (10672097916590867/12500000000000000:ℚ) (7929678453388,7932403655947)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1906968989157,1921723361100), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2171903724099,2187384006976)⟩,⟨powerIntervalFromScaled (48169814803318091/62500000000000000:ℚ) (6824048997866,6827912760802), powerIntervalFromScaled (10293285786352117/12500000000000000:ℚ) (7520129762895,7523305147620)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1228003795644,1240040842765), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1439024140026,1452058260660)⟩,⟨powerIntervalFromScaled (867735117812011193/1000000000000000000:ℚ) (8120749869202,8123254234495), powerIntervalFromScaled (912394829334900251/1000000000000000000:ℚ) (8741312659707,8743054682889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9332528167/20557977600:ℚ) (1830588289634,1845102471650), powerIntervalFromScaled (24722579197/51394944000:ℚ) (2073350692663,2088579602906)⟩,⟨powerIntervalFromScaled (804082983587411193/1000000000000000000:ℚ) (7261877895680,7265320295387), powerIntervalFromScaled (852136379935900251/1000000000000000000:ℚ) (7907454960085,7910205409080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2171903724099,2187384006976), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2455349042169,2471439143794)⟩,⟨powerIntervalFromScaled (765797029498611193/1000000000000000000:ℚ) (6760225613863,6764147389731), powerIntervalFromScaled (818004836489400251/1000000000000000000:ℚ) (7447106884631,7450359120724)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1439024140026,1452058260660), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1668030715465,1681983376283)⟩,⟨powerIntervalFromScaled (216478684031850363/250000000000000000:ℚ) (8095765160544,8098298784171), powerIntervalFromScaled (455020775838662091/500000000000000000:ℚ) (8708251280268,8710035604487)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24722579197/51394944000:ℚ) (2073350692663,2088579602906), powerIntervalFromScaled (52227675953/102789888000:ℚ) (2332346990491,2348192297486)⟩,⟨powerIntervalFromScaled (199823461001775363/250000000000000000:ℚ) (7198503181183,7202009047573), powerIntervalFromScaled (423304448206812091/500000000000000000:ℚ) (7832307987444,7835143119150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2455349042169,2471439143794), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2757464110796,2774036354744)⟩,⟨powerIntervalFromScaled (189177359570325363/250000000000000000:ℚ) (6642842991941,6646869129495), powerIntervalFromScaled (404204530731512091/500000000000000000:ℚ) (7319276765627,7322660976663)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1668030715465,1681983376283), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1915209920295,1929989343556)⟩,⟨powerIntervalFromScaled (860003596043911359/1000000000000000000:ℚ) (8014804169661,8017431817024), powerIntervalFromScaled (903638871900750551/1000000000000000000:ℚ) (8618501788689,8620400006394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52227675953/102789888000:ℚ) (2332346990491,2348192297486), powerIntervalFromScaled (404486717/755808000:ℚ) (2607711106187,2624064759698)⟩,⟨powerIntervalFromScaled (790596054429711359/1000000000000000000:ℚ) (7083858803220,7087477377588), powerIntervalFromScaled (837207244398150551/1000000000000000000:ℚ) (7705017357614,7707993492985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2757464110796,2774036354744), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3078400756608,3095316338256)⟩,⟨powerIntervalFromScaled (743470896573911359/1000000000000000000:ℚ) (6473020023018,6477191697541), powerIntervalFromScaled (794695532367650551/1000000000000000000:ℚ) (7137820430307,7141386293820)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB4T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB4T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1915209920295,1929989343556), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2464781713554,2480889383525)⟩,⟨powerIntervalFromScaled (410776926002948207/500000000000000000:ℚ) (7494563326198,7497765737664), powerIntervalFromScaled (905327012844397189/1000000000000000000:ℚ) (8642136533010,8644004891388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (404486717/755808000:ℚ) (2607711106187,2624064759698), powerIntervalFromScaled (6057522863/10278988800:ℚ) (3208049336150,3225058463821)⟩,⟨powerIntervalFromScaled (373568471988148207/500000000000000000:ℚ) (6519907466620,6524039610673), powerIntervalFromScaled (836076894255197189/1000000000000000000:ℚ) (7689758133290,7692750963910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3078400756608,3095316338256), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3777313481165,3794456856548)⟩,⟨powerIntervalFromScaled (345098552351798207/500000000000000000:ℚ) (5803993717673,5808672832845), powerIntervalFromScaled (789007929213097189/1000000000000000000:ℚ) (7062989309280,7066628106543)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2464781713554,2480889383525), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3089045181304,3105969386702)⟩,⟨powerIntervalFromScaled (392865216496138609/500000000000000000:ℚ) (7019981904604,7023662088680), powerIntervalFromScaled (434156559640910807/500000000000000000:ℚ) (8128688056726,8131183102183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6057522863/10278988800:ℚ) (3208049336150,3225058463821), powerIntervalFromScaled (16535065937/25697472000:ℚ) (3875327307189,3892451708994)⟩,⟨powerIntervalFromScaled (353541100381538609/500000000000000000:ℚ) (6013519714380,6018051601928), powerIntervalFromScaled (396993178511110807/500000000000000000:ℚ) (7128476194808,7132051229313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3777313481165,3794456856548), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4553179285493,4569871465870)⟩,⟨powerIntervalFromScaled (319670112537738609/500000000000000000:ℚ) (5187434238603,5192480019578), powerIntervalFromScaled (368529971260360807/500000000000000000:ℚ) (6391285730996,6395525111088)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3089045181304,3105969386702), powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723)⟩,⟨powerIntervalFromScaled (656222298661971281/1000000000000000000:ℚ) (5389652804086,5394589690703), powerIntervalFromScaled (409392740934912769/500000000000000000:ℚ) (7457537218102,7460778541632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16535065937/25697472000:ℚ) (3875327307189,3892451708994), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5414198230170,5429671167653)⟩,⟨powerIntervalFromScaled (571553144568971281/1000000000000000000:ℚ) (4400800424806,4406154250651), powerIntervalFromScaled (370078634640662769/500000000000000000:ℚ) (6430732751438,6434939647054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4553179285493,4569871465870), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (479200633273471281/1000000000000000000:ℚ) (3398023992158,3403461305533), powerIntervalFromScaled (336186035725462769/500000000000000000:ℚ) (5585389120188,5590209898448)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB4T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB4T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB4T10Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723), powerIntervalFromScaled (5944789937/6424368000:ℚ) (8463658298199,8470227211579)⟩,⟨powerIntervalFromScaled (2806672788421/10000000000000:ℚ) (1550020626659,1554306989141), powerIntervalFromScaled (364553570625051793/500000000000000000:ℚ) (6290355079328,6294675929609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5414198230170,5429671167653), powerIntervalFromScaled (12441309307/12848736000:ℚ) (9330656792860,9333663905058)⟩,⟨powerIntervalFromScaled (971618047471/5000000000000:ℚ) (903776160009,906999877959), powerIntervalFromScaled (322158693312301793/500000000000000000:ℚ) (5246795936632,5251810941614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10872370963368,10876621148523)⟩,⟨powerIntervalFromScaled (400278851477/10000000000000:ℚ) (88973582405,89598091490), powerIntervalFromScaled (275881437831351793/500000000000000000:ℚ) (4179035530324,4184440040736)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/6424368000:ℚ) (8463658298199,8470227211579), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13642979633513,13662798009297)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (268587119622563043/500000000000000000:ℚ) (4017915272788,4023345725225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12441309307/12848736000:ℚ) (9330656792860,9333663905058), powerIntervalFromScaled (7611913433/6424368000:ℚ) (14376055510883,14400460338171)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (225237194889513043/500000000000000000:ℚ) (3103371063945,3108754549606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10872370963368,10876621148523), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16698392947222,16738448967131)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (488906840160350551/1000000000000000000:ℚ) (3499489308915,3504936221606)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB4T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13642979633513,13662798009297), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16724525688807,16764766900530)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (147351953253859753/500000000000000000:ℚ) (1665081039107,1669508496393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7611913433/6424368000:ℚ) (14376055510883,14400460338171), powerIntervalFromScaled (33230171291/25697472000:ℚ) (17334617448168,17379236114307)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (178075413942709753/500000000000000000:ℚ) (2198452649914,2203391213209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16698392947222,16738448967131), powerIntervalFromScaled (5936833139/4282912000:ℚ) (20113404146035,20179190350071)⟩,⟨powerIntervalFromScaled (129697719696388077/1000000000000000000:ℚ) (499361139837,501582910847), powerIntervalFromScaled (318073125730909753/500000000000000000:ℚ) (5149453788637,5154518733661)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16724525688807,16764766900530), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20142258988553,20208274944147)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (482619908291456177/1000000000000000000:ℚ) (3433659379225,3439100568540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33230171291/25697472000:ℚ) (17334617448168,17379236114307), powerIntervalFromScaled (720253777/513949440:ℚ) (20589671373856,20659274515740)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (527719865450756177/1000000000000000000:ℚ) (3914582279088,3920024355826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (20113404146035,20179190350071), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23868689684551,23965921495329)⟩,⟨powerIntervalFromScaled (54872985677693547/200000000000000000:ℚ) (1499219844990,1503439934034), powerIntervalFromScaled (858384563409656177/1000000000000000000:ℚ) (7992674598793,7995327736190)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB4T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20142258988553,20208274944147), powerIntervalFromScaled (37128082913/25697472000:ℚ) (21978494719317,22059520395127)⟩,⟨powerIntervalFromScaled (81706811424075307/500000000000000000:ℚ) (700915960093,703680992675), powerIntervalFromScaled (9414536791496657/20000000000000000:ℚ) (3310223069257,3315648458035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (720253777/513949440:ℚ) (20589671373856,20659274515740), powerIntervalFromScaled (4400464427/3023232000:ℚ) (22329441611728,22413420202346)⟩,⟨powerIntervalFromScaled (104077430689225307/500000000000000000:ℚ) (999713608591,1003129610777), powerIntervalFromScaled (10122336405934657/20000000000000000:ℚ) (3681715251250,3687168542709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23868689684551,23965921495329), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25875143983080,25990350352895)⟩,⟨powerIntervalFromScaled (268028346223975307/500000000000000000:ℚ) (4005656246986,4011088286264), powerIntervalFromScaled (17276196707032657/20000000000000000:ℚ) (8066906016994,8069473294098)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (21978494719317,22059520395127), powerIntervalFromScaled (25246459837/17131648000:ℚ) (22928670844118,23017751294661)⟩,⟨powerIntervalFromScaled (71552879501032193/250000000000000000:ℚ) (1595153854647,1599497022433), powerIntervalFromScaled (452462782199636307/1000000000000000000:ℚ) (3123491106032,3128879543188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4400464427/3023232000:ℚ) (22329441611728,22413420202346), powerIntervalFromScaled (152398308077/102789888000:ℚ) (23227564282841,23319217234617)⟩,⟨powerIntervalFromScaled (80326551811307193/250000000000000000:ℚ) (1890198819008,1894868906969), powerIntervalFromScaled (482609376195236307/1000000000000000000:ℚ) (3433549432966,3438990611168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25875143983080,25990350352895), powerIntervalFromScaled (81624493463/51394944000:ℚ) (26910775814884,27035550634872)⟩,⟨powerIntervalFromScaled (168969111095107193/250000000000000000:ℚ) (5628155059127,5632949104902), powerIntervalFromScaled (854242716220736307/1000000000000000000:ℚ) (7936150991552,7938868823809)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (25246459837/17131648000:ℚ) (22928670844118,23017751294661), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23900298574108,23997807552678)⟩,⟨powerIntervalFromScaled (39722500654873093/125000000000000000:ℚ) (1859839346520,1864479143739), powerIntervalFromScaled (244736795272042407/500000000000000000:ℚ) (3505443240526,3510890579881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (152398308077/102789888000:ℚ) (23227564282841,23319217234617), powerIntervalFromScaled (38795206409/25697472000:ℚ) (24144577146249,24244234748529)⟩,⟨powerIntervalFromScaled (43458668638910593/125000000000000000:ℚ) (2122062556347,2126940935671), powerIntervalFromScaled (257058155064592407/500000000000000000:ℚ) (3767413902339,3772865532887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (26910775814884,27035550634872), powerIntervalFromScaled (20776926787/12848736000:ℚ) (27968085179560,28102822650427)⟩,⟨powerIntervalFromScaled (89498812789448093/125000000000000000:ℚ) (6125011609934,6129460725992), powerIntervalFromScaled (449987550159492407/500000000000000000:ℚ) (8567278290456,8569240892720)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB4T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23900298574108,23997807552678), powerIntervalFromScaled (78705806881/51394944000:ℚ) (24893436235642,24999752756646)⟩,⟨powerIntervalFromScaled (21803550740962179/62500000000000000:ℚ) (2132705796702,2137592802447), powerIntervalFromScaled (263009491233961971/500000000000000000:ℚ) (3896083420404,3901527154823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38795206409/25697472000:ℚ) (24144577146249,24244234748529), powerIntervalFromScaled (31592668639/20557977600:ℚ) (25080528115450,25188524982265)⟩,⟨powerIntervalFromScaled (23330291816843429/62500000000000000:ℚ) (2355368795212,2360418785597), powerIntervalFromScaled (272448102514911971/500000000000000000:ℚ) (4102947169614,4108365099675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (27968085179560,28102822650427), powerIntervalFromScaled (28196973611/17131648000:ℚ) (29047126800453,29192226103269)⟩,⟨powerIntervalFromScaled (47227217025037179/62500000000000000:ℚ) (6629014108294,6633052339646), powerIntervalFromScaled (472633158565111971/500000000000000000:ℚ) (9207270529076,9208397014263)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (24893436235642,24999752756646), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25908141199366,26023649464131)⟩,⟨powerIntervalFromScaled (189717391041798461/500000000000000000:ℚ) (2412527381667,2417614053853), powerIntervalFromScaled (562090691775507253/1000000000000000000:ℚ) (4294310997202,4299691279648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31592668639/20557977600:ℚ) (25080528115450,25188524982265), powerIntervalFromScaled (80372930377/51394944000:ℚ) (26035464370633,26152139383737)⟩,⟨powerIntervalFromScaled (199071985032198461/500000000000000000:ℚ) (2589065353462,2594252847260), powerIntervalFromScaled (574939683736107253/1000000000000000000:ℚ) (4439113518000,4444456886888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (29047126800453,29192226103269), powerIntervalFromScaled (43037067259/25697472000:ℚ) (30147954567263,30303819798096)⟩,⟨powerIntervalFromScaled (397401919282348461/500000000000000000:ℚ) (7139247837420,7142812298396), powerIntervalFromScaled (990107725172007253/1000000000000000000:ℚ) (9855187738262,9855400684772)⟩⟩])

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB4T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25908141199366,26023649464131), powerIntervalFromScaled (81672234251/51394944000:ℚ) (26944469913447,27069559238425)⟩,⟨powerIntervalFromScaled (799818445986653/1953125000000000:ℚ) (2698206004532,2703446822259), powerIntervalFromScaled (7471009842036637/12500000000000000:ℚ) (4699110907777,4704370587212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80372930377/51394944000:ℚ) (26035464370633,26152139383737), powerIntervalFromScaled (163528378313/102789888000:ℚ) (27009432382525,27135128636147)⟩,⟨powerIntervalFromScaled (13194980045995823/31250000000000000:ℚ) (2822189381906,2827482850142), powerIntervalFromScaled (7552971589189137/12500000000000000:ℚ) (4774946501082,4780177703354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (30147954567263,30303819798096), powerIntervalFromScaled (87557348203/51394944000:ℚ) (31270621563040,31437661669540)⟩,⟨powerIntervalFromScaled (26046511910464573/31250000000000000:ℚ) (7654850672270,7657881526821), powerIntervalFromScaled (12931137880930387/12500000000000000:ℚ) (10509362467574,10510137040194)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (26944469913447,27069559238425), powerIntervalFromScaled (3231915337/2015488000:ℚ) (27470760572469,27600788000628)⟩,⟨powerIntervalFromScaled (476438542256933199/1000000000000000000:ℚ) (3369324312425,3374758102015), powerIntervalFromScaled (57910618108279619/100000000000000000:ℚ) (4486395397053,4491725186502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163528378313/102789888000:ℚ) (27009432382525,27135128636147), powerIntervalFromScaled (65967854837/41115955200:ℚ) (27503567630950,27633904466865)⟩,⟨powerIntervalFromScaled (482934789164733199/1000000000000000000:ℚ) (3436946989467,3442388508673), powerIntervalFromScaled (58241782770649619/100000000000000000:ℚ) (4524089941534,4529408376027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (31270621563040,31437661669540), powerIntervalFromScaled (176597910091/102789888000:ℚ) (31840161146018,32012943544962)⟩,⟨powerIntervalFromScaled (909053707216233199/1000000000000000000:ℚ) (8694384871685,8696186882324), powerIntervalFromScaled (102032173551619619/100000000000000000:ℚ) (10299139097159,10299589439821)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3231915337/2015488000:ℚ) (27470760572469,27600788000628), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (245848028623337231/500000000000000000:ℚ) (3528822186542,3534271056591), powerIntervalFromScaled (595917512865297071/1000000000000000000:ℚ) (4678783472717,4684050478572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65967854837/41115955200:ℚ) (27503567630950,27633904466865), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (247488381547387231/500000000000000000:ℚ) (3563423447503,3568874162362), powerIntervalFromScaled (595917512865297071/1000000000000000000:ℚ) (4678783472717,4684050478572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (31840161146018,32012943544962), powerIntervalFromScaled (927505853/535364000:ℚ) (32415180089849,32593808809709)⟩,⟨powerIntervalFromScaled (464318057300787231/500000000000000000:ℚ) (8970571961921,8972015603422), powerIntervalFromScaled (1041544125604997071/1000000000000000000:ℚ) (10614507485909,10615446576807)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB4T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB4T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB4T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB4T10Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB4T10Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB4T10Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1414356026345,1427281494025)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9562207107154657/20000000000000000:ℚ) (3386686131202,3392122095578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (51813019/171316480:ℚ) (764496452899,773693729655)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10213633125044657/20000000000000000:ℚ) (3730541488003,3735994190977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (94731438099,96806782388), powerIntervalFromScaled (1017471559/3212184000:ℚ) (844407354693,854170933291)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10213633125044657/20000000000000000:ℚ) (3730541488003,3735994190977)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1414356026345,1427281494025), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2152096934477,2167528402941)⟩,⟨powerIntervalFromScaled (60330334698173547/200000000000000000:ℚ) (1722995414902,1727489375675), powerIntervalFromScaled (575736811242256177/1000000000000000000:ℚ) (4448147064044,4453487895869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/171316480:ℚ) (764496452899,773693729655), powerIntervalFromScaled (10186650787/25697472000:ℚ) (1367738858715,1380453479156)⟩,⟨powerIntervalFromScaled (76071833173873547/200000000000000000:ℚ) (2421156180271,2426248214467), powerIntervalFromScaled (640722768586856177/1000000000000000000:ℚ) (5203901999159,5208939342756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (844407354693,854170933291), powerIntervalFromScaled (536919011/1284873600:ℚ) (1531983217499,1545409309083)⟩,⟨powerIntervalFromScaled (72772716575333547/200000000000000000:ℚ) (2268661542750,2273651946174), powerIntervalFromScaled (632731678407456177/1000000000000000000:ℚ) (5108948571885,5114033497809)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2152096934477,2167528402941), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3057170854357,3074068724046)⟩,⟨powerIntervalFromScaled (407831552569588077/1000000000000000000:ℚ) (2682023108799,2687256439541), powerIntervalFromScaled (329198761503509753/500000000000000000:ℚ) (5415886879302,5420808806657)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10186650787/25697472000:ℚ) (1367738858715,1380453479156), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2160887969683,2176341208353)⟩,⟨powerIntervalFromScaled (497604304138888077/1000000000000000000:ℚ) (3591213272634,3596665108526), powerIntervalFromScaled (368416665291609753/500000000000000000:ℚ) (6388402676291,6392644416464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1531983217499,1545409309083), powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778)⟩,⟨powerIntervalFromScaled (469508444696388077/1000000000000000000:ℚ) (3297659026678,3303082429016), powerIntervalFromScaled (360204447352409753/500000000000000000:ℚ) (6180551479415,6184958238346)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3057170854357,3074068724046), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3573780654385,3590925280611)⟩,⟨powerIntervalFromScaled (256373701436936957/500000000000000000:ℚ) (3752704282048,3758156404803), powerIntervalFromScaled (631298442505536511/1000000000000000000:ℚ) (5091977256451,5097070413066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2160887969683,2176341208353), powerIntervalFromScaled (5523479077/10278988800:ℚ) (2630655563378,2647045251190)⟩,⟨powerIntervalFromScaled (303567702907986957/500000000000000000:ℚ) (4808583148183,4813801146864), powerIntervalFromScaled (720926730972936511/1000000000000000000:ℚ) (6187071206601,6191472944727)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2441236301647,2457299802778), powerIntervalFromScaled (7318145921/12848736000:ℚ) (2981346246793,2998175219744)⟩,⟨powerIntervalFromScaled (286011204480286957/500000000000000000:ℚ) (4406103060873,4411455468801), powerIntervalFromScaled (692891897776536511/1000000000000000000:ℚ) (5837274292832,5841930760467)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3573780654385,3590925280611), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3848314403473,3865445197719)⟩,⟨powerIntervalFromScaled (274444104925325717/500000000000000000:ℚ) (4147127694087,4152538084026), powerIntervalFromScaled (607721315985614249/1000000000000000000:ℚ) (4815393607084,4820608889925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5523479077/10278988800:ℚ) (2630655563378,2647045251190), powerIntervalFromScaled (57649488707/102789888000:ℚ) (2884143694677,2900871180688)⟩,⟨powerIntervalFromScaled (322672805776875717/500000000000000000:ℚ) (5259086171464,5264094679974), powerIntervalFromScaled (702033825086314249/1000000000000000000:ℚ) (5950626994933,5955204227780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (2981346246793,2998175219744), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3273135551641,3290182383623)⟩,⟨powerIntervalFromScaled (303207245630125717/500000000000000000:ℚ) (4800207648812,4805428967846), powerIntervalFromScaled (666964756744814249/1000000000000000000:ℚ) (5519604660925,5524465612646)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3848314403473,3865445197719), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4133742777037,4150762630874)⟩,⟨powerIntervalFromScaled (68568988454274689/125000000000000000:ℚ) (4143399942807,4148810995978), powerIntervalFromScaled (151493303663436227/250000000000000000:ℚ) (4795083244606,4800306584474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57649488707/102789888000:ℚ) (2884143694677,2900871180688), powerIntervalFromScaled (5005348887/8565824000:ℚ) (3150142473794,3167112893467)⟩,⟨powerIntervalFromScaled (80864610171862189/125000000000000000:ℚ) (5277885028748,5282883518177), powerIntervalFromScaled (175597571383336227/250000000000000000:ℚ) (5955060869746,5959634937911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3273135551641,3290182383623), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3579542215500,3596687533759)⟩,⟨powerIntervalFromScaled (75494927168212189/125000000000000000:ℚ) (4771719803333,4776952253796), powerIntervalFromScaled (165872774959236227/250000000000000000:ℚ) (5477475908791,5482361979035)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4133742777037,4150762630874), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4430120302542,4446928010445)⟩,⟨powerIntervalFromScaled (34047664781636841/62500000000000000:ℚ) (4101471540324,4106889710107), powerIntervalFromScaled (7509818551502117/12500000000000000:ℚ) (4734970698870,4740217136610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/8565824000:ℚ) (3150142473794,3167112893467), powerIntervalFromScaled (62478884581/102789888000:ℚ) (3428729157947,3445841935004)⟩,⟨powerIntervalFromScaled (40304452753143091/62500000000000000:ℚ) (5253414982380,5258426493903), powerIntervalFromScaled (8739318930555867/12500000000000000:ℚ) (5914739223690,5919341891174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3579542215500,3596687533759), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3900657806153,3917775418066)⟩,⟨powerIntervalFromScaled (37354868484005591/62500000000000000:ℚ) (4699077549560,4704337241125), powerIntervalFromScaled (8202569253423367/12500000000000000:ℚ) (5389450848750,5394387849794)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4430120302542,4446928010445), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4737500010492,4753990366258)⟩,⟨powerIntervalFromScaled (537541907252211193/1000000000000000000:ℚ) (4021951045970,4027380963878), powerIntervalFromScaled (592183178645100251/1000000000000000000:ℚ) (4635825991150,4641108048869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62478884581/102789888000:ℚ) (3428729157947,3445841935004), powerIntervalFromScaled (32446791259/51394944000:ℚ) (3719978406690,3737127417334)⟩,⟨powerIntervalFromScaled (639228202144611193/1000000000000000000:ℚ) (5186100638563,5191147099432), powerIntervalFromScaled (692322293104600251/1000000000000000000:ℚ) (5830234650412,5834895932022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3900657806153,3917775418066), powerIntervalFromScaled (574496653/856582400:ℚ) (4236570769918,4253527862066)⟩,⟨powerIntervalFromScaled (587588157671411193/1000000000000000000:ℚ) (4583141199143,4588440911749), powerIntervalFromScaled (645129428284000251/1000000000000000000:ℚ) (5256501401568,5261511279891)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4737500010492,4753990366258), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5055933521102,5071997409103)⟩,⟨powerIntervalFromScaled (131728333211350363/250000000000000000:ℚ) (3905806925279,3911249804556), powerIntervalFromScaled (290096982315362091/500000000000000000:ℚ) (4498765924076,4504092038586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32446791259/51394944000:ℚ) (3719978406690,3737127417334), powerIntervalFromScaled (263954041/403097600:ℚ) (4023962464844,4041036191318)⟩,⟨powerIntervalFromScaled (157502363655975363/250000000000000000:ℚ) (5076729387929,5081829867989), powerIntervalFromScaled (340973062505462091/500000000000000000:ℚ) (5702472254523,5707218703296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4236570769918,4253527862066), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4587366654393,4604023978522)⟩,⟨powerIntervalFromScaled (143427668975875363/250000000000000000:ℚ) (4425197100561,4430544324570), powerIntervalFromScaled (315143444344062091/500000000000000000:ℚ) (5080010018173,5085108928287)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5055933521102,5071997409103), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5385471123464,5400995605176)⟩,⟨powerIntervalFromScaled (512902969881911359/1000000000000000000:ℚ) (3754375007277,3759827078420), powerIntervalFromScaled (564848591337050551/1000000000000000000:ℚ) (4325262273971,4330635265662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263954041/403097600:ℚ) (4023962464844,4041036191318), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4340751326310,4357633000829)⟩,⟨powerIntervalFromScaled (617239230316611359/1000000000000000000:ℚ) (4926455969726,4931624965384), powerIntervalFromScaled (668045696962850551/1000000000000000000:ℚ) (5532735334680,5537588359994)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4587366654393,4604023978522), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4953128307624,4969340354795)⟩,⟨powerIntervalFromScaled (556068494920011359/1000000000000000000:ℚ) (4226971894024,4232366894064), powerIntervalFromScaled (611705278007950551/1000000000000000000:ℚ) (4861783386253,4866979791624)⟩⟩]))

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5385471123464,5400995605176), powerIntervalFromScaled (20385236771/25697472000:ℚ) (6078053533446,6092145502244)⟩,⟨powerIntervalFromScaled (230214120066998207/500000000000000000:ℚ) (3204505316672,3209911760473), powerIntervalFromScaled (558300892527497189/1000000000000000000:ℚ) (4251894610545,4257284347341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4340751326310,4357633000829), powerIntervalFromScaled (12425395711/17131648000:ℚ) (5013013049579,5029139985037)⟩,⟨powerIntervalFromScaled (283364395927348207/500000000000000000:ℚ) (4346403874998,4351771697977), powerIntervalFromScaled (662772872242897189/1000000000000000000:ℚ) (5468778027842,5473669224424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4953128307624,4969340354795), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5729867870134,5744728601627)⟩,⟨powerIntervalFromScaled (247584965097848207/500000000000000000:ℚ) (3565464110331,3570914918401), powerIntervalFromScaled (601535174111497189/1000000000000000000:ℚ) (4743642753921,4748885928893)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (20385236771/25697472000:ℚ) (6078053533446,6092145502244), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6815625543845,6827789350742)⟩,⟨powerIntervalFromScaled (206774218294138609/500000000000000000:ℚ) (2737367486185,2742625828377), powerIntervalFromScaled (253492968646310807/500000000000000000:ℚ) (3690995672786,3696448925833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12425395711/17131648000:ℚ) (5013013049579,5029139985037), powerIntervalFromScaled (3969088507/5139494400:ℚ) (5737283762020,5752129122799)⟩,⟨powerIntervalFromScaled (260557229691288609/500000000000000000:ℚ) (3842898222072,3848345995554), powerIntervalFromScaled (306744992839660807/500000000000000000:ℚ) (4882610646264,4887798362811)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5729867870134,5744728601627), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6567404623520,6580260784978)⟩,⟨powerIntervalFromScaled (219150646582338609/500000000000000000:ℚ) (2981102039900,2986451232869), powerIntervalFromScaled (270902251811910807/500000000000000000:ℚ) (4068834252532,4074257522866)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6815625543845,6827789350742), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (271132542385171281/1000000000000000000:ℚ) (1473374865539,1477560263279), powerIntervalFromScaled (223063722807862769/500000000000000000:ℚ) (3059529949846,3064901975201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3969088507/5139494400:ℚ) (5737283762020,5752129122799), powerIntervalFromScaled (927505853/1070728000:ℚ) (7343796316998,7354349213650)⟩,⟨powerIntervalFromScaled (379085339969271281/1000000000000000000:ℚ) (2409268018482,2414352653378), powerIntervalFromScaled (276980811899112769/500000000000000000:ℚ) (4203493411356,4208893170592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6567404623520,6580260784978), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (271132542385171281/1000000000000000000:ℚ) (1473374865539,1477560263279), powerIntervalFromScaled (235474768824112769/500000000000000000:ℚ) (3312521167723,3317946912190)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12193734828114,12205041333519)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7343796316998,7354349213650), powerIntervalFromScaled (796751069/755808000:ℚ) (11195149681543,11201057231854)⟩,⟨powerIntervalFromScaled (37921384073/5000000000000:ℚ) (7748539748,7831189729), powerIntervalFromScaled (225678788970901793/500000000000000000:ℚ) (3112302710755,3117688418254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12884759568122,12900029227362)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12193734828114,12205041333519), powerIntervalFromScaled (894817157/755808000:ℚ) (14351947290063,14376198439810)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (252681787428250551/1000000000000000000:ℚ) (1328626420698,1332604742406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (796751069/755808000:ℚ) (11195149681543,11201057231854), powerIntervalFromScaled (9834744761/8565824000:ℚ) (13439621733322,13458200212905)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (160881964737750551/1000000000000000000:ℚ) (685040753505,687766499337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12884759568122,12900029227362), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15488970219278,15520671269012)⟩,⟨powerIntervalFromScaled (1409462147680591/62500000000000000:ℚ) (38337894621,38655165682), powerIntervalFromScaled (367129070348450551/1000000000000000000:ℚ) (2298598197197,2303609719579)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14351947290063,14376198439810), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16698392947222,16738448967131)⟩,⟨powerIntervalFromScaled (25827329970636957/500000000000000000:ℚ) (129347729286,130183453719), powerIntervalFromScaled (102317387928536227/250000000000000000:ℚ) (2695910274142,2701150038529)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9834744761/8565824000:ℚ) (13439621733322,13458200212905), powerIntervalFromScaled (1595946611/1284873600:ℚ) (15903694309953,15938211989403)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (82311463485336227/250000000000000000:ℚ) (1959126675132,1963862868570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15488970219278,15520671269012), powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503)⟩,⟨powerIntervalFromScaled (82678476431386957/500000000000000000:ℚ) (713180255979,715975273088), powerIntervalFromScaled (143906254512836227/250000000000000000:ℚ) (4446879801314,4452220990689)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16698392947222,16738448967131), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17942793616009,17991876606418)⟩,⟨powerIntervalFromScaled (212955275344276459/1000000000000000000:ℚ) (1033723713492,1037204528545), powerIntervalFromScaled (208707438548259753/500000000000000000:ℚ) (2775001454941,2780275855575)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (15903694309953,15938211989403), powerIntervalFromScaled (22084187459/17131648000:ℚ) (17218847690453,17262627820499)⟩,⟨powerIntervalFromScaled (133485411617376459/1000000000000000000:ℚ) (520904384541,523189272509), powerIntervalFromScaled (172244999252309753/500000000000000000:ℚ) (2093649651099,2098504612856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503), powerIntervalFromScaled (1041916289/755808000:ℚ) (19877495989653,19941411155327)⟩,⟨powerIntervalFromScaled (378103781140076459/1000000000000000000:ℚ) (2400120202958,2405199085001), powerIntervalFromScaled (306184165993709753/500000000000000000:ℚ) (4869517812303,4874711006377)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896)⟩ ![
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17942793616009,17991876606418), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18582887518070,18636773900850)⟩,⟨powerIntervalFromScaled (580108009715373/1953125000000000:ℚ) (1684278042456,1688727869764), powerIntervalFromScaled (408681996613796429/1000000000000000000:ℚ) (2690233328464,2695470475678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22084187459/17131648000:ℚ) (17218847690453,17262627820499), powerIntervalFromScaled (134919822691/102789888000:ℚ) (17897331796287,17946077676489)⟩,⟨powerIntervalFromScaled (1754849284520867/7812500000000000:ℚ) (1117863942840,1121498077282), powerIntervalFromScaled (339612374177696429/1000000000000000000:ℚ) (2050297678050,2055115805469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19877495989653,19941411155327), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20665746786144,20735964455616)⟩,⟨powerIntervalFromScaled (3831918268270867/7812500000000000:ℚ) (3516082154886,3521530219351), powerIntervalFromScaled (618601052090396429/1000000000000000000:ℚ) (4942412591967,4947574630867)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18582887518070,18636773900850), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19234947141163,19293833447894)⟩,⟨powerIntervalFromScaled (318147176781188077/1000000000000000000:ℚ) (1862993268559,1867636246560), powerIntervalFromScaled (86808169897932601/200000000000000000:ℚ) (2938680578347,2944016152303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (134919822691/102789888000:ℚ) (17897331796287,17946077676489), powerIntervalFromScaled (34333630157/25697472000:ℚ) (18589801454270,18643740293835)⟩,⟨powerIntervalFromScaled (249591604602888077/1000000000000000000:ℚ) (1304853444162,1308795584199), powerIntervalFromScaled (73806306816752601/200000000000000000:ℚ) (2316096727334,2321120326015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20665746786144,20735964455616), powerIntervalFromScaled (122414859/85658240:ℚ) (21470347734382,21547144703041)⟩,⟨powerIntervalFromScaled (526433103588588077/1000000000000000000:ℚ) (3900584844717,3906028187717), powerIntervalFromScaled (131874395000872601/200000000000000000:ℚ) (5427652310165,5432567467447)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774)⟩ ![
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19234947141163,19293833447894), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19898999513854,19963084684733)⟩,⟨powerIntervalFromScaled (168980072830685397/500000000000000000:ℚ) (2035678430014,2040483831085), powerIntervalFromScaled (458100882350056177/1000000000000000000:ℚ) (3180766208744,3186167693954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34333630157/25697472000:ℚ) (18589801454270,18643740293835), powerIntervalFromScaled (9316614571/6852659200:ℚ) (19296291441715,19355653542633)⟩,⟨powerIntervalFromScaled (136722788486035397/500000000000000000:ℚ) (1491854487960,1496064758434), powerIntervalFromScaled (397357768140056177/1000000000000000000:ℚ) (2581567233917,2586750817187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21470347734382,21547144703041), powerIntervalFromScaled (37374109637/25697472000:ℚ) (22291339742314,22374996473508)⟩,⟨powerIntervalFromScaled (280750102491635397/500000000000000000:ℚ) (4287693305473,4293075103968), powerIntervalFromScaled (699292061227556177/1000000000000000000:ℚ) (5916558427923,5921159813827)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774), powerIntervalFromScaled (43/64:ℚ) (4252753742439,4269699893376)⟩ ![
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19898999513854,19963084684733), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20235531326502,20302291276973)⟩,⟨powerIntervalFromScaled (5948752564207529/15625000000000000:ℚ) (2424528635219,2429622752690), powerIntervalFromScaled (111654751588413739/250000000000000000:ℚ) (3064477618390,3069850983441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9316614571/6852659200:ℚ) (19296291441715,19355653542633), powerIntervalFromScaled (281913135067/205579776000:ℚ) (19654804783701,19716965834103)⟩,⟨powerIntervalFromScaled (10014042402980683/31250000000000000:ℚ) (1882807219752,1887469999881), powerIntervalFromScaled (97021615516663739/250000000000000000:ℚ) (2493670134520,2498805444111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (22291339742314,22374996473508), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22707995007936,22795187927330)⟩,⟨powerIntervalFromScaled (9686784171176279/15625000000000000:ℚ) (4958283695232,4963438738993), powerIntervalFromScaled (173977167847338739/250000000000000000:ℚ) (5874603128194,5879233859316)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4252753742439,4269699893376), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20235531326502,20302291276973), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20575071295603,20644556651187)⟩,⟨powerIntervalFromScaled (48761605589896327/125000000000000000:ℚ) (2512609435686,2517755529532), powerIntervalFromScaled (457186878337596409/1000000000000000000:ℚ) (3171458730620,3176858200171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (281913135067/205579776000:ℚ) (19654804783701,19716965834103), powerIntervalFromScaled (71081958251/51394944000:ℚ) (20016836013936,20081854731117)⟩,⟨powerIntervalFromScaled (41502523804883827/125000000000000000:ℚ) (1983396694669,1988155301798), powerIntervalFromScaled (400916686330596409/1000000000000000000:ℚ) (2615564347249,2620765403975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22707995007936,22795187927330), powerIntervalFromScaled (19011880787/12848736000:ℚ) (23128763100145,23219563677560)⟩,⟨powerIntervalFromScaled (79667401607821327/125000000000000000:ℚ) (5163629231695,5168687072467), powerIntervalFromScaled (714687580974896409/1000000000000000000:ℚ) (6108664199102,6113125640717)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777)⟩ ![
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20575071295603,20644556651187), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20917622697677,20989884377150)⟩,⟨powerIntervalFromScaled (399129011016188487/1000000000000000000:ℚ) (2598469597606,2603661950561), powerIntervalFromScaled (93483938393412027/200000000000000000:ℚ) (3276155324851,3281575162635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71081958251/51394944000:ℚ) (20016836013936,20081854731117), powerIntervalFromScaled (95580843647/68526592000:ℚ) (20382389335503,20450324812337)⟩,⟨powerIntervalFromScaled (343305482849488487/1000000000000000000:ℚ) (2083095220358,2087941338083), powerIntervalFromScaled (82692747097152027/200000000000000000:ℚ) (2736544882075,2741802864736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (23128763100145,23219563677560), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23553648961947,23648129112541)⟩,⟨powerIntervalFromScaled (654498191470388487/1000000000000000000:ℚ) (5368888224570,5373836817632), powerIntervalFromScaled (146648833101232027/200000000000000000:ℚ) (6342795062820,6347073880829)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20917622697677,20989884377150), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21263188787491,21338278001213)⟩,⟨powerIntervalFromScaled (407826982181414197/1000000000000000000:ℚ) (2681979007689,2687212317831), powerIntervalFromScaled (477315586439136551/1000000000000000000:ℚ) (3378428893443,3383863839981)⟩⟩,
    ⟨⟨powerIntervalFromScaled (95580843647/68526592000:ℚ) (20382389335503,20450324812337), powerIntervalFromScaled (144578614439/102789888000:ℚ) (20751468920900,20822380623493)⟩,⟨powerIntervalFromScaled (354303645964014197/1000000000000000000:ℚ) (2181742451081,2186668190300), powerIntervalFromScaled (425725848667136551/1000000000000000000:ℚ) (2856447792822,2861754370451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23553648961947,23648129112541), powerIntervalFromScaled (12891137837/8565824000:ℚ) (23982657500167,24080889581626)⟩,⟨powerIntervalFromScaled (671429608608414197/1000000000000000000:ℚ) (5573905426746,5578733300923), powerIntervalFromScaled (751576744480436551/1000000000000000000:ℚ) (6576835014912,6580918493319)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814)⟩ ![
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21263188787491,21338278001213), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21611772798364,21689741046630)⟩,⟨powerIntervalFromScaled (208092556625422017/500000000000000000:ℚ) (2763013815268,2768283183349), powerIntervalFromScaled (486872741040443001/1000000000000000000:ℚ) (3478146879338,3483592139127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144578614439/102789888000:ℚ) (20751468920900,20822380623493), powerIntervalFromScaled (58314385363/41115955200:ℚ) (21124078912512,21198026677892)⟩,⟨powerIntervalFromScaled (182506563295872017/500000000000000000:ℚ) (2279185831601,2284183725785), powerIntervalFromScaled (437701304166643001/1000000000000000000:ℚ) (2975116211087,2980463536859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (23982657500167,24080889581626), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24415793586011,24517850395791)⟩,⟨powerIntervalFromScaled (344065992259222017/500000000000000000:ℚ) (5778530626126,5783226878354), powerIntervalFromScaled (769683675956543001/1000000000000000000:ℚ) (6810628180331,6814504215887)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21611772798364,21689741046630), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21963377942480,22044277013888)⟩,⟨powerIntervalFromScaled (84840358724273547/200000000000000000:ℚ) (2841456152271,2846757068522), powerIntervalFromScaled (496089373453066521/1000000000000000000:ℚ) (3575182424235,3580633652484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58314385363/41115955200:ℚ) (21124078912512,21198026677892), powerIntervalFromScaled (6124721349/4282912000:ℚ) (21500223423083,21577267456915)⟩,⟨powerIntervalFromScaled (75086481007233547/200000000000000000:ℚ) (2375280037856,2380343037221), powerIntervalFromScaled (449388417755766521/1000000000000000000:ℚ) (3092399884450,3097780588781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24415793586011,24517850395791), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24853062055628,24959016828232)⟩,⟨powerIntervalFromScaled (140920774477213547/200000000000000000:ℚ) (5982618358518,5987172648074), powerIntervalFromScaled (787563354887466521/1000000000000000000:ℚ) (7044023251578,7047680348133)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805)⟩ ![
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21963377942480,22044277013888), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22318007411175,22401889381020)⟩,⟨powerIntervalFromScaled (86375089130002991/200000000000000000:ℚ) (2917193885335,2922522215809), powerIntervalFromScaled (10099274763282657/20000000000000000:ℚ) (3669414143917,3674867432872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6124721349/4282912000:ℚ) (21500223423083,21577267456915), powerIntervalFromScaled (296401322689/205579776000:ℚ) (21879906536167,21960107410507)⟩,⟨powerIntervalFromScaled (77111998742062991/200000000000000000:ℚ) (2469886490371,2475007955122), powerIntervalFromScaled (9215710822256657/20000000000000000:ℚ) (3208154770298,3213561953237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24853062055628,24959016828232), powerIntervalFromScaled (26431927611/17131648000:ℚ) (25294467710644,25404394114938)⟩,⟨powerIntervalFromScaled (144168771392962991/200000000000000000:ℚ) (6186027648728,6190430191176), powerIntervalFromScaled (16104284231118657/20000000000000000:ℚ) (7276873251485,7280300514072)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805), powerIntervalFromScaled (99/128:ℚ) (5755913167543,5770719719525)⟩ ![
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22318007411175,22401889381020), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22496457258904,22581850295363)⟩,⟨powerIntervalFromScaled (18134097962655411/40000000000000000:ℚ) (3132506819638,3137897413166), powerIntervalFromScaled (247710497058935851/500000000000000000:ℚ) (3568116964825,3573567891482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296401322689/205579776000:ℚ) (21879906536167,21960107410507), powerIntervalFromScaled (39681156221/27410636800:ℚ) (22071076336890,22152878459896)⟩,⟨powerIntervalFromScaled (16381694462623411/40000000000000000:ℚ) (2698547452764,2703788426909), powerIntervalFromScaled (226261905285585851/500000000000000000:ℚ) (3124109291446,3129497877689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (25294467710644,25404394114938), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25516723473878,25628663454855)⟩,⟨powerIntervalFromScaled (30039939160531411/40000000000000000:ℚ) (6569411515869,6573501381885), powerIntervalFromScaled (400051155033535851/500000000000000000:ℚ) (7209189201724,7212684424259)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5755913167543,5770719719525), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22496457258904,22581850295363), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22675664375233,22762581603923)⟩,⟨powerIntervalFromScaled (457049508108416793/1000000000000000000:ℚ) (3170060614274,3175459777551), powerIntervalFromScaled (499479588401643433/1000000000000000000:ℚ) (3611088954396,3616541396532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39681156221/27410636800:ℚ) (22071076336890,22152878459896), powerIntervalFromScaled (8788706489/6046464000:ℚ) (22263132306572,22346550957654)⟩,⟨powerIntervalFromScaled (414511415907016793/1000000000000000000:ℚ) (2746725327503,2751987733908), powerIntervalFromScaled (457876523774743433/1000000000000000000:ℚ) (3178480718006,3183881712004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25516723473878,25628663454855), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25740015318697,25853987455264)⟩,⟨powerIntervalFromScaled (759076129605816793/1000000000000000000:ℚ) (6673349984714,6677349292393), powerIntervalFromScaled (808620173535743433/1000000000000000000:ℚ) (7322081504525,7325462855118)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (101/128:ℚ) (6008824488227,6023076855085)⟩ ![
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22675664375233,22762581603923), powerIntervalFromScaled (302506152043/205579776000:ℚ) (22855629153342,22944083735275)⟩,⟨powerIntervalFromScaled (92132016730443927/200000000000000000:ℚ) (3206873203620,3212280127699), powerIntervalFromScaled (503451519453458931/1000000000000000000:ℚ) (3653301645889,3658754839128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8788706489/6046464000:ℚ) (22263132306572,22346550957654), powerIntervalFromScaled (600046739189/411159552000:ℚ) (22456074947646,22541125451392)⟩,⟨powerIntervalFromScaled (83881375357223927/200000000000000000:ℚ) (2794454338851,2799736742880), powerIntervalFromScaled (463155691065158931/1000000000000000000:ℚ) (3232396818729,3237808755712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25740015318697,25853987455264), powerIntervalFromScaled (53513507159/34263296000:ℚ) (25964343835831,26080366760451)⟩,⟨powerIntervalFromScaled (153419035599723927/200000000000000000:ℚ) (6777046918911,6780953491076), powerIntervalFromScaled (817079821971058931/1000000000000000000:ℚ) (7434753631051,7438018763565)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6008824488227,6023076855085), powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694)⟩ ![
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (22855629153342,22944083735275), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23036351985168,23126357116653)⟩,⟨powerIntervalFromScaled (232091994444400657/500000000000000000:ℚ) (3242932378011,3248346297007), powerIntervalFromScaled (507336582952429437/1000000000000000000:ℚ) (3694741969152,3700195196895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (600046739189/411159552000:ℚ) (22456074947646,22541125451392), powerIntervalFromScaled (100410239521/68526592000:ℚ) (22649904760799,22736602486845)⟩,⟨powerIntervalFromScaled (212114284159600657/500000000000000000:ℚ) (2841719309506,2847020326144), powerIntervalFromScaled (468361119971629437/1000000000000000000:ℚ) (3285841776552,3291263245807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (25964343835831,26080366760451), powerIntervalFromScaled (80595086707/51394944000:ℚ) (26189709613948,26307802012481)⟩,⟨powerIntervalFromScaled (387527728568850657/500000000000000000:ℚ) (6880486127192,6884297854782), powerIntervalFromScaled (825481072535229437/1000000000000000000:ℚ) (7547188777575,7550335417641)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694), powerIntervalFromScaled (103/128:ℚ) (6267561416850,6281195716154)⟩ ![
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23036351985168,23126357116653), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23217833261401,23309402173949)⟩,⟨powerIntervalFromScaled (233810519400914787/500000000000000000:ℚ) (3278226237900,3283646428046), powerIntervalFromScaled (511134576534541759/1000000000000000000:ℚ) (3735397158748,3740849751245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100410239521/68526592000:ℚ) (22649904760799,22736602486845), powerIntervalFromScaled (604876135063/411159552000:ℚ) (22844622244989,22932982607883)⟩,⟨powerIntervalFromScaled (214488158182464787/500000000000000000:ℚ) (2888505392792,2893823686066), powerIntervalFromScaled (473492619927941759/1000000000000000000:ℚ) (3338800095216,3344229739499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (26189709613948,26307802012481), powerIntervalFromScaled (161839825351/102789888000:ℚ) (26416113239669,26536293851212)⟩,⟨powerIntervalFromScaled (391478400839914787/500000000000000000:ℚ) (6983651648473,6987366490108), powerIntervalFromScaled (833823744260841759/1000000000000000000:ℚ) (7659370367803,7662396312400)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6267561416850,6281195716154), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23217833261401,23309402173949), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23400073371503,23493219331731)⟩,⟨powerIntervalFromScaled (235485525066475307/500000000000000000:ℚ) (3312743189397,3318168968102), powerIntervalFromScaled (10296905995126847/20000000000000000:ℚ) (3775254749668,3780706083068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (604876135063/411159552000:ℚ) (22844622244989,22932982607883), powerIntervalFromScaled (607290833/411159552:ℚ) (23040227897458,23130266356527)⟩,⟨powerIntervalFromScaled (216824974245875307/500000000000000000:ℚ) (2934798064421,2940132346805), powerIntervalFromScaled (9571000044718847/20000000000000000:ℚ) (3391256591595,3396693106528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (26416113239669,26536293851212), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26643555297587,26765842914317)⟩,⟨powerIntervalFromScaled (395399523979875307/500000000000000000:ℚ) (7086527746695,7090143728243), powerIntervalFromScaled (16842153160298847/20000000000000000:ℚ) (7771282047904,7774185164941)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (105/128:ℚ) (6532141114261,6545092142347)⟩ ![
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23400073371503,23493219331731), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23583072703709,23677809013246)⟩,⟨powerIntervalFromScaled (474233841349971157/1000000000000000000:ℚ) (3346471940086,3351902664984), powerIntervalFromScaled (518468554058136307/1000000000000000000:ℚ) (3814302573249,3819752068655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (607290833/411159552:ℚ) (23040227897458,23130266356527), powerIntervalFromScaled (203235176979/137053184000:ℚ) (23236722213743,23328454272962)⟩,⟨powerIntervalFromScaled (438249293945471157/1000000000000000000:ℚ) (2980583114716,2985932146519), powerIntervalFromScaled (483533080029736307/1000000000000000000:ℚ) (3443196388433,3448638521885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26643555297587,26765842914317), powerIntervalFromScaled (6525565169/4111595520:ℚ) (26872036370281,26996449837294)⟩,⟨powerIntervalFromScaled (798582033958371157/1000000000000000000:ℚ) (7189098905888,7192614120026), powerIntervalFromScaled (850332636462936307/1000000000000000000:ℚ) (7882907681736,7885685909620)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6532141114261,6545092142347), powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247)⟩ ![
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23583072703709,23677809013246), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23766831645042,23863171640432)⟩,⟨powerIntervalFromScaled (477409232613466057/1000000000000000000:ℚ) (3379401495061,3384836563040), powerIntervalFromScaled (522004142729101291/1000000000000000000:ℚ) (3852528753342,3857975875846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (203235176979/137053184000:ℚ) (23236722213743,23328454272962), powerIntervalFromScaled (306060114437/205579776000:ℚ) (23434105687691,23527546895551)⟩,⟨powerIntervalFromScaled (442774183616866057/1000000000000000000:ℚ) (3025846641251,3031209229996), powerIntervalFromScaled (488441668241001291/1000000000000000000:ℚ) (3494604907472,3500051458939)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (26872036370281,26996449837294), powerIntervalFromScaled (4817317093/3023232000:ℚ) (27101557038328,27228115253487)⟩,⟨powerIntervalFromScaled (806305599270666057/1000000000000000000:ℚ) (7291349825436,7294762431209), powerIntervalFromScaled (858498504034601291/1000000000000000000:ℚ) (7994231346281,7996882693494)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247), powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911)⟩ ![
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23766831645042,23863171640432), powerIntervalFromScaled (309198516421/205579776000:ℚ) (23951350581313,24049307633925)⟩,⟨powerIntervalFromScaled (480497045746477441/1000000000000000000:ℚ) (3411521153207,3416959999444), powerIntervalFromScaled (32840741929557273/62500000000000000:ℚ) (3889921702670,3895365960387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306060114437/205579776000:ℚ) (23434105687691,23527546895551), powerIntervalFromScaled (614534926811/411159552000:ℚ) (23632378811466,23727544760847)⟩,⟨powerIntervalFromScaled (447224450011377441/1000000000000000000:ℚ) (3070575041915,3075950041707), powerIntervalFromScaled (30829723972819773/62500000000000000:ℚ) (3545467862952,3550917682917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (27101557038328,27228115253487), powerIntervalFromScaled (54812811033/34263296000:ℚ) (27332117880323,27460839794098)⟩,⟨powerIntervalFromScaled (813969585075077441/1000000000000000000:ℚ) (7393265415545,7396573637913), powerIntervalFromScaled (54162817930638523/62500000000000000:ℚ) (8105237327267,8107759871924)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (23951350581313,24049307633925), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24136629897137,24236217413069)⟩,⟨powerIntervalFromScaled (120874276050932193/250000000000000000:ℚ) (3442820503686,3448262600668), powerIntervalFromScaled (26440577268740927/50000000000000000:ℚ) (3926470119414,3931911062507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (614534926811/411159552000:ℚ) (23632378811466,23727544760847), powerIntervalFromScaled (51412468729/34263296000:ℚ) (23831542075570,23928448403606)⟩,⟨powerIntervalFromScaled (112899981804757193/250000000000000000:ℚ) (3114755008342,3120141319224), powerIntervalFromScaled (24901732221425927/50000000000000000:ℚ) (3595771255452,3601223244738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (27332117880323,27460839794098), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27563719472888,27694624088207)⟩,⟨powerIntervalFromScaled (205393458526182193/250000000000000000:ℚ) (7494830792912,7498032922302), powerIntervalFromScaled (43732610644430927/50000000000000000:ℚ) (8215910114976,8218302004391)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954)⟩ ![
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24136629897137,24236217413069), powerIntervalFromScaled (311429304547/205579776000:ℚ) (24322669975937,24423901395925)⟩,⟨powerIntervalFromScaled (243204616521106687/500000000000000000:ℚ) (3473289422647,3478734279183), powerIntervalFromScaled (266041487434392407/500000000000000000:ℚ) (3962162983968,3967600203664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51412468729/34263296000:ℚ) (23831542075570,23928448403606), powerIntervalFromScaled (123872864537/82231910400:ℚ) (24031595968847,24130258356802)⟩,⟨powerIntervalFromScaled (227950225442756687/500000000000000000:ℚ) (3158373519705,3163770087008), powerIntervalFromScaled (251359335478242407/500000000000000000:ℚ) (3645501366045,3650954475159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27563719472888,27694624088207), powerIntervalFromScaled (165737736973/102789888000:ℚ) (27796362390690,27929468762783)⟩,⟨powerIntervalFromScaled (414559095308656687/500000000000000000:ℚ) (7596031276546,7599125668398), powerIntervalFromScaled (441319855777292407/500000000000000000:ℚ) (8326234400202,8328493850440)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954), powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129)⟩ ![
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (24322669975937,24423901395925), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24509471199950,24612359999277)⟩,⟨powerIntervalFromScaled (489233258892612799/1000000000000000000:ℚ) (3502918070119,3508365230349), powerIntervalFromScaled (267632984853278441/500000000000000000:ℚ) (3996989555902,4002422683501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123872864537/82231910400:ℚ) (24031595968847,24130258356802), powerIntervalFromScaled (310889510311/205579776000:ℚ) (24232540978499,24332975151639)⟩,⟨powerIntervalFromScaled (460125858183612799/1000000000000000000:ℚ) (3201417836841,3206823650514), powerIntervalFromScaled (253663742471378441/500000000000000000:ℚ) (3694644750771,3700097979242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (27796362390690,27929468762783), powerIntervalFromScaled (5546246297/3426329600:ℚ) (28030047206455,28165374442701)⟩,⟨powerIntervalFromScaled (836602500367912799/1000000000000000000:ℚ) (7696852383787,7699837458093), powerIntervalFromScaled (445283707024478441/500000000000000000:ℚ) (8436195070396,8438320365830)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129), powerIntervalFromScaled (111/128:ℚ) (7361104271597,7371601327175)⟩ ![
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24509471199950,24612359999277), powerIntervalFromScaled (313660092673/205579776000:ℚ) (24697033950241,24801593638644)⟩,⟨powerIntervalFromScaled (19678760397232097/40000000000000000:ℚ) (3531696887100,3537145929492), powerIntervalFromScaled (134590085481675489/250000000000000000:ℚ) (4030939371085,4036368076963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310889510311/205579776000:ℚ) (24232540978499,24332975151639), powerIntervalFromScaled (208064572853/137053184000:ℚ) (24434377590098,24536599317563)⟩,⟨powerIntervalFromScaled (18571039511428097/40000000000000000:ℚ) (3243875496679,3249289590624), powerIntervalFromScaled (127965227454650489/250000000000000000:ℚ) (3743188235382,3748640631084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (28030047206455,28165374442701), powerIntervalFromScaled (167037040847/102789888000:ℚ) (28264774490982,28402341750760)⟩,⟨powerIntervalFromScaled (33761064423252097/40000000000000000:ℚ) (7797279826470,7800154067314), powerIntervalFromScaled (224608788284575489/250000000000000000:ℚ) (8545777205948,8547766698806)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7361104271597,7371601327175), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (313660092673/205579776000:ℚ) (24697033950241,24801593638644), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24885358606705,24991602728284)⟩,⟨powerIntervalFromScaled (61827039481410593/125000000000000000:ℚ) (3559616592833,3565067129179), powerIntervalFromScaled (541365905224677907/1000000000000000000:ℚ) (4064002238981,4069426231585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (208064572853/137053184000:ℚ) (24434377590098,24536599317563), powerIntervalFromScaled (39163026031/25697472000:ℚ) (24637106287596,24741131382275)⟩,⟨powerIntervalFromScaled (58543834979623093/125000000000000000:ℚ) (3285734306979,3291155758365), powerIntervalFromScaled (516318770623777907/1000000000000000000:ℚ) (3791118910358,3796569568829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (28264774490982,28402341750760), powerIntervalFromScaled (10480418299/6424368000:ℚ) (28500544813155,28640371307692)⟩,⟨powerIntervalFromScaled (106423796240673093/125000000000000000:ℚ) (7897299507246,7900061462337), powerIntervalFromScaled (906242763165477907/1000000000000000000:ℚ) (8654966076612,8656818186526)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (113/128:ℚ) (7649221177540,7658761298142)⟩ ![
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24885358606705,24991602728284), powerIntervalFromScaled (315890880799/205579776000:ℚ) (25074445548079,25182387681207)⟩,⟨powerIntervalFromScaled (248587503920162401/500000000000000000:ℚ) (3586668182247,3592119856647), powerIntervalFromScaled (272141237462011971/500000000000000000:ℚ) (4096168240116,4101587264952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39163026031/25697472000:ℚ) (24637106287596,24741131382275), powerIntervalFromScaled (629023114433/411159552000:ℚ) (24840727553337,24946571871744)⟩,⟨powerIntervalFromScaled (236174887964712401/500000000000000000:ℚ) (3326982341334,3332410269912), powerIntervalFromScaled (260350446988861971/500000000000000000:ℚ) (3838424126178,3843872189931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (28500544813155,28640371307692), powerIntervalFromScaled (56112114907/34263296000:ℚ) (28737358739960,28879463732183)⟩,⟨powerIntervalFromScaled (429346814242662401/500000000000000000:ℚ) (7996897516045,7999545796250), powerIntervalFromScaled (456995040010811971/500000000000000000:ℚ) (8763747138083,8765460351630)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7649221177540,7658761298142), powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770)⟩ ![
    ⟨⟨powerIntervalFromScaled (315890880799/205579776000:ℚ) (25074445548079,25182387681207), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25264295151945,25373948909180)⟩,⟨powerIntervalFromScaled (49964491854997287/100000000000000000:ℚ) (3612842923567,3618295411408), powerIntervalFromScaled (27355493397399587/50000000000000000:ℚ) (4127427723690,4132841562305)⟩⟩,
    ⟨⟨powerIntervalFromScaled (629023114433/411159552000:ℚ) (24840727553337,24946571871744), powerIntervalFromScaled (21047927079/13705318400:ℚ) (25045241868072,25152921310219)⟩,⟨powerIntervalFromScaled (47627311907577287/100000000000000000:ℚ) (3367607934436,3373041501840), powerIntervalFromScaled (26250355402594587/50000000000000000:ℚ) (3885091488830,3890536146658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (28737358739960,28879463732183), powerIntervalFromScaled (84492998329/51394944000:ℚ) (28975216836496,29119619640884)⟩,⟨powerIntervalFromScaled (86593623773807287/100000000000000000:ℚ) (8096060126681,8098593405552), powerIntervalFromScaled (46083847055919587/50000000000000000:ℚ) (8872106028696,8873678898940)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25264295151945,25373948909180), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25646283851770,25759401831181)⟩,⟨powerIntervalFromScaled (30328529352443429/62500000000000000:ℚ) (3461218107983,3466661918781), powerIntervalFromScaled (284579701818376601/500000000000000000:ℚ) (4373783085404,4379143988489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21047927079/13705318400:ℚ) (25045241868072,25152921310219), powerIntervalFromScaled (159066802061/102789888000:ℚ) (25456951559605,25568349122657)⟩,⟨powerIntervalFromScaled (28959446328237179/62500000000000000:ℚ) (3234398488567,3239810806025), powerIntervalFromScaled (275027066392176601/500000000000000000:ℚ) (4160059662348,4165467713025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (28975216836496,29119619640884), powerIntervalFromScaled (14190441711/8565824000:ℚ) (29454067789808,29603124367438)⟩,⟨powerIntervalFromScaled (53521789880887179/62500000000000000:ℚ) (7964874450467,7967559481070), powerIntervalFromScaled (476765828631226601/500000000000000000:ℚ) (9325639617429,9326604106942)⟩⟩])

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25646283851770,25759401831181), powerIntervalFromScaled (160733925557/102789888000:ℚ) (26031327704085,26147964763888)⟩,⟨powerIntervalFromScaled (244709733504732757/500000000000000000:ℚ) (3504874512696,3510321811943), powerIntervalFromScaled (574522221751207253/1000000000000000000:ℚ) (4434384912529,4439729598590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159066802061/102789888000:ℚ) (25456951559605,25568349122657), powerIntervalFromScaled (320548302059/205579776000:ℚ) (25872239176699,25987418979638)⟩,⟨powerIntervalFromScaled (235243118896482757/500000000000000000:ℚ) (3307740787124,3313165789048), powerIntervalFromScaled (558467643326207253/1000000000000000000:ℚ) (4253758105712,4259147440262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (29454067789808,29603124367438), powerIntervalFromScaled (85792302203/51394944000:ℚ) (29937102156676,30090890380428)⟩,⟨powerIntervalFromScaled (435098930406632757/500000000000000000:ℚ) (8154589972064,8157054527645), powerIntervalFromScaled (968814783405207253/1000000000000000000:ℚ) (9545775240442,9546432571494)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (26031327704085,26147964763888), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26419429688831,26539640957536)⟩,⟨powerIntervalFromScaled (246611964463948461/500000000000000000:ℚ) (3544923111372,3550372902085), powerIntervalFromScaled (579525629502256797/1000000000000000000:ℚ) (4491164176783,4496492555535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (320548302059/205579776000:ℚ) (25872239176699,25987418979638), powerIntervalFromScaled (26913583333/17131648000:ℚ) (26291108509038,26410135014461)⟩,⟨powerIntervalFromScaled (238657538094648461/500000000000000000:ℚ) (3378423594273,3383858540148), powerIntervalFromScaled (566575035194756797/1000000000000000000:ℚ) (4344673751592,4350042003284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (29937102156676,30090890380428), powerIntervalFromScaled (4322097707/2569747200:ℚ) (30424324391360,30582922541296)⟩,⟨powerIntervalFromScaled (441900687093498461/500000000000000000:ℚ) (8342318418561,8344558379362), powerIntervalFromScaled (983853787878256797/1000000000000000000:ℚ) (9763984612416,9764330060762)⟩⟩])

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763)⟩ ![
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26419429688831,26539640957536), powerIntervalFromScaled (162964713683/102789888000:ℚ) (26810592768217,26934433643248)⟩,⟨powerIntervalFromScaled (496668588976291253/1000000000000000000:ℚ) (3581308929095,3586760402112), powerIntervalFromScaled (7302102848065387/12500000000000000:ℚ) (4544054259344,4549366491227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26913583333/17131648000:ℚ) (26291108509038,26410135014461), powerIntervalFromScaled (325377697933/205579776000:ℚ) (26713563321834,26836501334039)⟩,⟨powerIntervalFromScaled (483836470996991253/1000000000000000000:ℚ) (3446366815595,3451809254238), powerIntervalFromScaled (7179687461554137/12500000000000000:ℚ) (4432717674993,4438062823690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (30424324391360,30582922541296), powerIntervalFromScaled (29030535359/17131648000:ℚ) (30915738919205,31079225680293)⟩,⟨powerIntervalFromScaled (897158059229191253/1000000000000000000:ℚ) (8527959194199,8529970910738), powerIntervalFromScaled (12483092894371637/12500000000000000:ℚ) (9980160175461,9980189534314)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9019286885962,9023618014763), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (162964713683/102789888000:ℚ) (26810592768217,26934433643248), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27204819886949,27332346033272)⟩,⟨powerIntervalFromScaled (15617256288445823/31250000000000000:ℚ) (3613981218706,3619433735534), powerIntervalFromScaled (294224320242075611/500000000000000000:ℚ) (4592992573227,4598289052456)⟩⟩,
    ⟨⟨powerIntervalFromScaled (325377697933/205579776000:ℚ) (26713563321834,26836501334039), powerIntervalFromScaled (32779239587/20557977600:ℚ) (27139607356166,27266522019269)⟩,⟨powerIntervalFromScaled (3828509817124737/7812500000000000:ℚ) (3511494133388,3516941891006), powerIntervalFromScaled (290933119541925611/500000000000000000:ℚ) (4517804560392,4523124920682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (30915738919205,31079225680293), powerIntervalFromScaled (43870629007/25697472000:ℚ) (31411350137045,31579804596910)⟩,⟨powerIntervalFromScaled (28445838010283323/31250000000000000:ℚ) (8711414313598,8713194598834), powerIntervalFromScaled (506597248423975611/500000000000000000:ℚ) (10193906516641,10194196944262)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529)⟩ ![
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27204819886949,27332346033272), powerIntervalFromScaled (165195501809/102789888000:ℚ) (27602113972448,27733381321222)⟩,⟨powerIntervalFromScaled (502473539607133199/1000000000000000000:ℚ) (3642893426646,3648346502123), powerIntervalFromScaled (59236551314219619/100000000000000000:ℚ) (4637920523236,4643201860677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32779239587/20557977600:ℚ) (27139607356166,27266522019269), powerIntervalFromScaled (110069031269/68526592000:ℚ) (27569244329312,27700201125386)⟩,⟨powerIntervalFromScaled (495952286528833199/1000000000000000000:ℚ) (3573732911126,3579184079190), powerIntervalFromScaled (58904749355859619/100000000000000000:ℚ) (4599852612017,4605146821189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (31411350137045,31579804596910), powerIntervalFromScaled (88390909951/51394944000:ℚ) (31911162413597,32084664060304)⟩,⟨powerIntervalFromScaled (923126564616733199/1000000000000000000:ℚ) (8892588323675,8894134445100), powerIntervalFromScaled (102749378705039619/100000000000000000:ℚ) (10405379022267,10405992431239)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9667078322641,9668600848529), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (165195501809/102789888000:ℚ) (27602113972448,27733381321222), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (252415698622287231/500000000000000000:ℚ) (3668003166815,3673456451582), powerIntervalFromScaled (595917512865297071/1000000000000000000:ℚ) (4678783472717,4684050478572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110069031269/68526592000:ℚ) (27569244329312,27700201125386), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (250772216465487231/500000000000000000:ℚ) (3633014107923,3638467030874), powerIntervalFromScaled (595917512865297071/1000000000000000000:ℚ) (4678783472717,4684050478572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (31911162413597,32084664060304), powerIntervalFromScaled (927505853/535364000:ℚ) (32415180089849,32593808809709)⟩,⟨powerIntervalFromScaled (467868120679737231/500000000000000000:ℚ) (9071388231078,9072697902757), powerIntervalFromScaled (1041544125604997071/1000000000000000000:ℚ) (10614507485909,10615446576807)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB4T10Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB4T10Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB4T10Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB4T10Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB4T10Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB4T10Pack4Fast.wy smallRowParametersB4T10Pack4Fast.wz smallRowParametersB4T10Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB4T11Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(157/50:ℚ), (63/20:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(7131866273129/8000000000000:ℚ),(3211914273129/8000000000000:ℚ),(1149/10000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1005321169873,1016120634213), powerIntervalFromScaled (44982853/535364000:ℚ) (48691745125,49912734287)⟩,⟨powerIntervalFromScaled (2434587256137231/500000000000000000:ℚ) (4044147566,4091223194), powerIntervalFromScaled (12435337269668657/20000000000000000:ℚ) (4979570201856,4984715745607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (3978399/2141456000:ℚ) (13438419,14310615)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (11256471111348657/20000000000000000:ℚ) (4302528852471,4307907231269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (12240313/401523000:ℚ) (5505243160,5700798428)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (11256471111348657/20000000000000000:ℚ) (4302528852471,4307907231269)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/535364000:ℚ) (48691745125,49912734287), powerIntervalFromScaled (18788821/107072800:ℚ) (237177667448,241341267871)⟩,⟨powerIntervalFromScaled (98854077399573547/200000000000000000:ℚ) (3555964292656,3561414652068), powerIntervalFromScaled (439299244941709753/500000000000000000:ℚ) (8270357989562,8272684788943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/2141456000:ℚ) (13438419,14310615), powerIntervalFromScaled (747574441/3212184000:ℚ) (435247379462,441639210356)⟩,⟨powerIntervalFromScaled (94848118549873547/200000000000000000:ℚ) (3346541844688,3351972579312), powerIntervalFromScaled (436802936306409753/500000000000000000:ℚ) (8201492691139,8203901726697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (5505243160,5700798428), powerIntervalFromScaled (232871063/803046000:ℚ) (698403601439,707103064121)⟩,⟨powerIntervalFromScaled (89538841474573547/200000000000000000:ℚ) (3075308627094,3080684883605), powerIntervalFromScaled (436528346069359753/500000000000000000:ℚ) (8193928813061,8196346829086)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB4T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (237177667448,241341267871), powerIntervalFromScaled (257351689/1070728000:ℚ) (466469127088,473166976965)⟩,⟨powerIntervalFromScaled (412261616619236957/500000000000000000:ℚ) (7534342750355,7537503054623), powerIntervalFromScaled (913297761196436511/1000000000000000000:ℚ) (8754008606125,8755734336030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (435247379462,441639210356), powerIntervalFromScaled (7463809213/25697472000:ℚ) (700810782875,709528874841)⟩,⟨powerIntervalFromScaled (400443521725436957/500000000000000000:ℚ) (7219566358914,7223051222805), powerIntervalFromScaled (893490789995036511/1000000000000000000:ℚ) (8476859353780,8478934499203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (698403601439,707103064121), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1078007781407,1089234350067)⟩,⟨powerIntervalFromScaled (381458247964136957/500000000000000000:ℚ) (6722947474742,6726902722965), powerIntervalFromScaled (867175167797336511/1000000000000000000:ℚ) (8113061953664,8115575334018)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/1070728000:ℚ) (466469127088,473166976965), powerIntervalFromScaled (584166857/2141456000:ℚ) (612392241033,620399446963)⟩,⟨powerIntervalFromScaled (436696392463125717/500000000000000000:ℚ) (8198557564566,8200970086177), powerIntervalFromScaled (918452468715314249/1000000000000000000:ℚ) (8826600183992,8828232231933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (700810782875,709528874841), powerIntervalFromScaled (16410832111/51394944000:ℚ) (859116265300,868980116692)⟩,⟨powerIntervalFromScaled (424267358976675717/500000000000000000:ℚ) (7858463877864,7861269655156), powerIntervalFromScaled (895018303136614249/1000000000000000000:ℚ) (8498131882294,8500180677899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1078007781407,1089234350067), powerIntervalFromScaled (497627963/1284873600:ℚ) (1301054223554,1313454259207)⟩,⟨powerIntervalFromScaled (402043651850925717/500000000000000000:ℚ) (7261935143604,7265377485609), powerIntervalFromScaled (857298603283414249/1000000000000000000:ℚ) (7977842194089,7980512365523)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (584166857/2141456000:ℚ) (612392241033,620399446963), powerIntervalFromScaled (5106487/16730125:ℚ) (779721565918,789029636411)⟩,⟨powerIntervalFromScaled (110590650885062189/125000000000000000:ℚ) (8355116575170,8357340995319), powerIntervalFromScaled (232391357724436227/250000000000000000:ℚ) (8983747110083,8985173338577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16410832111/51394944000:ℚ) (859116265300,868980116692), powerIntervalFromScaled (1491170483/4282912000:ℚ) (1034771638123,1045747018943)⟩,⟨powerIntervalFromScaled (107381683603412189/125000000000000000:ℚ) (8001815097158,8004457717011), powerIntervalFromScaled (226223257117761227/250000000000000000:ℚ) (8636058585258,8637934631451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1301054223554,1313454259207), powerIntervalFromScaled (674132563/1606092000:ℚ) (1546664104885,1560149648679)⟩,⟨powerIntervalFromScaled (100951650731712189/125000000000000000:ℚ) (7308706467679,7312101444652), powerIntervalFromScaled (215174808161411227/250000000000000000:ℚ) (8024318385630,8026935046202)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB4T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (779721565918,789029636411), powerIntervalFromScaled (144618763/428291200:ℚ) (968821585401,979397410536)⟩,⟨powerIntervalFromScaled (55719731031068091/62500000000000000:ℚ) (8449378894890,8451487962818), powerIntervalFromScaled (11702345065400867/12500000000000000:ℚ) (9077809367726,9079110450329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (1034771638123,1045747018943), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1228003795644,1240040842765)⟩,⟨powerIntervalFromScaled (54090709579636841/62500000000000000:ℚ) (8089409154580,8091950203217), powerIntervalFromScaled (11383532475144617/12500000000000000:ℚ) (8717253435309,8719026259910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1546664104885,1560149648679), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1815111545889,1829575266924)⟩,⟨powerIntervalFromScaled (50406119428643091/62500000000000000:ℚ) (7293901667475,7297311685221), powerIntervalFromScaled (10743666891692117/12500000000000000:ℚ) (8007827842823,8010463535665)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (21/64:ℚ) (910929023655,921136828453)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/428291200:ℚ) (968821585401,979397410536), powerIntervalFromScaled (1515651109/4282912000:ℚ) (1071640688007,1082830783268)⟩,⟨powerIntervalFromScaled (904657865551211193/1000000000000000000:ℚ) (8632765699346,8634645907971), powerIntervalFromScaled (185616657278269861/200000000000000000:ℚ) (8962737300751,8964191283404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1228003795644,1240040842765), powerIntervalFromScaled (13412577549/34263296000:ℚ) (1331277775464,1343822322039)⟩,⟨powerIntervalFromScaled (878558711674111193/1000000000000000000:ℚ) (8269808587399,8272136046220), powerIntervalFromScaled (180433013073409861/200000000000000000:ℚ) (8597884685308,8599808871662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1815111545889,1829575266924), powerIntervalFromScaled (1203646363/2569747200:ℚ) (1957980168346,1972886965968)⟩,⟨powerIntervalFromScaled (815652247281211193/1000000000000000000:ℚ) (7415701681059,7418986643670), powerIntervalFromScaled (168690858068509861/200000000000000000:ℚ) (7789523195313,7792406065028)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (910929023655,921136828453), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1515651109/4282912000:ℚ) (1071640688007,1082830783268), powerIntervalFromScaled (396278647/1070728000:ℚ) (1180025113638,1191812771621)⟩,⟨powerIntervalFromScaled (904633043830083643/1000000000000000000:ℚ) (8632418154724,8634298802560), powerIntervalFromScaled (928031140098600251/1000000000000000000:ℚ) (8961998397925,8963453355351)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13412577549/34263296000:ℚ) (1331277775464,1343822322039), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1439024140026,1452058260660)⟩,⟨powerIntervalFromScaled (878608494926183643/1000000000000000000:ℚ) (8270496177405,8272822810912), powerIntervalFromScaled (902067431352900251/1000000000000000000:ℚ) (8596519436995,8598445340392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1203646363/2569747200:ℚ) (1957980168346,1972886965968), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2106653183693,2121969429479)⟩,⟨powerIntervalFromScaled (811617378044283643/1000000000000000000:ℚ) (7361937892419,7365278423521), powerIntervalFromScaled (839397192064700251/1000000000000000000:ℚ) (7734608073735,7737551706296)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB4T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (19/64:ℚ) (734570186550,743545520772)⟩ ![
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1180025113638,1191812771621), powerIntervalFromScaled (1654578067/4282912000:ℚ) (1294012407664,1306378305024)⟩,⟨powerIntervalFromScaled (225868810813325363/250000000000000000:ℚ) (8616212008932,8618113114376), powerIntervalFromScaled (18537014865382861/20000000000000000:ℚ) (8945277595735,8946754587402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1439024140026,1452058260660), powerIntervalFromScaled (43204160017/102789888000:ℚ) (1551267243709,1564771294225)⟩,⟨powerIntervalFromScaled (219408986083300363/250000000000000000:ℚ) (8257066923399,8259409660726), powerIntervalFromScaled (18019016812606861/20000000000000000:ℚ) (8580910695480,8582856206845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2106653183693,2121969429479), powerIntervalFromScaled (6435012689/12848736000:ℚ) (2261160310295,2276850229254)⟩,⟨powerIntervalFromScaled (201607012707575363/250000000000000000:ℚ) (7292974640231,7296385598302), powerIntervalFromScaled (16683758725272861/20000000000000000:ℚ) (7664279552886,7667300159938)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (734570186550,743545520772), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654578067/4282912000:ℚ) (1294012407664,1306378305024), powerIntervalFromScaled (862020773/2141456000:ℚ) (1413638741239,1426561019667)⟩,⟨powerIntervalFromScaled (225296253300340583/250000000000000000:ℚ) (8584183428348,8586124831928), powerIntervalFromScaled (462271362456762091/500000000000000000:ℚ) (8912612323039,8914132226691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43204160017/102789888000:ℚ) (1551267243709,1564771294225), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1668030715465,1681983376283)⟩,⟨powerIntervalFromScaled (218910694384940583/250000000000000000:ℚ) (8229566440496,8231942054394), powerIntervalFromScaled (449408620654512091/500000000000000000:ℚ) (8551110400728,8553093231016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6435012689/12848736000:ℚ) (2261160310295,2276850229254), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2421530432514,2437556154355)⟩,⟨powerIntervalFromScaled (200021374933140583/250000000000000000:ℚ) (7208966957237,7212462401378), powerIntervalFromScaled (413913967325212091/500000000000000000:ℚ) (7578693073974,7581806066352)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1413638741239,1426561019667), powerIntervalFromScaled (232871063/535364000:ℚ) (1669946958694,1683906655961)⟩,⟨powerIntervalFromScaled (884611864803411359/1000000000000000000:ℚ) (8353546071625,8355772400381), powerIntervalFromScaled (929078069323350551/1000000000000000000:ℚ) (8976836895962,8978272260946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1668030715465,1681983376283), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1915209920295,1929989343556)⟩,⟨powerIntervalFromScaled (860003596043911359/1000000000000000000:ℚ) (8014804169661,8017431817024), powerIntervalFromScaled (903638871900750551/1000000000000000000:ℚ) (8618501788689,8620400006394)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2421530432514,2437556154355), powerIntervalFromScaled (882523/1606092:ℚ) (2759971322823,2776546898168)⟩,⟨powerIntervalFromScaled (775347840582711359/1000000000000000000:ℚ) (6884294971963,6888103163036), powerIntervalFromScaled (828288900195850551/1000000000000000000:ℚ) (7584885988350,7587992343664)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB4T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB4T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB4T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1669946958694,1683906655961), powerIntervalFromScaled (107041121/214145600:ℚ) (2251693169081,2267361642927)⟩,⟨powerIntervalFromScaled (421453313032848207/500000000000000000:ℚ) (7782103027746,7784994141338), powerIntervalFromScaled (929853309004497189/1000000000000000000:ℚ) (8987829678653,8989250505596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1915209920295,1929989343556), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2464781713554,2480889383525)⟩,⟨powerIntervalFromScaled (410776926002948207/500000000000000000:ℚ) (7494563326198,7497765737664), powerIntervalFromScaled (905327012844397189/1000000000000000000:ℚ) (8642136533010,8644004891388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2759971322823,2776546898168), powerIntervalFromScaled (1973436437/3212184000:ℚ) (3508398086143,3525531814730)⟩,⟨powerIntervalFromScaled (358544804442698207/500000000000000000:ℚ) (6138812624975,6143251285118), powerIntervalFromScaled (820850872591597189/1000000000000000000:ℚ) (7485155659288,7488367983312)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (273497105819,278113917278), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2251693169081,2267361642927), powerIntervalFromScaled (151167271/267682000:ℚ) (2927204064303,2943978360557)⟩,⟨powerIntervalFromScaled (400964767803388609/500000000000000000:ℚ) (7233359416402,7236830477683), powerIntervalFromScaled (444810986864560807/500000000000000000:ℚ) (8423057288404,8425198724349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2464781713554,2480889383525), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3089045181304,3105969386702)⟩,⟨powerIntervalFromScaled (392865216496138609/500000000000000000:ℚ) (7019981904604,7023662088680), powerIntervalFromScaled (434156559640910807/500000000000000000:ℚ) (8128688056726,8131183102183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1973436437/3212184000:ℚ) (3508398086143,3525531814730), powerIntervalFromScaled (1090913437/1606092000:ℚ) (4353541866288,4370413474924)⟩,⟨powerIntervalFromScaled (329643012085038609/500000000000000000:ℚ) (5426614221907,5431529978046), powerIntervalFromScaled (381975741011460807/500000000000000000:ℚ) (6736334087622,6740277351006)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2927204064303,2943978360557), powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723)⟩,⟨powerIntervalFromScaled (656222298661971281/1000000000000000000:ℚ) (5389652804086,5394589690703), powerIntervalFromScaled (417484796784962769/500000000000000000:ℚ) (7674819410726,7677828542531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3089045181304,3105969386702), powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723)⟩,⟨powerIntervalFromScaled (656222298661971281/1000000000000000000:ℚ) (5389652804086,5394589690703), powerIntervalFromScaled (409392740934912769/500000000000000000:ℚ) (7457537218102,7460778541632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/1606092000:ℚ) (4353541866288,4370413474924), powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608)⟩,⟨powerIntervalFromScaled (479200633273471281/1000000000000000000:ℚ) (3398023992158,3403461305533), powerIntervalFromScaled (346167906685712769/500000000000000000:ℚ) (5830401713628,5835062881139)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB4T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB4T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB4T11Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723), powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (463455000336763043/500000000000000000:ℚ) (8946116763912,8947592650847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4566300683915,4582979626723), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13642979633513,13662798009297)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (463455000336763043/500000000000000000:ℚ) (8946116763912,8947592650847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6339743339789,6353196280608), powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (374782867543063043/500000000000000000:ℚ) (6551030133557,6555135762523)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB4T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15129604220922,15158906808843), powerIntervalFromScaled (89889427/66920500:ℚ) (18803547461363,18859113966086)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (252069306531659753/500000000000000000:ℚ) (3660619741664,3666072991396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13642979633513,13662798009297), powerIntervalFromScaled (16339220929/12848736000:ℚ) (16724525688807,16764766900530)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (147351953253859753/500000000000000000:ℚ) (1665081039107,1669508496393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18349878005180,18402003630503), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22401235939027,22485821832824)⟩,⟨powerIntervalFromScaled (294846225492188077/1000000000000000000:ℚ) (1666261026015,1670689867754), powerIntervalFromScaled (433404699868559753/500000000000000000:ℚ) (8108041339947,8110560601793)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (89889427/66920500:ℚ) (18803547461363,18859113966086), powerIntervalFromScaled (157715779/107072800:ℚ) (22905480632274,22994362255051)⟩,⟨powerIntervalFromScaled (28675851984253547/200000000000000000:ℚ) (578523586689,580970922893), powerIntervalFromScaled (761228639381856177/1000000000000000000:ℚ) (6701134771918,6705109464190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16339220929/12848736000:ℚ) (16724525688807,16764766900530), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20142258988553,20208274944147)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (482619908291456177/1000000000000000000:ℚ) (3433659379225,3439100568540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22401235939027,22485821832824), powerIntervalFromScaled (79676453/50190375:ℚ) (26885519979530,27010059188804)⟩,⟨powerIntervalFromScaled (100629621537533547/200000000000000000:ℚ) (3650071553044,3655524714443), powerIntervalFromScaled (1162798332757156177/1000000000000000000:ℚ) (12473018410530,12477107971446)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB4T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22905480632274,22994362255051), powerIntervalFromScaled (1646621269/1070728000:ℚ) (25118700082808,25227040596937)⟩,⟨powerIntervalFromScaled (219867893610125307/500000000000000000:ℚ) (2995428882713,3000782472487), powerIntervalFromScaled (15749577195116657/20000000000000000:ℚ) (7042914403736,7046572567821)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20142258988553,20208274944147), powerIntervalFromScaled (37128082913/25697472000:ℚ) (21978494719317,22059520395127)⟩,⟨powerIntervalFromScaled (81706811424075307/500000000000000000:ℚ) (700915960093,703680992675), powerIntervalFromScaled (9414536791496657/20000000000000000:ℚ) (3310223069257,3315648458035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (26885519979530,27010059188804), powerIntervalFromScaled (5307683429/3212184000:ℚ) (29291650152522,29439124107264)⟩,⟨powerIntervalFromScaled (418869860972925307/500000000000000000:ℚ) (7712208904953,7715177156481), powerIntervalFromScaled (24173744215770657/20000000000000000:ℚ) (13200776379493,13206215462736)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (1646621269/1070728000:ℚ) (25118700082808,25227040596937), powerIntervalFromScaled (429021187/267682000:ℚ) (27440971536607,27570718180468)⟩,⟨powerIntervalFromScaled (67097866138498093/125000000000000000:ℚ) (4013621405304,4019052419864), powerIntervalFromScaled (907759470780336307/1000000000000000000:ℚ) (8676228281574,8678053401228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37128082913/25697472000:ℚ) (21978494719317,22059520395127), powerIntervalFromScaled (19305648299/12848736000:ℚ) (23900298574108,23997807552678)⟩,⟨powerIntervalFromScaled (27845299094860593/125000000000000000:ℚ) (1104320378194,1107930487556), powerIntervalFromScaled (550468408001336307/1000000000000000000:ℚ) (4164657730048,4170064934625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (29291650152522,29439124107264), powerIntervalFromScaled (2758036933/1606092000:ℚ) (31807934583955,31980390772077)⟩,⟨powerIntervalFromScaled (119259742009923093/125000000000000000:ℚ) (9333479902792,9334433583582), powerIntervalFromScaled (1348726729941236307/1000000000000000000:ℚ) (15500785828920,15510867850783)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB4T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (27440971536607,27570718180468), powerIntervalFromScaled (140065319/85658240:ℚ) (28643200388368,28784398332149)⟩,⟨powerIntervalFromScaled (43932756756580929/62500000000000000:ℚ) (5961702850580,5966272168883), powerIntervalFromScaled (452241770009111971/500000000000000000:ℚ) (8630324951512,8632208244208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (23900298574108,23997807552678), powerIntervalFromScaled (78705806881/51394944000:ℚ) (24893436235642,24999752756646)⟩,⟨powerIntervalFromScaled (21803550740962179/62500000000000000:ℚ) (2132705796702,2137592802447), powerIntervalFromScaled (263009491233961971/500000000000000000:ℚ) (3896083420404,3901527154823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (31807934583955,31980390772077), powerIntervalFromScaled (11240538169/6424368000:ℚ) (33107571540920,33293303754555)⟩,⟨powerIntervalFromScaled (71226275802505929/62500000000000000:ℚ) (12110451141591,12113891704709), powerIntervalFromScaled (677687041129411971/500000000000000000:ℚ) (15612845051415,15623166902994)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (140065319/85658240:ℚ) (28643200388368,28784398332149), powerIntervalFromScaled (1785548227/1070728000:ℚ) (29872927819992,30026085281559)⟩,⟨powerIntervalFromScaled (377205598678098461/500000000000000000:ℚ) (6613260973203,6617312929148), powerIntervalFromScaled (962334273518307253/1000000000000000000:ℚ) (9452231353793,9453020135681)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78705806881/51394944000:ℚ) (24893436235642,24999752756646), powerIntervalFromScaled (13364836761/8565824000:ℚ) (25908141199366,26023649464131)⟩,⟨powerIntervalFromScaled (189717391041798461/500000000000000000:ℚ) (2412527381667,2417614053853), powerIntervalFromScaled (562090691775507253/1000000000000000000:ℚ) (4294310997202,4299691279648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (33107571540920,33293303754555), powerIntervalFromScaled (5724464303/3212184000:ℚ) (34434968903956,34634509344147)⟩,⟨powerIntervalFromScaled (600424156305698461/500000000000000000:ℚ) (13075532536249,13080735030714), powerIntervalFromScaled (1423176679777107253/1000000000000000000:ℚ) (16770344740284,16783212338146)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (29872927819992,30026085281559), powerIntervalFromScaled (3640559933/2141456000:ℚ) (31130229562378,31295861676617)⟩,⟨powerIntervalFromScaled (12593526662621349/15625000000000000:ℚ) (7287105697929,7290522605081), powerIntervalFromScaled (12753887889776637/12500000000000000:ℚ) (10298980792217,10299430893109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (25908141199366,26023649464131), powerIntervalFromScaled (81672234251/51394944000:ℚ) (26944469913447,27069559238425)⟩,⟨powerIntervalFromScaled (799818445986653/1953125000000000:ℚ) (2698206004532,2703446822259), powerIntervalFromScaled (7471009842036637/12500000000000000:ℚ) (4699110907777,4704370587212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (34434968903956,34634509344147), powerIntervalFromScaled (11657319043/6424368000:ℚ) (35790198160405,36004085609954)⟩,⟨powerIntervalFromScaled (19721715856315099/15625000000000000:ℚ) (14065636904316,14072757066395), powerIntervalFromScaled (18639167806447887/12500000000000000:ℚ) (17956506891198,17972106534991)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/2141456000:ℚ) (31130229562378,31295861676617), powerIntervalFromScaled (927505853/535364000:ℚ) (32415180089849,32593808809709)⟩,⟨powerIntervalFromScaled (428821478118787231/500000000000000000:ℚ) (7982544531262,7985209306786), powerIntervalFromScaled (107840826199089619/100000000000000000:ℚ) (11169435111799,11171267771040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81672234251/51394944000:ℚ) (26944469913447,27069559238425), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (219533495672237231/500000000000000000:ℚ) (2988746639688,2994098191394), powerIntervalFromScaled (63278164925119619/100000000000000000:ℚ) (5109540613894,5114625251183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (35790198160405,36004085609954), powerIntervalFromScaled (296642737/160609200:ℚ) (37173329687094,37402109422318)⟩,⟨powerIntervalFromScaled (661819908020137231/500000000000000000:ℚ) (15080194721533,15089387407295), powerIntervalFromScaled (155923832325179619/100000000000000000:ℚ) (19170756227017,19189273316668)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB4T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB4T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB4T11Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB4T11Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB4T11Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (1005321169873,1016120634213), powerIntervalFromScaled (221487453/428291200:ℚ) (2422486984621,2438514557532)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (8392453661496657/20000000000000000:ℚ) (2796564393219,2801847653286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1414356026345,1427281494025)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9562207107154657/20000000000000000:ℚ) (3386686131202,3392122095578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (420444447044,426687555053), powerIntervalFromScaled (461763727/1070728000:ℚ) (1639428225967,1653274630307)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (9562207107154657/20000000000000000:ℚ) (3386686131202,3392122095578)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2422486984621,2438514557532), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3381854761113,3398951199154)⟩,⟨powerIntervalFromScaled (35701878773913547/200000000000000000:ℚ) (797939545535,800933500541), powerIntervalFromScaled (474923715414656177/1000000000000000000:ℚ) (3353617362144,3359049070070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1414356026345,1427281494025), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2152096934477,2167528402941)⟩,⟨powerIntervalFromScaled (60330334698173547/200000000000000000:ℚ) (1722995414902,1727489375675), powerIntervalFromScaled (575736811242256177/1000000000000000000:ℚ) (4448147064044,4453487895869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1639428225967,1653274630307), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2578604359381,2594910946334)⟩,⟨powerIntervalFromScaled (51782683830313547/200000000000000000:ℚ) (1376980274015,1381030253300), powerIntervalFromScaled (553229591280056177/1000000000000000000:ℚ) (4195345565596,4200746931100)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3381854761113,3398951199154), powerIntervalFromScaled (5545143123/8565824000:ℚ) (3926076597087,3943186626566)⟩,⟨powerIntervalFromScaled (320919762317588077/1000000000000000000:ℚ) (1886864019163,1891530815433), powerIntervalFromScaled (462199130417496429/1000000000000000000:ℚ) (3222606059859,3228016109341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2152096934477,2167528402941), powerIntervalFromScaled (13692872393/25697472000:ℚ) (2583443349375,2599757866750)⟩,⟨powerIntervalFromScaled (455262638299188077/1000000000000000000:ℚ) (3151892245282,3157287345340), powerIntervalFromScaled (585174913081096429/1000000000000000000:ℚ) (4555548755084,4560857356845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2578604359381,2594910946334), powerIntervalFromScaled (499341369/856582400:ℚ) (3134014934699,3150973695667)⟩,⟨powerIntervalFromScaled (400141055407488077/1000000000000000000:ℚ) (2608142947157,2613340245688), powerIntervalFromScaled (542524170590696429/1000000000000000000:ℚ) (4076766743025,4082188809218)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (5545143123/8565824000:ℚ) (3926076597087,3943186626566), powerIntervalFromScaled (739617643/1070728000:ℚ) (4513936241838,4530666962141)⟩,⟨powerIntervalFromScaled (345429284407976459/1000000000000000000:ℚ) (2102031069451,2106892998166), powerIntervalFromScaled (240499778373009753/500000000000000000:ℚ) (3416757457553,3422196877157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/25697472000:ℚ) (2583443349375,2599757866750), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3057170854357,3074068724046)⟩,⟨powerIntervalFromScaled (491089108217476459/1000000000000000000:ℚ) (3522432554571,3527881029119), powerIntervalFromScaled (307631440758609753/500000000000000000:ℚ) (4903328115241,4908507058263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3134014934699,3150973695667), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3747714491033,3764861284900)⟩,⟨powerIntervalFromScaled (422009852132076459/1000000000000000000:ℚ) (2819938832702,2825231418249), powerIntervalFromScaled (280102861492409753/500000000000000000:ℚ) (4273197191505,4278582258028)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4513936241838,4530666962141), powerIntervalFromScaled (12205680309/17131648000:ℚ) (4824364619076,4840748229547)⟩,⟨powerIntervalFromScaled (193882553990136957/500000000000000000:ℚ) (2490640946927,2495774511930), powerIntervalFromScaled (227566430615138939/500000000000000000:ℚ) (3150574005970,3155968805186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3057170854357,3074068724046), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3310085410186,3327150959105)⟩,⟨powerIntervalFromScaled (269562417512236957/500000000000000000:ℚ) (4039341061631,4044768607740), powerIntervalFromScaled (300404699989188939/500000000000000000:ℚ) (4735247268028,4740493602076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3747714491033,3764861284900), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4076653517630,4093703101556)⟩,⟨powerIntervalFromScaled (231234810389686957/500000000000000000:ℚ) (3225373671431,3230784258927), powerIntervalFromScaled (265877518155388939/500000000000000000:ℚ) (3958580380186,3964017995184)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (12205680309/17131648000:ℚ) (4824364619076,4840748229547), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5145860821932,5161787142357)⟩,⟨powerIntervalFromScaled (388665682424886107/1000000000000000000:ℚ) (2499133013533,2504271455557), powerIntervalFromScaled (454579066033636511/1000000000000000000:ℚ) (3144950682837,3150344189549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3310085410186,3327150959105), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3573780654385,3590925280611)⟩,⟨powerIntervalFromScaled (545751868599486107/1000000000000000000:ℚ) (4112404320687,4117820695742), powerIntervalFromScaled (606006986922636511/1000000000000000000:ℚ) (4795475369569,4800698555088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4076653517630,4093703101556), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4420435557257,4437251688602)⟩,⟨powerIntervalFromScaled (461119227800386107/1000000000000000000:ℚ) (3211564223160,3216972091072), powerIntervalFromScaled (529350176178236511/1000000000000000000:ℚ) (3932339763302,3937780126987)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (27/64:ℚ) (1563670161467,1577223760434)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5145860821932,5161787142357), powerIntervalFromScaled (25526754681/34263296000:ℚ) (5310775011679,5326430178857)⟩,⟨powerIntervalFromScaled (201394855868425717/500000000000000000:ℚ) (2633513511243,2638723528579), powerIntervalFromScaled (436770397368327877/1000000000000000000:ℚ) (2965836547621,2971180943441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3573780654385,3590925280611), powerIntervalFromScaled (3812355067/6046464000:ℚ) (3709689169851,3726838758655)⟩,⟨powerIntervalFromScaled (281374426878525717/500000000000000000:ℚ) (4301690966230,4307069540187), powerIntervalFromScaled (593978414123027877/1000000000000000000:ℚ) (4656461524393,4661736424861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4420435557257,4437251688602), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4597919090344,4614565416072)⟩,⟨powerIntervalFromScaled (236988094007675717/500000000000000000:ℚ) (3343804521642,3349234873779), powerIntervalFromScaled (509312923835827877/1000000000000000000:ℚ) (3715879803616,3721332783315)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1563670161467,1577223760434), powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552)⟩ ![
    ⟨⟨powerIntervalFromScaled (25526754681/34263296000:ℚ) (5310775011679,5326430178857), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5478474784807,5493829835194)⟩,⟨powerIntervalFromScaled (200222535120109127/500000000000000000:ℚ) (2611051024831,2616249799735), powerIntervalFromScaled (434021880256214249/1000000000000000000:ℚ) (2938492134050,2943827645492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3812355067/6046464000:ℚ) (3709689169851,3726838758655), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3848314403473,3865445197719)⟩,⟨powerIntervalFromScaled (281641766993859127/500000000000000000:ℚ) (4307689304758,4313066476263), powerIntervalFromScaled (594130464439014249/1000000000000000000:ℚ) (4658210623956,4663484911531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4597919090344,4614565416072), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4779144704822,4795584799709)⟩,⟨powerIntervalFromScaled (235134786894359127/500000000000000000:ℚ) (3305505977930,3310930629208), powerIntervalFromScaled (505307472389714249/1000000000000000000:ℚ) (3673079736967,3678533033048)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1441802433079,1454848666552), powerIntervalFromScaled (25/64:ℚ) (1325208078169,1337723862780)⟩ ![
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5478474784807,5493829835194), powerIntervalFromScaled (26270350723/34263296000:ℚ) (5648966189974,5663991697681)⟩,⟨powerIntervalFromScaled (49653625119187189/125000000000000000:ℚ) (2580339823151,2585522763212), powerIntervalFromScaled (430400131752260039/1000000000000000000:ℚ) (2902583552466,2907906823744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3848314403473,3865445197719), powerIntervalFromScaled (13408164853/20557977600:ℚ) (3989663318073,4006751039060)⟩,⟨powerIntervalFromScaled (70369133351949689/125000000000000000:ℚ) (4303981627069,4309359666915), powerIntervalFromScaled (593416169885660039/1000000000000000000:ℚ) (4649995606764,4655272764474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4779144704822,4795584799709), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4964122507369,4980319179758)⟩,⟨powerIntervalFromScaled (58199531593224689/125000000000000000:ℚ) (3257419692935,3262836254596), powerIntervalFromScaled (500333139750760039/1000000000000000000:ℚ) (3620147099713,3625599764330)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1325208078169,1337723862780), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (26270350723/34263296000:ℚ) (5648966189974,5663991697681), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5822255202470,5836921284079)⟩,⟨powerIntervalFromScaled (19657204465513109/50000000000000000:ℚ) (2541499051432,2546661188363), powerIntervalFromScaled (106477009000911227/250000000000000000:ℚ) (2858241591712,2863548838921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (3989663318073,4006751039060), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4133742777037,4150762630874)⟩,⟨powerIntervalFromScaled (28087997731538109/50000000000000000:ℚ) (4290603966089,4295985099642), powerIntervalFromScaled (147959580798436227/250000000000000000:ℚ) (4631865355171,4637148771061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4964122507369,4980319179758), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5152862452711,5168777754396)⟩,⟨powerIntervalFromScaled (22997922113928109/50000000000000000:ℚ) (3199708839505,3205114302491), powerIntervalFromScaled (123598101066036227/250000000000000000:ℚ) (3557252408769,3562702831217)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (23/64:ℚ) (1107714659926,1119109093678)⟩ ![
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5822255202470,5836921284079), powerIntervalFromScaled (5402789353/6852659200:ℚ) (5998347726129,6012624045390)⟩,⟨powerIntervalFromScaled (24262064563230591/62500000000000000:ℚ) (2494674965612,2499810852707), powerIntervalFromScaled (210274302633902453/500000000000000000:ℚ) (2805623387625,2810910296100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4133742777037,4150762630874), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4280559547359,4297486231160)⟩,⟨powerIntervalFromScaled (34981675902168091/62500000000000000:ℚ) (4267614394678,4273000700384), powerIntervalFromScaled (294699923905552453/500000000000000000:ℚ) (4603890457379,4609183323302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5152862452711,5168777754396), powerIntervalFromScaled (38405957321/51394944000:ℚ) (5345374348502,5360969584319)⟩,⟨powerIntervalFromScaled (28334904944924341/62500000000000000:ℚ) (3132567955265,3137958563284), powerIntervalFromScaled (243743940121852453/500000000000000000:ℚ) (3484596733485,3490042513196)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1107714659926,1119109093678), powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503)⟩ ![
    ⟨⟨powerIntervalFromScaled (5402789353/6852659200:ℚ) (5998347726129,6012624045390), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6177249595156,6191105367580)⟩,⟨powerIntervalFromScaled (191189324928512809/500000000000000000:ℚ) (2440041446745,2445145057583), powerIntervalFromScaled (5179062365137117/12500000000000000:ℚ) (2744912914908,2750174537857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4280559547359,4297486231160), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4430120302542,4446928010445)⟩,⟨powerIntervalFromScaled (278398192785262809/500000000000000000:ℚ) (4235093012743,4240486321585), powerIntervalFromScaled (7326297588599617/12500000000000000:ℚ) (4566163218203,4571468429627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38405957321/51394944000:ℚ) (5345374348502,5360969584319), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5541667859978,5556903597112)⟩,⟨powerIntervalFromScaled (222899413451912809/500000000000000000:ℚ) (3056223749469,3061594872986), powerIntervalFromScaled (5995279087170867/12500000000000000:ℚ) (3402412443787,3407850264253)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1006750420560,1017558514503), powerIntervalFromScaled (21/64:ℚ) (910929023655,921136828453)⟩ ![
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6177249595156,6191105367580), powerIntervalFromScaled (27757542807/34263296000:ℚ) (6358966575896,6372370573235)⟩,⟨powerIntervalFromScaled (375703886554511193/1000000000000000000:ℚ) (2377800687974,2382865316516), powerIntervalFromScaled (81448097083169861/200000000000000000:ℚ) (2676321633201,2681552291740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4430120302542,4446928010445), powerIntervalFromScaled (71502400517/102789888000:ℚ) (4582431625356,4599094054387)⟩,⟨powerIntervalFromScaled (553031538439311193/1000000000000000000:ℚ) (4193142015348,4198543811236), powerIntervalFromScaled (116390682935449861/200000000000000000:ℚ) (4518797745659,4524117802506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5541667859978,5556903597112), powerIntervalFromScaled (2647017413/3426329600:ℚ) (5741752514378,5756588591410)⟩,⟨powerIntervalFromScaled (437282084737011193/1000000000000000000:ℚ) (2970936116032,2976282127301), powerIntervalFromScaled (94159731786729861/200000000000000000:ℚ) (3310964142578,3316389646314)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (910929023655,921136828453), powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292)⟩ ![
    ⟨⟨powerIntervalFromScaled (27757542807/34263296000:ℚ) (6358966575896,6372370573235), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6543504368526,6556424923150)⟩,⟨powerIntervalFromScaled (368171828677183643/1000000000000000000:ℚ) (2308184072962,2313202235226), powerIntervalFromScaled (399298551309700251/1000000000000000000:ℚ) (2600089303812,2605282488569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71502400517/102789888000:ℚ) (4582431625356,4599094054387), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4737500010492,4753990366258)⟩,⟨powerIntervalFromScaled (548415284366383643/1000000000000000000:ℚ) (4141885843380,4147297164517), powerIntervalFromScaled (576952046363700251/1000000000000000000:ℚ) (4461930115344,4467267023885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2647017413/3426329600:ℚ) (5741752514378,5756588591410), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5945637705164,5960033240856)⟩,⟨powerIntervalFromScaled (427810996906583643/1000000000000000000:ℚ) (2876999379455,2882313528747), powerIntervalFromScaled (461019957461500251/1000000000000000000:ℚ) (3210549805241,3215957469912)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (820214696421,829810730292), powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889)⟩ ![
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6543504368526,6556424923150), powerIntervalFromScaled (2887293687/3426329600:ℚ) (6921064869058,6932921799122)⟩,⟨powerIntervalFromScaled (85205223460875363/250000000000000000:ℚ) (2061011975992,2065839332224), powerIntervalFromScaled (199796764413662091/500000000000000000:ℚ) (2602908142773,2608102771582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4737500010492,4753990366258), powerIntervalFromScaled (37424291353/51394944000:ℚ) (5055933521102,5071997409103)⟩,⟨powerIntervalFromScaled (131728333211350363/250000000000000000:ℚ) (3905806925279,3911249804556), powerIntervalFromScaled (290096982315362091/500000000000000000:ℚ) (4498765924076,4504092038586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5945637705164,5960033240856), powerIntervalFromScaled (6942369501/8565824000:ℚ) (6364846624814,6378235597323)⟩,⟨powerIntervalFromScaled (99072378505850363/250000000000000000:ℚ) (2571390248010,2576568471979), powerIntervalFromScaled (229690097581762091/500000000000000000:ℚ) (3193808274454,3199212516239)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (653956622122,662304973889), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (2887293687/3426329600:ℚ) (6921064869058,6932921799122), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7309975435289,7320636902828)⟩,⟨powerIntervalFromScaled (320938840116711359/1000000000000000000:ℚ) (1887028605705,1891695564639), powerIntervalFromScaled (378335456541450551/1000000000000000000:ℚ) (2402278344547,2407358588446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (5055933521102,5071997409103), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5385471123464,5400995605176)⟩,⟨powerIntervalFromScaled (512902969881911359/1000000000000000000:ℚ) (3754375007277,3759827078420), powerIntervalFromScaled (564848591337050551/1000000000000000000:ℚ) (4325262273971,4330635265662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6942369501/8565824000:ℚ) (6364846624814,6378235597323), powerIntervalFromScaled (536919011/642436800:ℚ) (6799367239434,6811577695203)⟩,⟨powerIntervalFromScaled (371844760879211359/1000000000000000000:ℚ) (2342049612335,2347090761518), powerIntervalFromScaled (433957280965850551/1000000000000000000:ℚ) (2937850420179,2943185718610)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7309975435289,7320636902828), powerIntervalFromScaled (814772927/856582400:ℚ) (8979972419841,8984467217883)⟩,⟨powerIntervalFromScaled (85598034285048207/500000000000000000:ℚ) (750435401951,753319604081), powerIntervalFromScaled (191896873554160807/500000000000000000:ℚ) (2453302586186,2458414196511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5385471123464,5400995605176), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6815625543845,6827789350742)⟩,⟨powerIntervalFromScaled (193431927642098207/500000000000000000:ℚ) (2482151706263,2487280352976), powerIntervalFromScaled (288122089145410807/500000000000000000:ℚ) (4453899909003,4459239110985)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6799367239434,6811577695203), powerIntervalFromScaled (6018842047/6424368000:ℚ) (8691954665438,8697623960919)⟩,⟨powerIntervalFromScaled (99940197133248207/500000000000000000:ℚ) (941948803980,945250756121), powerIntervalFromScaled (217427283346910807/500000000000000000:ℚ) (2946767835970,2952106075869)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (114381694994,116785097551), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (814772927/856582400:ℚ) (8979972419841,8984467217883), powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653)⟩,⟨powerIntervalFromScaled (31031751568971281/1000000000000000000:ℚ) (61241084625,61705069125), powerIntervalFromScaled (114846379008062769/500000000000000000:ℚ) (1155095799796,1158794734223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6815625543845,6827789350742), powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491)⟩,⟨powerIntervalFromScaled (271132542385171281/1000000000000000000:ℚ) (1473374865539,1477560263279), powerIntervalFromScaled (223063722807862769/500000000000000000:ℚ) (3059529949846,3064901975201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/6424368000:ℚ) (8691954665438,8697623960919), powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653)⟩,⟨powerIntervalFromScaled (31031751568971281/1000000000000000000:ℚ) (61241084625,61705069125), powerIntervalFromScaled (129247266728212769/500000000000000000:ℚ) (1373712738479,1377757955832)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15080078612305,15109053785835)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (766430757167/2000000000000:ℚ) (2447879821427,2452988173463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8427167104869,8433877189491), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12193734828114,12205041333519)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171510249577351793/500000000000000000:ℚ) (2080558456642,2085402436896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10830844895686,10834885097653), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15852833574626,15887003065194)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2305051532597/5000000000000:ℚ) (3210451190203,3215858835091)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (507657747721,514744385794), powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976)⟩ ![
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15080078612305,15109053785835), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17486983136181,17532710950453)⟩,⟨powerIntervalFromScaled (15130206173824341/62500000000000000:ℚ) (1247664810276,1251517255922), powerIntervalFromScaled (568333038492550551/1000000000000000000:ℚ) (4364468494155,4369831780001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12193734828114,12205041333519), powerIntervalFromScaled (894817157/755808000:ℚ) (14351947290063,14376198439810)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (252681787428250551/1000000000000000000:ℚ) (1328626420698,1332604742406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15852833574626,15887003065194), powerIntervalFromScaled (574496653/428291200:ℚ) (18747936446930,18803078370233)⟩,⟨powerIntervalFromScaled (19959924688330591/62500000000000000:ℚ) (1873412864806,1878066294930), powerIntervalFromScaled (695369780470550551/1000000000000000000:ℚ) (5867929462768,5872564820914)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1213856157268,1225820592976), powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214)⟩ ![
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17486983136181,17532710950453), powerIntervalFromScaled (11493911459/8565824000:ℚ) (18761830974701,18817078907858)⟩,⟨powerIntervalFromScaled (214375521620325717/500000000000000000:ℚ) (2886279973598,2891597470676), powerIntervalFromScaled (154283136446711227/250000000000000000:ℚ) (4925206629086,4930376166204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14351947290063,14376198439810), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15501521083517,15533306613771)⟩,⟨powerIntervalFromScaled (57623729314425717/500000000000000000:ℚ) (419895613192,421872120495), powerIntervalFromScaled (72188829094536227/250000000000000000:ℚ) (1615999413073,1620368174679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18747936446930,18803078370233), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20292790302200,20360007987595)⟩,⟨powerIntervalFromScaled (277423187157775717/500000000000000000:ℚ) (4213347792992,4218745578288), powerIntervalFromScaled (192856363440136227/250000000000000000:ℚ) (6833254451881,6837109774332)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1690841206881,1704876964214), powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797)⟩ ![
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (18761830974701,18817078907858), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19417201081016,19477503658636)⟩,⟨powerIntervalFromScaled (525647494130686107/1000000000000000000:ℚ) (3892046815787,3897490894655), powerIntervalFromScaled (629385893804836511/1000000000000000000:ℚ) (5069358307001,5074462303041)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15501521083517,15533306613771), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16094030173996,16129857649976)⟩,⟨powerIntervalFromScaled (199616505012286107/1000000000000000000:ℚ) (940124653488,943422920058), powerIntervalFromScaled (294621292938836511/1000000000000000000:ℚ) (1664396200408,1668822853619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20292790302200,20360007987595), powerIntervalFromScaled (12139584997/8565824000:ℚ) (21089692326012,21163358600824)⟩,⟨powerIntervalFromScaled (678743426880586107/1000000000000000000:ℚ) (5663219712440,5667991480639), powerIntervalFromScaled (797971388023636511/1000000000000000000:ℚ) (7181034309077,7184557524840)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1961208440138,1976124673797), powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294)⟩ ![
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19417201081016,19477503658636), powerIntervalFromScaled (296642737/214145600:ℚ) (20084571338423,20150128161102)⟩,⟨powerIntervalFromScaled (279090019518286957/500000000000000000:ℚ) (4250544195470,4255934223005), powerIntervalFromScaled (333079650762138939/500000000000000000:ℚ) (5509826891800,5514693715895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16094030173996,16129857649976), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16698392947222,16738448967131)⟩,⟨powerIntervalFromScaled (112931474167286957/500000000000000000:ℚ) (1126946764166,1130596874141), powerIntervalFromScaled (162495691063588939/500000000000000000:ℚ) (1922093792233,1926794924356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12139584997/8565824000:ℚ) (21089692326012,21163358600824), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21902966237916,21983359845506)⟩,⟨powerIntervalFromScaled (362714581768086957/500000000000000000:ℚ) (6243850454270,6248208038274), powerIntervalFromScaled (424741234982338939/500000000000000000:ℚ) (7871346134081,7874137406415)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2253126156526,2268797888294), powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20084571338423,20150128161102), powerIntervalFromScaled (1417836293/1007744000:ℚ) (20763968306322,20834981347351)⟩,⟨powerIntervalFromScaled (589474523471359007/1000000000000000000:ℚ) (4604746356861,4610038937383), powerIntervalFromScaled (350862675594909753/500000000000000000:ℚ) (5946790855427,5951370822377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16698392947222,16738448967131), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17314638026068,17359111718030)⟩,⟨powerIntervalFromScaled (250856684351259007/1000000000000000000:ℚ) (1314569255873,1318526260030), powerIntervalFromScaled (177069194128859753/500000000000000000:ℚ) (2180249456881,2185174041105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21902966237916,21983359845506), powerIntervalFromScaled (443741869/302323200:ℚ) (22732652616272,22820055942566)⟩,⟨powerIntervalFromScaled (771314013420659007/1000000000000000000:ℚ) (6831806089381,6835662741053), powerIntervalFromScaled (450116405355659753/500000000000000000:ℚ) (8570878180544,8572836272755)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2566804119206,2583091189697), powerIntervalFromScaled (35/64:ℚ) (2731865737148,2748403358595)⟩ ![
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (20763968306322,20834981347351), powerIntervalFromScaled (48578231983/34263296000:ℚ) (21108185009032,21182002633206)⟩,⟨powerIntervalFromScaled (127754426457360089/200000000000000000:ℚ) (5180672388498,5185721611555), powerIntervalFromScaled (350527164800929293/500000000000000000:ℚ) (5938448843482,5943034743325)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17314638026068,17359111718030), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17627225260256,17673979493211)⟩,⟨powerIntervalFromScaled (58767820852280089/200000000000000000:ℚ) (1657916567840,1662335592554), powerIntervalFromScaled (175126007801179293/500000000000000000:ℚ) (2145232667300,2150129725313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22732652616272,22820055942566), powerIntervalFromScaled (76085769667/51394944000:ℚ) (23153662994564,23244678200383)⟩,⟨powerIntervalFromScaled (167128112656360089/200000000000000000:ℚ) (7683870436819,7686869697245), powerIntervalFromScaled (453660943159779293/500000000000000000:ℚ) (8670092229639,8671925146324)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2731865737148,2748403358595), powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989)⟩ ![
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (21108185009032,21182002633206), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21455418188615,21532091766693)⟩,⟨powerIntervalFromScaled (653934481525276459/1000000000000000000:ℚ) (5362104627159,5367057018867), powerIntervalFromScaled (179362352339214297/250000000000000000:ℚ) (6143332635610,6147767861316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17627225260256,17673979493211), powerIntervalFromScaled (33769965527/25697472000:ℚ) (17942793616009,17991876606418)⟩,⟨powerIntervalFromScaled (305838506647676459/1000000000000000000:ℚ) (1758198649829,1762731617661), powerIntervalFromScaled (90856973332339297/250000000000000000:ℚ) (2264676778894,2269664327255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76085769667/51394944000:ℚ) (23153662994564,23244678200383), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23578791432323,23673490458952)⟩,⟨powerIntervalFromScaled (858482280078476459/1000000000000000000:ℚ) (7994009675786,7996661277937), powerIntervalFromScaled (232897319645689297/250000000000000000:ℚ) (9012461000120,9013849179775)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2902441215859,2919188955989), powerIntervalFromScaled (37/64:ℚ) (3078553906812,3095469613750)⟩ ![
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21455418188615,21532091766693), powerIntervalFromScaled (1972873121/1370531840:ℚ) (21805671066676,21885252258449)⟩,⟨powerIntervalFromScaled (535023044790821/800000000000000:ℚ) (5541646397044,5546494016862), powerIntervalFromScaled (733529832373696429/1000000000000000000:ℚ) (6346421225956,6350697113702)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (17942793616009,17991876606418), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18261346555918,18312806827728)⟩,⟨powerIntervalFromScaled (254013078982341/800000000000000:ℚ) (1857575645690,1862213155043), powerIntervalFromScaled (376285289301596429/1000000000000000000:ℚ) (2383201756276,2388269862373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23578791432323,23673490458952), powerIntervalFromScaled (77385073541/51394944000:ℚ) (24008042834259,24106498065353)⟩,⟨powerIntervalFromScaled (704892904287461/800000000000000:ℚ) (8305154361490,8307439285361), powerIntervalFromScaled (955654413064096429/1000000000000000000:ℚ) (9356117526567,9357039944180)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3078553906812,3095469613750), powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896)⟩ ![
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (21805671066676,21885252258449), powerIntervalFromScaled (24846813023/17131648000:ℚ) (22158946843842,22241487596515)⟩,⟨powerIntervalFromScaled (21353220188780343/31250000000000000:ℚ) (5719128815879,5723864399485), powerIntervalFromScaled (187323328533554393/250000000000000000:ℚ) (6547536966383,6551645582289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18261346555918,18312806827728), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18582887518070,18636773900850)⟩,⟨powerIntervalFromScaled (10277206092661593/31250000000000000:ℚ) (1955851206257,1960584340736), powerIntervalFromScaled (97205486141929393/250000000000000000:ℚ) (2500607441694,2505746726125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (24008042834259,24106498065353), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24441422069501,24543706328320)⟩,⟨powerIntervalFromScaled (14117815981238609/15625000000000000:ℚ) (8617121293802,8619021252616), powerIntervalFromScaled (244878796828679393/250000000000000000:ℚ) (9700872310630,9701308712883)⟩⟩])

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3260226616355,3277266452896), powerIntervalFromScaled (77/128:ℚ) (3353154962703,3370239907412)⟩ ![
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (22158946843842,22241487596515), powerIntervalFromScaled (99759050113/68526592000:ℚ) (22336719314122,22420759416827)⟩,⟨powerIntervalFromScaled (177036525066314043/250000000000000000:ℚ) (6026800627115,6031322814349), powerIntervalFromScaled (149346689276592601/200000000000000000:ℚ) (6514741599450,6518878123335)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18582887518070,18636773900850), powerIntervalFromScaled (275736694531/205579776000:ℚ) (18744779575282,18799897419637)⟩,⟨powerIntervalFromScaled (87635041922014043/250000000000000000:ℚ) (2147822757331,2152721880229), powerIntervalFromScaled (76929449332792601/200000000000000000:ℚ) (2461311947834,2466428338128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24441422069501,24543706328320), powerIntervalFromScaled (156719102893/102789888000:ℚ) (24659661136622,24763887354659)⟩,⟨powerIntervalFromScaled (234098405707789043/250000000000000000:ℚ) (9080740670615,9082037829999), powerIntervalFromScaled (196209248033232601/200000000000000000:ℚ) (9723129186541,9723533582554)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3353154962703,3370239907412), powerIntervalFromScaled (39/64:ℚ) (3447481632678,3464600108995)⟩ ![
    ⟨⟨powerIntervalFromScaled (99759050113/68526592000:ℚ) (22336719314122,22420759416827), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22515248700058,22600801246654)⟩,⟨powerIntervalFromScaled (143056488344188569/200000000000000000:ℚ) (6116126034074,6120581857666), powerIntervalFromScaled (754258192676345393/1000000000000000000:ℚ) (6611293052731,6615346719285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (275736694531/205579776000:ℚ) (18744779575282,18799897419637), powerIntervalFromScaled (138426044297/102789888000:ℚ) (18907419916422,18963781543520)⟩,⟨powerIntervalFromScaled (71217693567388569/200000000000000000:ℚ) (2197887858991,2202825991925), powerIntervalFromScaled (390556222362945393/1000000000000000000:ℚ) (2516989983701,2522138541695)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156719102893/102789888000:ℚ) (24659661136622,24763887354659), powerIntervalFromScaled (5245625161/3426329600:ℚ) (24878933972149,24985120518843)⟩,⟨powerIntervalFromScaled (189515324794188569/200000000000000000:ℚ) (9240308250279,9241389746459), powerIntervalFromScaled (992690119895245393/1000000000000000000:ℚ) (9892926305292,9893084058588)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3447481632678,3464600108995), powerIntervalFromScaled (79/128:ℚ) (3543209335436,3560349565095)⟩ ![
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22515248700058,22600801246654), powerIntervalFromScaled (20100529231/13705318400:ℚ) (22694535395959,22781613515787)⟩,⟨powerIntervalFromScaled (144467561979920389/200000000000000000:ℚ) (6204848255283,6209236251770), powerIntervalFromScaled (380851147671617309/500000000000000000:ℚ) (6707253698491,6711222946884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (18907419916422,18963781543520), powerIntervalFromScaled (277967482657/205579776000:ℚ) (19070808964526,19128426733224)⟩,⟨powerIntervalFromScaled (72310986307200389/200000000000000000:ℚ) (2247572332235,2252547507067), powerIntervalFromScaled (198191808543467309/500000000000000000:ℚ) (2572286229716,2577464927910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (24878933972149,24985120518843), powerIntervalFromScaled (158018406767/102789888000:ℚ) (25099241174962,25207406473942)⟩,⟨powerIntervalFromScaled (191741267421740389/200000000000000000:ℚ) (9399991618531,9400853214317), powerIntervalFromScaled (502140795579367309/500000000000000000:ℚ) (10062792703197,10062886145910)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3543209335436,3560349565095), powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667)⟩ ![
    ⟨⟨powerIntervalFromScaled (20100529231/13705318400:ℚ) (22694535395959,22781613515787), powerIntervalFromScaled (6304652761/4282912000:ℚ) (22874579794876,22963196652659)⟩,⟨powerIntervalFromScaled (729311964570088077/1000000000000000000:ℚ) (6292948109610,6297266896659), powerIntervalFromScaled (192266372929529429/250000000000000000:ℚ) (6802603510353,6806486865348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (277967482657/205579776000:ℚ) (19070808964526,19128426733224), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19234947141163,19293833447894)⟩,⟨powerIntervalFromScaled (366939321426788077/1000000000000000000:ℚ) (2296855238780,2301865547502), powerIntervalFromScaled (100532292810404429/250000000000000000:ℚ) (2627179103421,2632385979249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158018406767/102789888000:ℚ) (25099241174962,25207406473942), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25320583341816,25430745870738)⟩,⟨powerIntervalFromScaled (969782542470388077/1000000000000000000:ℚ) (9559769660334,9560407209058), powerIntervalFromScaled (253955103381504429/250000000000000000:ℚ) (10232637847532,10232986945794)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3640340750767,3657490755667), powerIntervalFromScaled (81/128:ℚ) (3738878529780,3756026133811)⟩ ![
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (22874579794876,22963196652659), powerIntervalFromScaled (101246242197/68526592000:ℚ) (23055382288611,23145551084363)⟩,⟨powerIntervalFromScaled (736204668403867341/1000000000000000000:ℚ) (6380406734340,6384655009948), powerIntervalFromScaled (776347522313056177/1000000000000000000:ℚ) (6897322778434,6901118849609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19234947141163,19293833447894), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19399834866452,19460002145117)⟩,⟨powerIntervalFromScaled (372241403032567341/1000000000000000000:ℚ) (2345716160288,2350759754478), powerIntervalFromScaled (407792628388456177/1000000000000000000:ℚ) (2681647524553,2686880679817)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25320583341816,25430745870738), powerIntervalFromScaled (53105903547/34263296000:ℚ) (25542961067360,25655139357745)⟩,⟨powerIntervalFromScaled (980805023097867341/1000000000000000000:ℚ) (9719621542319,9720030987465), powerIntervalFromScaled (1027306349651256177/1000000000000000000:ℚ) (10402598101484,10403207221444)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3738878529780,3756026133811), powerIntervalFromScaled (41/64:ℚ) (3838825295561,3855958126395)⟩ ![
    ⟨⟨powerIntervalFromScaled (101246242197/68526592000:ℚ) (23055382288611,23145551084363), powerIntervalFromScaled (50809020109/34263296000:ℚ) (23236943267728,23328677236651)⟩,⟨powerIntervalFromScaled (148603137381132449/200000000000000000:ℚ) (6467205579036,6471382120717), powerIntervalFromScaled (39177406537016959/50000000000000000:ℚ) (6991392103348,6995099584307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19399834866452,19460002145117), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19565472559070,19626933280925)⟩,⟨powerIntervalFromScaled (75492188937952449/200000000000000000:ℚ) (2394135181132,2399210271377), powerIntervalFromScaled (20668686758386959/50000000000000000:ℚ) (2735670899082,2740928499356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53105903547/34263296000:ℚ) (25542961067360,25655139357745), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25766374944152,25880587581222)⟩,⟨powerIntervalFromScaled (198354712956112449/200000000000000000:ℚ) (9879526705708,9879704080539), powerIntervalFromScaled (51936958259871959/50000000000000000:ℚ) (10572652346798,10573525761549)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3838825295561,3855958126395), powerIntervalFromScaled (83/128:ℚ) (3940183643816,3957289134655)⟩ ![
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (23236943267728,23328677236651), powerIntervalFromScaled (101989838239/68526592000:ℚ) (23419263121557,23512575533952)⟩,⟨powerIntervalFromScaled (149948957669378061/200000000000000000:ℚ) (6553326399676,6557430063648), powerIntervalFromScaled (790667063640081591/1000000000000000000:ℚ) (7084792390499,7088410058076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19565472559070,19626933280925), powerIntervalFromScaled (282429058909/205579776000:ℚ) (19731860636262,19794627309809)⟩,⟨powerIntervalFromScaled (76519543496218061/200000000000000000:ℚ) (2442092872314,2447197727599), powerIntervalFromScaled (418872241225781591/1000000000000000000:ℚ) (2789229104305,2794509378313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25766374944152,25880587581222), powerIntervalFromScaled (32123402903/20557977600:ℚ) (25990825562679,26107091185191)⟩,⟨powerIntervalFromScaled (200537591197858061/200000000000000000:ℚ) (10039406286713,10039464859543), powerIntervalFromScaled (1050118628763981591/1000000000000000000:ℚ) (10742779730478,10743921620408)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3940183643816,3957289134655), powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774)⟩ ![
    ⟨⟨powerIntervalFromScaled (101989838239/68526592000:ℚ) (23419263121557,23512575533952), powerIntervalFromScaled (5118081813/3426329600:ℚ) (23602342238209,23697246399376)⟩,⟨powerIntervalFromScaled (378195871850385397/500000000000000000:ℚ) (6638751253054,6642780973406), powerIntervalFromScaled (99713008826014187/125000000000000000:ℚ) (7177504844604,7181031558056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (19731860636262,19794627309809), powerIntervalFromScaled (70886113243/51394944000:ℚ) (19898999513854,19963084684733)⟩,⟨powerIntervalFromScaled (193825747585635397/500000000000000000:ℚ) (2489570276430,2494703223501), powerIntervalFromScaled (53035987392976687/125000000000000000:ℚ) (2842302474864,2847603713832)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32123402903/20557977600:ℚ) (25990825562679,26107091185191), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26216313511365,26334650811456)⟩,⟨powerIntervalFromScaled (506773993906485397/500000000000000000:ℚ) (10199117665387,10199415974202), powerIntervalFromScaled (132680563977014187/125000000000000000:ℚ) (10912959658464,10914374111617)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4042956143476,4060021534774), powerIntervalFromScaled (85/128:ℚ) (4147145337299,4164157678438)⟩ ![
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (23602342238209,23697246399376), powerIntervalFromScaled (6043143193/4030976000:ℚ) (23786181004575,23882690254722)⟩,⟨powerIntervalFromScaled (381478163290562589/500000000000000000:ℚ) (6723462491440,6727417279305), powerIntervalFromScaled (201164726032138739/250000000000000000:ℚ) (7269510964477,7272945664672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (19898999513854,19963084684733), powerIntervalFromScaled (56931969407/41115955200:ℚ) (20066889606262,20132305857141)⟩,⟨powerIntervalFromScaled (196311027072812589/500000000000000000:ℚ) (2536548893625,2541708316324), powerIntervalFromScaled (107405116092613739/250000000000000000:ℚ) (2894871789667,2900192346647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26216313511365,26334650811456), powerIntervalFromScaled (9524489317/6046464000:ℚ) (26442839376594,26563267099620)⟩,⟨powerIntervalFromScaled (512176726948362589/500000000000000000:ℚ) (10358818530693,10359360275203), powerIntervalFromScaled (268179147154588739/250000000000000000:ℚ) (11083171789601,11084862802039)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4147145337299,4164157678438), powerIntervalFromScaled (43/64:ℚ) (4252753742439,4269699893376)⟩ ![
    ⟨⟨powerIntervalFromScaled (6043143193/4030976000:ℚ) (23786181004575,23882690254722), powerIntervalFromScaled (51552616151/34263296000:ℚ) (23970779806343,24068907520492)⟩,⟨powerIntervalFromScaled (24044947286918183/31250000000000000:ℚ) (6807442757454,6811321700164), powerIntervalFromScaled (811531319507329069/1000000000000000000:ℚ) (7360792538027,7364134246624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (20066889606262,20132305857141), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20235531326502,20302291276973)⟩,⟨powerIntervalFromScaled (6211080833595029/15625000000000000:ℚ) (2583010668434,2588195007011), powerIntervalFromScaled (434869695155429069/1000000000000000000:ℚ) (2946918259597,2952256548771)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (26442839376594,26563267099620), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26670403742719,26792940687095)⟩,⟨powerIntervalFromScaled (16173502349738779/15625000000000000:ℚ) (10518489445565,10519278237258), powerIntervalFromScaled (1083934636167629069/1000000000000000000:ℚ) (11253396029811,11255367505983)⟩⟩])

private theorem secondRRLRLRLChecked : secondRRLRLRL.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4252753742439,4269699893376), powerIntervalFromScaled (173/256:ℚ) (4306090929000,4322998998568)⟩ ![
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (23970779806343,24068907520492), powerIntervalFromScaled (1652658101/1096425472:ℚ) (24063364340702,24162306313338)⟩,⟨powerIntervalFromScaled (97735963320598151/125000000000000000:ℚ) (6969664203949,6973392314535), powerIntervalFromScaled (808961844552696409/1000000000000000000:ℚ) (7326621515175,7329998232220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20235531326502,20302291276973), powerIntervalFromScaled (572665876259/411159552000:ℚ) (20320134175746,20387570719869)⟩,⟨powerIntervalFromScaled (51045357322585651/125000000000000000:ℚ) (2687151420786,2692387139752), powerIntervalFromScaled (431488285205796409/1000000000000000000:ℚ) (2913357496246,2918684508793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26670403742719,26792940687095), powerIntervalFromScaled (325781592589/205579776000:ℚ) (26784575545679,26908174166674)⟩,⟨powerIntervalFromScaled (131481262525298151/125000000000000000:ℚ) (10768741374066,10769924587268), powerIntervalFromScaled (1083548629886296409/1000000000000000000:ℚ) (11247525044369,11249486783387)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (173/256:ℚ) (4306090929000,4322998998568), powerIntervalFromScaled (87/128:ℚ) (4359783851002,4376650483887)⟩ ![
    ⟨⟨powerIntervalFromScaled (1652658101/1096425472:ℚ) (24063364340702,24162306313338), powerIntervalFromScaled (103477030323/68526592000:ℚ) (24156139028001,24255898615893)⟩,⟨powerIntervalFromScaled (785095935652746897/1000000000000000000:ℚ) (7011665681372,7015353823389), powerIntervalFromScaled (812306293616899/1000000000000000:ℚ) (7371108725674,7374439819086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (572665876259/411159552000:ℚ) (20320134175746,20387570719869), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20404925086200,20473041392669)⟩,⟨powerIntervalFromScaled (410772919157146897/1000000000000000000:ℚ) (2710453118054,2715699506219), powerIntervalFromScaled (434020571294499/1000000000000000:ℚ) (2938479130695,2943814637823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (325781592589/205579776000:ℚ) (26784575545679,26908174166674), powerIntervalFromScaled (54405207421/34263296000:ℚ) (26899007192084,27023672209128)⟩,⟨powerIntervalFromScaled (1057217056150446897/1000000000000000000:ℚ) (10849339655454,10850651748830), powerIntervalFromScaled (1089083652940399/1000000000000000:ℚ) (11331803242201,11333905193723)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4359783851002,4376650483887), powerIntervalFromScaled (175/256:ℚ) (4413832816135,4430654633791)⟩ ![
    ⟨⟨powerIntervalFromScaled (103477030323/68526592000:ℚ) (24156139028001,24255898615893), powerIntervalFromScaled (207325858667/137053184000:ℚ) (24249103916115,24349684480357)⟩,⟨powerIntervalFromScaled (788283410402122721/1000000000000000000:ℚ) (7053474950609,7057122937180), powerIntervalFromScaled (407814991471027731/500000000000000000:ℚ) (7415404671705,7418689942883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20404925086200,20473041392669), powerIntervalFromScaled (114979332877/82231910400:ℚ) (20489904109102,20558703351198)⟩,⟨powerIntervalFromScaled (413162016222022721/1000000000000000000:ℚ) (2733615270770,2738871970028), powerIntervalFromScaled (218265935013077731/500000000000000000:ℚ) (2963460294848,2968803933478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (26899007192084,27023672209128), powerIntervalFromScaled (327080896463/205579776000:ℚ) (27013698754416,27139434893528)⟩,⟨powerIntervalFromScaled (1062570226810422721/1000000000000000000:ℚ) (10929920714124,10931362549511), powerIntervalFromScaled (547302512129577731/500000000000000000:ℚ) (11416072294309,11418315374365)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (175/256:ℚ) (4413832816135,4430654633791), powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336)⟩ ![
    ⟨⟨powerIntervalFromScaled (207325858667/137053184000:ℚ) (24249103916115,24349684480357), powerIntervalFromScaled (12981103543/8565824000:ℚ) (24342259052846,24443663958852)⟩,⟨powerIntervalFromScaled (98931262960058827/125000000000000000:ℚ) (7095089937615,7098697591148), powerIntervalFromScaled (163786576608494437/200000000000000000:ℚ) (7459507191563,7462746451617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114979332877/82231910400:ℚ) (20489904109102,20558703351198), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20575071295603,20644556651187)⟩,⟨powerIntervalFromScaled (51941265372396327/125000000000000000:ℚ) (2756635771855,2761902430967), powerIntervalFromScaled (87804430455194437/200000000000000000:ℚ) (2988298802240,2993650216565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (327080896463/205579776000:ℚ) (27013698754416,27139434893528), powerIntervalFromScaled (819326371/513949440:ℚ) (27128650305032,27255462298808)⟩,⟨powerIntervalFromScaled (133488698438821327/125000000000000000:ℚ) (11010482203566,11012054631868), powerIntervalFromScaled (220022543407614437/200000000000000000:ℚ) (11500329783806,11502714897174)⟩⟩]))

private theorem secondRRLRLRRChecked : secondRRLRLRR.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split secondRRLRLRL secondRRLRLRR

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLRLChecked secondRRLRLRRChecked

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4468238130585,4485011731336), powerIntervalFromScaled (177/256:ℚ) (4523000099057,4539722058190)⟩ ![
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (24342259052846,24443663958852), powerIntervalFromScaled (208069454709/137053184000:ℚ) (24435604485922,24537837103419)⟩,⟨powerIntervalFromScaled (79459598850457189/100000000000000000:ℚ) (7136508585377,7140075737506), powerIntervalFromScaled (164442992918792027/200000000000000000:ℚ) (7503414140596,7506607210290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20575071295603,20644556651187), powerIntervalFromScaled (577127452511/411159552000:ℚ) (20660426696772,20730601348274)⟩,⟨powerIntervalFromScaled (41787721278027189/100000000000000000:ℚ) (2779512539152,2784788813702), powerIntervalFromScaled (88298277815892027/200000000000000000:ℚ) (3012992491086,3018351332524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27128650305032,27255462298808), powerIntervalFromScaled (109460066779/68526592000:ℚ) (27243861916164,27371754503771)⟩,⟨powerIntervalFromScaled (107323511372317189/100000000000000000:ℚ) (11091021791529,11092725652745), powerIntervalFromScaled (221121340925832027/200000000000000000:ℚ) (11584573308047,11587101348278)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (177/256:ℚ) (4523000099057,4539722058190), powerIntervalFromScaled (89/128:ℚ) (4578119024787,4594785894648)⟩ ![
    ⟨⟨powerIntervalFromScaled (208069454709/137053184000:ℚ) (24435604485922,24537837103419), powerIntervalFromScaled (20844125273/13705318400:ℚ) (24529140262995,24632203966020)⟩,⟨powerIntervalFromScaled (99715129754829961/125000000000000000:ℚ) (7177728853775,7181255345311), powerIntervalFromScaled (825476198431441167/1000000000000000000:ℚ) (7547123391067,7550270100766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (577127452511/411159552000:ℚ) (20660426696772,20730601348274), powerIntervalFromScaled (289121423287/205579776000:ℚ) (20745970363590,20816837498008)⟩,⟨powerIntervalFromScaled (52525407390454961/125000000000000000:ℚ) (2802243515134,2807529067480), powerIntervalFromScaled (443939551630241167/1000000000000000000:ℚ) (3037539223976,3042905151120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (109460066779/68526592000:ℚ) (27243861916164,27371754503771), powerIntervalFromScaled (164514926137/102789888000:ℚ) (27359333659923,27488311587088)⟩,⟨powerIntervalFromScaled (134818347632854961/125000000000000000:ℚ) (11171537159866,11173373283115), powerIntervalFromScaled (1111086960538241167/1000000000000000000:ℚ) (11668800478465,11671472327902)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4578119024787,4594785894648), powerIntervalFromScaled (179/256:ℚ) (4633595209560,4650203519646)⟩ ![
    ⟨⟨powerIntervalFromScaled (20844125273/13705318400:ℚ) (24529140262995,24632203966020), powerIntervalFromScaled (208813050751/137053184000:ℚ) (24622866431647,24726764598539)⟩,⟨powerIntervalFromScaled (400412612796270113/500000000000000000:ℚ) (7218748719455,7222234400329), powerIntervalFromScaled (828716555547694797/1000000000000000000:ℚ) (7590632832032,7593733021652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (20745970363590,20816837498008), powerIntervalFromScaled (579358240637/411159552000:ℚ) (20831702346954,20903265155845)⟩,⟨powerIntervalFromScaled (211254117826020113/500000000000000000:ℚ) (2824826666598,2830121165821), powerIntervalFromScaled (446366611278294797/1000000000000000000:ℚ) (3061936887596,3067309566165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (27359333659923,27488311587088), powerIntervalFromScaled (329679504211/205579776000:ℚ) (27475065608296,27605133627294)⟩,⟨powerIntervalFromScaled (541922282642670113/500000000000000000:ℚ) (11252026004387,11253995207935), powerIntervalFromScaled (1116553458423194797/1000000000000000000:ℚ) (11753008920414,11755825450224)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (179/256:ℚ) (4633595209560,4650203519646), powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777)⟩ ![
    ⟨⟨powerIntervalFromScaled (208813050751/137053184000:ℚ) (24622866431647,24726764598539), powerIntervalFromScaled (52296212193/34263296000:ℚ) (24716783039387,24821519052782)⟩,⟨powerIntervalFromScaled (803908524620588487/1000000000000000000:ℚ) (7259566175711,7263010904918), powerIntervalFromScaled (20798400177283209/25000000000000000:ℚ) (7633940369216,7636993888165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (579358240637/411159552000:ℚ) (20831702346954,20903265155845), powerIntervalFromScaled (5804736347/4111595520:ℚ) (20917622697677,20989884377150)⟩,⟨powerIntervalFromScaled (424792116151288487/1000000000000000000:ℚ) (2847259984382,2852563106238), powerIntervalFromScaled (11219313488203209/25000000000000000:ℚ) (3086183392442,3091562495232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (329679504211/205579776000:ℚ) (27475065608296,27605133627294), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27591057833149,27722220702796)⟩,⟨powerIntervalFromScaled (1089128442285488487/1000000000000000000:ℚ) (11332486034706,11334589125994), powerIntervalFromScaled (28050154302318209/25000000000000000:ℚ) (11837196273041,11840158343233)⟩⟩]))

private theorem secondRRLRRLLChecked : secondRRLRRLL.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4689428953721,4705975210777), powerIntervalFromScaled (181/256:ℚ) (4745620556193,4762101244302)⟩ ![
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (24716783039387,24821519052782), powerIntervalFromScaled (209556646793/137053184000:ℚ) (24810890133648,24916467380475)⟩,⟨powerIntervalFromScaled (403485454360003881/500000000000000000:ℚ) (7300179232357,7303582877906), powerIntervalFromScaled (835134524365336551/1000000000000000000:ℚ) (7677043924890,7680050632022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (20917622697677,20989884377150), powerIntervalFromScaled (34211119339/24185856000:ℚ) (21003731466490,21076695217200)⟩,⟨powerIntervalFromScaled (213527437274503881/500000000000000000:ℚ) (2869541483093,2874852909959), powerIntervalFromScaled (451157308037836551/1000000000000000000:ℚ) (3110276672562,3115661879397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27591057833149,27722220702796), powerIntervalFromScaled (66195761617/41115955200:ℚ) (27707310406226,27839572891868)⟩,⟨powerIntervalFromScaled (547199194048103881/500000000000000000:ℚ) (11412914974106,11415152749770), powerIntervalFromScaled (1127445075504636551/1000000000000000000:ℚ) (11921360189131,11924468648587)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (181/256:ℚ) (4745620556193,4762101244302), powerIntervalFromScaled (91/128:ℚ) (4802170314492,4818581895167)⟩ ![
    ⟨⟨powerIntervalFromScaled (209556646793/137053184000:ℚ) (24810890133648,24916467380475), powerIntervalFromScaled (104964222407/68526592000:ℚ) (24905187761795,25011609633267)⟩,⟨powerIntervalFromScaled (810012351628712577/1000000000000000000:ℚ) (7340585915604,7343948354457), powerIntervalFromScaled (838312078825371583/1000000000000000000:ℚ) (7719941437758,7722901201311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34211119339/24185856000:ℚ) (21003731466490,21076695217200), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21090028704035,21163697731178)⟩,⟨powerIntervalFromScaled (429296484912912577/1000000000000000000:ℚ) (2891669200827,2896988621656), powerIntervalFromScaled (453520888616471583/1000000000000000000:ℚ) (3134214685285,3139605682964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66195761617/41115955200:ℚ) (27707310406226,27839572891868), powerIntervalFromScaled (165814230011/102789888000:ℚ) (27823823399149,27957190272655)⟩,⟨powerIntervalFromScaled (1099654378886512577/1000000000000000000:ℚ) (11493310559385,11495683805289), powerIntervalFromScaled (1132870142764171583/1000000000000000000:ℚ) (12005498334976,12008754021471)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4802170314492,4818581895167), powerIntervalFromScaled (183/256:ℚ) (4859078524737,4875417437011)⟩ ![
    ⟨⟨powerIntervalFromScaled (104964222407/68526592000:ℚ) (24905187761795,25011609633267), powerIntervalFromScaled (42060048567/27410636800:ℚ) (24999675971118,25106945862728)⟩,⟨powerIntervalFromScaled (813032827225206541/1000000000000000000:ℚ) (7380784267954,7384105385978), powerIntervalFromScaled (210367160519462913/250000000000000000:ℚ) (7762630862833,7765543560379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21090028704035,21163697731178), powerIntervalFromScaled (583819816889/411159552000:ℚ) (21176514460876,21250891974181)⟩,⟨powerIntervalFromScaled (431516921449206541/1000000000000000000:ℚ) (2913641198917,2918968309182), powerIntervalFromScaled (113965813305787913/250000000000000000:ℚ) (3157995410969,3163391893217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (27823823399149,27957190272655), powerIntervalFromScaled (110759370653/68526592000:ℚ) (27940596883420,28075072923170)⟩,⟨powerIntervalFromScaled (1104896390960606541/1000000000000000000:ℚ) (11573670540727,11576180031987), powerIntervalFromScaled (284570337030512913/250000000000000000:ℚ) (12089608390225,12093012130454)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (183/256:ℚ) (4859078524737,4875417437011), powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187)⟩ ![
    ⟨⟨powerIntervalFromScaled (42060048567/27410636800:ℚ) (24999675971118,25106945862728), powerIntervalFromScaled (26334005107/17131648000:ℚ) (25094354808835,25202476120351)⟩,⟨powerIntervalFromScaled (816032309525514197/1000000000000000000:ℚ) (7420772348073,7424052039980), powerIntervalFromScaled (844604185879033247/1000000000000000000:ℚ) (7805110171335,7807975689725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (583819816889/411159552000:ℚ) (21176514460876,21250891974181), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21263188787491,21338278001213)⟩,⟨powerIntervalFromScaled (433716158501314197/1000000000000000000:ℚ) (2935455561673,2940790063318), powerIntervalFromScaled (458184373965233247/1000000000000000000:ℚ) (3181616852759,3187018520173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110759370653/68526592000:ℚ) (27940596883420,28075072923170), powerIntervalFromScaled (41615970487/25697472000:ℚ) (28057630930421,28193220921296)⟩,⟨powerIntervalFromScaled (1110124400755714197/1000000000000000000:ℚ) (11653992681556,11656639182568), powerIntervalFromScaled (1143678665973533247/1000000000000000000:ℚ) (12173688047764,12177240657368)⟩⟩]))

private theorem secondRRLRRLRChecked : secondRRLRRLR.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) true)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split secondRRLRRLL secondRRLRRLR

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRRLLChecked secondRRLRRLRChecked

private def secondRRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4916345481671,4932608142187), powerIntervalFromScaled (185/256:ℚ) (4973971478668,4990154281769)⟩ ![
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (25094354808835,25202476120351), powerIntervalFromScaled (211043838877/137053184000:ℚ) (25189224322093,25298200457554)⟩,⟨powerIntervalFromScaled (819010772682691639/1000000000000000000:ℚ) (7460548230684,7463786399977), powerIntervalFromScaled (847718682132843001/1000000000000000000:ℚ) (7847377350569,7850195585879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21263188787491,21338278001213), powerIntervalFromScaled (117210121003/82231910400:ℚ) (21350051734275,21425855867191)⟩,⟨powerIntervalFromScaled (435894170548291639/1000000000000000000:ℚ) (2957110396137,2962451997523), powerIntervalFromScaled (460484223096543001/1000000000000000000:ℚ) (3205077036340,3210483596340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (28057630930421,28193220921296), powerIntervalFromScaled (333577415833/205579776000:ℚ) (28174925611412,28311634344788)⟩,⟨powerIntervalFromScaled (1115338384841291639/1000000000000000000:ℚ) (11734274758412,11737059022876), powerIntervalFromScaled (1149062070856243001/1000000000000000000:ℚ) (12257735013569,12261437297159)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (185/256:ℚ) (4973971478668,4990154281769), powerIntervalFromScaled (93/128:ℚ) (5031956807751,5048056125568)⟩ ![
    ⟨⟨powerIntervalFromScaled (211043838877/137053184000:ℚ) (25189224322093,25298200457554), powerIntervalFromScaled (105707818449/68526592000:ℚ) (25284284557968,25394118925673)⟩,⟨powerIntervalFromScaled (25686505968285069/31250000000000000:ℚ) (7500110006457,7503306565375), powerIntervalFromScaled (212703025722347077/250000000000000000:ℚ) (7889430403821,7892201261296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117210121003/82231910400:ℚ) (21350051734275,21425855867191), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21437103351542,21513625626942)⟩,⟨powerIntervalFromScaled (13689091631353819/31250000000000000:ℚ) (2978603831845,2983952247699), powerIntervalFromScaled (115690693254072077/250000000000000000:ℚ) (3228374009710,3233785176485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (333577415833/205579776000:ℚ) (28174925611412,28311634344788), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28292480997536,28430313271271)⟩,⟨powerIntervalFromScaled (1094275703043967/976562500000000:ℚ) (11814514560809,11817437331757), powerIntervalFromScaled (288607884362297077/250000000000000000:ℚ) (12341747006590,12345599757774)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5031956807751,5048056125568), powerIntervalFromScaled (187/256:ℚ) (5090301759606,5106313942143)⟩ ![
    ⟨⟨powerIntervalFromScaled (105707818449/68526592000:ℚ) (25284284557968,25394118925673), powerIntervalFromScaled (12458084407/8061952000:ℚ) (25379535563464,25490231575972)⟩,⟨powerIntervalFromScaled (824904538855276033/1000000000000000000:ℚ) (7539455781901,7542610651364), powerIntervalFromScaled (853884420343927481/1000000000000000000:ℚ) (7931267350255,7933990744256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21437103351542,21513625626942), powerIntervalFromScaled (588281393141/411159552000:ℚ) (21524343689522,21601587335205)⟩,⟨powerIntervalFromScaled (440186418212676033/1000000000000000000:ℚ) (2999934020592,3005288971955), powerIntervalFromScaled (465019996267227481/1000000000000000000:ℚ) (3251505842952,3256921337408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28292480997536,28430313271271), powerIntervalFromScaled (19698630571/12092928000:ℚ) (28410297159815,28549257778244)⟩,⟨powerIntervalFromScaled (1125724182812076033/1000000000000000000:ℚ) (11894709891115,11897771900940), powerIntervalFromScaled (1159787040571127481/1000000000000000000:ℚ) (12425721758618,12429725760025)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (187/256:ℚ) (5090301759606,5106313942143), powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814)⟩ ![
    ⟨⟨powerIntervalFromScaled (12458084407/8061952000:ℚ) (25379535563464,25490231575972), powerIntervalFromScaled (10607961647/6852659200:ℚ) (25474977385514,25586538459636)⟩,⟨powerIntervalFromScaled (413909895424072017/500000000000000000:ℚ) (7578583679259,7581696788811), powerIntervalFromScaled (428467803417295493/500000000000000000:ℚ) (7972886224801,7975562078747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (588281393141/411159552000:ℚ) (21524343689522,21601587335205), powerIntervalFromScaled (147349196801/102789888000:ℚ) (21611772798364,21689741046630)⟩,⟨powerIntervalFromScaled (221150301726972017/500000000000000000:ℚ) (3021099136210,3026460350379), powerIntervalFromScaled (233627932766995493/500000000000000000:ℚ) (3274470628012,3279890177717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19698630571/12092928000:ℚ) (28410297159815,28549257778244), powerIntervalFromScaled (83881592911/51394944000:ℚ) (28528374169155,28668467943074)⟩,⟨powerIntervalFromScaled (565447975241622017/500000000000000000:ℚ) (11974858564420,11978060534902), powerIntervalFromScaled (582564277589195493/500000000000000000:ℚ) (12509657014151,12513813037458)⟩⟩]))

private theorem secondRRLRRRLChecked : secondRRLRRRL.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5149006623591,5164927998814), powerIntervalFromScaled (189/256:ℚ) (5208071687752,5223898561675)⟩ ![
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (25474977385514,25586538459636), powerIntervalFromScaled (212531030961/137053184000:ℚ) (25570610070980,25683039627774)⟩,⟨powerIntervalFromScaled (33228556865994877/40000000000000000:ℚ) (7617491836403,7620563124157), powerIntervalFromScaled (859965634841666521/1000000000000000000:ℚ) (8014285078060,8016913324377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (21611772798364,21689741046630), powerIntervalFromScaled (590512181267/411159552000:ℚ) (21699390728136,21778086815780)⟩,⟨powerIntervalFromScaled (17775738517394877/40000000000000000:ℚ) (3042097374345,3047464584825), powerIntervalFromScaled (469470353642266521/1000000000000000000:ℚ) (3297266478493,3302689817626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (28528374169155,28668467943074), powerIntervalFromScaled (112058674527/68526592000:ℚ) (28646712096341,28787943843004)⟩,⟨powerIntervalFromScaled (45442144000558877/40000000000000000:ℚ) (12054958408418,12058301050748), powerIntervalFromScaled (1170456056364666521/1000000000000000000:ℚ) (12593550530290,12597859336247)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (189/256:ℚ) (5208071687752,5223898561675), powerIntervalFromScaled (95/128:ℚ) (5267497238838,5283225895604)⟩ ![
    ⟨⟨powerIntervalFromScaled (212531030961/137053184000:ℚ) (25570610070980,25683039627774), powerIntervalFromScaled (106451414491/68526592000:ℚ) (25666433666654,25779735131419)⟩,⟨powerIntervalFromScaled (208396726519158131/250000000000000000:ℚ) (7656178406735,7659207819316), powerIntervalFromScaled (107871809623224339/125000000000000000:ℚ) (8055461976202,8058042556265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (590512181267/411159552000:ℚ) (21699390728136,21778086815780), powerIntervalFromScaled (59162757533/41115955200:ℚ) (21787197528823,21866624697129)⟩,⟨powerIntervalFromScaled (111616242948058131/250000000000000000:ℚ) (3062926952249,3068299898696), powerIntervalFromScaled (58957929194599339/125000000000000000:ℚ) (3319891529438,3325318398733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112058674527/68526592000:ℚ) (28646712096341,28787943843004), powerIntervalFromScaled (168412837759/102789888000:ℚ) (28765311012041,28907685555148)⟩,⟨powerIntervalFromScaled (285299277153183131/250000000000000000:ℚ) (12135007263277,12138491278088), powerIntervalFromScaled (146971189919836839/125000000000000000:ℚ) (12677400076604,12681862415060)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5267497238838,5283225895604), powerIntervalFromScaled (191/256:ℚ) (5327283562308,5342910264279)⟩ ![
    ⟨⟨powerIntervalFromScaled (106451414491/68526592000:ℚ) (25666433666654,25779735131419), powerIntervalFromScaled (213274627003/137053184000:ℚ) (25762448219257,25876625021528)⟩,⟨powerIntervalFromScaled (836438719072921449/1000000000000000000:ℚ) (7694641559084,7697629051576), powerIntervalFromScaled (432981053013138789/500000000000000000:ℚ) (8096415000865,8098947864940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59162757533/41115955200:ℚ) (21787197528823,21866624697129), powerIntervalFromScaled (592742969393/411159552000:ℚ) (21875193250330,21955354745065)⟩,⟨powerIntervalFromScaled (448515105289821449/1000000000000000000:ℚ) (3083586108566,3088964536731), powerIntervalFromScaled (236917539189988789/500000000000000000:ℚ) (3342343937136,3347774083827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (28765311012041,28907685555148), powerIntervalFromScaled (67495065491/41115955200:ℚ) (28884170986807,29027693156495)⟩,⟨powerIntervalFromScaled (1146326453611621449/1000000000000000000:ℚ) (12215002981521,12218629058915), powerIntervalFromScaled (590534459761488789/500000000000000000:ℚ) (12761203435015,12765820044946)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (191/256:ℚ) (5327283562308,5342910264279), powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185)⟩ ![
    ⟨⟨powerIntervalFromScaled (213274627003/137053184000:ℚ) (25762448219257,25876625021528), powerIntervalFromScaled (3338225391/2141456000:ℚ) (25858653775441,25973709348983)⟩,⟨powerIntervalFromScaled (167853867142133547/200000000000000000:ℚ) (7732879477614,7735825013500), powerIntervalFromScaled (217232123715097287/250000000000000000:ℚ) (8137142249064,8139627356259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (592742969393/411159552000:ℚ) (21875193250330,21955354745065), powerIntervalFromScaled (9279036929/6424368000:ℚ) (21963377942480,22044277013888)⟩,⟨powerIntervalFromScaled (90108767763593547/200000000000000000:ℚ) (3104073103139,3109456764816), powerIntervalFromScaled (118996315337722287/250000000000000000:ℚ) (3364621878922,3370055056692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67495065491/41115955200:ℚ) (28884170986807,29027693156495), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29003292091072,29147966723907)⟩,⟨powerIntervalFromScaled (230288322493133547/200000000000000000:ℚ) (12294943427920,12298712247495), powerIntervalFromScaled (296588558088197287/250000000000000000:ℚ) (12844958399691,12849730009222)⟩⟩]))

private theorem secondRRLRRRRChecked : secondRRLRRRR.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split secondRRLRRRL secondRRLRRRR

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRRLChecked secondRRLRRRRChecked

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5387430942350,5402951930185), powerIntervalFromScaled (193/256:ℚ) (5447939661887,5463351154629)⟩ ![
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (25858653775441,25973709348983), powerIntervalFromScaled (42803644609/27410636800:ℚ) (25955050381787,26070988164590)⟩,⟨powerIntervalFromScaled (842078731187742299/1000000000000000000:ℚ) (7770890361728,7773793912834), powerIntervalFromScaled (17437472330422657/20000000000000000:ℚ) (8177641833093,8180079151295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (21963377942480,22044277013888), powerIntervalFromScaled (594973757519/411159552000:ℚ) (22051751655017,22133391557811)⟩,⟨powerIntervalFromScaled (452551147891642299/1000000000000000000:ℚ) (3124386216808,3129774869778), powerIntervalFromScaled (9562279116864657/20000000000000000:ℚ) (3386723552987,3392159521909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29003292091072,29147966723907), powerIntervalFromScaled (338774631329/205579776000:ℚ) (29122674395154,29268506334119)⟩,⟨powerIntervalFromScaled (1156542562750842299/1000000000000000000:ℚ) (12374826479364,12378738710240), powerIntervalFromScaled (23832508669480657/20000000000000000:ℚ) (12928662776913,12933590103347)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (193/256:ℚ) (5447939661887,5463351154629), powerIntervalFromScaled (97/128:ℚ) (5508810002595,5524108197750)⟩ ![
    ⟨⟨powerIntervalFromScaled (42803644609/27410636800:ℚ) (25955050381787,26070988164590), powerIntervalFromScaled (107195010533/68526592000:ℚ) (26051638084807,26168461519080)⟩,⟨powerIntervalFromScaled (3379467523306521/4000000000000000:ℚ) (7808672425970,7811533972411), powerIntervalFromScaled (874797444176664897/1000000000000000000:ℚ) (8217911880438,8220301386261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (594973757519/411159552000:ℚ) (22051751655017,22133391557811), powerIntervalFromScaled (298044575791/205579776000:ℚ) (22140314437603,22222698430961)⟩,⟨powerIntervalFromScaled (1818148032598521/4000000000000000:ℚ) (3144523751225,3149917159200), powerIntervalFromScaled (480221135364764897/1000000000000000000:ℚ) (3408647178199,3414085704680)⟩⟩,
    ⟨⟨powerIntervalFromScaled (338774631329/205579776000:ℚ) (29122674395154,29268506334119), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29242317969255,29389312063744)⟩,⟨powerIntervalFromScaled (4646517128653321/4000000000000000:ℚ) (12454650024759,12458706325606), powerIntervalFromScaled (1196882498643064897/1000000000000000000:ℚ) (13012314384987,13017398134832)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5508810002595,5524108197750), powerIntervalFromScaled (195/256:ℚ) (5570042244909,5585223318530)⟩ ![
    ⟨⟨powerIntervalFromScaled (107195010533/68526592000:ℚ) (26051638084807,26168461519080), powerIntervalFromScaled (214761819087/137053184000:ℚ) (26148416930942,26266129463111)⟩,⟨powerIntervalFromScaled (84763376007339043/100000000000000000:ℚ) (7846223899942,7849043430063), powerIntervalFromScaled (175539990225692889/200000000000000000:ℚ) (8257950533681,8260292212411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (298044575791/205579776000:ℚ) (22140314437603,22222698430961), powerIntervalFromScaled (119440909129/82231910400:ℚ) (22229066339821,22312197687379)⟩,⟨powerIntervalFromScaled (45650139535299043/100000000000000000:ℚ) (3164484028670,3169881961236), powerIntervalFromScaled (96461354711052889/200000000000000000:ℚ) (3430390993911,3435831850642)⟩⟩,
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29242317969255,29389312063744), powerIntervalFromScaled (113357978401/68526592000:ℚ) (29362222883460,29510383989267)⟩,⟨powerIntervalFromScaled (116670174851819043/100000000000000000:ℚ) (12534411964911,12538612983978), powerIntervalFromScaled (240425080748812889/200000000000000000:ℚ) (13095911054113,13101151923107)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (195/256:ℚ) (5570042244909,5585223318530), powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805)⟩ ![
    ⟨⟨powerIntervalFromScaled (214761819087/137053184000:ℚ) (26148416930942,26266129463111), powerIntervalFromScaled (53783404277/34263296000:ℚ) (26245386966567,26363992047262)⟩,⟨powerIntervalFromScaled (170075868899242991/200000000000000000:ℚ) (7883543028207,7886320538526), powerIntervalFromScaled (880581110810056979/1000000000000000000:ℚ) (8297755950416,8300049795951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119440909129/82231910400:ℚ) (22229066339821,22312197687379), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22318007411175,22401889381020)⟩,⟨powerIntervalFromScaled (91688857076822991/200000000000000000:ℚ) (3184265391870,3189667624431), powerIntervalFromScaled (484370844185856979/1000000000000000000:ℚ) (3451953259803,3457396225696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (113357978401/68526592000:ℚ) (29362222883460,29510383989267), powerIntervalFromScaled (17036179357/10278988800:ℚ) (29482389207739,29631722187052)⟩,⟨powerIntervalFromScaled (234351987949602991/200000000000000000:ℚ) (12614110212417,12618456587561), powerIntervalFromScaled (1207354124789056979/1000000000000000000:ℚ) (13179450626297,13184849299434)⟩⟩]))

private theorem secondRRRLLLLChecked : secondRRRLLLL.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5631636668042,5646696774805), powerIntervalFromScaled (99/128:ℚ) (5755913167543,5770719719525)⟩ ![
    ⟨⟨powerIntervalFromScaled (53783404277/34263296000:ℚ) (26245386966567,26363992047262), powerIntervalFromScaled (4317544263/2741063680:ℚ) (26439900791431,26560301337884)⟩,⟨powerIntervalFromScaled (33843616184223411/40000000000000000:ℚ) (7825270744448,7828113751915), powerIntervalFromScaled (446633049184985851/500000000000000000:ℚ) (8473731675041,8475810687996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22318007411175,22401889381020), powerIntervalFromScaled (17663256701/12092928000:ℚ) (22496457258904,22581850295363)⟩,⟨powerIntervalFromScaled (18134097962655411/40000000000000000:ℚ) (3132506819638,3137897413166), powerIntervalFromScaled (247710497058935851/500000000000000000:ℚ) (3568116964825,3573567891482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (29482389207739,29631722187052), powerIntervalFromScaled (57003815169/34263296000:ℚ) (29723506365831,29875197704231)⟩,⟨powerIntervalFromScaled (46791625148911411/40000000000000000:ℚ) (12583062146325,12587351805823), powerIntervalFromScaled (612377867502335851/500000000000000000:ℚ) (13458688113617,13464619943362)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5755913167543,5770719719525), powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103)⟩ ![
    ⟨⟨powerIntervalFromScaled (4317544263/2741063680:ℚ) (26439900791431,26560301337884), powerIntervalFromScaled (27077601149/17131648000:ℚ) (26635179929007,26757389794118)⟩,⟨powerIntervalFromScaled (851393861361116793/1000000000000000000:ℚ) (7897347026566,7900108927863), powerIntervalFromScaled (898960407421143433/1000000000000000000:ℚ) (8553108989239,8555089321495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17663256701/12092928000:ℚ) (22496457258904,22581850295363), powerIntervalFromScaled (15069537899/10278988800:ℚ) (22675664375233,22762581603923)⟩,⟨powerIntervalFromScaled (457049508108416793/1000000000000000000:ℚ) (3170060614274,3175459777551), powerIntervalFromScaled (499479588401643433/1000000000000000000:ℚ) (3611088954396,3616541396532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (29723506365831,29875197704231), powerIntervalFromScaled (42915274361/25697472000:ℚ) (29965670001004,30119739223709)⟩,⟨powerIntervalFromScaled (1179754418801116793/1000000000000000000:ℚ) (12740399912943,12744978149671), powerIntervalFromScaled (1235195350380243433/1000000000000000000:ℚ) (13627098387540,13633355942547)⟩⟩])

private theorem secondRRRLLLRChecked : secondRRRLLLR.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRRLLL : SmallRowFastTree := .split secondRRRLLLL secondRRRLLLR

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLLChecked secondRRRLLLRChecked

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5881641710701,5896179072103), powerIntervalFromScaled (101/128:ℚ) (6008824488227,6023076855085)⟩ ![
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (26635179929007,26757389794118), powerIntervalFromScaled (108682202617/68526592000:ℚ) (26831224747811,26955257817954)⟩,⟨powerIntervalFromScaled (171322327805923927/200000000000000000:ℚ) (7968463939673,7971144860363), powerIntervalFromScaled (904568927721358931/1000000000000000000:ℚ) (8631520445140,8633402227366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (22675664375233,22762581603923), powerIntervalFromScaled (302506152043/205579776000:ℚ) (22855629153342,22944083735275)⟩,⟨powerIntervalFromScaled (92132016730443927/200000000000000000:ℚ) (3206873203620,3212280127699), powerIntervalFromScaled (503451519453458931/1000000000000000000:ℚ) (3653301645889,3658754839128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (29965670001004,30119739223709), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30208880668914,30365347351951)⟩,⟨powerIntervalFromScaled (237932129245863927/200000000000000000:ℚ) (12897442636136,12902311788665), powerIntervalFromScaled (1245577881121058931/1000000000000000000:ℚ) (13795245696423,13801831554460)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6008824488227,6023076855085), powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694)⟩ ![
    ⟨⟨powerIntervalFromScaled (108682202617/68526592000:ℚ) (26831224747811,26955257817954), powerIntervalFromScaled (3207470607/2015488000:ℚ) (27028035615271,27153905810214)⟩,⟨powerIntervalFromScaled (430871774167850657/500000000000000000:ℚ) (8038608229638,8041208357284), powerIntervalFromScaled (910091452308529437/1000000000000000000:ℚ) (8708951923946,8710735353637)⟩⟩,
    ⟨⟨powerIntervalFromScaled (302506152043/205579776000:ℚ) (22855629153342,22944083735275), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23036351985168,23126357116653)⟩,⟨powerIntervalFromScaled (232091994444400657/500000000000000000:ℚ) (3242932378011,3248346297007), powerIntervalFromScaled (507336582952429437/1000000000000000000:ℚ) (3694741969152,3700195196895)⟩⟩,
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30208880668914,30365347351951), powerIntervalFromScaled (1695690209/1007744000:ℚ) (30453138923412,30612022693473)⟩,⟨powerIntervalFromScaled (599754570223000657/500000000000000000:ℚ) (13054174217098,13059336542645), powerIntervalFromScaled (1255903140634429437/1000000000000000000:ℚ) (13963113271650,13970029925373)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6137463672289,6151415073694), powerIntervalFromScaled (103/128:ℚ) (6267561416850,6281195716154)⟩ ![
    ⟨⟨powerIntervalFromScaled (3207470607/2015488000:ℚ) (27028035615271,27153905810214), powerIntervalFromScaled (109425798659/68526592000:ℚ) (27225612897738,27353334170554)⟩,⟨powerIntervalFromScaled (433394700906064787/500000000000000000:ℚ) (8107766872520,8110286455763), powerIntervalFromScaled (915527776195041759/1000000000000000000:ℚ) (8785389536820,8787074877381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23036351985168,23126357116653), powerIntervalFromScaled (304736940169/205579776000:ℚ) (23217833261401,23309402173949)⟩,⟨powerIntervalFromScaled (233810519400914787/500000000000000000:ℚ) (3278226237900,3283646428046), powerIntervalFromScaled (511134576534541759/1000000000000000000:ℚ) (3735397158748,3740849751245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (30453138923412,30612022693473), powerIntervalFromScaled (34722010651/20557977600:ℚ) (30698445316554,30859765850859)⟩,⟨powerIntervalFromScaled (604649866313114787/500000000000000000:ℚ) (13210578733735,13216036408612), powerIntervalFromScaled (1266170944225541759/1000000000000000000:ℚ) (14130684521158,14137934378546)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6267561416850,6281195716154), powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994)⟩ ![
    ⟨⟨powerIntervalFromScaled (109425798659/68526592000:ℚ) (27225612897738,27353334170554), powerIntervalFromScaled (2744939917/1713164800:ℚ) (27423956960488,27553543297475)⟩,⟨powerIntervalFromScaled (435874506883325307/500000000000000000:ℚ) (8175927072222,8178366419846), powerIntervalFromScaled (18417553926614847/20000000000000000:ℚ) (8860819622555,8862407202379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (304736940169/205579776000:ℚ) (23217833261401,23309402173949), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23400073371503,23493219331731)⟩,⟨powerIntervalFromScaled (235485525066475307/500000000000000000:ℚ) (3312743189397,3318168968102), powerIntervalFromScaled (10296905995126847/20000000000000000:ℚ) (3775254749668,3780706083068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (30698445316554,30859765850859), powerIntervalFromScaled (21782463149/12848736000:ℚ) (30944800398618,31108577424770)⟩,⟨powerIntervalFromScaled (609516127824125307/500000000000000000:ℚ) (13366640437674,13372395557742), powerIntervalFromScaled (25527622181204847/20000000000000000:ℚ) (14297943026492,14305528411281)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6399119857997,6412420753994), powerIntervalFromScaled (105/128:ℚ) (6532141114261,6545092142347)⟩ ![
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (27423956960488,27553543297475), powerIntervalFromScaled (110169394701/68526592000:ℚ) (27623068167733,27754533588326)⟩,⟨powerIntervalFromScaled (876622200248471157/1000000000000000000:ℚ) (8243076258216,8245435738215), powerIntervalFromScaled (926141011566136307/1000000000000000000:ℚ) (8935228745318,8936718956864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23400073371503,23493219331731), powerIntervalFromScaled (61393545659/41115955200:ℚ) (23583072703709,23677809013246)⟩,⟨powerIntervalFromScaled (474233841349971157/1000000000000000000:ℚ) (3346471940086,3351902664984), powerIntervalFromScaled (518468554058136307/1000000000000000000:ℚ) (3814302573249,3819752068655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (30944800398618,31108577424770), powerIntervalFromScaled (58303119043/34263296000:ℚ) (31192204718112,31358458013963)⟩,⟨powerIntervalFromScaled (1228706544061471157/1000000000000000000:ℚ) (13522343751386,13528398332510), powerIntervalFromScaled (1286533454129836307/1000000000000000000:ℚ) (14464872539973,14472795692095)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6532141114261,6545092142347), powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247)⟩ ![
    ⟨⟨powerIntervalFromScaled (110169394701/68526592000:ℚ) (27623068167733,27754533588326), powerIntervalFromScaled (55270596361/34263296000:ℚ) (27822946882625,27956305439318)⟩,⟨powerIntervalFromScaled (881408779015866057/1000000000000000000:ℚ) (8309202083376,8311482122015), powerIntervalFromScaled (931317522617701291/1000000000000000000:ℚ) (9008603692508,9009996991368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61393545659/41115955200:ℚ) (23583072703709,23677809013246), powerIntervalFromScaled (154041561179/102789888000:ℚ) (23766831645042,23863171640432)⟩,⟨powerIntervalFromScaled (477409232613466057/1000000000000000000:ℚ) (3379401495061,3384836563040), powerIntervalFromScaled (522004142729101291/1000000000000000000:ℚ) (3852528753342,3857975875846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (31192204718112,31358458013963), powerIntervalFromScaled (87779504533/51394944000:ℚ) (31440658821791,31609408215296)⟩,⟨powerIntervalFromScaled (1238322434053766057/1000000000000000000:ℚ) (13677673265372,13684029243884), powerIntervalFromScaled (1296627800215501291/1000000000000000000:ℚ) (14631456981936,14639720057958)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6666627286928,6679211820247), powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911)⟩ ![
    ⟨⟨powerIntervalFromScaled (55270596361/34263296000:ℚ) (27822946882625,27956305439318), powerIntervalFromScaled (110912990743/68526592000:ℚ) (28023593467263,28158859245524)⟩,⟨powerIntervalFromScaled (886108569504777441/1000000000000000000:ℚ) (8374292421891,8376493502766), powerIntervalFromScaled (58525439502051023/62500000000000000:ℚ) (9080931472682,9082228376650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (23766831645042,23863171640432), powerIntervalFromScaled (309198516421/205579776000:ℚ) (23951350581313,24049307633925)⟩,⟨powerIntervalFromScaled (480497045746477441/1000000000000000000:ℚ) (3411521153207,3416959999444), powerIntervalFromScaled (32840741929557273/62500000000000000:ℚ) (3889921702670,3895365960387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (31440658821791,31609408215296), powerIntervalFromScaled (176208661003/102789888000:ℚ) (31690163254662,31861428623749)⟩,⟨powerIntervalFromScaled (1247879763421377441/1000000000000000000:ℚ) (13832613735483,13839272968635), powerIntervalFromScaled (81666498115957273/62500000000000000:ℚ) (14797680438089,14806285511658)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6802580460340,6814781710911), powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012)⟩ ![
    ⟨⟨powerIntervalFromScaled (110912990743/68526592000:ℚ) (28023593467263,28158859245524), powerIntervalFromScaled (27821197191/17131648000:ℚ) (28225008282702,28362195400890)⟩,⟨powerIntervalFromScaled (222680348199682193/250000000000000000:ℚ) (8438335367286,8440458030374), powerIntervalFromScaled (47070467207845927/50000000000000000:ℚ) (9152199313580,9153400401713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (309198516421/205579776000:ℚ) (23951350581313,24049307633925), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24136629897137,24236217413069)⟩,⟨powerIntervalFromScaled (120874276050932193/250000000000000000:ℚ) (3442820503686,3448262600668), powerIntervalFromScaled (26440577268740927/50000000000000000:ℚ) (3926470119414,3931911062507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (31690163254662,31861428623749), powerIntervalFromScaled (2947638549/1713164800:ℚ) (31940718560005,32114519832433)⟩,⟨powerIntervalFromScaled (314344592884657193/250000000000000000:ℚ) (13987150080294,13994114346722), powerIntervalFromScaled (65832089365560927/50000000000000000:ℚ) (14963527156941,14972476219227)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6940002702194,6951803722012), powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954)⟩ ![
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (28225008282702,28362195400890), powerIntervalFromScaled (22331317357/13705318400:ℚ) (28427191688956,28566314298242)⟩,⟨powerIntervalFromScaled (447623535799356687/500000000000000000:ℚ) (8501319230502,8503364071217), powerIntervalFromScaled (473162132550242407/500000000000000000:ℚ) (9222394660221,9223500571898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24136629897137,24236217413069), powerIntervalFromScaled (311429304547/205579776000:ℚ) (24322669975937,24423901395925)⟩,⟨powerIntervalFromScaled (243204616521106687/500000000000000000:ℚ) (3473289422647,3478734279183), powerIntervalFromScaled (266041487434392407/500000000000000000:ℚ) (3962162983968,3967600203664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (31940718560005,32114519832433), powerIntervalFromScaled (177507964877/102789888000:ℚ) (32192325279376,32368682432601)⟩,⟨powerIntervalFromScaled (633409049664506687/500000000000000000:ℚ) (14141267378588,14148538378777), powerIntervalFromScaled (663280539268192407/500000000000000000:ℚ) (15128981547301,15138276507444)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7078896063822,7090279745954), powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129)⟩ ![
    ⟨⟨powerIntervalFromScaled (22331317357/13705318400:ℚ) (28427191688956,28566314298242), powerIntervalFromScaled (56014192403/34263296000:ℚ) (28630144045006,28771216329291)⟩,⟨powerIntervalFromScaled (899685430194512799/1000000000000000000:ℚ) (8563232538077,8565200206314), powerIntervalFromScaled (475575801353978441/500000000000000000:ℚ) (9291505173092,9292516607069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (311429304547/205579776000:ℚ) (24322669975937,24423901395925), powerIntervalFromScaled (31254469861/20557977600:ℚ) (24509471199950,24612359999277)⟩,⟨powerIntervalFromScaled (489233258892612799/1000000000000000000:ℚ) (3502918070119,3508365230349), powerIntervalFromScaled (267632984853278441/500000000000000000:ℚ) (3996989555902,4002422683501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (32192325279376,32368682432601), powerIntervalFromScaled (89078808407/51394944000:ℚ) (32444983952626,32623917013666)⟩,⟨powerIntervalFromScaled (1276198789236512799/1000000000000000000:ℚ) (14294950866904,14302530223647), powerIntervalFromScaled (668210835572728441/500000000000000000:ℚ) (15294028175897,15303670861456)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7219262580476,7230211660129), powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224)⟩ ![
    ⟨⟨powerIntervalFromScaled (56014192403/34263296000:ℚ) (28630144045006,28771216329291), powerIntervalFromScaled (7048248803/4282912000:ℚ) (29038357037296,29183371353794)⟩,⟨powerIntervalFromScaled (110990915665973093/125000000000000000:ℚ) (8399524882372,8401695153399), powerIntervalFromScaled (244134528360425489/250000000000000000:ℚ) (9657641197250,9658139551507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31254469861/20557977600:ℚ) (24509471199950,24612359999277), powerIntervalFromScaled (19673467921/12848736000:ℚ) (24885358606705,24991602728284)⟩,⟨powerIntervalFromScaled (59482505102773093/125000000000000000:ℚ) (3363323183018,3368756190103), powerIntervalFromScaled (139340312722675489/250000000000000000:ℚ) (4241398668283,4246790648083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (32444983952626,32623917013666), powerIntervalFromScaled (11216057543/6424368000:ℚ) (32953459311691,33137604466989)⟩,⟨powerIntervalFromScaled (158676414511223093/125000000000000000:ℚ) (14183699193798,14191055083879), powerIntervalFromScaled (342990356190300489/250000000000000000:ℚ) (15893584465567,15904512388498)⟩⟩])

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7504423141082,7514450595224), powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (29038357037296,29183371353794), powerIntervalFromScaled (11351557689/6852659200:ℚ) (29449650111006,29598663586068)⟩,⟨powerIntervalFromScaled (89603606747167287/100000000000000000:ℚ) (8512314944274,8514346127846), powerIntervalFromScaled (492955032705061971/500000000000000000:ℚ) (9793942147385,9794244211188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (24885358606705,24991602728284), powerIntervalFromScaled (158503137431/102789888000:ℚ) (25264295151945,25373948909180)⟩,⟨powerIntervalFromScaled (48073622441257287/100000000000000000:ℚ) (3414013142447,3419452263037), powerIntervalFromScaled (281719298860661971/500000000000000000:ℚ) (4309429393344,4314806155690)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (32953459311691,33137604466989), powerIntervalFromScaled (30126037427/17131648000:ℚ) (33466148922272,33655586871299)⟩,⟨powerIntervalFromScaled (128754629491117287/100000000000000000:ℚ) (14481559848477,14489516923901), powerIntervalFromScaled (695801196966611971/500000000000000000:ℚ) (16228052637955,16239712237502)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7795500354542,7804535255770), powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744)⟩ ![
    ⟨⟨powerIntervalFromScaled (11351557689/6852659200:ℚ) (29449650111006,29598663586068), powerIntervalFromScaled (28564793233/17131648000:ℚ) (29864026101448,30017096120392)⟩,⟨powerIntervalFromScaled (56486997846574679/62500000000000000:ℚ) (8620644319608,8622539834461), powerIntervalFromScaled (497464416278926601/500000000000000000:ℚ) (9925679524334,9925789202935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158503137431/102789888000:ℚ) (25264295151945,25373948909180), powerIntervalFromScaled (4694662691/3023232000:ℚ) (25646283851770,25759401831181)⟩,⟨powerIntervalFromScaled (30328529352443429/62500000000000000:ℚ) (3461218107983,3466661918781), powerIntervalFromScaled (284579701818376601/500000000000000000:ℚ) (4373783085404,4379143988489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (33466148922272,33655586871299), powerIntervalFromScaled (45513882109/25697472000:ℚ) (33983057042846,34177868876787)⟩,⟨powerIntervalFromScaled (81590115416987179/62500000000000000:ℚ) (14777407237625,14785970450718), powerIntervalFromScaled (705503054098676601/500000000000000000:ℚ) (16560643815203,16573041149115)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8092509950763,8100480145744), powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894)⟩ ![
    ⟨⟨powerIntervalFromScaled (28564793233/17131648000:ℚ) (29864026101448,30017096120392), powerIntervalFromScaled (57501384487/34263296000:ℚ) (30281487828005,30438672033861)⟩,⟨powerIntervalFromScaled (455596845988632757/500000000000000000:ℚ) (8724432803073,8726196446680), powerIntervalFromScaled (1003592948748507253/1000000000000000000:ℚ) (10052684833983,10052763195626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (25646283851770,25759401831181), powerIntervalFromScaled (160733925557/102789888000:ℚ) (26031327704085,26147964763888)⟩,⟨powerIntervalFromScaled (244709733504732757/500000000000000000:ℚ) (3504874512696,3510321811943), powerIntervalFromScaled (574522221751207253/1000000000000000000:ℚ) (4434384912529,4439729598590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (33983057042846,34177868876787), powerIntervalFromScaled (18335483231/10278988800:ℚ) (34504187905643,34704455105316)⟩,⟨powerIntervalFromScaled (661548393058532757/500000000000000000:ℚ) (15071131313296,15080305024779), powerIntervalFromScaled (1430171255894007253/1000000000000000000:ℚ) (16891240852128,16904381339935)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8395467426787,8402299551894), powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662)⟩ ![
    ⟨⟨powerIntervalFromScaled (57501384487/34263296000:ℚ) (30281487828005,30438672033861), powerIntervalFromScaled (14468295627/8565824000:ℚ) (30702038094322,30863394386596)⟩,⟨powerIntervalFromScaled (459119970659948461/500000000000000000:ℚ) (8823603478374,8825239411196), powerIntervalFromScaled (1011900972408256797/1000000000000000000:ℚ) (10174844643922,10175106276639)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160733925557/102789888000:ℚ) (26031327704085,26147964763888), powerIntervalFromScaled (8092465981/5139494400:ℚ) (26419429688831,26539640957536)⟩,⟨powerIntervalFromScaled (246611964463948461/500000000000000000:ℚ) (3544923111372,3550372902085), powerIntervalFromScaled (579525629502256797/1000000000000000000:ℚ) (4491164176783,4496492555535)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (34504187905643,34704455105316), powerIntervalFromScaled (7693922341/4282912000:ℚ) (35029545716996,35235350150797)⟩,⟨powerIntervalFromScaled (670254974541848461/500000000000000000:ℚ) (15362624299317,15372412285908), powerIntervalFromScaled (1449096548828356797/1000000000000000000:ℚ) (17219728874190,17233617304552)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8704388054160,8710007550662), powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456)⟩ ![
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (30702038094322,30863394386596), powerIntervalFromScaled (1172335571/685265920:ℚ) (31552415383276,31722290566680)⟩,⟨powerIntervalFromScaled (6944505733130987/7812500000000000:ℚ) (8412983819061,8415137610303), powerIntervalFromScaled (13286924002355387/12500000000000000:ℚ) (10935703701354,10937154881843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (26419429688831,26539640957536), powerIntervalFromScaled (82040053873/51394944000:ℚ) (27204819886949,27332346033272)⟩,⟨powerIntervalFromScaled (14394871665364573/31250000000000000:ℚ) (3206626114232,3212032988315), powerIntervalFromScaled (7799493335595387/12500000000000000:ℚ) (5005357016190,5010490871066)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (35029545716996,35235350150797), powerIntervalFromScaled (46813185983/25697472000:ℚ) (36092958883251,36310084930670)⟩,⟨powerIntervalFromScaled (20650742126690099/15625000000000000:ℚ) (15046950496645,15056073625161), powerIntervalFromScaled (19021666957342887/12500000000000000:ℚ) (18498954887802,18515843242311)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9340178763490,9343144619456), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172335571/685265920:ℚ) (31552415383276,31722290566680), powerIntervalFromScaled (927505853/535364000:ℚ) (32415180089849,32593808809709)⟩,⟨powerIntervalFromScaled (449930769163687231/500000000000000000:ℚ) (8565692125132,8567656713883), powerIntervalFromScaled (107840826199089619/100000000000000000:ℚ) (11169435111799,11171267771040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82040053873/51394944000:ℚ) (27204819886949,27332346033272), powerIntervalFromScaled (649651937/401523000:ℚ) (28002477935073,28137542682312)⟩,⟨powerIntervalFromScaled (232550994347337231/500000000000000000:ℚ) (3252347083930,3257762731167), powerIntervalFromScaled (63278164925119619/100000000000000000:ℚ) (5109540613894,5114625251183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (36092958883251,36310084930670), powerIntervalFromScaled (296642737/160609200:ℚ) (37173329687094,37402109422318)⟩,⟨powerIntervalFromScaled (676957944162437231/500000000000000000:ℚ) (15588241287053,15598510378788), powerIntervalFromScaled (155923832325179619/100000000000000000:ℚ) (19170756227017,19189273316668)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB4T11Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB4T11Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB4T11Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB4T11Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB4T11Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB4T11Pack4Fast.wy smallRowParametersB4T11Pack4Fast.wz smallRowParametersB4T11Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((157/50:ℚ)):ℝ)≤p → p≤(((63/20:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(2414697937/3212184000:ℚ),(649651937/803046000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(927505853/1070728000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6254448273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5470040273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-63691/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((157/50:ℚ)):ℝ)≤p → p≤(((63/20:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(2414697937/3212184000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6978445273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4622477273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-10199/200000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((157/50:ℚ)):ℝ)≤p → p≤(((63/20:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7131866273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3211914273129/8000000000000:ℚ)):ℝ)*|v|^p+(((1149/10000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB4T9Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB4T10Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB4T11Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
