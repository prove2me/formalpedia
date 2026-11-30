-- Prove2me | solution 1 for Hlawka310.small_row_band_2_packet_0_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T07:59:09.83616+00:00
-- url     : https://prove2.me/submissions/faac082c-ec0e-4c83-b178-5bc561c2a8f0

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

def smallRowParametersB2T0Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(78/25:ℚ), (313/100:ℚ)⟩ : RatInterval),⟨![(296642737/321218400:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(4958231273129/8000000000000:ℚ),(3930543273129/8000000000000:ℚ),(70889/250000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (98927592611,101094864832), powerIntervalFromScaled (232871063/1606092000:ℚ) (163555471513,166744541675)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (263379335741044931/500000000000000000:ℚ) (3893108027391,3898638419910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (500757921710,507846965733)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (258324592499444931/500000000000000000:ℚ) (3783647982970,3789185488117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (519/2000:ℚ) (565083441488,572758057920)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (258324592499444931/500000000000000000:ℚ) (3783647982970,3789185488117)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (163555471513,166744541675), powerIntervalFromScaled (882523/3212184:ℚ) (638133532686,646431201319)⟩,⟨powerIntervalFromScaled (112561419760851279/250000000000000000:ℚ) (3090169928592,3095635465501), powerIntervalFromScaled (696939777708142599/1000000000000000000:ℚ) (5878015798027,5882717594417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (500757921710,507846965733), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1187687566750,1199627274356)⟩,⟨powerIntervalFromScaled (98731517934926279/250000000000000000:ℚ) (2547962735701,2553210407522), powerIntervalFromScaled (663219532688442599/1000000000000000000:ℚ) (5464285684193,5469257172563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/2000:ℚ) (565083441488,572758057920), powerIntervalFromScaled (1557/4000:ℚ) (1340253540753,1352959127946)⟩,⟨powerIntervalFromScaled (94898221595176279/250000000000000000:ℚ) (2403716198403,2408878022139), powerIntervalFromScaled (656786980710642599/1000000000000000000:ℚ) (5386467367069,5391484421917)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (638133532686,646431201319), powerIntervalFromScaled (1090913437/3212184000:ℚ) (1002324710064,1013207832219)⟩,⟨powerIntervalFromScaled (610022287385550969/1000000000000000000:ℚ) (4831630067484,4836921474761), powerIntervalFromScaled (732783103650197619/1000000000000000000:ℚ) (6328264457369,6332623058334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1187687566750,1199627274356), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1649297011408,1663311251035)⟩,⟨powerIntervalFromScaled (545011945503950969/1000000000000000000:ℚ) (4093259125743,4098764626821), powerIntervalFromScaled (677827700243797619/1000000000000000000:ℚ) (5642331668408,5647192670788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/4000:ℚ) (1340253540753,1352959127946), powerIntervalFromScaled (3633/8000:ℚ) (1861159635897,1875909449385)⟩,⟨powerIntervalFromScaled (523752125668950969/1000000000000000000:ℚ) (3860450318352,3865983323628), powerIntervalFromScaled (662571102843497619/1000000000000000000:ℚ) (5456425048936,5461401216168)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (1002324710064,1013207832219), powerIntervalFromScaled (649651937/1606092000:ℚ) (1454517594598,1467742520344)⟩,⟨powerIntervalFromScaled (20247241265637283/31250000000000000:ℚ) (5279687427725,5284764250741), powerIntervalFromScaled (192456970491617783/250000000000000000:ℚ) (6804649016202,6808592085517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1649297011408,1663311251035), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2191904958339,2207580009957)⟩,⟨powerIntervalFromScaled (8967624555298329/15625000000000000:ℚ) (4416831973734,4422266379909), powerIntervalFromScaled (176282662958017783/250000000000000000:ℚ) (5979965072667,5984593564592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/8000:ℚ) (1861159635897,1875909449385), powerIntervalFromScaled (519/1000:ℚ) (2473469002834,2489744597334)⟩,⟨powerIntervalFromScaled (17053484775043533/31250000000000000:ℚ) (4100993815081,4106498053989), powerIntervalFromScaled (170986097345792783/250000000000000000:ℚ) (5717424123536,5722235978631)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1454517594598,1467742520344), powerIntervalFromScaled (561399637/1284873600:ℚ) (1714261087434,1728513794664)⟩,⟨powerIntervalFromScaled (173854254400026071/250000000000000000:ℚ) (5859124500871,5863839590019), powerIntervalFromScaled (47356109693533849/62500000000000000:ℚ) (6647440999098,6651526916800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2191904958339,2207580009957), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2494033935927,2510347263814)⟩,⟨powerIntervalFromScaled (154308417671276071/250000000000000000:ℚ) (4915923152976,4921178795707), powerIntervalFromScaled (42747438670152599/62500000000000000:ℚ) (5717604103953,5722415839464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2473469002834,2489744597334), powerIntervalFromScaled (8823/16000:ℚ) (2814408357015,2831210424684)⟩,⟨powerIntervalFromScaled (146286838649526071/250000000000000000:ℚ) (4544485285900,4549881682915), powerIntervalFromScaled (40987663392058849/62500000000000000:ℚ) (5374590512296,5379614373519)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1714261087434,1728513794664), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1996744228303,2011904254117)⟩,⟨powerIntervalFromScaled (43765707274160897/62500000000000000:ℚ) (5919165820206,5923838345981), powerIntervalFromScaled (762410683673318553/1000000000000000000:ℚ) (6708381220597,6712412420685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2494033935927,2510347263814), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2816933482339,2833738693904)⟩,⟨powerIntervalFromScaled (38629242025492147/62500000000000000:ℚ) (4925704162227,4930955513509), powerIntervalFromScaled (684433398824018553/1000000000000000000:ℚ) (5723441245497,5728249098002)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8823/16000:ℚ) (2814408357015,2831210424684), powerIntervalFromScaled (4671/8000:ℚ) (3178786390853,3195936533029)⟩,⟨powerIntervalFromScaled (36365505530960897/62500000000000000:ℚ) (4506825569144,4512233747289), powerIntervalFromScaled (652395956715218553/1000000000000000000:ℚ) (5333552477080,5338599551972)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1996744228303,2011904254117), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2302179864374,2318109263754)⟩,⟨powerIntervalFromScaled (70041668088019091/100000000000000000:ℚ) (5921223092407,5925894143499), powerIntervalFromScaled (762469224853663913/1000000000000000000:ℚ) (6709139303730,6713169817886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2816933482339,2833738693904), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3160758583876,3177896316295)⟩,⟨powerIntervalFromScaled (61443797562609091/100000000000000000:ℚ) (4883189124765,4888458916417), powerIntervalFromScaled (680450299450063913/1000000000000000000:ℚ) (5674489430160,5679329568427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4671/8000:ℚ) (3178786390853,3195936533029), powerIntervalFromScaled (9861/16000:ℚ) (3566777999618,3584083090397)⟩,⟨powerIntervalFromScaled (57381929821589091/100000000000000000:ℚ) (4415601206937,4421035952817), powerIntervalFromScaled (644265008598663913/1000000000000000000:ℚ) (5236012207812,5241112545031)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2302179864374,2318109263754), powerIntervalFromScaled (429021187/803046000:ℚ) (2630768390646,2647312631666)⟩,⟨powerIntervalFromScaled (139182885737111407/200000000000000000:ℚ) (5865293217967,5870003976588), powerIntervalFromScaled (151574987006459081/200000000000000000:ℚ) (6649728786762,6653812665408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3160758583876,3177896316295), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3525656901802,3542955359695)⟩,⟨powerIntervalFromScaled (121270031176531407/200000000000000000:ℚ) (4788886845625,4794195545534), powerIntervalFromScaled (134403412616419081/200000000000000000:ℚ) (5571291904396,5576198018516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9861/16000:ℚ) (3566777999618,3584083090397), powerIntervalFromScaled (519/800:ℚ) (3978549812599,3995802609923)⟩,⟨powerIntervalFromScaled (112213086171971407/200000000000000000:ℚ) (4271925379232,4277396195954), powerIntervalFromScaled (126283024301579081/200000000000000000:ℚ) (5083044719110,5088223061580)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2630768390646,2647312631666), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2982699218642,2999687978952)⟩,⟨powerIntervalFromScaled (686748177782883611/1000000000000000000:ℚ) (5751951452140,5756740210508), powerIntervalFromScaled (748632202097007863/1000000000000000000:ℚ) (6530721965855,6534910332847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3525656901802,3542955359695), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3911769478625,3929044923220)⟩,⟨powerIntervalFromScaled (593812483356083611/1000000000000000000:ℚ) (4643870881941,4649233943896), powerIntervalFromScaled (659143350981407863/1000000000000000000:ℚ) (5414932214594,5419932796696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/800:ℚ) (3978549812599,3995802609923), powerIntervalFromScaled (10899/16000:ℚ) (4414260990103,4431240691686)⟩,⟨powerIntervalFromScaled (543592906509483611/1000000000000000000:ℚ) (4077584059457,4083092050958), powerIntervalFromScaled (613854059901707863/1000000000000000000:ℚ) (4876361069434,4881633770907)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2982699218642,2999687978952), powerIntervalFromScaled (384895037/642436800:ℚ) (3358151994784,3375399875445)⟩,⟨powerIntervalFromScaled (672923925655733143/1000000000000000000:ℚ) (5582360027815,5587259202591), powerIntervalFromScaled (4592177227488431/6250000000000000:ℚ) (6353257596324,6357595702786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3911769478625,3929044923220), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4319231344914,4336288541235)⟩,⟨powerIntervalFromScaled (576835059076733143/1000000000000000000:ℚ) (4449796617049,4455221733104), powerIntervalFromScaled (250719269687441/390625000000000:ℚ) (5207049174621,5212164803320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10899/16000:ℚ) (4414260990103,4431240691686), powerIntervalFromScaled (5709/8000:ℚ) (4874063908232,4890536659750)⟩,⟨powerIntervalFromScaled (521410247225233143/1000000000000000000:ℚ) (3835073530037,3840608278739), powerIntervalFromScaled (1848725560162653/3125000000000000:ℚ) (4618339248474,4623711182193)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3358151994784,3375399875445), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4180299130419,4197451908364)⟩,⟨powerIntervalFromScaled (612165483462791117/1000000000000000000:ℚ) (4856632836074,4861913863996), powerIntervalFromScaled (733017282030534071/1000000000000000000:ℚ) (6331240967975,6335597135959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4319231344914,4336288541235), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5198716093446,5214707124314)⟩,⟨powerIntervalFromScaled (510439961867791117/1000000000000000000:ℚ) (3716915759212,3722455271218), powerIntervalFromScaled (636909347017534071/1000000000000000000:ℚ) (5148271082523,5153416997794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/8000:ℚ) (4874063908232,4890536659750), powerIntervalFromScaled (1557/2000:ℚ) (5866524030958,5881231407643)⟩,⟨powerIntervalFromScaled (443787533534891117/1000000000000000000:ℚ) (3025159362678,3030606877788), powerIntervalFromScaled (581426090685734071/1000000000000000000:ℚ) (4502015893784,4507425542539)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4180299130419,4197451908364), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (55819880502552167/250000000000000000:ℚ) (1100784094045,1104445141465), powerIntervalFromScaled (354830043479162769/500000000000000000:ℚ) (6036582292713,6041168943626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5198716093446,5214707124314), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9594351158697,9596216634537)⟩,⟨powerIntervalFromScaled (27097299428752167/250000000000000000:ℚ) (380006232431,381880767326), powerIntervalFromScaled (303909195327812769/500000000000000000:ℚ) (4805962335274,4811264195496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5866524030958,5881231407643), powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (270518798452212769/500000000000000000:ℚ) (4049406119165,4054918359318)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14279786340414,14303803284833)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85827469283447833/250000000000000000:ℚ) (2073339403232,2078254095716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9594351158697,9596216634537), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15401012423010,15432416561802)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2077758280901/5000000000000:ℚ) (2746193645426,2751539362106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270), powerIntervalFromScaled (519/400:ℚ) (17369511999896,17414808000327)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6137908000327/10000000000000:ℚ) (4875621520035,4880894535810)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14279786340414,14303803284833), powerIntervalFromScaled (527096249/401523000:ℚ) (17804940879711,17853457372365)⟩,⟨powerIntervalFromScaled (159315609719483611/1000000000000000000:ℚ) (669830763193,672561068474), powerIntervalFromScaled (598798218745434071/1000000000000000000:ℚ) (4701366752699,4706709064530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15401012423010,15432416561802), powerIntervalFromScaled (34653708991/25697472000:ℚ) (18849583726922,18906030620119)⟩,⟨powerIntervalFromScaled (271438217979083611/1000000000000000000:ℚ) (1467353230602,1471596796329), powerIntervalFromScaled (704055543520834071/1000000000000000000:ℚ) (5966551521672,5971189808604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/400:ℚ) (17369511999896,17414808000327), powerIntervalFromScaled (5709/4000:ℚ) (21258866738440,21334629737290)⟩,⟨powerIntervalFromScaled (468288175667683611/1000000000000000000:ℚ) (3274122212800,3279627728744), powerIntervalFromScaled (946915455237934071/1000000000000000000:ℚ) (9228630229339,9229745054264)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (527096249/401523000:ℚ) (17804940879711,17853457372365), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21743059950897,21822866631440)⟩,⟨powerIntervalFromScaled (98345621259401071/250000000000000000:ℚ) (2533319865148,2538559395001), powerIntervalFromScaled (182999916922739081/200000000000000000:ℚ) (8774516738282,8776243046257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (18849583726922,18906030620119), powerIntervalFromScaled (3150337181/2141456000:ℚ) (22668016119412,22755689102810)⟩,⟨powerIntervalFromScaled (124461692439676071/250000000000000000:ℚ) (3582748342604,3588286399547), powerIntervalFromScaled (201656366350139081/200000000000000000:ℚ) (10121936407593,10122121286053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/4000:ℚ) (21258866738440,21334629737290), powerIntervalFromScaled (1557/1000:ℚ) (25565356821068,25678801181497)⟩,⟨powerIntervalFromScaled (184693767727626071/250000000000000000:ℚ) (6404565923782,6408861494550), powerIntervalFromScaled (260118607923879081/200000000000000000:ℚ) (14713938929357,14722505339375)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21743059950897,21822866631440), powerIntervalFromScaled (4841941303/3212184000:ℚ) (23868465783597,23966614777845)⟩,⟨powerIntervalFromScaled (348443343566647/488281250000000:ℚ) (6086119641378,6090669028225), powerIntervalFromScaled (252835457689342783/250000000000000000:ℚ) (10167109185879,10167363118987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (22668016119412,22755689102810), powerIntervalFromScaled (3150337181/2055797760:ℚ) (24717156009184,24822885570646)⟩,⟨powerIntervalFromScaled (25190862014874783/31250000000000000:ℚ) (7281800318313,7285276887971), powerIntervalFromScaled (274242227509367783/250000000000000000:ℚ) (11456841145991,11459189558036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/1000:ℚ) (25565356821068,25678801181497), powerIntervalFromScaled (519/320:ℚ) (27876410077001,28011542100078)⟩,⟨powerIntervalFromScaled (34245051707549783/31250000000000000:ℚ) (11439544860867,11441863676019), powerIntervalFromScaled (353958640745167783/250000000000000000:ℚ) (16669032833263,16681873594635)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (23868465783597,23966614777845), powerIntervalFromScaled (252516587/160609200:ℚ) (26098847088386,26217212717914)⟩,⟨powerIntervalFromScaled (842809648967150969/1000000000000000000:ℚ) (7774925635399,7777870701605), powerIntervalFromScaled (1162937728710197619/1000000000000000000:ℚ) (12483436064612,12487609776375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (24717156009184,24822885570646), powerIntervalFromScaled (40954383353/25697472000:ℚ) (26860196040806,26985674521760)⟩,⟨powerIntervalFromScaled (927678671525850969/1000000000000000000:ℚ) (8954040777239,8955529470907), powerIntervalFromScaled (1239783909094797619/1000000000000000000:ℚ) (13714197718674,13720727064715)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/320:ℚ) (27876410077001,28011542100078), powerIntervalFromScaled (6747/4000:ℚ) (30293365438319,30452154960550)⟩,⟨powerIntervalFromScaled (1243604078307550969/1000000000000000000:ℚ) (13776339770999,13782992609292), powerIntervalFromScaled (1586431952973797619/1000000000000000000:ℚ) (19702259068632,19722404769757)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398)⟩ ![
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26098847088386,26217212717914), powerIntervalFromScaled (10309053917/6424368000:ℚ) (27253570646049,27382764650188)⟩,⟨powerIntervalFromScaled (510238421247634469/500000000000000000:ℚ) (10302345014564,10302807485403), powerIntervalFromScaled (1196191789878242599/1000000000000000000:ℚ) (13011489709394,13016652655075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (26860196040806,26985674521760), powerIntervalFromScaled (166967870593/102789888000:ℚ) (27967067661664,28103069555377)⟩,⟨powerIntervalFromScaled (548305868868634469/500000000000000000:ℚ) (11451359892591,11453698921008), powerIntervalFromScaled (1268222280397142599/1000000000000000000:ℚ) (14178944849929,14186407939557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6747/4000:ℚ) (30293365438319,30452154960550), powerIntervalFromScaled (27507/16000:ℚ) (31541713233437,31713086448048)⟩,⟨powerIntervalFromScaled (719964338744284469/500000000000000000:ℚ) (17087537079097,17101339280632), powerIntervalFromScaled (1629223969664242599/1000000000000000000:ℚ) (20488128485994,20510286649531)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309053917/6424368000:ℚ) (27253570646049,27382764650188), powerIntervalFromScaled (5258722177/3212184000:ℚ) (28434736165928,28575247528936)⟩,⟨powerIntervalFromScaled (27202309082853221/25000000000000000:ℚ) (11320868222551,11322985029623), powerIntervalFromScaled (1270057614201810783/1000000000000000000:ℚ) (14209107938167,14216632432941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (27967067661664,28103069555377), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29097579295840,29244544706880)⟩,⟨powerIntervalFromScaled (28986051621890721/25000000000000000:ℚ) (12428334318246,12432406723821), powerIntervalFromScaled (1336987331996210783/1000000000000000000:ℚ) (15322935855673,15332793904055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27507/16000:ℚ) (31541713233437,31713086448048), powerIntervalFromScaled (14013/8000:ℚ) (32816722619605,33001191296758)⟩,⟨powerIntervalFromScaled (37922665551323221/25000000000000000:ℚ) (18446588191953,18463617479710), powerIntervalFromScaled (1712651990984010783/1000000000000000000:ℚ) (22048189744577,22074476274162)⟩⟩])

private theorem firstRRLRLChecked : firstRRLRL.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746)⟩ ![
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (28434736165928,28575247528936), powerIntervalFromScaled (10725834791/6424368000:ℚ) (29642407229129,29794731514437)⟩,⟨powerIntervalFromScaled (577926130917224663/500000000000000000:ℚ) (12371829784097,12375798687473), powerIntervalFromScaled (672057110275421949/500000000000000000:ℚ) (15443113026954,15453230327755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29097579295840,29244544706880), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30251784031445,30410158564534)⟩,⟨powerIntervalFromScaled (611068287412824663/500000000000000000:ℚ) (13428299791143,13434266492476), powerIntervalFromScaled (702828462780271949/500000000000000000:ℚ) (16493250507465,16505692150208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14013/8000:ℚ) (32816722619605,33001191296758), powerIntervalFromScaled (5709/3200:ℚ) (34118453470460,34316535620977)⟩,⟨powerIntervalFromScaled (797025453601074663/500000000000000000:ℚ) (19841460465440,19861959236369), powerIntervalFromScaled (898147315602421949/500000000000000000:ℚ) (23648503422596,23679198193733)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746), powerIntervalFromScaled (47/64:ℚ) (5180898604923,5196918594158)⟩ ![
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (29642407229129,29794731514437), powerIntervalFromScaled (21660060019/12848736000:ℚ) (30256201906895,30414620518172)⟩,⟨powerIntervalFromScaled (625249704984148249/500000000000000000:ℚ) (13888731911298,13895609175472), powerIntervalFromScaled (1355686773875069129/1000000000000000000:ℚ) (15638892938258,15649435605509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30251784031445,30410158564534), powerIntervalFromScaled (116562475697/68526592000:ℚ) (30837787666823,31002035560040)⟩,⟨powerIntervalFromScaled (655718545099948249/500000000000000000:ℚ) (14894569696478,14903515309896), powerIntervalFromScaled (1414428278061869129/1000000000000000000:ℚ) (16644708852210,16657494217726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/3200:ℚ) (34118453470460,34316535620977), powerIntervalFromScaled (57609/32000:ℚ) (34779357890060,34984442957153)⟩,⟨powerIntervalFromScaled (849052017050698249/500000000000000000:ℚ) (21773525326457,21799072569645), powerIntervalFromScaled (1812669017773169129/1000000000000000000:ℚ) (23965958804411,23997547858632)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5180898604923,5196918594158), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (21660060019/12848736000:ℚ) (30256201906895,30414620518172), powerIntervalFromScaled (2733556307/1606092000:ℚ) (30876646317523,31041285567656)⟩,⟨powerIntervalFromScaled (321282247466201279/250000000000000000:ℚ) (14457573722645,14465607696998), powerIntervalFromScaled (1392193801987038213/1000000000000000000:ℚ) (16261639982132,16273560072286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (30837787666823,31002035560040), powerIntervalFromScaled (22052360267/12848736000:ℚ) (31429734098301,31599968780066)⟩,⟨powerIntervalFromScaled (335821891464401279/250000000000000000:ℚ) (15429158187857,15439245311863), powerIntervalFromScaled (1448062123228038213/1000000000000000000:ℚ) (17229558119744,17243690127500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57609/32000:ℚ) (34779357890060,34984442957153), powerIntervalFromScaled (3633/2000:ℚ) (35446964691641,35659184478163)⟩,⟨powerIntervalFromScaled (434361147045326279/250000000000000000:ℚ) (22518798634283,22546363838168), powerIntervalFromScaled (1853983693037738213/1000000000000000000:ℚ) (24772921652678,24806812368433)⟩⟩]))

private theorem firstRRLRRChecked : firstRRLRR.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split firstRRLRL firstRRLRR

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRLRLChecked firstRRLRRChecked

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109)⟩ ![
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (30876646317523,31041285567656), powerIntervalFromScaled (22076840893/12848736000:ℚ) (31503748106025,31674735102708)⟩,⟨powerIntervalFromScaled (1319792019777835179/1000000000000000000:ℚ) (15034218204081,15043459255249), powerIntervalFromScaled (714371347634844931/500000000000000000:ℚ) (16892829183496,16906182128452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (31429734098301,31599968780066), powerIntervalFromScaled (355988101453/205579776000:ℚ) (32027629725273,32203965289929)⟩,⟨powerIntervalFromScaled (1375100797855635179/1000000000000000000:ℚ) (15969095741957,15980364196155), powerIntervalFromScaled (740832856995894931/500000000000000000:ℚ) (17820285565239,17835808193790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/2000:ℚ) (35446964691641,35659184478163), powerIntervalFromScaled (58647/32000:ℚ) (36121281092547,36340768156909)⟩,⟨powerIntervalFromScaled (1776823857189635179/1000000000000000000:ℚ) (23272782436316,23302427116931), powerIntervalFromScaled (947673000344894931/500000000000000000:ℚ) (25589316890676,25625576600946)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (22076840893/12848736000:ℚ) (31503748106025,31674735102708), powerIntervalFromScaled (2228523133/1284873600:ℚ) (32137514853566,32314977493462)⟩,⟨powerIntervalFromScaled (1354487699589006661/1000000000000000000:ℚ) (15618570899378,15629069240436), powerIntervalFromScaled (1465332545945023367/1000000000000000000:ℚ) (17532365378814,17547206462564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (32027629725273,32203965289929), powerIntervalFromScaled (59856406439/34263296000:ℚ) (32631480897050,32814032100273)⟩,⟨powerIntervalFromScaled (1406875861513806661/1000000000000000000:ℚ) (16514271872902,16526761096859), powerIntervalFromScaled (1515238006626123367/1000000000000000000:ℚ) (18416777914749,18433734752801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58647/32000:ℚ) (36121281092547,36340768156909), powerIntervalFromScaled (29583/16000:ℚ) (36802314253630,37029201904596)⟩,⟨powerIntervalFromScaled (1816240998241206661/1000000000000000000:ℚ) (24035389398770,24067174891324), powerIntervalFromScaled (1936754987058423367/1000000000000000000:ℚ) (26415055613492,26453751478227)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650)⟩ ![
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (32137514853566,32314977493462), powerIntervalFromScaled (22493621767/12848736000:ℚ) (32777954078597,32962021041592)⟩,⟨powerIntervalFromScaled (27784305012997183/20000000000000000:ℚ) (16210540532775,16222346222976), powerIntervalFromScaled (1501962470736113563/1000000000000000000:ℚ) (18180156478716,18196540836877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (32631480897050,32814032100273), powerIntervalFromScaled (72457755163/41115955200:ℚ) (33241293913685,33430176167971)⟩,⟨powerIntervalFromScaled (28772237099965183/20000000000000000:ℚ) (17064578912553,17078327966856), powerIntervalFromScaled (1548777983374013563/1000000000000000000:ℚ) (19018924657234,19037358904400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29583/16000:ℚ) (36802314253630,37029201904596), powerIntervalFromScaled (11937/6400:ℚ) (37490071280195,37724493571752)⟩,⟨powerIntervalFromScaled (37113903813125183/20000000000000000:ℚ) (24806534587933,24840522047233), powerIntervalFromScaled (1978209723752113563/1000000000000000000:ℚ) (27250051284576,27291250290777)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (22493621767/12848736000:ℚ) (32777954078597,32962021041592), powerIntervalFromScaled (5675503051/3212184000:ℚ) (33425073237951,33615873981505)⟩,⟨powerIntervalFromScaled (355993478714306493/250000000000000000:ℚ) (16810038814423,16823201759043), powerIntervalFromScaled (76931580489998409/50000000000000000:ℚ) (18836113285958,18854095905410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (33241293913685,33430176167971), powerIntervalFromScaled (91359778249/51394944000:ℚ) (33857075026785,34052404397006)⟩,⟨powerIntervalFromScaled (367576974591506493/250000000000000000:ℚ) (17619911861674,17634959429057), powerIntervalFromScaled (79114232567503409/50000000000000000:ℚ) (19626617902750,19646572370382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/6400:ℚ) (37490071280195,37724493571752), powerIntervalFromScaled (15051/8000:ℚ) (38184559222904,38426650949220)⟩,⟨powerIntervalFromScaled (473796408754256493/250000000000000000:ℚ) (25586135348330,25622385749247), powerIntervalFromScaled (100985465328573409/50000000000000000:ℚ) (28094219618248,28137988580112)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860)⟩ ![
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (33425073237951,33615873981505), powerIntervalFromScaled (22910402641/12848736000:ℚ) (34078879727912,34276544481503)⟩,⟨powerIntervalFromScaled (72938147689092833/50000000000000000:ℚ) (17416980262289,17431550212578), powerIntervalFromScaled (1575339125725059363/1000000000000000000:ℚ) (19500149328353,19519785046980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (33857075026785,34052404397006), powerIntervalFromScaled (122863150059/68526592000:ℚ) (34478830440299,34680723639324)⟩,⟨powerIntervalFromScaled (75098156633262833/50000000000000000:ℚ) (18180168252466,18196552638997), powerIntervalFromScaled (1615757041507159363/1000000000000000000:ℚ) (20239752251192,20261269363290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15051/8000:ℚ) (38184559222904,38426650949220), powerIntervalFromScaled (60723/32000:ℚ) (38885785078673,39135681769122)⟩,⟨powerIntervalFromScaled (96735577613857833/50000000000000000:ℚ) (26374111189493,26412685327464), powerIntervalFromScaled (2061252854486959363/1000000000000000000:ℚ) (28947478470382,28993884029491)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860), powerIntervalFromScaled (107/128:ℚ) (6827004845893,6839249904553)⟩ ![
    ⟨⟨powerIntervalFromScaled (22910402641/12848736000:ℚ) (34078879727912,34276544481503), powerIntervalFromScaled (46029195719/25697472000:ℚ) (34408293016908,34609438851331)⟩,⟨powerIntervalFromScaled (1508942600304662743/1000000000000000000:ℚ) (18304447538259,18321132028894), powerIntervalFromScaled (1578624023230493063/1000000000000000000:ℚ) (19559930288346,19579716523827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (34478830440299,34680723639324), powerIntervalFromScaled (148065847507/82231910400:ℚ) (34791950435603,34997169517675)⟩,⟨powerIntervalFromScaled (1548937671543362743/1000000000000000000:ℚ) (19021806330776,19040247718313), powerIntervalFromScaled (1617397089864893063/1000000000000000000:ℚ) (20269948567882,20291543370960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60723/32000:ℚ) (38885785078673,39135681769122), powerIntervalFromScaled (24393/12800:ℚ) (39238926896007,39492777120450)⟩,⟨powerIntervalFromScaled (1989633135380762743/1000000000000000000:ℚ) (27481600471381,27523500514154), powerIntervalFromScaled (2066957850142393063/1000000000000000000:ℚ) (29065288280041,29112060888061)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6827004845893,6839249904553), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (46029195719/25697472000:ℚ) (34408293016908,34609438851331), powerIntervalFromScaled (11559396539/6424368000:ℚ) (34739380885254,34944040644912)⟩,⟨powerIntervalFromScaled (381630744187158097/250000000000000000:ℚ) (18618686856142,18636135824828), powerIntervalFromScaled (1596839555024692283/1000000000000000000:ℚ) (19892488414059,19913116982175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (34791950435603,34997169517675), powerIntervalFromScaled (185869893679/102789888000:ℚ) (35106566311287,35315140695672)⟩,⟨powerIntervalFromScaled (391222179654533097/250000000000000000:ℚ) (19310354573634,19329514264972), powerIntervalFromScaled (1633949560100692283/1000000000000000000:ℚ) (20575513660574,20597898447296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24393/12800:ℚ) (39238926896007,39492777120450), powerIntervalFromScaled (30621/16000:ℚ) (39593755791534,39851593705803)⟩,⟨powerIntervalFromScaled (502396591164633097/250000000000000000:ℚ) (27887544657643,27930680836274), powerIntervalFromScaled (2087594861113792283/1000000000000000000:ℚ) (29492722640073,29540833004467)⟩⟩]))

private theorem firstRRRLRLChecked : firstRRRLRL.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def firstRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (109/128:ℚ) (7101681734355,7113102058476)⟩ ![
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (34739380885254,34944040644912), powerIntervalFromScaled (46445976593/25697472000:ℚ) (35072144240913,35280350865189)⟩,⟨powerIntervalFromScaled (386027670623279989/250000000000000000:ℚ) (18934761924073,18952987919484), powerIntervalFromScaled (323012816093660247/200000000000000000:ℚ) (20226997882760,20248482200059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (35106566311287,35315140695672), powerIntervalFromScaled (248876637299/137053184000:ℚ) (35422678829780,35634638015541)⟩,⟨powerIntervalFromScaled (395207306274104989/250000000000000000:ℚ) (19600094942641,19619982460011), powerIntervalFromScaled (330098559100700247/200000000000000000:ℚ) (20882363814384,20905548806974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30621/16000:ℚ) (39593755791534,39851593705803), powerIntervalFromScaled (123003/64000:ℚ) (39950272625134,40212132475597)⟩,⟨powerIntervalFromScaled (507387043280279989/250000000000000000:ℚ) (28295561363096,28339948989592), powerIntervalFromScaled (421648448301820247/200000000000000000:ℚ) (29922361670298,29971826128731)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7101681734355,7113102058476), powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312)⟩ ![
    ⟨⟨powerIntervalFromScaled (46445976593/25697472000:ℚ) (35072144240913,35280350865189), powerIntervalFromScaled (4665436703/2569747200:ℚ) (35406583988258,35618370511181)⟩,⟨powerIntervalFromScaled (195213203891504759/125000000000000000:ℚ) (19252662970588,19271678521954), powerIntervalFromScaled (326659500723324201/200000000000000000:ℚ) (20563448827882,20585802292459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (35422678829780,35634638015541), powerIntervalFromScaled (22052360267/12092928000:ℚ) (35740288750673,35955662316412)⟩,⟨powerIntervalFromScaled (199594886252342259/125000000000000000:ℚ) (19891015442109,19911640260727), powerIntervalFromScaled (333405336827944201/200000000000000000:ℚ) (21190486751919,21214482124954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123003/64000:ℚ) (39950272625134,40212132475597), powerIntervalFromScaled (61761/32000:ℚ) (40308478253486,40574394376753)⟩,⟨powerIntervalFromScaled (256189808694267259/125000000000000000:ℚ) (28705641222791,28751295586715), powerIntervalFromScaled (425779978034764201/200000000000000000:ℚ) (30354195876719,30405030745581)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312), powerIntervalFromScaled (111/128:ℚ) (7382113351720,7392640366591)⟩ ![
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (35406583988258,35618370511181), powerIntervalFromScaled (46862757467/25697472000:ℚ) (35742701028096,35958100578017)⟩,⟨powerIntervalFromScaled (1579307737325699521/1000000000000000000:ℚ) (19572380364585,19592197981700), powerIntervalFromScaled (66061589188291037/40000000000000000:ℚ) (20901831521426,20925067512919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (35740288750673,35955662316412), powerIntervalFromScaled (752930586259/411159552000:ℚ) (36059396830743,36278214434337)⟩,⟨powerIntervalFromScaled (1612678213567199521/1000000000000000000:ℚ) (20183104207188,20204475755343), powerIntervalFromScaled (67342044613571037/40000000000000000:ℚ) (21499870325749,21524686206229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61761/32000:ℚ) (40308478253486,40574394376753), powerIntervalFromScaled (124041/64000:ℚ) (40668373530095,40938380352719)⟩,⟨powerIntervalFromScaled (2069497163848499521/1000000000000000000:ℚ) (29117774984454,29164711352968), powerIntervalFromScaled (85982708287099037/40000000000000000:ℚ) (30788215877420,30840437451844)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7382113351720,7392640366591), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (46862757467/25697472000:ℚ) (35742701028096,35958100578017), powerIntervalFromScaled (367743343/200761500:ℚ) (36080496257699,36299542056961)⟩,⟨powerIntervalFromScaled (1596916916777844223/1000000000000000000:ℚ) (19893904611509,19914536784757), powerIntervalFromScaled (41744766628399683/25000000000000000:ℚ) (21242136370274,21266268249870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (36059396830743,36278214434337), powerIntervalFromScaled (3150337181/1713164800:ℚ) (36380003823974,36602295202319)⟩,⟨powerIntervalFromScaled (1628586497042544223/1000000000000000000:ℚ) (20476349500804,20498477159944), powerIntervalFromScaled (42501649491794683/25000000000000000:ℚ) (21810502515447,21836148982858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124041/64000:ℚ) (40668373530095,40938380352719), powerIntervalFromScaled (1557/800:ℚ) (41029959305317,41304091343503)⟩,⟨powerIntervalFromScaled (2089484166977744223/1000000000000000000:ℚ) (29531953505907,29580187123808), powerIntervalFromScaled (54256139844754683/25000000000000000:ℚ) (31224412400055,31278036953939)⟩⟩]))

private theorem firstRRRLRRChecked : firstRRRLRR.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split firstRRRLRL firstRRRLRR

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split firstRRRLRLChecked firstRRRLRRChecked

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (113/128:ℚ) (7668313317192,7677877249541)⟩ ![
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (36080496257699,36299542056961), powerIntervalFromScaled (47279538341/25697472000:ℚ) (36419970570837,36642695935455)⟩,⟨powerIntervalFromScaled (1614533086216410971/1000000000000000000:ℚ) (20217226349750,20238685550116), powerIntervalFromScaled (844025108717242781/500000000000000000:ℚ) (21584353912670,21609395023103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (36380003823974,36602295202319), powerIntervalFromScaled (759231260621/411159552000:ℚ) (36702110481578,36927905450335)⟩,⟨powerIntervalFromScaled (1644483842843910971/1000000000000000000:ℚ) (20770739710755,20793632815574), powerIntervalFromScaled (858285584461242781/500000000000000000:ℚ) (22122371424697,22148858511087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/800:ℚ) (41029959305317,41304091343503), powerIntervalFromScaled (125079/64000:ℚ) (41393236426380,41671528285697)⟩,⟨powerIntervalFromScaled (2109479390978210971/1000000000000000000:ℚ) (29948167752610,29997713842367), powerIntervalFromScaled (1095466726229342781/500000000000000000:ℚ) (31662776279392,31717820065420)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7668313317192,7677877249541), powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416)⟩ ![
    ⟨⟨powerIntervalFromScaled (47279538341/25697472000:ℚ) (36419970570837,36642695935455), powerIntervalFromScaled (23743964389/12848736000:ℚ) (36761124857804,36987563197142)⟩,⟨powerIntervalFromScaled (51004880105393503/31250000000000000:ℚ) (20542336347126,20564635026220), powerIntervalFromScaled (213289786905971919/125000000000000000:ℚ) (21928474814800,21954438480359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (36702110481578,36927905450335), powerIntervalFromScaled (381190798901/205579776000:ℚ) (37025717552018,37255046005356)⟩,⟨powerIntervalFromScaled (6485820915807391/3906250000000000:ℚ) (21066263346846,21089931185372), powerIntervalFromScaled (216633322008646919/125000000000000000:ℚ) (22435465278527,22462802968569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125079/64000:ℚ) (41393236426380,41671528285697), powerIntervalFromScaled (62799/32000:ℚ) (41758205737415,42040692112503)⟩,⟨powerIntervalFromScaled (33273167951982689/15625000000000000:ℚ) (30366408795219,30417282557019), powerIntervalFromScaled (276453898347984419/125000000000000000:ℚ) (32103298454953,32159777704617)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416), powerIntervalFromScaled (115/128:ℚ) (7960295038112,7968824932549)⟩ ![
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (36761124857804,36987563197142), powerIntervalFromScaled (9539263843/5139494400:ℚ) (37103960005447,37334144821901)⟩,⟨powerIntervalFromScaled (1649786066961781819/1000000000000000000:ℚ) (20869225497529,20892376087605), powerIntervalFromScaled (344918961662452539/200000000000000000:ℚ) (22274489867516,22301389394048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (37025717552018,37255046005356), powerIntervalFromScaled (255177311661/137053184000:ℚ) (37350825781029,37583717691376)⟩,⟨powerIntervalFromScaled (1676245336383181819/1000000000000000000:ℚ) (21362909038173,21387360851855), powerIntervalFromScaled (349910419051952539/200000000000000000:ℚ) (22749772420613,22777970651682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62799/32000:ℚ) (41758205737415,42040692112503), powerIntervalFromScaled (126117/64000:ℚ) (42124868079471,42411583753760)⟩,⟨powerIntervalFromScaled (2149494154922881819/1000000000000000000:ℚ) (30786667807296,30838884419078), powerIntervalFromScaled (446467740299632539/200000000000000000:ℚ) (32545969968715,32603900892335)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7960295038112,7968824932549), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (9539263843/5139494400:ℚ) (37103960005447,37334144821901), powerIntervalFromScaled (11976177413/6424368000:ℚ) (37448476897194,37682441785877)⟩,⟨powerIntervalFromScaled (333484543332919813/200000000000000000:ℚ) (21197884817680,21221899731658), powerIntervalFromScaled (13616247401834749/7812500000000000:ℚ) (22622389983168,22650238658087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (37350825781029,37583717691376), powerIntervalFromScaled (192170568041/102789888000:ℚ) (37677435911638,37913921329430)⟩,⟨powerIntervalFromScaled (338421858844559813/200000000000000000:ℚ) (21660665530469,21685910514269), powerIntervalFromScaled (55188363180942121/31250000000000000:ℚ) (23065281310684,23094349972927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126117/64000:ℚ) (42124868079471,42411583753760), powerIntervalFromScaled (31659/16000:ℚ) (42493224290550,42784204135973)⟩,⟨powerIntervalFromScaled (433902704813399813/200000000000000000:ℚ) (31208936063030,31262510680531), powerIntervalFromScaled (17601999237847249/7812500000000000:ℚ) (32990781962894,33050180749647)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (117/128:ℚ) (8258071716916,8265495451868)⟩ ![
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (37448476897194,37682441785877), powerIntervalFromScaled (48113100089/25697472000:ℚ) (37794676413086,38032455061511)⟩,⟨powerIntervalFromScaled (421266508276924377/250000000000000000:ℚ) (21528305443990,21553197075480), powerIntervalFromScaled (1761172784472582257/1000000000000000000:ℚ) (22972166192568,23000977284863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (37677435911638,37913921329430), powerIntervalFromScaled (154366521869/82231910400:ℚ) (38005548684189,38245657737620)⟩,⟨powerIntervalFromScaled (426990483638024377/250000000000000000:ℚ) (21959521683536,21985568986016), powerIntervalFromScaled (1782493052083482257/1000000000000000000:ℚ) (23381980522016,23411929458425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31659/16000:ℚ) (42493224290550,42784204135973), powerIntervalFromScaled (25431/12800:ℚ) (42863275205620,43158554182332)⟩,⟨powerIntervalFromScaled (547385193110824377/250000000000000000:ℚ) (31633204935065,31688152691857), powerIntervalFromScaled (2273782696554682257/1000000000000000000:ℚ) (33437725677793,33498608495731)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8258071716916,8265495451868), powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319)⟩ ![
    ⟨⟨powerIntervalFromScaled (48113100089/25697472000:ℚ) (37794676413086,38032455061511), powerIntervalFromScaled (24160745263/12848736000:ℚ) (38142559429798,38384185617573)⟩,⟨powerIntervalFromScaled (1702715937846892689/1000000000000000000:ℚ) (21860478629570,21886259352897), powerIntervalFromScaled (444868518078099899/250000000000000000:ℚ) (23323809642040,23353596402282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (38005548684189,38245657737620), powerIntervalFromScaled (129163824421/68526592000:ℚ) (38335164836358,38578927731135)⟩,⟨powerIntervalFromScaled (1723803164957192689/1000000000000000000:ℚ) (22259466468787,22286325192201), powerIntervalFromScaled (449737070917149899/250000000000000000:ℚ) (23699858738986,23730697745473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25431/12800:ℚ) (42863275205620,43158554182332), powerIntervalFromScaled (63837/32000:ℚ) (43235021656645,43534634812743)⟩,⟨powerIntervalFromScaled (2209575817100292689/1000000000000000000:ℚ) (32059465892377,32115801899909), powerIntervalFromScaled (573629747957349899/250000000000000000:ℚ) (33886792449708,33949175445787)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319), powerIntervalFromScaled (119/128:ℚ) (8561656357754,8567900660919)⟩ ![
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (38142559429798,38384185617573), powerIntervalFromScaled (48529880963/25697472000:ℚ) (38492126820672,38737634419186)⟩,⟨powerIntervalFromScaled (1720372353348625289/1000000000000000000:ℚ) (22194395741307,22221077911534), powerIntervalFromScaled (1797783444851413283/1000000000000000000:ℚ) (23677311590578,23708087250936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (38335164836358,38578927731135), powerIntervalFromScaled (778133283707/411159552000:ℚ) (38666285103176,38913732122275)⟩,⟨powerIntervalFromScaled (1739632894004625289/1000000000000000000:ℚ) (22560488966834,22588168167217), powerIntervalFromScaled (1815393215160313283/1000000000000000000:ℚ) (24018904754729,24050643580198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63837/32000:ℚ) (43235021656645,43534634812743), powerIntervalFromScaled (128193/64000:ℚ) (43608464472607,43912446943852)⟩,⟨powerIntervalFromScaled (2229618576033325289/1000000000000000000:ℚ) (32487710498226,32545449845869), powerIntervalFromScaled (2315264697318013283/1000000000000000000:ℚ) (34337973708913,34401873009013)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8561656357754,8567900660919), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (48529880963/25697472000:ℚ) (38492126820672,38737634419186), powerIntervalFromScaled (243691357/128487360:ℚ) (38843379455740,39092802427860)⟩,⟨powerIntervalFromScaled (869017601486763277/500000000000000000:ℚ) (22530048257074,22557644210029), powerIntervalFromScaled (908050408489219587/500000000000000000:ℚ) (24032663407122,24064441181369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (38666285103176,38913732122275), powerIntervalFromScaled (97660452611/51394944000:ℚ) (38998910217052,39250071720473)⟩,⟨powerIntervalFromScaled (877725515611963277/500000000000000000:ℚ) (22862578365174,22891087052437), powerIntervalFromScaled (915913873119869587/500000000000000000:ℚ) (24339107468857,24371755815282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128193/64000:ℚ) (43608464472607,43912446943852), powerIntervalFromScaled (16089/8000:ℚ) (43983604479526,44291991489068)⟩,⟨powerIntervalFromScaled (1124834484083513277/500000000000000000:ℚ) (32917930408171,32977088163256), powerIntervalFromScaled (1168009861549619587/500000000000000000:ℚ) (34791260977693,34856692686649)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (241/256:ℚ) (8793164027828,8798474988434)⟩ ![
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (38843379455740,39092802427860), powerIntervalFromScaled (97684933237/51394944000:ℚ) (39019638010835,39271031434336)⟩,⟨powerIntervalFromScaled (882226359801643127/500000000000000000:ℚ) (23035061715236,23064046723311), powerIntervalFromScaled (1816560187836743939/1000000000000000000:ℚ) (24041596789220,24073399858970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (38998910217052,39250071720473), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (39165787319800,39418817474388)⟩,⟨powerIntervalFromScaled (890002897867243127/500000000000000000:ℚ) (23334051737258,23363867035826), powerIntervalFromScaled (1831338791841943939/1000000000000000000:ℚ) (24329561370776,24362182509462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16089/8000:ℚ) (43983604479526,44291991489068), powerIntervalFromScaled (257943/128000:ℚ) (44171811186922,44482413701527)⟩,⟨powerIntervalFromScaled (1139237610990943127/500000000000000000:ℚ) (33539179732319,33600400680439), powerIntervalFromScaled (2337698414555843939/1000000000000000000:ℚ) (34828006339131,34893562664433)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8793164027828,8798474988434), powerIntervalFromScaled (121/128:ℚ) (8871061772782,8876052236118)⟩ ![
    ⟨⟨powerIntervalFromScaled (97684933237/51394944000:ℚ) (39019638010835,39271031434336), powerIntervalFromScaled (48946661837/25697472000:ℚ) (39196318201756,39449690601521)⟩,⟨powerIntervalFromScaled (886665133234354629/500000000000000000:ℚ) (23205571471780,23235029268952), powerIntervalFromScaled (456420686474491067/250000000000000000:ℚ) (24219222610632,24251529679559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (39165787319800,39418817474388), powerIntervalFromScaled (261477986023/137053184000:ℚ) (39333040907787,39587947332315)⟩,⟨powerIntervalFromScaled (893972598682604629/500000000000000000:ℚ) (23487151799645,23517394500685), powerIntervalFromScaled (459877104744341067/250000000000000000:ℚ) (24489217922699,24522294847943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257943/128000:ℚ) (44171811186922,44482413701527), powerIntervalFromScaled (129231/64000:ℚ) (44360442500485,44673269358587)⟩,⟨powerIntervalFromScaled (1144273792038704629/500000000000000000:ℚ) (33757279036033,33819228443552), powerIntervalFromScaled (587010155401141067/250000000000000000:ℚ) (35054663024062,35120989314992)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8871061772782,8876052236118), powerIntervalFromScaled (243/256:ℚ) (8949324106138,8953989351558)⟩ ![
    ⟨⟨powerIntervalFromScaled (48946661837/25697472000:ℚ) (39196318201756,39449690601521), powerIntervalFromScaled (98101714111/51394944000:ℚ) (39373420136337,39628780048600)⟩,⟨powerIntervalFromScaled (891104697494877949/500000000000000000:ℚ) (23376512936207,23406446620066), powerIntervalFromScaled (917403619902573321/500000000000000000:ℚ) (24397303442757,24430117778309)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (39333040907787,39587947332315), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (39500671071833,39757461394638)⟩,⟨powerIntervalFromScaled (897940832796427949/500000000000000000:ℚ) (23640514627646,23671186976777), powerIntervalFromScaled (923837687204473321/500000000000000000:ℚ) (24649155342340,24682690433229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129231/64000:ℚ) (44360442500485,44673269358587), powerIntervalFromScaled (258981/128000:ℚ) (44549498522646,44864558573525)⟩,⟨powerIntervalFromScaled (1149310912431327949/500000000000000000:ℚ) (33975870269595,34038551917441), powerIntervalFromScaled (1179192546148823321/500000000000000000:ℚ) (35281838660143,35348938903311)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8949324106138,8953989351558), powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877)⟩ ![
    ⟨⟨powerIntervalFromScaled (98101714111/51394944000:ℚ) (39373420136337,39628780048600), powerIntervalFromScaled (24577526137/12848736000:ℚ) (39550943922214,39808299894537)⟩,⟨powerIntervalFromScaled (1791090095863073587/1000000000000000000:ℚ) (23547885080893,23578297746622), powerIntervalFromScaled (921966829664311939/500000000000000000:ℚ) (24575838248132,24609163115475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (39500671071833,39757461394638), powerIntervalFromScaled (3150337181/1644638208:ℚ) (39668677902599,39927359761563)⟩,⟨powerIntervalFromScaled (1803815189412673587/1000000000000000000:ℚ) (23794138905025,23825243142112), powerIntervalFromScaled (927919823015611939/500000000000000000:ℚ) (24809372283700,24843367913506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (258981/128000:ℚ) (44549498522646,44864558573525), powerIntervalFromScaled (519/256:ℚ) (44738979355653,45056281459420)⟩,⟨powerIntervalFromScaled (2308697934493973587/1000000000000000000:ℚ) (34194952420551,34258370086898), powerIntervalFromScaled (1184365907908461939/500000000000000000:ℚ) (35509532223450,35577410402858)⟩⟩]))

private theorem firstRRRRRLLChecked : firstRRRRRLL.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877), powerIntervalFromScaled (245/256:ℚ) (9106943319365,9110943897556)⟩ ![
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (39550943922214,39808299894537), powerIntervalFromScaled (19703698997/10278988800:ℚ) (39728889666818,39988250258077)⟩,⟨powerIntervalFromScaled (449993089959476859/250000000000000000:ℚ) (23719686884538,23750581624916), powerIntervalFromScaled (1853061994296443707/1000000000000000000:ℚ) (24754825995588,24788664657608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (39668677902599,39927359761563), powerIntervalFromScaled (526106309227/274106368000:ℚ) (39837061490587,40097642533121)⟩,⟨powerIntervalFromScaled (452936439469101859/250000000000000000:ℚ) (23948023321717,23979561680873), powerIntervalFromScaled (1864001221800843707/1000000000000000000:ℚ) (24969867406941,25004325943129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/256:ℚ) (44738979355653,45056281459420), powerIntervalFromScaled (260019/128000:ℚ) (44928885101575,45248438129154)⟩,⟨powerIntervalFromScaled (579693975795451859/250000000000000000:ℚ) (34414524481771,34478681942044), powerIntervalFromScaled (2379080781404143707/1000000000000000000:ℚ) (35737742695382,35806402792425)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9106943319365,9110943897556), powerIntervalFromScaled (123/128:ℚ) (9186300588151,9189961682435)⟩ ![
    ⟨⟨powerIntervalFromScaled (19703698997/10278988800:ℚ) (39728889666818,39988250258077), powerIntervalFromScaled (49363442711/25697472000:ℚ) (39907257477382,40168631257747)⟩,⟨powerIntervalFromScaled (361771235543057497/200000000000000000:ℚ) (23891917332088,23923297237488), powerIntervalFromScaled (372438446918645663/200000000000000000:ℚ) (24934265660164,24968621377466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (39837061490587,40097642533121), powerIntervalFromScaled (790734632431/411159552000:ℚ) (40005821926140,40268309809173)⟩,⟨powerIntervalFromScaled (363934672018437497/200000000000000000:ℚ) (24102166573775,24134141283370), powerIntervalFromScaled (374432017947165663/200000000000000000:ℚ) (25130639378327,25165563182556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (260019/128000:ℚ) (44928885101575,45248438129154), powerIntervalFromScaled (130269/64000:ℚ) (45119215862302,45441028695413)⟩,⟨powerIntervalFromScaled (465771144238197497/200000000000000000:ℚ) (34634585451414,34699486478292), powerIntervalFromScaled (477886395671965663/200000000000000000:ℚ) (35966469062598,36035915056065)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9186300588151,9189961682435), powerIntervalFromScaled (247/256:ℚ) (9266023223178,9269340043721)⟩ ![
    ⟨⟨powerIntervalFromScaled (49363442711/25697472000:ℚ) (39907257477382,40168631257747), powerIntervalFromScaled (98935275859/51394944000:ℚ) (40086047460940,40349443011854)⟩,⟨powerIntervalFromScaled (1817741540347826551/1000000000000000000:ℚ) (24064575414664,24096443573058), powerIntervalFromScaled (1871324370160199881/1000000000000000000:ℚ) (25114156223043,25149032253954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (40005821926140,40268309809173), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (40174959299441,40439361689403)⟩,⟨powerIntervalFromScaled (1827597985223626551/1000000000000000000:ℚ) (24256567363299,24288980645963), powerIntervalFromScaled (1880316237915099881/1000000000000000000:ℚ) (25291686870156,25327078298288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (130269/64000:ℚ) (45119215862302,45441028695413), powerIntervalFromScaled (261057/128000:ℚ) (45309971739545,45634053270687)⟩,⟨powerIntervalFromScaled (2338937378839826551/1000000000000000000:ℚ) (34855134332867,34920782696283), powerIntervalFromScaled (2399785396043499881/1000000000000000000:ℚ) (36195710316977,36265946183054)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9266023223178,9269340043721), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (98935275859/51394944000:ℚ) (40086047460940,40349443011854), powerIntervalFromScaled (12392958287/6424368000:ℚ) (40265259724325,40530685638490)⟩,⟨powerIntervalFromScaled (14270534676868509/7812500000000000:ℚ) (24237660129487,24270019626447), powerIntervalFromScaled (940229195497220059/500000000000000000:ℚ) (25294496671480,25329896272048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (40174959299441,40439361689403), powerIntervalFromScaled (66157080801/34263296000:ℚ) (40344473700515,40610798273323)⟩,⟨powerIntervalFromScaled (57359988202789661/31250000000000000:ℚ) (24411224398372,24444078471003), powerIntervalFromScaled (944234827238870059/500000000000000000:ℚ) (25453008560703,25488869962804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261057/128000:ℚ) (45309971739545,45634053270687), powerIntervalFromScaled (32697/16000:ℚ) (45501152834835,45827511967272)⟩,⟨powerIntervalFromScaled (73406902078114661/31250000000000000:ℚ) (35076170134688,35142569601835), powerIntervalFromScaled (1205070511936320059/500000000000000000:ℚ) (36425465455555,36496495167826)⟩⟩]))

private theorem firstRRRRRLRChecked : firstRRRRRLR.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split firstRRRRRLL firstRRRRRLR

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRRLLChecked firstRRRRRLRChecked

private def firstRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (249/256:ℚ) (9426565362237,9429179197200)⟩ ![
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (40265259724325,40530685638490), powerIntervalFromScaled (99352056733/51394944000:ℚ) (40444894374175,40712359255530)⟩,⟨powerIntervalFromScaled (4588792158858633/2500000000000000:ℚ) (24411170479812,24444024398510), powerIntervalFromScaled (944797143574175983/500000000000000000:ℚ) (25475285998729,25511212422726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (40344473700515,40610798273323), powerIntervalFromScaled (318184055281/164463820800:ℚ) (40514365219232,40782619660274)⟩,⟨powerIntervalFromScaled (4608595652906133/2500000000000000:ℚ) (24566136393011,24599433466779), powerIntervalFromScaled (948310163811375983/500000000000000000:ℚ) (25614603134161,25650936854508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32697/16000:ℚ) (45501152834835,45827511967272), powerIntervalFromScaled (52419/25600:ℚ) (45692759249530,46021404897269)⟩,⟨powerIntervalFromScaled (5897765436486133/2500000000000000:ℚ) (35297691870560,35364846205892), powerIntervalFromScaled (1210249425661125983/500000000000000000:ℚ) (36655733480477,36727561009925)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9426565362237,9429179197200), powerIntervalFromScaled (125/128:ℚ) (9507385249719,9509640338679)⟩ ![
    ⟨⟨powerIntervalFromScaled (99352056733/51394944000:ℚ) (40444894374175,40712359255530), powerIntervalFromScaled (9956044717/5139494400:ℚ) (40624951516928,40894463980632)⟩,⟨powerIntervalFromScaled (1844406806065007849/1000000000000000000:ℚ) (24585105474853,24618456896067), powerIntervalFromScaled (1898732048729095747/1000000000000000000:ℚ) (25656523203973,25692979702894)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (40514365219232,40782619660274), powerIntervalFromScaled (797035306793/411159552000:ℚ) (40684633945303,40954825949426)⟩,⟨powerIntervalFromScaled (1851353890570707849/1000000000000000000:ℚ) (24721302067102,24755044347457), powerIntervalFromScaled (1904768245608495747/1000000000000000000:ℚ) (25776469280586,25813277657673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52419/25600:ℚ) (45692759249530,46021404897269), powerIntervalFromScaled (131307/64000:ℚ) (45884791084805,46215732172587)⟩,⟨powerIntervalFromScaled (2369193293600507849/1000000000000000000:ℚ) (35519698559245,35587611524479), powerIntervalFromScaled (2430858867924595747/1000000000000000000:ℚ) (36886513398952,36959142713961)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9507385249719,9509640338679), powerIntervalFromScaled (251/256:ℚ) (9588571270355,9590462755148)⟩ ![
    ⟨⟨powerIntervalFromScaled (9956044717/5139494400:ℚ) (40624951516928,40894463980632), powerIntervalFromScaled (99768837607/51394944000:ℚ) (40805431258829,41076999931243)⟩,⟨powerIntervalFromScaled (463324564314378797/250000000000000000:ℚ) (24759464129714,24793316131827), powerIntervalFromScaled (1907871665898738089/1000000000000000000:ℚ) (25838207292269,25875197115336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (40684633945303,40954825949426), powerIntervalFromScaled (532406983589/274106368000:ℚ) (40855279968283,41127417239776)⟩,⟨powerIntervalFromScaled (464816625023753797/250000000000000000:ℚ) (24876720146340,24910909833017), powerIntervalFromScaled (1912913396752038089/1000000000000000000:ℚ) (25938605695833,25975891062372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131307/64000:ℚ) (45884791084805,46215732172587), powerIntervalFromScaled (263133/128000:ℚ) (46077248441665,46410493904940)⟩,⟨powerIntervalFromScaled (594820553511303797/250000000000000000:ℚ) (35742189224509,35810864578630), powerIntervalFromScaled (2441221063268438089/1000000000000000000:ℚ) (37117804223193,37191239289552)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9588571270355,9590462755148), powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714)⟩ ![
    ⟨⟨powerIntervalFromScaled (99768837607/51394944000:ℚ) (40805431258829,41076999931243), powerIntervalFromScaled (24994307011/12848736000:ℚ) (40986333705924,41259967224594)⟩,⟨powerIntervalFromScaled (931095604112185967/500000000000000000:ℚ) (24934245465333,24968601124334), powerIntervalFromScaled (383402625774547401/200000000000000000:ℚ) (26020337274462,26057863668621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (40855279968283,41127417239776), powerIntervalFromScaled (400092821987/205579776000:ℚ) (41026303377573,41300393630154)⟩,⟨powerIntervalFromScaled (933588039584885967/500000000000000000:ℚ) (25032389362178,25067028649199), powerIntervalFromScaled (384211153885747401/200000000000000000:ℚ) (26101011081504,26138775764435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263133/128000:ℚ) (46077248441665,46410493904940), powerIntervalFromScaled (65913/32000:ℚ) (46270131420935,46605690205854)⟩,⟨powerIntervalFromScaled (1194686463253985967/500000000000000000:ℚ) (35965162895113,36034604394373), powerIntervalFromScaled (490317085399747401/200000000000000000:ℚ) (37349604970378,37423849751279)⟩⟩]))

private theorem firstRRRRRRLChecked : firstRRRRRRL.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714), powerIntervalFromScaled (253/256:ℚ) (9752042470668,9753192104880)⟩ ![
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (40986333705924,41259967224594), powerIntervalFromScaled (100185618481/51394944000:ℚ) (41167658964067,41443365977703)⟩,⟨powerIntervalFromScaled (23388570626464841/12500000000000000:ℚ) (25109448508397,25144310897886), powerIntervalFromScaled (481539106980032281/250000000000000000:ℚ) (26202912167132,26240978377058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (41026303377573,41300393630154), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (41197704262417,41473755219218)⟩,⟨powerIntervalFromScaled (23438532716026091/12500000000000000:ℚ) (25188308451763,25223399527452), powerIntervalFromScaled (482298838017907281/250000000000000000:ℚ) (26263684144889,26301930465380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65913/32000:ℚ) (46270131420935,46605690205854), powerIntervalFromScaled (264171/128000:ℚ) (46463440123267,46801321186659)⟩,⟨powerIntervalFromScaled (29993317770228591/12500000000000000:ℚ) (36188618604723,36258830002647), powerIntervalFromScaled (615487987203932281/250000000000000000:ℚ) (37581914662587,37656973118631)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9752042470668,9753192104880), powerIntervalFromScaled (127/128:ℚ) (9834328028494,9835099382546)⟩ ![
    ⟨⟨powerIntervalFromScaled (100185618481/51394944000:ℚ) (41167658964067,41443365977703), powerIntervalFromScaled (50197004459/25697472000:ℚ) (41349407138917,41627196307377)⟩,⟨powerIntervalFromScaled (939990787068185063/500000000000000000:ℚ) (25285072291296,25320444482484), powerIntervalFromScaled (483825388340735077/250000000000000000:ℚ) (26385930992525,26424540260622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (41197704262417,41473755219218), powerIntervalFromScaled (3150337181/1612390400:ℚ) (41369482711906,41647502105458)⟩,⟨powerIntervalFromScaled (941493051985685063/500000000000000000:ℚ) (25344476157890,25380021204868), powerIntervalFromScaled (484333033292760077/250000000000000000:ℚ) (26426623598912,26465353872368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (264171/128000:ℚ) (46463440123267,46801321186659), powerIntervalFromScaled (26469/12800:ℚ) (46657174649138,46997386958498)⟩,⟨powerIntervalFromScaled (1204779845028185063/500000000000000000:ℚ) (36412555391888,36483540439277), powerIntervalFromScaled (618080154618760077/250000000000000000:ℚ) (37814732326771,37890608415965)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9834328028494,9835099382546), powerIntervalFromScaled (255/256:ℚ) (9916980475786,9917368624016)⟩ ![
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (41349407138917,41627196307377), powerIntervalFromScaled (20120479871/10278988800:ℚ) (41531578335940,41811458330211)⟩,⟨powerIntervalFromScaled (118054935720627481/62500000000000000:ℚ) (25461115852047,25497000913757), powerIntervalFromScaled (972224247787930057/500000000000000000:ℚ) (26569392778499,26608548344898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (41369482711906,41647502105458), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (41541638814975,41821634387198)⟩,⟨powerIntervalFromScaled (118180408051808731/62500000000000000:ℚ) (25500891228939,25536892424138), powerIntervalFromScaled (972733050637280057/500000000000000000:ℚ) (26589828162088,26629044698154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/12800:ℚ) (46657174649138,46997386958498), powerIntervalFromScaled (265209/128000:ℚ) (46851335098854,47193887632324)⟩,⟨powerIntervalFromScaled (151228482659508731/62500000000000000:ℚ) (36636972299982,36708734744914), powerIntervalFromScaled (1241345712893580057/500000000000000000:ℚ) (38048056994703,38124754672465)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9916980475786,9917368624016), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (20120479871/10278988800:ℚ) (41531578335940,41811458330211), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41714172660409,41996152162590)⟩,⟨powerIntervalFromScaled (948888916796887231/500000000000000000:ℚ) (25637578234230,25673979232904), powerIntervalFromScaled (976798622492544283/500000000000000000:ℚ) (26753296558439,26793001661004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (41541638814975,41821634387198), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41714172660409,41996152162590)⟩,⟨powerIntervalFromScaled (949391940748637231/500000000000000000:ℚ) (25657552418821,25694011933485), powerIntervalFromScaled (976798622492544283/500000000000000000:ℚ) (26753296558439,26793001661004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265209/128000:ℚ) (46851335098854,47193887632324), powerIntervalFromScaled (519/250:ℚ) (47045921572544,47390823318898)⟩,⟨powerIntervalFromScaled (1214876754942587231/500000000000000000:ℚ) (36861868377164,36934411964995), powerIntervalFromScaled (1246532180307944283/500000000000000000:ℚ) (38281887702903,38359410922064)⟩⟩]))

private theorem firstRRRRRRRChecked : firstRRRRRRR.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split firstRRRRRRL firstRRRRRRR

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRRLChecked firstRRRRRRRChecked

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB2T0Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB2T0Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (98927592611,101094864832), powerIntervalFromScaled (739617643/2141456000:ℚ) (1038902921794,1050006497715)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (253378212868894931/500000000000000000:ℚ) (3677508068672,3683047921189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (500757921710,507846965733)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (258324592499444931/500000000000000000:ℚ) (3783647982970,3789185488117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (519/2000:ℚ) (565083441488,572758057920)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (258324592499444931/500000000000000000:ℚ) (3783647982970,3789185488117)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (1038902921794,1050006497715), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1920066390352,1934999949742)⟩,⟨powerIntervalFromScaled (80347201050276279/250000000000000000:ℚ) (1881473369648,1886208850682), powerIntervalFromScaled (609405032680042599/1000000000000000000:ℚ) (4824436779592,4829731137001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (500757921710,507846965733), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1187687566750,1199627274356)⟩,⟨powerIntervalFromScaled (98731517934926279/250000000000000000:ℚ) (2547962735701,2553210407522), powerIntervalFromScaled (663219532688442599/1000000000000000000:ℚ) (5464285684193,5469257172563)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/2000:ℚ) (565083441488,572758057920), powerIntervalFromScaled (1557/4000:ℚ) (1340253540753,1352959127946)⟩,⟨powerIntervalFromScaled (94898221595176279/250000000000000000:ℚ) (2403716198403,2408878022139), powerIntervalFromScaled (656786980710642599/1000000000000000000:ℚ) (5386467367069,5391484421917)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1920066390352,1934999949742), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2468756644851,2485023479909)⟩,⟨powerIntervalFromScaled (462840722616550969/1000000000000000000:ℚ) (3218223949575,3223719003589), powerIntervalFromScaled (604589817883597619/1000000000000000000:ℚ) (4768439908625,4773756678158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1187687566750,1199627274356), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1649297011408,1663311251035)⟩,⟨powerIntervalFromScaled (545011945503950969/1000000000000000000:ℚ) (4093259125743,4098764626821), powerIntervalFromScaled (677827700243797619/1000000000000000000:ℚ) (5642331668408,5647192670788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/4000:ℚ) (1340253540753,1352959127946), powerIntervalFromScaled (3633/8000:ℚ) (1861159635897,1875909449385)⟩,⟨powerIntervalFromScaled (523752125668950969/1000000000000000000:ℚ) (3860450318352,3865983323628), powerIntervalFromScaled (662571102843497619/1000000000000000000:ℚ) (5456425048936,5461401216168)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113)⟩ ![
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2468756644851,2485023479909), powerIntervalFromScaled (1654901131/3023232000:ℚ) (2770640823227,2787386697917)⟩,⟨powerIntervalFromScaled (8061676605360829/15625000000000000:ℚ) (3776085598288,3781623420423), powerIntervalFromScaled (146918348569828889/250000000000000000:ℚ) (4573386758473,4578773795614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1649297011408,1663311251035), powerIntervalFromScaled (3150337181/6852659200:ℚ) (1910383409174,1925287356357)⟩,⟨powerIntervalFromScaled (9408706826548329/15625000000000000:ℚ) (4740230829024,4745558515003), powerIntervalFromScaled (167404839405903889/250000000000000000:ℚ) (5542062205649,5546986486675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/8000:ℚ) (1861159635897,1875909449385), powerIntervalFromScaled (1557/3200:ℚ) (2155784231494,2171370356764)⟩,⟨powerIntervalFromScaled (18048404276824783/31250000000000000:ℚ) (4457903573278,4463326348237), powerIntervalFromScaled (162108273793678889/250000000000000000:ℚ) (5285941219898,5291014631370)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2599481606076,2615976024113), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654901131/3023232000:ℚ) (2770640823227,2787386697917), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3091059993153,3108145177938)⟩,⟨powerIntervalFromScaled (521874481943001103/1000000000000000000:ℚ) (3840099751895,3845634175299), powerIntervalFromScaled (148249067662542783/250000000000000000:ℚ) (4634479877414,4639846227178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6852659200:ℚ) (1910383409174,1925287356357), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2191904958339,2207580009957)⟩,⟨powerIntervalFromScaled (611930998741101103/1000000000000000000:ℚ) (4853895296044,4859177469853), powerIntervalFromScaled (169755503013867783/250000000000000000:ℚ) (5656968805503,5661820345317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/3200:ℚ) (2155784231494,2171370356764), powerIntervalFromScaled (519/1000:ℚ) (2473469002834,2489744597334)⟩,⟨powerIntervalFromScaled (583714540003401103/1000000000000000000:ℚ) (4528117980144,4533519555269), powerIntervalFromScaled (163620482455867783/250000000000000000:ℚ) (5358669024853,5363701948407)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3091059993153,3108145177938), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3430138414904,3447412728283)⟩,⟨powerIntervalFromScaled (130881781059551071/250000000000000000:ℚ) (3858009855654,3863543039529), powerIntervalFromScaled (37127719702565099/62500000000000000:ℚ) (4646530145082,4651892270831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2191904958339,2207580009957), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2494033935927,2510347263814)⟩,⟨powerIntervalFromScaled (154308417671276071/250000000000000000:ℚ) (4915923152976,4921178795707), powerIntervalFromScaled (42747438670152599/62500000000000000:ℚ) (5717604103953,5722415839464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2473469002834,2489744597334), powerIntervalFromScaled (8823/16000:ℚ) (2814408357015,2831210424684)⟩,⟨powerIntervalFromScaled (146286838649526071/250000000000000000:ℚ) (4544485285900,4549881682915), powerIntervalFromScaled (40987663392058849/62500000000000000:ℚ) (5374590512296,5379614373519)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3430138414904,3447412728283), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3787995043782,3805298243856)⟩,⟨powerIntervalFromScaled (32556994838292147/62500000000000000:ℚ) (3829680512727,3835215599440), powerIntervalFromScaled (590822950926318553/1000000000000000000:ℚ) (4609504296886,4614879251198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2494033935927,2510347263814), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2816933482339,2833738693904)⟩,⟨powerIntervalFromScaled (38629242025492147/62500000000000000:ℚ) (4925704162227,4930955513509), powerIntervalFromScaled (684433398824018553/1000000000000000000:ℚ) (5723441245497,5728249098002)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8823/16000:ℚ) (2814408357015,2831210424684), powerIntervalFromScaled (4671/8000:ℚ) (3178786390853,3195936533029)⟩,⟨powerIntervalFromScaled (36365505530960897/62500000000000000:ℚ) (4506825569144,4512233747289), powerIntervalFromScaled (652395956715218553/1000000000000000000:ℚ) (5333552477080,5338599551972)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3787995043782,3805298243856), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4164743994424,4181906138389)⟩,⟨powerIntervalFromScaled (51403699341669091/100000000000000000:ℚ) (3755527674232,3761066242772), powerIntervalFromScaled (583344143305763913/1000000000000000000:ℚ) (4523889950208,4529292848501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2816933482339,2833738693904), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3160758583876,3177896316295)⟩,⟨powerIntervalFromScaled (61443797562609091/100000000000000000:ℚ) (4883189124765,4888458916417), powerIntervalFromScaled (680450299450063913/1000000000000000000:ℚ) (5674489430160,5679329568427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4671/8000:ℚ) (3178786390853,3195936533029), powerIntervalFromScaled (9861/16000:ℚ) (3566777999618,3584083090397)⟩,⟨powerIntervalFromScaled (57381929821589091/100000000000000000:ℚ) (4415601206937,4421035952817), powerIntervalFromScaled (644265008598663913/1000000000000000000:ℚ) (5236012207812,5241112545031)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4164743994424,4181906138389), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4560494945486,4577336720990)⟩,⟨powerIntervalFromScaled (100582403950631407/200000000000000000:ℚ) (3636523198881,3642062731331), powerIntervalFromScaled (114323704405459081/200000000000000000:ℚ) (4390700251095,4396141758878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3160758583876,3177896316295), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3525656901802,3542955359695)⟩,⟨powerIntervalFromScaled (121270031176531407/200000000000000000:ℚ) (4788886845625,4794195545534), powerIntervalFromScaled (134403412616419081/200000000000000000:ℚ) (5571291904396,5576198018516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9861/16000:ℚ) (3566777999618,3584083090397), powerIntervalFromScaled (519/800:ℚ) (3978549812599,3995802609923)⟩,⟨powerIntervalFromScaled (112213086171971407/200000000000000000:ℚ) (4271925379232,4277396195954), powerIntervalFromScaled (126283024301579081/200000000000000000:ℚ) (5083044719110,5088223061580)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4560494945486,4577336720990), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5409421471571,5425048605519)⟩,⟨powerIntervalFromScaled (444212115126183611/1000000000000000000:ℚ) (3029419769002,3034868529056), powerIntervalFromScaled (3606054898210931/6250000000000000:ℚ) (4451314864001,4456739543312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3525656901802,3542955359695), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4319231344914,4336288541235)⟩,⟨powerIntervalFromScaled (553088121554583611/1000000000000000000:ℚ) (4182836632407,4188326179197), powerIntervalFromScaled (4252828675513431/6250000000000000:ℚ) (5674517518459,5679357638382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/800:ℚ) (3978549812599,3995802609923), powerIntervalFromScaled (5709/8000:ℚ) (4874063908232,4890536659750)⟩,⟨powerIntervalFromScaled (497663309703083611/1000000000000000000:ℚ) (3580805475412,3586343456421), powerIntervalFromScaled (1984885303132653/3125000000000000:ℚ) (5127513433228,5132669803724)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5409421471571,5425048605519), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6335575824675,6349165894069)⟩,⟨powerIntervalFromScaled (396994084892291117/1000000000000000000:ℚ) (2567622795381,2572881199790), powerIntervalFromScaled (527890334351834071/1000000000000000000:ℚ) (3905423199153,3910952499191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4319231344914,4336288541235), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5198716093446,5214707124314)⟩,⟨powerIntervalFromScaled (510439961867791117/1000000000000000000:ℚ) (3716915759212,3722455271218), powerIntervalFromScaled (636909347017534071/1000000000000000000:ℚ) (5148271082523,5153416997794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/8000:ℚ) (4874063908232,4890536659750), powerIntervalFromScaled (1557/2000:ℚ) (5866524030958,5881231407643)⟩,⟨powerIntervalFromScaled (443787533534891117/1000000000000000000:ℚ) (3025159362678,3030606877788), powerIntervalFromScaled (581426090685734071/1000000000000000000:ℚ) (4502015893784,4507425542539)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6335575824675,6349165894069), powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (247066208766362769/500000000000000000:ℚ) (3543478736207,3549014949329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5198716093446,5214707124314), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9594351158697,9596216634537)⟩,⟨powerIntervalFromScaled (27097299428752167/250000000000000000:ℚ) (380006232431,381880767326), powerIntervalFromScaled (303909195327812769/500000000000000000:ℚ) (4805962335274,4811264195496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/2000:ℚ) (5866524030958,5881231407643), powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (270518798452212769/500000000000000000:ℚ) (4049406119165,4054918359318)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16567102370496,16606600484307)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5329700484307/10000000000000:ℚ) (3960855798716,3966379460548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9594351158697,9596216634537), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15401012423010,15432416561802)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2077758280901/5000000000000:ℚ) (2746193645426,2751539362106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270), powerIntervalFromScaled (519/400:ℚ) (17369511999896,17414808000327)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6137908000327/10000000000000:ℚ) (4875621520035,4880894535810)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16567102370496,16606600484307), powerIntervalFromScaled (5928876341/4282912000:ℚ) (19925740558317,19990644854309)⟩,⟨powerIntervalFromScaled (388047212727683611/1000000000000000000:ℚ) (2482916959272,2488127484401), powerIntervalFromScaled (812516966939834071/1000000000000000000:ℚ) (7367167941304,7370556000290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15401012423010,15432416561802), powerIntervalFromScaled (34653708991/25697472000:ℚ) (18849583726922,18906030620119)⟩,⟨powerIntervalFromScaled (271438217979083611/1000000000000000000:ℚ) (1467353230602,1471596796329), powerIntervalFromScaled (704055543520834071/1000000000000000000:ℚ) (5966551521672,5971189808604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/400:ℚ) (17369511999896,17414808000327), powerIntervalFromScaled (5709/4000:ℚ) (21258866738440,21334629737290)⟩,⟨powerIntervalFromScaled (468288175667683611/1000000000000000000:ℚ) (3274122212800,3279627728744), powerIntervalFromScaled (946915455237934071/1000000000000000000:ℚ) (9228630229339,9229745054264)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (19925740558317,19990644854309), powerIntervalFromScaled (37056471731/25697472000:ℚ) (21728220976637,21807902963574)⟩,⟨powerIntervalFromScaled (66942166308729091/100000000000000000:ℚ) (5539654371590,5544580138819), powerIntervalFromScaled (182700643565419081/200000000000000000:ℚ) (8753406578798,8755160467213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (18849583726922,18906030620119), powerIntervalFromScaled (72457755163/51394944000:ℚ) (20712317401378,20783579044035)⟩,⟨powerIntervalFromScaled (56180597994779091/100000000000000000:ℚ) (4280226139538,4285695067849), powerIntervalFromScaled (162214165174639081/200000000000000000:ℚ) (7347878700981,7351286890048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/4000:ℚ) (21258866738440,21334629737290), powerIntervalFromScaled (11937/8000:ℚ) (23359688036573,23453361122156)⟩,⟨powerIntervalFromScaled (80273428109959091/100000000000000000:ℚ) (7236999005983,7240521425617), powerIntervalFromScaled (215609806737059081/200000000000000000:ℚ) (11167649137539,11169507919769)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (21728220976637,21807902963574), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23613352990827,23709251141778)⟩,⟨powerIntervalFromScaled (196427623682551071/250000000000000000:ℚ) (7012261420250,7016007493631), powerIntervalFromScaled (1049381906594518553/1000000000000000000:ℚ) (10733998736628,10735144587981)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (20712317401378,20783579044035), powerIntervalFromScaled (3150337181/2141456000:ℚ) (22668016119412,22755689102810)⟩,⟨powerIntervalFromScaled (171030034301076071/250000000000000000:ℚ) (5719586416918,5724396834752), powerIntervalFromScaled (954025702697718553/1000000000000000000:ℚ) (9330793999816,9331766569552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/8000:ℚ) (23359688036573,23453361122156), powerIntervalFromScaled (1557/1000:ℚ) (25565356821068,25678801181497)⟩,⟨powerIntervalFromScaled (237214300180951071/250000000000000000:ℚ) (9256494455708,9257570649604), powerIntervalFromScaled (1246336910566418553/1000000000000000000:ℚ) (13820849331135,13827590881651)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23613352990827,23709251141778), powerIntervalFromScaled (13340966367/8565824000:ℚ) (25581526851590,25695119601846)⟩,⟨powerIntervalFromScaled (14072519869023329/15625000000000000:ℚ) (8572629123290,8574616045420), powerIntervalFromScaled (296048078289367783/250000000000000000:ℚ) (12820140115928,12824940786592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (22668016119412,22755689102810), powerIntervalFromScaled (3150337181/2055797760:ℚ) (24717156009184,24822885570646)⟩,⟨powerIntervalFromScaled (25190862014874783/31250000000000000:ℚ) (7281800318313,7285276887971), powerIntervalFromScaled (274242227509367783/250000000000000000:ℚ) (11456841145991,11459189558036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/1000:ℚ) (25565356821068,25678801181497), powerIntervalFromScaled (519/320:ℚ) (27876410077001,28011542100078)⟩,⟨powerIntervalFromScaled (34245051707549783/31250000000000000:ℚ) (11439544860867,11441863676019), powerIntervalFromScaled (353958640745167783/250000000000000000:ℚ) (16669032833263,16681873594635)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680)⟩ ![
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (25581526851590,25695119601846), powerIntervalFromScaled (81529011887/51394944000:ℚ) (26596872846436,26719879475314)⟩,⟨powerIntervalFromScaled (6606345698377613/6250000000000000:ℚ) (10848933396728,10850265670484), powerIntervalFromScaled (1213204404450197619/1000000000000000000:ℚ) (13284328361674,13290015195997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (24717156009184,24822885570646), powerIntervalFromScaled (3150337181/2015488000:ℚ) (25776910456156,25892300047905)⟩,⟨powerIntervalFromScaled (6066113921873863/6250000000000000:ℚ) (9570020701282,9570653621835), powerIntervalFromScaled (1130446461709297619/1000000000000000000:ℚ) (11974296241886,11977548079045)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/320:ℚ) (27876410077001,28011542100078), powerIntervalFromScaled (26469/16000:ℚ) (29071618357993,29218329625522)⟩,⟨powerIntervalFromScaled (251270241070609/195312500000000:ℚ) (14480304422923,14488385330258), powerIntervalFromScaled (1463049419470997619/1000000000000000000:ℚ) (17492238063438,17506984725014)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (26596872846436,26719879475314), powerIntervalFromScaled (20753056393/12848736000:ℚ) (27633119803771,27765924379296)⟩,⟨powerIntervalFromScaled (1115650355251050969/1000000000000000000:ℚ) (11744695833679,11747542556304), powerIntervalFromScaled (1277396768761045117/1000000000000000000:ℚ) (14329928895061,14337700320956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (25776910456156,25892300047905), powerIntervalFromScaled (40954383353/25697472000:ℚ) (26860196040806,26985674521760)⟩,⟨powerIntervalFromScaled (1033654116223050969/1000000000000000000:ℚ) (10498425643966,10499195226808), powerIntervalFromScaled (1199371783007445117/1000000000000000000:ℚ) (13062351064682,13067611021629)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/16000:ℚ) (29071618357993,29218329625522), powerIntervalFromScaled (6747/4000:ℚ) (30293365438319,30452154960550)⟩,⟨powerIntervalFromScaled (1363124906406750969/1000000000000000000:ℚ) (15765143621603,15775962556901), powerIntervalFromScaled (1546019826886445117/1000000000000000000:ℚ) (18969174004860,18987485081158)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398)⟩ ![
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (27633119803771,27765924379296), powerIntervalFromScaled (28165146419/17131648000:ℚ) (28690312993423,28833304261767)⟩,⟨powerIntervalFromScaled (586952057016884469/500000000000000000:ℚ) (12656802336765,12661297175265), powerIntervalFromScaled (1341245751036142599/1000000000000000000:ℚ) (15394707389322,15404720096475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (26860196040806,26985674521760), powerIntervalFromScaled (166967870593/102789888000:ℚ) (27967067661664,28103069555377)⟩,⟨powerIntervalFromScaled (548305868868634469/500000000000000000:ℚ) (11451359892591,11453698921008), powerIntervalFromScaled (1268222280397142599/1000000000000000000:ℚ) (14178944849929,14186407939557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6747/4000:ℚ) (30293365438319,30452154960550), powerIntervalFromScaled (27507/16000:ℚ) (31541713233437,31713086448048)⟩,⟨powerIntervalFromScaled (719964338744284469/500000000000000000:ℚ) (17087537079097,17101339280632), powerIntervalFromScaled (1629223969664242599/1000000000000000000:ℚ) (20488128485994,20510286649531)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398), powerIntervalFromScaled (43/64:ℚ) (4286713570445,4303795042731)⟩ ![
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (28690312993423,28833304261767), powerIntervalFromScaled (170474092199/102789888000:ℚ) (29226778378408,29375010217285)⟩,⟨powerIntervalFromScaled (1256006636168567861/1000000000000000000:ℚ) (13978707593693,13985765512692), powerIntervalFromScaled (1350033883036710783/1000000000000000000:ℚ) (15543161107768,15553495315329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (27967067661664,28103069555377), powerIntervalFromScaled (337086078367/205579776000:ℚ) (28529365138613,28670793432295)⟩,⟨powerIntervalFromScaled (1183682102992667861/1000000000000000000:ℚ) (12812024145697,12816809545577), powerIntervalFromScaled (1279612204537710783/1000000000000000000:ℚ) (14366464713584,14374311114077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27507/16000:ℚ) (31541713233437,31713086448048), powerIntervalFromScaled (55533/32000:ℚ) (32175881462453,32353738044907)⟩,⟨powerIntervalFromScaled (1541146660169967861/1000000000000000000:ℚ) (18881375378428,18899469567288), powerIntervalFromScaled (1647906665798910783/1000000000000000000:ℚ) (20834299666327,20857358864352)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4286713570445,4303795042731), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (29226778378408,29375010217285), powerIntervalFromScaled (42989326471/25697472000:ℚ) (29768496978874,29922068300148)⟩,⟨powerIntervalFromScaled (32135328413750721/25000000000000000:ℚ) (14462271349997,14470315019307), powerIntervalFromScaled (276221685477857559/200000000000000000:ℚ) (16071721999041,16083218136809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337086078367/205579776000:ℚ) (28529365138613,28670793432295), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29097579295840,29244544706880)⟩,⟨powerIntervalFromScaled (30391795314263221/25000000000000000:ℚ) (13324049214350,13329813028042), powerIntervalFromScaled (262671213612497559/200000000000000000:ℚ) (14926607616195,14935620834318)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55533/32000:ℚ) (32175881462453,32353738044907), powerIntervalFromScaled (14013/8000:ℚ) (32816722619605,33001191296758)⟩,⟨powerIntervalFromScaled (39508086123863221/25000000000000000:ℚ) (19590880541684,19610744812401), powerIntervalFromScaled (337804145410057559/200000000000000000:ℚ) (21602591898354,21627681696190)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (45/64:ℚ) (4722579849909,4739243077124)⟩ ![
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (29768496978874,29922068300148), powerIntervalFromScaled (57813506523/34263296000:ℚ) (30315474258688,30474484541255)⟩,⟨powerIntervalFromScaled (328679998830800911/250000000000000000:ℚ) (14949392164090,14958453524150), powerIntervalFromScaled (706044761616321949/500000000000000000:ℚ) (16604281429778,16616974843993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29097579295840,29244544706880), powerIntervalFromScaled (343386752729/205579776000:ℚ) (29671716741833,29824330672634)⟩,⟨powerIntervalFromScaled (311907056754950911/250000000000000000:ℚ) (13841896916927,13848680492910), powerIntervalFromScaled (673537068185271949/500000000000000000:ℚ) (15493112695296,15503338274669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14013/8000:ℚ) (32816722619605,33001191296758), powerIntervalFromScaled (56571/32000:ℚ) (33464244158050,33655454433995)⟩,⟨powerIntervalFromScaled (404885639849075911/250000000000000000:ℚ) (20309472327963,20331168922939), powerIntervalFromScaled (865093256253321949/500000000000000000:ℚ) (22380698507136,22407886929438)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4722579849909,4739243077124), powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746)⟩ ![
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (30315474258688,30474484541255), powerIntervalFromScaled (87461866627/51394944000:ℚ) (30867715640393,31032264926414)⟩,⟨powerIntervalFromScaled (671963035555224663/500000000000000000:ℚ) (15439936503488,15450046933506), powerIntervalFromScaled (1442975885547011979/1000000000000000000:ℚ) (17140701481856,17154626935617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343386752729/205579776000:ℚ) (29671716741833,29824330672634), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30251784031445,30410158564534)⟩,⟨powerIntervalFromScaled (639775159712474663/500000000000000000:ℚ) (14365443732897,14373288036343), powerIntervalFromScaled (1380765249359011979/1000000000000000000:ℚ) (16065853952983,16077337045339)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56571/32000:ℚ) (33464244158050,33655454433995), powerIntervalFromScaled (5709/3200:ℚ) (34118453470460,34316535620977)⟩,⟨powerIntervalFromScaled (829401530523324663/500000000000000000:ℚ) (21037052378118,21060643357834), powerIntervalFromScaled (1771402955003311979/1000000000000000000:ℚ) (23168519745597,23197874644327)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746), powerIntervalFromScaled (47/64:ℚ) (5180898604923,5196918594158)⟩ ![
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (30867715640393,31032264926414), powerIntervalFromScaled (176406946939/102789888000:ℚ) (31425226505880,31595415397061)⟩,⟨powerIntervalFromScaled (686515125547348249/500000000000000000:ℚ) (15933774009738,15944964330290), powerIntervalFromScaled (1473766261763969129/1000000000000000000:ℚ) (17680847368711,17696039044182)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30251784031445,30410158564534), powerIntervalFromScaled (116562475697/68526592000:ℚ) (30837787666823,31002035560040)⟩,⟨powerIntervalFromScaled (655718545099948249/500000000000000000:ℚ) (14894569696478,14903515309896), powerIntervalFromScaled (1414428278061869129/1000000000000000000:ℚ) (16644708852210,16657494217726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5709/3200:ℚ) (34118453470460,34316535620977), powerIntervalFromScaled (57609/32000:ℚ) (34779357890060,34984442957153)⟩,⟨powerIntervalFromScaled (849052017050698249/500000000000000000:ℚ) (21773525326457,21799072569645), powerIntervalFromScaled (1812669017773169129/1000000000000000000:ℚ) (23965958804411,23997547858632)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5180898604923,5196918594158), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (31425226505880,31595415397061), powerIntervalFromScaled (3706045013/2141456000:ℚ) (31988012197030,32163941850965)⟩,⟨powerIntervalFromScaled (350507862440826279/250000000000000000:ℚ) (16430777340690,16443077816389), powerIntervalFromScaled (1504459430317938213/1000000000000000000:ℚ) (18224587283822,18241078784533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (30837787666823,31002035560040), powerIntervalFromScaled (22052360267/12848736000:ℚ) (31429734098301,31599968780066)⟩,⟨powerIntervalFromScaled (335821891464401279/250000000000000000:ℚ) (15429158187857,15439245311863), powerIntervalFromScaled (1448062123228038213/1000000000000000000:ℚ) (17229558119744,17243690127500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57609/32000:ℚ) (34779357890060,34984442957153), powerIntervalFromScaled (3633/2000:ℚ) (35446964691641,35659184478163)⟩,⟨powerIntervalFromScaled (434361147045326279/250000000000000000:ℚ) (22518798634283,22546363838168), powerIntervalFromScaled (1853983693037738213/1000000000000000000:ℚ) (24772921652678,24806812368433)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (31988012197030,32163941850965), powerIntervalFromScaled (179373374309/102789888000:ℚ) (32556078016341,32737850142906)⟩,⟨powerIntervalFromScaled (1430928607728535179/1000000000000000000:ℚ) (16930822024607,16944262366842), powerIntervalFromScaled (767527099644744931/500000000000000000:ℚ) (18771792260336,18789616613560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (31429734098301,31599968780066), powerIntervalFromScaled (355988101453/205579776000:ℚ) (32027629725273,32203965289929)⟩,⟨powerIntervalFromScaled (1375100797855635179/1000000000000000000:ℚ) (15969095741957,15980364196155), powerIntervalFromScaled (740832856995894931/500000000000000000:ℚ) (17820285565239,17835808193790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3633/2000:ℚ) (35446964691641,35659184478163), powerIntervalFromScaled (58647/32000:ℚ) (36121281092547,36340768156909)⟩,⟨powerIntervalFromScaled (1776823857189635179/1000000000000000000:ℚ) (23272782436316,23302427116931), powerIntervalFromScaled (947673000344894931/500000000000000000:ℚ) (25589316890676,25625576600946)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109), powerIntervalFromScaled (99/128:ℚ) (5785564359981,5800447186901)⟩ ![
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (32556078016341,32737850142906), powerIntervalFromScaled (120076654101/68526592000:ℚ) (32842092620473,33026824296171)⟩,⟨powerIntervalFromScaled (1473807172814461131/1000000000000000000:ℚ) (17681568613453,17696761996517), powerIntervalFromScaled (1536517226215923367/1000000000000000000:ℚ) (18798088655355,18815977672464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (32027629725273,32203965289929), powerIntervalFromScaled (715126540087/411159552000:ℚ) (32328810473163,32508239471486)⟩,⟨powerIntervalFromScaled (1420962343707661131/1000000000000000000:ℚ) (16757822188952,16770865615194), powerIntervalFromScaled (1484658743747423367/1000000000000000000:ℚ) (17873208754975,17888857427588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58647/32000:ℚ) (36121281092547,36340768156909), powerIntervalFromScaled (117813/64000:ℚ) (36460957632694,36684128280066)⟩,⟨powerIntervalFromScaled (1830327480435061131/1000000000000000000:ℚ) (24309820835827,24342385729136), powerIntervalFromScaled (1902247624605423367/1000000000000000000:ℚ) (25726359948850,25763021220557)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5785564359981,5800447186901), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (32842092620473,33026824296171), powerIntervalFromScaled (90428293997/51394944000:ℚ) (33129429227550,33317146085349)⟩,⟨powerIntervalFromScaled (1488322151033806661/1000000000000000000:ℚ) (17938053860187,17953857293239), powerIntervalFromScaled (1551592301224202611/1000000000000000000:ℚ) (19069731220922,19088291456051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (715126540087/411159552000:ℚ) (32328810473163,32508239471486), powerIntervalFromScaled (59856406439/34263296000:ℚ) (32631480897050,32814032100273)⟩,⟨powerIntervalFromScaled (1436993936302806661/1000000000000000000:ℚ) (17036384783898,17050068633762), powerIntervalFromScaled (1501280902716602611/1000000000000000000:ℚ) (18168034704067,18184389859670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117813/64000:ℚ) (36460957632694,36684128280066), powerIntervalFromScaled (29583/16000:ℚ) (36802314253630,37029201904596)⟩,⟨powerIntervalFromScaled (1850208652255906661/1000000000000000000:ℚ) (24698833290509,24732511011335), powerIntervalFromScaled (1922797883148902611/1000000000000000000:ℚ) (26135800808410,26173668367233)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (101/128:ℚ) (6037363027211,6051683084800)⟩ ![
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (33129429227550,33317146085349), powerIntervalFromScaled (363196389673/205579776000:ℚ) (33418088489581,33608816230494)⟩,⟨powerIntervalFromScaled (939256670603243/625000000000000:ℚ) (18195245471201,18211666197300), powerIntervalFromScaled (1566641989626313563/1000000000000000000:ℚ) (19342155132766,19361394387803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (32631480897050,32814032100273), powerIntervalFromScaled (721427214449/411159552000:ℚ) (32935641782908,33121344044224)⟩,⟨powerIntervalFromScaled (908134899946993/625000000000000:ℚ) (17316240583664,17330574758421), powerIntervalFromScaled (1517894770999313563/1000000000000000000:ℚ) (18464249007281,18481321251514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29583/16000:ℚ) (36802314253630,37029201904596), powerIntervalFromScaled (118851/64000:ℚ) (37145351841791,37375990009925)⟩,⟨powerIntervalFromScaled (1168811984733243/625000000000000:ℚ) (25089997578614,25124803619795), powerIntervalFromScaled (1943359367569413563/1000000000000000000:ℚ) (26547526658215,26586617012605)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6037363027211,6051683084800), powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650)⟩ ![
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (33418088489581,33608816230494), powerIntervalFromScaled (3575290229/2015488000:ℚ) (33708071056226,33901835449092)⟩,⟨powerIntervalFromScaled (30345452285027183/20000000000000000:ℚ) (18453128803594,18470173997131), powerIntervalFromScaled (1581666153693642741/1000000000000000000:ℚ) (19615345310705,19635271317012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (721427214449/411159552000:ℚ) (32935641782908,33121344044224), powerIntervalFromScaled (72457755163/41115955200:ℚ) (33241293913685,33430176167971)⟩,⟨powerIntervalFromScaled (29380558871681183/20000000000000000:ℚ) (17597376422218,17612370775483), powerIntervalFromScaled (1534500225581542741/1000000000000000000:ℚ) (18761838226380,18779638116752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (118851/64000:ℚ) (37145351841791,37375990009925), powerIntervalFromScaled (11937/6400:ℚ) (37490071280195,37724493571752)⟩,⟨powerIntervalFromScaled (37799978989447183/20000000000000000:ℚ) (25483303330161,25519253161815), powerIntervalFromScaled (1963931965959642741/1000000000000000000:ℚ) (26961527005641,27001856642657)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650), powerIntervalFromScaled (103/128:ℚ) (6294859675173,6308553358439)⟩ ![
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (33708071056226,33901835449092), powerIntervalFromScaled (366162817043/205579776000:ℚ) (33999377574814,34196204456089)⟩,⟨powerIntervalFromScaled (1531707851944792409/1000000000000000000:ℚ) (18711689364851,18729366131737), powerIntervalFromScaled (79833232862918409/50000000000000000:ℚ) (19889286824444,19909907243020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (33241293913685,33430176167971), powerIntervalFromScaled (242575962937/137053184000:ℚ) (33548438069322,33740529332865)⟩,⟨powerIntervalFromScaled (1485030137690692409/1000000000000000000:ℚ) (17879779293093,17895443630906), powerIntervalFromScaled (77554857246798409/50000000000000000:ℚ) (19060789081199,19079327127145)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11937/6400:ℚ) (37490071280195,37724493571752), powerIntervalFromScaled (119889/64000:ℚ) (37836473448475,38074713562075)⟩,⟨powerIntervalFromScaled (1909907874341692409/1000000000000000000:ℚ) (25878740311842,25915849381394), powerIntervalFromScaled (99225778392848409/50000000000000000:ℚ) (27377791493745,27419376879060)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6294859675173,6308553358439), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (33999377574814,34196204456089), powerIntervalFromScaled (45955753841/25697472000:ℚ) (34292008690361,34491923963903)⟩,⟨powerIntervalFromScaled (386529066119731493/250000000000000000:ℚ) (18970912809595,18989228187442), powerIntervalFromScaled (1611637365680715963/1000000000000000000:ℚ) (20163964890361,20185287312005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (242575962937/137053184000:ℚ) (33548438069322,33740529332865), powerIntervalFromScaled (91359778249/51394944000:ℚ) (33857075026785,34052404397006)⟩,⟨powerIntervalFromScaled (375255578482431493/250000000000000000:ℚ) (18163436345295,18179780426191), powerIntervalFromScaled (1567685408991015963/1000000000000000000:ℚ) (19361088445658,19380375108593)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119889/64000:ℚ) (37836473448475,38074713562075), powerIntervalFromScaled (15051/8000:ℚ) (38184559222904,38426650949220)⟩,⟨powerIntervalFromScaled (482456462961256493/250000000000000000:ℚ) (26276298423643,26314582155863), powerIntervalFromScaled (2005110064212415963/1000000000000000000:ℚ) (27796309897931,27839167475847)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (105/128:ℚ) (6558068847938,6571071281957)⟩ ![
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (34292008690361,34491923963903), powerIntervalFromScaled (123043081471/68526592000:ℚ) (34585965045590,34788994682447)⟩,⟨powerIntervalFromScaled (1560497731641091067/1000000000000000000:ℚ) (19230784936453,19249745894757), powerIntervalFromScaled (1626584145819459363/1000000000000000000:ℚ) (20439364868444,20461396813920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (33857075026785,34052404397006), powerIntervalFromScaled (734028563173/411159552000:ℚ) (34167205560084,34365802215268)⟩,⟨powerIntervalFromScaled (1517004365283491067/1000000000000000000:ℚ) (18448334879393,18465368414487), powerIntervalFromScaled (1584264899101559363/1000000000000000000:ℚ) (19662723343937,19682769037314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15051/8000:ℚ) (38184559222904,38426650949220), powerIntervalFromScaled (120927/64000:ℚ) (38534329476425,38780306697877)⟩,⟨powerIntervalFromScaled (1949752784895391067/1000000000000000000:ℚ) (26675967695586,26715441492619), powerIntervalFromScaled (2025715347362459363/1000000000000000000:ℚ) (28217072122775,28261218316236)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6558068847938,6571071281957), powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860)⟩ ![
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (34585965045590,34788994682447), powerIntervalFromScaled (185306229049/102789888000:ℚ) (34881247280943,35087417319144)⟩,⟨powerIntervalFromScaled (78742606727287833/50000000000000000:ℚ) (19491291685022,19510905125354), powerIntervalFromScaled (820752433000639839/500000000000000000:ℚ) (20715472259284,20738221179486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (34167205560084,34365802215268), powerIntervalFromScaled (122863150059/68526592000:ℚ) (34478830440299,34680723639324)⟩,⟨powerIntervalFromScaled (76648809299757833/50000000000000000:ℚ) (18734462343730,18752194996792), powerIntervalFromScaled (800417749009639839/500000000000000000:ℚ) (19965680946768,19986496036139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120927/64000:ℚ) (38534329476425,38780306697877), powerIntervalFromScaled (60723/32000:ℚ) (38885785078673,39135681769122)⟩,⟨powerIntervalFromScaled (98484428881462833/50000000000000000:ℚ) (27077738284584,27118417525985), powerIntervalFromScaled (1023165655499539839/500000000000000000:ℚ) (28640068198909,28685519409514)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860), powerIntervalFromScaled (107/128:ℚ) (6827004845893,6839249904553)⟩ ![
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (34881247280943,35087417319144), powerIntervalFromScaled (372095671783/205579776000:ℚ) (35177856034603,35387192578953)⟩,⟨powerIntervalFromScaled (1589179355607762743/1000000000000000000:ℚ) (19752419132925,19772691889114), powerIntervalFromScaled (1656399395992693063/1000000000000000000:ℚ) (20992272701211,21015745977331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (34478830440299,34680723639324), powerIntervalFromScaled (148065847507/82231910400:ℚ) (34791950435603,34997169517675)⟩,⟨powerIntervalFromScaled (1548937671543362743/1000000000000000000:ℚ) (19021806330776,19040247718313), powerIntervalFromScaled (1617397089864893063/1000000000000000000:ℚ) (20269948567882,20291543370960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60723/32000:ℚ) (38885785078673,39135681769122), powerIntervalFromScaled (24393/12800:ℚ) (39238926896007,39492777120450)⟩,⟨powerIntervalFromScaled (1989633135380762743/1000000000000000000:ℚ) (27481600471381,27523500514154), powerIntervalFromScaled (2066957850142393063/1000000000000000000:ℚ) (29065288280041,29112060888061)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6827004845893,6839249904553), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (35177856034603,35387192578953), powerIntervalFromScaled (31131573789/17131648000:ℚ) (35475791942511,35688321164377)⟩,⟨powerIntervalFromScaled (400869819629533097/250000000000000000:ℚ) (20014153492993,20035092331313), powerIntervalFromScaled (1671267606971192283/1000000000000000000:ℚ) (21269751967484,21293956911178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (34791950435603,34997169517675), powerIntervalFromScaled (185869893679/102789888000:ℚ) (35106566311287,35315140695672)⟩,⟨powerIntervalFromScaled (391222179654533097/250000000000000000:ℚ) (19310354573634,19329514264972), powerIntervalFromScaled (1633949560100692283/1000000000000000000:ℚ) (20575513660574,20597898447296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24393/12800:ℚ) (39238926896007,39492777120450), powerIntervalFromScaled (30621/16000:ℚ) (39593755791534,39851593705803)⟩,⟨powerIntervalFromScaled (502396591164633097/250000000000000000:ℚ) (27887544657643,27930680836274), powerIntervalFromScaled (2087594861113792283/1000000000000000000:ℚ) (29492722640073,29540833004467)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (109/128:ℚ) (7101681734355,7113102058476)⟩ ![
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (35475791942511,35688321164377), powerIntervalFromScaled (375062099153/205579776000:ℚ) (35775055638378,35990803775493)⟩,⟨powerIntervalFromScaled (404437947054704989/250000000000000000:ℚ) (20276481110507,20298092729868), powerIntervalFromScaled (337221874299740247/200000000000000000:ℚ) (21547895963604,21572839817162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (35106566311287,35315140695672), powerIntervalFromScaled (248876637299/137053184000:ℚ) (35422678829780,35634638015541)⟩,⟨powerIntervalFromScaled (395207306274104989/250000000000000000:ℚ) (19600094942641,19619982460011), powerIntervalFromScaled (330098559100700247/200000000000000000:ℚ) (20882363814384,20905548806974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30621/16000:ℚ) (39593755791534,39851593705803), powerIntervalFromScaled (123003/64000:ℚ) (39950272625134,40212132475597)⟩,⟨powerIntervalFromScaled (507387043280279989/250000000000000000:ℚ) (28295561363096,28339948989592), powerIntervalFromScaled (421648448301820247/200000000000000000:ℚ) (29922361670298,29971826128731)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7101681734355,7113102058476), powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312)⟩ ![
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (35775055638378,35990803775493), powerIntervalFromScaled (188272656419/102789888000:ℚ) (36075647753707,36294641109958)⟩,⟨powerIntervalFromScaled (203999596359817259/125000000000000000:ℚ) (20539388460542,20561679492674), powerIntervalFromScaled (340184912698864201/200000000000000000:ℚ) (21826690724684,21852380661200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (35422678829780,35634638015541), powerIntervalFromScaled (22052360267/12092928000:ℚ) (35740288750673,35955662316412)⟩,⟨powerIntervalFromScaled (199594886252342259/125000000000000000:ℚ) (19891015442109,19911640260727), powerIntervalFromScaled (333405336827944201/200000000000000000:ℚ) (21190486751919,21214482124954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123003/64000:ℚ) (39950272625134,40212132475597), powerIntervalFromScaled (61761/32000:ℚ) (40308478253486,40574394376753)⟩,⟨powerIntervalFromScaled (256189808694267259/125000000000000000:ℚ) (28705641222791,28751295586715), powerIntervalFromScaled (425779978034764201/200000000000000000:ℚ) (30354195876719,30405030745581)⟩⟩])

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312), powerIntervalFromScaled (221/256:ℚ) (7311465193068,7322222029962)⟩ ![
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (36075647753707,36294641109958), powerIntervalFromScaled (44386696433/24185856000:ℚ) (36226442165414,36447068015811)⟩,⟨powerIntervalFromScaled (827077559636957611/500000000000000000:ℚ) (20950489919507,20973853499544), powerIntervalFromScaled (68017458939467037/40000000000000000:ℚ) (21817487537912,21843152759506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (35740288750673,35955662316412), powerIntervalFromScaled (500903611779/274106368000:ℚ) (35899655473622,36116747346109)⟩,⟨powerIntervalFromScaled (810309609485257611/500000000000000000:ℚ) (20329315777722,20351063522560), powerIntervalFromScaled (66696176260659037/40000000000000000:ℚ) (21197542757684,21221556768073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61761/32000:ℚ) (40308478253486,40574394376753), powerIntervalFromScaled (247563/128000:ℚ) (40488214632537,40756171796554)⟩,⟨powerIntervalFromScaled (1038719084625907611/500000000000000000:ℚ) (29282107810014,29329557826884), powerIntervalFromScaled (85253874062439037/40000000000000000:ℚ) (30405478765562,30456476998421)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7311465193068,7322222029962), powerIntervalFromScaled (111/128:ℚ) (7382113351720,7392640366591)⟩ ![
    ⟨⟨powerIntervalFromScaled (44386696433/24185856000:ℚ) (36226442165414,36447068015811), powerIntervalFromScaled (126009508841/68526592000:ℚ) (36377568917806,36599833863038)⟩,⟨powerIntervalFromScaled (1661293555041299521/1000000000000000000:ℚ) (21083481801151,21107194972907), powerIntervalFromScaled (426946691986678677/250000000000000000:ℚ) (21956212275777,21982250659909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (500903611779/274106368000:ℚ) (35899655473622,36116747346109), powerIntervalFromScaled (752930586259/411159552000:ℚ) (36059396830743,36278214434337)⟩,⟨powerIntervalFromScaled (1628614885862099521/1000000000000000000:ℚ) (20476874012950,20499003030217), powerIntervalFromScaled (418906206269153677/250000000000000000:ℚ) (21351289215528,21375710202651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (247563/128000:ℚ) (40488214632537,40756171796554), powerIntervalFromScaled (124041/64000:ℚ) (40668373530095,40938380352719)⟩,⟨powerIntervalFromScaled (2087470801753599521/1000000000000000000:ℚ) (29490147167910,29538249443577), powerIntervalFromScaled (535410354228703677/250000000000000000:ℚ) (30621532698926,30673220614885)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7382113351720,7392640366591), powerIntervalFromScaled (223/256:ℚ) (7453122033163,7463414865101)⟩ ![
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (36377568917806,36599833863038), powerIntervalFromScaled (757540266731/411159552000:ℚ) (36529028089208,36752938738178)⟩,⟨powerIntervalFromScaled (1668425060858025331/1000000000000000000:ℚ) (21216612744342,21240677142920), powerIntervalFromScaled (42878258331442183/25000000000000000:ℚ) (22095090225447,22121503510909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (36059396830743,36278214434337), powerIntervalFromScaled (1509011509699/822319104000:ℚ) (36219512916198,36440063685127)⟩,⟨powerIntervalFromScaled (1636607852151725331/1000000000000000000:ℚ) (20624722740676,20647235392318), powerIntervalFromScaled (42096070698814683/25000000000000000:ℚ) (21505344859524,21530175319719)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124041/64000:ℚ) (40668373530095,40938380352719), powerIntervalFromScaled (248601/128000:ℚ) (40848955052354,41121020162642)⟩,⟨powerIntervalFromScaled (2097505522086925331/1000000000000000000:ℚ) (29698699916356,29747458287348), powerIntervalFromScaled (53798461892602183/25000000000000000:ℚ) (30838127269456,30890508907631)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7453122033163,7463414865101), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (757540266731/411159552000:ℚ) (36529028089208,36752938738178), powerIntervalFromScaled (23719483763/12848736000:ℚ) (36680819757806,36906382727618)⟩,⟨powerIntervalFromScaled (1675549622889044223/1000000000000000000:ℚ) (21349881101095,21374298353239), powerIntervalFromScaled (1722467154204041653/1000000000000000000:ℚ) (22234119692373,22260909609409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1509011509699/822319104000:ℚ) (36219512916198,36440063685127), powerIntervalFromScaled (3150337181/1713164800:ℚ) (36380003823974,36602295202319)⟩,⟨powerIntervalFromScaled (1644598105588044223/1000000000000000000:ℚ) (20772860506385,20795759148477), powerIntervalFromScaled (1692058401674141653/1000000000000000000:ℚ) (21659708205792,21684950629493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248601/128000:ℚ) (40848955052354,41121020162642), powerIntervalFromScaled (1557/800:ℚ) (41029959305317,41304091343503)⟩,⟨powerIntervalFromScaled (2107542319203644223/1000000000000000000:ℚ) (29907764923444,29957183223481), powerIntervalFromScaled (2162238015792541653/1000000000000000000:ℚ) (31055261334197,31108340731068)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (225/256:ℚ) (7596221806421,7606033115568)⟩ ![
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (36680819757806,36906382727618), powerIntervalFromScaled (253502231367/137053184000:ℚ) (36832944001656,37060165917600)⟩,⟨powerIntervalFromScaled (105166701710694513/62500000000000000:ℚ) (21483285230958,21508056955062), powerIntervalFromScaled (864898607824492781/500000000000000000:ℚ) (22373298989544,22400467259857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (36380003823974,36602295202319), powerIntervalFromScaled (1515312184061/822319104000:ℚ) (36540869647887,36764909089567)⟩,⟨powerIntervalFromScaled (103286602124244513/62500000000000000:ℚ) (20921285863224,20944572845977), powerIntervalFromScaled (850135766422842781/500000000000000000:ℚ) (21814377778093,21840034649833)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1557/800:ℚ) (41029959305317,41304091343503), powerIntervalFromScaled (249639/128000:ℚ) (41211386394788,41487594012270)⟩,⟨powerIntervalFromScaled (132348823882638263/62500000000000000:ℚ) (30117341063890,30167423123893), powerIntervalFromScaled (1086270012557992781/500000000000000000:ℚ) (31272933756782,31326714946189)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7596221806421,7606033115568), powerIntervalFromScaled (113/128:ℚ) (7668313317192,7677877249541)⟩ ![
    ⟨⟨powerIntervalFromScaled (253502231367/137053184000:ℚ) (36832944001656,37060165917600), powerIntervalFromScaled (380994953893/205579776000:ℚ) (36985400898677,37214288394221)⟩,⟨powerIntervalFromScaled (1689777860612110971/1000000000000000000:ℚ) (21616823500939,21641951307060), powerIntervalFromScaled (1737120502533810251/1000000000000000000:ℚ) (22512626437414,22540174774181)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1515312184061/822319104000:ℚ) (36540869647887,36764909089567), powerIntervalFromScaled (759231260621/411159552000:ℚ) (36702110481578,36927905450335)⟩,⟨powerIntervalFromScaled (1660570425235210971/1000000000000000000:ℚ) (21069997371911,21093675039677), powerIntervalFromScaled (1708482208145210251/1000000000000000000:ℚ) (21969352107729,21995425906143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (249639/128000:ℚ) (41211386394788,41487594012270), powerIntervalFromScaled (125079/64000:ℚ) (41393236426380,41671528285697)⟩,⟨powerIntervalFromScaled (2127622099925310971/1000000000000000000:ℚ) (30327427218929,30378176867019), powerIntervalFromScaled (2182844491681410251/1000000000000000000:ℚ) (31491143407350,31545630420497)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7668313317192,7677877249541), powerIntervalFromScaled (227/256:ℚ) (7740766188679,7750078309440)⟩ ![
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (36985400898677,37214288394221), powerIntervalFromScaled (763473121471/411159552000:ℚ) (37138190526654,37368750243428)⟩,⟨powerIntervalFromScaled (10605509431190379/6250000000000000:ℚ) (21750494285439,21775979775306), powerIntervalFromScaled (218054624984546919/125000000000000000:ℚ) (22652100363818,22680030471696)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (36702110481578,36927905450335), powerIntervalFromScaled (507204286141/274106368000:ℚ) (36863726418521,37091284387901)⟩,⟨powerIntervalFromScaled (651778307531469/390625000000000:ℚ) (21218993600650,21243064291929), powerIntervalFromScaled (214586301790459419/125000000000000000:ℚ) (22124629733465,22151122931296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125079/64000:ℚ) (41393236426380,41671528285697), powerIntervalFromScaled (250677/128000:ℚ) (41575509505514,41855894280330)⟩,⟨powerIntervalFromScaled (6680203318002377/3125000000000000:ℚ) (30538022276272,30589443337772), powerIntervalFromScaled (274143925445821919/125000000000000000:ℚ) (31709889162484,31765086027940)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7740766188679,7750078309440), powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416)⟩ ![
    ⟨⟨powerIntervalFromScaled (763473121471/411159552000:ℚ) (37138190526654,37368750243428), powerIntervalFromScaled (63746361263/34263296000:ℚ) (37291312963240,37523551551027)⟩,⟨powerIntervalFromScaled (13312329366830407/7812500000000000:ℚ) (21884295966177,21910140733206), powerIntervalFromScaled (1751746692771557849/1000000000000000000:ℚ) (22791719103925,22820032679064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (507204286141/274106368000:ℚ) (36863726418521,37091284387901), powerIntervalFromScaled (381190798901/205579776000:ℚ) (37025717552018,37255046005356)⟩,⟨powerIntervalFromScaled (52391617129406003/31250000000000000:ℚ) (21368273125059,21392739172503), powerIntervalFromScaled (1724896138204457849/1000000000000000000:ℚ) (22280209201449,22307124265552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250677/128000:ℚ) (41575509505514,41855894280330), powerIntervalFromScaled (62799/32000:ℚ) (41758205737415,42040692112503)⟩,⟨powerIntervalFromScaled (8389492409532391/3906250000000000:ℚ) (30749125130024,30801221427464), powerIntervalFromScaled (2203460748919157849/1000000000000000000:ℚ) (31929169905132,31985080648832)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416), powerIntervalFromScaled (229/256:ℚ) (7886756842862,7895551962888)⟩ ![
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (37291312963240,37523551551027), powerIntervalFromScaled (766439548841/411159552000:ℚ) (37444768285957,37678692402677)⟩,⟨powerIntervalFromScaled (213883474627635391/125000000000000000:ℚ) (22018226932127,22044432561431), powerIntervalFromScaled (351809913277972539/200000000000000000:ℚ) (22931481000154,22960179730210)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (37025717552018,37255046005356), powerIntervalFromScaled (305582706557/164463820800:ℚ) (37188083975199,37419190405607)⟩,⟨powerIntervalFromScaled (210563531987360391/125000000000000000:ℚ) (21517834528075,21542698258494), powerIntervalFromScaled (346619873336572539/200000000000000000:ℚ) (22436089065128,22463428456475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62799/32000:ℚ) (41758205737415,42040692112503), powerIntervalFromScaled (50343/25600:ℚ) (41941325227119,42225921898341)⟩,⟨powerIntervalFromScaled (269719634304822891/125000000000000000:ℚ) (30960734680606,31013510033723), powerIntervalFromScaled (442754503191252539/200000000000000000:ℚ) (32148984524546,32205613169793)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7886756842862,7895551962888), powerIntervalFromScaled (115/128:ℚ) (7960295038112,7968824932549)⟩ ![
    ⟨⟨powerIntervalFromScaled (766439548841/411159552000:ℚ) (37444768285957,37678692402677), powerIntervalFromScaled (383961381263/205579776000:ℚ) (37598556572191,37834172883891)⟩,⟨powerIntervalFromScaled (1718150409777081819/1000000000000000000:ℚ) (22152285579450,22178853647853), powerIntervalFromScaled (883172802988197561/500000000000000000:ℚ) (23071384402107,23100469966250)⟩⟩,
    ⟨⟨powerIntervalFromScaled (305582706557/164463820800:ℚ) (37188083975199,37419190405607), powerIntervalFromScaled (255177311661/137053184000:ℚ) (37350825781029,37583717691376)⟩,⟨powerIntervalFromScaled (1692481978701281819/1000000000000000000:ℚ) (21667676399875,21692940134242), powerIntervalFromScaled (870650043362447561/500000000000000000:ℚ) (22592267885165,22620034058849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50343/25600:ℚ) (41941325227119,42225921898341), powerIntervalFromScaled (126117/64000:ℚ) (42124868079471,42411583753760)⟩,⟨powerIntervalFromScaled (2167806103893281819/1000000000000000000:ℚ) (31172849834696,31226308060440), powerIntervalFromScaled (1112043346481647561/500000000000000000:ℚ) (32369331916199,32426682483665)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7960295038112,7968824932549), powerIntervalFromScaled (231/256:ℚ) (8034195419197,8042455580371)⟩ ![
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (37598556572191,37834172883891), powerIntervalFromScaled (256468658737/137053184000:ℚ) (37752677899200,37989993080041)⟩,⟨powerIntervalFromScaled (1725225983876242701/1000000000000000000:ℚ) (22286470311424,22313402387471), powerIntervalFromScaled (6928260925200187/3906250000000000:ℚ) (23211427666517,23240901735444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (37350825781029,37583717691376), powerIntervalFromScaled (1534214207147/822319104000:ℚ) (37513943062299,37748627965199)⟩,⟨powerIntervalFromScaled (1700452904760042701/1000000000000000000:ℚ) (21817797337806,21843463391264), powerIntervalFromScaled (27335910708860123/15625000000000000:ℚ) (22748744229366,22776939634604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126117/64000:ℚ) (42124868079471,42411583753760), powerIntervalFromScaled (252753/128000:ℚ) (42308834399126,42597677794470)⟩,⟨powerIntervalFromScaled (2177857134604242701/1000000000000000000:ℚ) (31385469505164,31439614417695), powerIntervalFromScaled (69825102134192121/31250000000000000:ℚ) (32590210981741,32648287489468)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (8034195419197,8042455580371), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (256468658737/137053184000:ℚ) (37752677899200,37989993080041), powerIntervalFromScaled (96361148737/51394944000:ℚ) (37907132344108,38146153076354)⟩,⟨powerIntervalFromScaled (346458901207979813/200000000000000000:ℚ) (22420779538377,22448077182349), powerIntervalFromScaled (1780917124407973507/1000000000000000000:ℚ) (23351609157172,23381473393115)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1534214207147/822319104000:ℚ) (37513943062299,37748627965199), powerIntervalFromScaled (192170568041/102789888000:ℚ) (37677435911638,37913921329430)⟩,⟨powerIntervalFromScaled (341684204469959813/200000000000000000:ℚ) (21968195946285,21994266628153), powerIntervalFromScaled (1757693949715573507/1000000000000000000:ℚ) (22905516672597,22934143752738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252753/128000:ℚ) (42308834399126,42597677794470), powerIntervalFromScaled (31659/16000:ℚ) (42493224290550,42784204135973)⟩,⟨powerIntervalFromScaled (437582031206499813/200000000000000000:ℚ) (31598592610988,31653428021684), powerIntervalFromScaled (2244722230369873507/1000000000000000000:ℚ) (32811620628913,32870427092316)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (233/256:ℚ) (8183083555420,8190790654831)⟩ ![
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (37907132344108,38146153076354), powerIntervalFromScaled (772372403581/411159552000:ℚ) (38061919983910,38302652957916)⟩,⟨powerIntervalFromScaled (1739355963056162961/1000000000000000000:ℚ) (22555211677631,22582876441551), powerIntervalFromScaled (1788192574113082257/1000000000000000000:ℚ) (23491927244850,23522183301589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (37677435911638,37913921329430), powerIntervalFromScaled (513504960503/274106368000:ℚ) (37841304421504,38079597886241)⟩,⟨powerIntervalFromScaled (1716386319809162961/1000000000000000000:ℚ) (22118870836751,22145348450528), powerIntervalFromScaled (1765887066945582257/1000000000000000000:ℚ) (23062583796709,23091644989236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31659/16000:ℚ) (42493224290550,42784204135973), powerIntervalFromScaled (253791/128000:ℚ) (42678037858018,42971162893563)⟩,⟨powerIntervalFromScaled (2197965157700362961/1000000000000000000:ℚ) (31812218077207,31867747794666), powerIntervalFromScaled (2255043567677782257/1000000000000000000:ℚ) (33033559771477,33093100203344)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8183083555420,8190790654831), powerIntervalFromScaled (117/128:ℚ) (8258071716916,8265495451868)⟩ ![
    ⟨⟨powerIntervalFromScaled (772372403581/411159552000:ℚ) (38061919983910,38302652957916), powerIntervalFromScaled (128975936211/68526592000:ℚ) (38217040895470,38459492809668)⟩,⟨powerIntervalFromScaled (436602585444824377/250000000000000000:ℚ) (22689765153431,22717798581081), powerIntervalFromScaled (89773056575282101/50000000000000000:ℚ) (23632380307263,23663029830137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (513504960503/274106368000:ℚ) (37841304421504,38079597886241), powerIntervalFromScaled (154366521869/82231910400:ℚ) (38005548684189,38245657737620)⟩,⟨powerIntervalFromScaled (431087196384674377/250000000000000000:ℚ) (22269820627566,22296707470936), powerIntervalFromScaled (88703881215042101/50000000000000000:ℚ) (23219944190469,23249441927004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253791/128000:ℚ) (42678037858018,42971162893563), powerIntervalFromScaled (25431/12800:ℚ) (42863275205620,43158554182332)⟩,⟨powerIntervalFromScaled (552005532297524377/250000000000000000:ℚ) (32026344834841,32082572664879), powerIntervalFromScaled (113268363438602101/50000000000000000:ℚ) (33256027329180,33316305739675)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8258071716916,8265495451868), powerIntervalFromScaled (235/256:ℚ) (8333422876976,8340558667877)⟩ ![
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (38217040895470,38459492809668), powerIntervalFromScaled (775338830951/411159552000:ℚ) (38372495155523,38616672716411)⟩,⟨powerIntervalFromScaled (1753457629129178587/1000000000000000000:ℚ) (22824438396884,22852842023818), powerIntervalFromScaled (450680695549049899/250000000000000000:ℚ) (23772966728985,23804011354904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (38005548684189,38245657737620), powerIntervalFromScaled (1546815555871/822319104000:ℚ) (38170168791820,38412100985375)⟩,⟨powerIntervalFromScaled (1732308408001078587/1000000000000000000:ℚ) (22421043943950,22448342308792), powerIntervalFromScaled (445566402273149899/250000000000000000:ℚ) (23377596449473,23407533155781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25431/12800:ℚ) (42863275205620,43158554182332), powerIntervalFromScaled (254829/128000:ℚ) (43048936437257,43346378117165)⟩,⟨powerIntervalFromScaled (2218081060144178587/1000000000000000000:ℚ) (32240971820841,32297901566500), powerIntervalFromScaled (568923330567899899/250000000000000000:ℚ) (33479022227659,33540042624321)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8333422876976,8340558667877), powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319)⟩ ![
    ⟨⟨powerIntervalFromScaled (775338830951/411159552000:ℚ) (38372495155523,38616672716411), powerIntervalFromScaled (194205511159/102789888000:ℚ) (38528282840674,38774192762805)⟩,⟨powerIntervalFromScaled (1760497812090592689/1000000000000000000:ℚ) (22959229845901,22988005199452), powerIntervalFromScaled (113123594491674591/62500000000000000:ℚ) (23913684901407,23945126258860)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1546815555871/822319104000:ℚ) (38170168791820,38412100985375), powerIntervalFromScaled (129163824421/68526592000:ℚ) (38335164836358,38578927731135)⟩,⟨powerIntervalFromScaled (1740265175720292689/1000000000000000000:ℚ) (22572539417907,22600251590295), powerIntervalFromScaled (111903188043737091/62500000000000000:ℚ) (23535539176093,23565917272089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (254829/128000:ℚ) (43048936437257,43346378117165), powerIntervalFromScaled (63837/32000:ℚ) (43235021656645,43534634812743)⟩,⟨powerIntervalFromScaled (2228141940263992689/1000000000000000000:ℚ) (32456097978013,32513733439561), powerIntervalFromScaled (142876357303787091/62500000000000000:ℚ) (33702543398396,33764309786144)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319), powerIntervalFromScaled (237/256:ℚ) (8485214997215,8491761089968)⟩ ![
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (38528282840674,38774192762805), powerIntervalFromScaled (259435086107/137053184000:ℚ) (38684404027398,38932053033367)⟩,⟨powerIntervalFromScaled (110470679857049913/62500000000000000:ℚ) (23094137945131,23123286544428), powerIntervalFromScaled (1817225306269513283/1000000000000000000:ℚ) (24054533222658,24086372931725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (38335164836358,38578927731135), powerIntervalFromScaled (91359778249/48371712000:ℚ) (38500536909599,38746138076346)⟩,⟨powerIntervalFromScaled (109263692330074913/62500000000000000:ℚ) (22724305688153,22752433948365), powerIntervalFromScaled (1798633810567413283/1000000000000000000:ℚ) (23693770979383,23724592879136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63837/32000:ℚ) (43235021656645,43534634812743), powerIntervalFromScaled (255867/128000:ℚ) (43421530967313,43723324383547)⟩,⟨powerIntervalFromScaled (139887797456868663/62500000000000000:ℚ) (32671722254967,32730067229901), powerIntervalFromScaled (2296352441287513283/1000000000000000000:ℚ) (33926589778659,33989106159792)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8485214997215,8491761089968), powerIntervalFromScaled (119/128:ℚ) (8561656357754,8567900660919)⟩ ![
    ⟨⟨powerIntervalFromScaled (259435086107/137053184000:ℚ) (38684404027398,38932053033367), powerIntervalFromScaled (22934955059/12092928000:ℚ) (38840858792045,39090253612476)⟩,⟨powerIntervalFromScaled (1774556813108625289/1000000000000000000:ℚ) (23229161145901,23258684501877), powerIntervalFromScaled (364893230245332333/200000000000000000:ℚ) (24195510097560,24227749769925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/48371712000:ℚ) (38500536909599,38746138076346), powerIntervalFromScaled (778133283707/411159552000:ℚ) (38666285103176,38913732122275)⟩,⟨powerIntervalFromScaled (1756170101328725289/1000000000000000000:ℚ) (22876341400040,22904888022566), powerIntervalFromScaled (361362800441312333/200000000000000000:ℚ) (23852290475025,23883558586760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255867/128000:ℚ) (43421530967313,43723324383547), powerIntervalFromScaled (128193/64000:ℚ) (43608464472607,43912446943852)⟩,⟨powerIntervalFromScaled (2248269507100125289/1000000000000000000:ℚ) (32887843606047,32946901889095), powerIntervalFromScaled (461337096872852333/200000000000000000:ℚ) (34151160311428,34214430685624)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8561656357754,8567900660919), powerIntervalFromScaled (239/256:ℚ) (8638461517588,8644399380591)⟩ ![
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (38840858792045,39090253612476), powerIntervalFromScaled (781271685691/411159552000:ℚ) (38997647210833,39248794584371)⟩,⟨powerIntervalFromScaled (1781575605454633521/1000000000000000000:ℚ) (23364297906168,23394197521574), powerIntervalFromScaled (915850016314769587/500000000000000000:ℚ) (24336613937561,24369255176520)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (38666285103176,38913732122275), powerIntervalFromScaled (103961126973/54821273600:ℚ) (38832409508558,39081709970014)⟩,⟨powerIntervalFromScaled (1764118236567733521/1000000000000000000:ℚ) (23028645205497,23057612459038), powerIntervalFromScaled (907495785596919587/500000000000000000:ℚ) (24011096285255,24042813011360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128193/64000:ℚ) (43608464472607,43912446943852), powerIntervalFromScaled (51381/25600:ℚ) (43795822275686,44102002607735)⟩,⟨powerIntervalFromScaled (2258336173510833521/1000000000000000000:ℚ) (33104460991279,33164236374405), powerIntervalFromScaled (1158510417482969587/500000000000000000:ℚ) (34376253945345,34440282309667)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8638461517588,8644399380591), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (781271685691/411159552000:ℚ) (38997647210833,39248794584371), powerIntervalFromScaled (16307393737/8565824000:ℚ) (39154769359855,39407676033151)⟩,⟨powerIntervalFromScaled (894293620994813277/500000000000000000:ℚ) (23499546690443,23529824059860), powerIntervalFromScaled (459731734109554707/250000000000000000:ℚ) (24477843160681,24510887561157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (103961126973/54821273600:ℚ) (38832409508558,39081709970014), powerIntervalFromScaled (97660452611/51394944000:ℚ) (38998910217052,39250071720473)⟩,⟨powerIntervalFromScaled (886031735881063277/500000000000000000:ℚ) (23181215762949,23210605910429), powerIntervalFromScaled (455791626292604707/250000000000000000:ℚ) (24170187038791,24202354775823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51381/25600:ℚ) (43795822275686,44102002607735), powerIntervalFromScaled (16089/8000:ℚ) (43983604479526,44291991489068)⟩,⟨powerIntervalFromScaled (1134202374237463277/500000000000000000:ℚ) (33321573376304,33382069648706), powerIntervalFromScaled (581839620507479707/250000000000000000:ℚ) (34601869634650,34666659983545)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (241/256:ℚ) (8793164027828,8798474988434)⟩ ![
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (39154769359855,39407676033151), powerIntervalFromScaled (784238113061/411159552000:ℚ) (39312225315077,39566898042776)⟩,⟨powerIntervalFromScaled (897795855007393127/500000000000000000:ℚ) (23634905969746,23665562579596), powerIntervalFromScaled (1846146848680743939/1000000000000000000:ℚ) (24619196191456,24652645340004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (38998910217052,39250071720473), powerIntervalFromScaled (1565717578957/822319104000:ℚ) (39165787319800,39418817474388)⟩,⟨powerIntervalFromScaled (890002897867243127/500000000000000000:ℚ) (23334051737258,23363867035826), powerIntervalFromScaled (1831338791841943939/1000000000000000000:ℚ) (24329561370776,24362182509462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16089/8000:ℚ) (43983604479526,44291991489068), powerIntervalFromScaled (257943/128000:ℚ) (44171811186922,44482413701527)⟩,⟨powerIntervalFromScaled (1139237610990943127/500000000000000000:ℚ) (33539179732319,33600400680439), powerIntervalFromScaled (2337698414555843939/1000000000000000000:ℚ) (34828006339131,34893562664433)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8793164027828,8798474988434), powerIntervalFromScaled (121/128:ℚ) (8871061772782,8876052236118)⟩ ![
    ⟨⟨powerIntervalFromScaled (784238113061/411159552000:ℚ) (39312225315077,39566898042776), powerIntervalFromScaled (392860663373/205579776000:ℚ) (39470015152338,39726460697069)⟩,⟨powerIntervalFromScaled (901294498446454629/500000000000000000:ℚ) (23770374221547,23801411550108), powerIntervalFromScaled (463339938863191067/250000000000000000:ℚ) (24760671460880,24794526935705)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565717578957/822319104000:ℚ) (39165787319800,39418817474388), powerIntervalFromScaled (261477986023/137053184000:ℚ) (39333040907787,39587947332315)⟩,⟨powerIntervalFromScaled (893972598682604629/500000000000000000:ℚ) (23487151799645,23517394500685), powerIntervalFromScaled (459877104744341067/250000000000000000:ℚ) (24489217922699,24522294847943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257943/128000:ℚ) (44171811186922,44482413701527), powerIntervalFromScaled (129231/64000:ℚ) (44360442500485,44673269358587)⟩,⟨powerIntervalFromScaled (1144273792038704629/500000000000000000:ℚ) (33757279036033,33819228443552), powerIntervalFromScaled (587010155401141067/250000000000000000:ℚ) (35054663024062,35120989314992)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8871061772782,8876052236118), powerIntervalFromScaled (243/256:ℚ) (8949324106138,8953989351558)⟩ ![
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (39470015152338,39726460697069), powerIntervalFromScaled (262401513477/137053184000:ℚ) (39628138947350,39886364079712)⟩,⟨powerIntervalFromScaled (904789545023977949/500000000000000000:ℚ) (23905949929714,23937369447126), powerIntervalFromScaled (930282821458173321/500000000000000000:ℚ) (24902267406344,24936530777308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (39333040907787,39587947332315), powerIntervalFromScaled (1572018253319/822319104000:ℚ) (39500671071833,39757461394638)⟩,⟨powerIntervalFromScaled (897940832796427949/500000000000000000:ℚ) (23640514627646,23671186976777), powerIntervalFromScaled (923837687204473321/500000000000000000:ℚ) (24649155342340,24682690433229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129231/64000:ℚ) (44360442500485,44673269358587), powerIntervalFromScaled (258981/128000:ℚ) (44549498522646,44864558573525)⟩,⟨powerIntervalFromScaled (1149310912431327949/500000000000000000:ℚ) (33975870269595,34038551917441), powerIntervalFromScaled (1179192546148823321/500000000000000000:ℚ) (35281838660143,35348938903311)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8949324106138,8953989351558), powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877)⟩ ![
    ⟨⟨powerIntervalFromScaled (262401513477/137053184000:ℚ) (39628138947350,39886364079712), powerIntervalFromScaled (197171938529/102789888000:ℚ) (39786596775701,40046608274255)⟩,⟨powerIntervalFromScaled (1816561976964373587/1000000000000000000:ℚ) (24041631584447,24073434752732), powerIntervalFromScaled (933882248650211939/500000000000000000:ℚ) (25043982471599,25078655300231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1572018253319/822319104000:ℚ) (39500671071833,39757461394638), powerIntervalFromScaled (3150337181/1644638208:ℚ) (39668677902599,39927359761563)⟩,⟨powerIntervalFromScaled (1803815189412673587/1000000000000000000:ℚ) (23794138905025,23825243142112), powerIntervalFromScaled (927919823015611939/500000000000000000:ℚ) (24809372283700,24843367913506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (258981/128000:ℚ) (44549498522646,44864558573525), powerIntervalFromScaled (519/256:ℚ) (44738979355653,45056281459420)⟩,⟨powerIntervalFromScaled (2308697934493973587/1000000000000000000:ℚ) (34194952420551,34258370086898), powerIntervalFromScaled (1184365907908461939/500000000000000000:ℚ) (35509532223450,35577410402858)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877), powerIntervalFromScaled (245/256:ℚ) (9106943319365,9110943897556)⟩ ![
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (39786596775701,40046608274255), powerIntervalFromScaled (790170967801/411159552000:ℚ) (39945388712852,40207193364106)⟩,⟨powerIntervalFromScaled (455884411296651859/250000000000000000:ℚ) (24177417682234,24209605955301), powerIntervalFromScaled (1874956304899343707/1000000000000000000:ℚ) (25185815106683,25220898946193)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (39668677902599,39927359761563), powerIntervalFromScaled (526106309227/274106368000:ℚ) (39837061490587,40097642533121)⟩,⟨powerIntervalFromScaled (452936439469101859/250000000000000000:ℚ) (23948023321717,23979561680873), powerIntervalFromScaled (1864001221800843707/1000000000000000000:ℚ) (24969867406941,25004325943129)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/256:ℚ) (44738979355653,45056281459420), powerIntervalFromScaled (260019/128000:ℚ) (44928885101575,45248438129154)⟩,⟨powerIntervalFromScaled (579693975795451859/250000000000000000:ℚ) (34414524481771,34478681942044), powerIntervalFromScaled (2379080781404143707/1000000000000000000:ℚ) (35737742695382,35806402792425)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9106943319365,9110943897556), powerIntervalFromScaled (123/128:ℚ) (9186300588151,9189961682435)⟩ ![
    ⟨⟨powerIntervalFromScaled (790170967801/411159552000:ℚ) (39945388712852,40207193364106), powerIntervalFromScaled (131942363581/68526592000:ℚ) (40104514834141,40368119432539)⟩,⟨powerIntervalFromScaled (366101216463737497/200000000000000000:ℚ) (24313306725795,24345881549455), powerIntervalFromScaled (376428210414485663/200000000000000000:ℚ) (25327763767873,25363260163163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (526106309227/274106368000:ℚ) (39837061490587,40097642533121), powerIntervalFromScaled (790734632431/411159552000:ℚ) (40005821926140,40268309809173)⟩,⟨powerIntervalFromScaled (363934672018437497/200000000000000000:ℚ) (24102166573775,24134141283370), powerIntervalFromScaled (374432017947165663/200000000000000000:ℚ) (25130639378327,25165563182556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (260019/128000:ℚ) (44928885101575,45248438129154), powerIntervalFromScaled (130269/64000:ℚ) (45119215862302,45441028695413)⟩,⟨powerIntervalFromScaled (465771144238197497/200000000000000000:ℚ) (34634585451414,34699486478292), powerIntervalFromScaled (477886395671965663/200000000000000000:ℚ) (35966469062598,36035915056065)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9186300588151,9189961682435), powerIntervalFromScaled (247/256:ℚ) (9266023223178,9269340043721)⟩ ![
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (40104514834141,40368119432539), powerIntervalFromScaled (793137395171/411159552000:ℚ) (40263975214780,40529386562693)⟩,⟨powerIntervalFromScaled (1837467276023726551/1000000000000000000:ℚ) (24449297224028,24482260036006), powerIntervalFromScaled (1889318725244099881/1000000000000000000:ℚ) (25469826917648,25505737405320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (40005821926140,40268309809173), powerIntervalFromScaled (1584619602043/822319104000:ℚ) (40174959299441,40439361689403)⟩,⟨powerIntervalFromScaled (1827597985223626551/1000000000000000000:ℚ) (24256567363299,24288980645963), powerIntervalFromScaled (1880316237915099881/1000000000000000000:ℚ) (25291686870156,25327078298288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (130269/64000:ℚ) (45119215862302,45441028695413), powerIntervalFromScaled (261057/128000:ℚ) (45309971739545,45634053270687)⟩,⟨powerIntervalFromScaled (2338937378839826551/1000000000000000000:ℚ) (34855134332867,34920782696283), powerIntervalFromScaled (2399785396043499881/1000000000000000000:ℚ) (36195710316977,36265946183054)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (247/256:ℚ) (9266023223178,9269340043721), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (793137395171/411159552000:ℚ) (40263975214780,40529386562693), powerIntervalFromScaled (99327576107/51394944000:ℚ) (40423769929858,40690994837570)⟩,⟨powerIntervalFromScaled (14409540734556009/7812500000000000:ℚ) (24585387691956,24618739921904), powerIntervalFromScaled (948244655451220059/500000000000000000:ℚ) (25612003024615,25648329132984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1584619602043/822319104000:ℚ) (40174959299441,40439361689403), powerIntervalFromScaled (66157080801/34263296000:ℚ) (40344473700515,40610798273323)⟩,⟨powerIntervalFromScaled (57359988202789661/31250000000000000:ℚ) (24411224398372,24444078471003), powerIntervalFromScaled (944234827238870059/500000000000000000:ℚ) (25453008560703,25488869962804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261057/128000:ℚ) (45309971739545,45634053270687), powerIntervalFromScaled (32697/16000:ℚ) (45501152834835,45827511967272)⟩,⟨powerIntervalFromScaled (73406902078114661/31250000000000000:ℚ) (35076170134688,35142569601835), powerIntervalFromScaled (1205070511936320059/500000000000000000:ℚ) (36425465455555,36496495167826)⟩⟩]))

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (249/256:ℚ) (9426565362237,9429179197200)⟩ ![
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (40423769929858,40690994837570), powerIntervalFromScaled (265367940847/137053184000:ℚ) (40583899054341,40852944340037)⟩,⟨powerIntervalFromScaled (4628419710241883/2500000000000000:ℚ) (24721576650682,24755319720190), powerIntervalFromScaled (951826397799525983/500000000000000000:ℚ) (25754290563469,25791033812576)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (40344473700515,40610798273323), powerIntervalFromScaled (318184055281/164463820800:ℚ) (40514365219232,40782619660274)⟩,⟨powerIntervalFromScaled (4608595652906133/2500000000000000:ℚ) (24566136393011,24599433466779), powerIntervalFromScaled (948310163811375983/500000000000000000:ℚ) (25614603134161,25650936854508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32697/16000:ℚ) (45501152834835,45827511967272), powerIntervalFromScaled (52419/25600:ℚ) (45692759249530,46021404897269)⟩,⟨powerIntervalFromScaled (5897765436486133/2500000000000000:ℚ) (35297691870560,35364846205892), powerIntervalFromScaled (1210249425661125983/500000000000000000:ℚ) (36655733480477,36727561009925)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (249/256:ℚ) (9426565362237,9429179197200), powerIntervalFromScaled (125/128:ℚ) (9507385249719,9509640338679)⟩ ![
    ⟨⟨powerIntervalFromScaled (265367940847/137053184000:ℚ) (40583899054341,40852944340037), powerIntervalFromScaled (398793518113/205579776000:ℚ) (40744362663070,41015235152827)⟩,⟨powerIntervalFromScaled (1858307274081607849/1000000000000000000:ℚ) (24857862627333,24891997949938), powerIntervalFromScaled (1910809165948595747/1000000000000000000:ℚ) (25896688014944,25933849916565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (318184055281/164463820800:ℚ) (40514365219232,40782619660274), powerIntervalFromScaled (797035306793/411159552000:ℚ) (40684633945303,40954825949426)⟩,⟨powerIntervalFromScaled (1851353890570707849/1000000000000000000:ℚ) (24721302067102,24755044347457), powerIntervalFromScaled (1904768245608495747/1000000000000000000:ℚ) (25776469280586,25813277657673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52419/25600:ℚ) (45692759249530,46021404897269), powerIntervalFromScaled (131307/64000:ℚ) (45884791084805,46215732172587)⟩,⟨powerIntervalFromScaled (2369193293600507849/1000000000000000000:ℚ) (35519698559245,35587611524479), powerIntervalFromScaled (2430858867924595747/1000000000000000000:ℚ) (36886513398952,36959142713961)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9507385249719,9509640338679), powerIntervalFromScaled (251/256:ℚ) (9588571270355,9590462755148)⟩ ![
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (40744362663070,41015235152827), powerIntervalFromScaled (799070249911/411159552000:ℚ) (40905160830766,41177867358540)⟩,⟨powerIntervalFromScaled (466309842967928797/250000000000000000:ℚ) (24994244155006,25028773136209), powerIntervalFromScaled (1917958408628438089/1000000000000000000:ℚ) (26039193865768,26076775923424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (40684633945303,40954825949426), powerIntervalFromScaled (532406983589/274106368000:ℚ) (40855279968283,41127417239776)⟩,⟨powerIntervalFromScaled (464816625023753797/250000000000000000:ℚ) (24876720146340,24910909833017), powerIntervalFromScaled (1912913396752038089/1000000000000000000:ℚ) (25938605695833,25975891062372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131307/64000:ℚ) (45884791084805,46215732172587), powerIntervalFromScaled (263133/128000:ℚ) (46077248441665,46410493904940)⟩,⟨powerIntervalFromScaled (594820553511303797/250000000000000000:ℚ) (35742189224509,35810864578630), powerIntervalFromScaled (2441221063268438089/1000000000000000000:ℚ) (37117804223193,37191239289552)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (251/256:ℚ) (9588571270355,9590462755148), powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714)⟩ ![
    ⟨⟨powerIntervalFromScaled (799070249911/411159552000:ℚ) (40905160830766,41177867358540), powerIntervalFromScaled (66712788633/34263296000:ℚ) (41066293632027,41340841039641)⟩,⟨powerIntervalFromScaled (936082082709035967/500000000000000000:ℚ) (25130719772732,25165643810010), powerIntervalFromScaled (385020102075487401/200000000000000000:ℚ) (26181806608600,26219810317570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (532406983589/274106368000:ℚ) (40855279968283,41127417239776), powerIntervalFromScaled (400092821987/205579776000:ℚ) (41026303377573,41300393630154)⟩,⟨powerIntervalFromScaled (933588039584885967/500000000000000000:ℚ) (25032389362178,25067028649199), powerIntervalFromScaled (384211153885747401/200000000000000000:ℚ) (26101011081504,26138775764435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263133/128000:ℚ) (46077248441665,46410493904940), powerIntervalFromScaled (65913/32000:ℚ) (46270131420935,46605690205854)⟩,⟨powerIntervalFromScaled (1194686463253985967/500000000000000000:ℚ) (35965162895113,36034604394373), powerIntervalFromScaled (490317085399747401/200000000000000000:ℚ) (37349604970378,37423849751279)⟩⟩]))

private theorem secondRRRRRRLChecked : secondRRRRRRL.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714), powerIntervalFromScaled (253/256:ℚ) (9752042470668,9753192104880)⟩ ![
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (41066293632027,41340841039641), powerIntervalFromScaled (802036677281/411159552000:ℚ) (41227761141327,41504156278463)⟩,⟨powerIntervalFromScaled (23488520534093591/12500000000000000:ℚ) (25267288025418,25302608508230), powerIntervalFromScaled (483058864499032281/250000000000000000:ℚ) (26324524741992,26362951589326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (41026303377573,41300393630154), powerIntervalFromScaled (1603521625129/822319104000:ℚ) (41197704262417,41473755219218)⟩,⟨powerIntervalFromScaled (23438532716026091/12500000000000000:ℚ) (25188308451763,25223399527452), powerIntervalFromScaled (482298838017907281/250000000000000000:ℚ) (26263684144889,26301930465380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65913/32000:ℚ) (46270131420935,46605690205854), powerIntervalFromScaled (264171/128000:ℚ) (46463440123267,46801321186659)⟩,⟨powerIntervalFromScaled (29993317770228591/12500000000000000:ℚ) (36188618604723,36258830002647), powerIntervalFromScaled (615487987203932281/250000000000000000:ℚ) (37581914662587,37656973118631)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (253/256:ℚ) (9752042470668,9753192104880), powerIntervalFromScaled (127/128:ℚ) (9834328028494,9835099382546)⟩ ![
    ⟨⟨powerIntervalFromScaled (802036677281/411159552000:ℚ) (41227761141327,41504156278463), powerIntervalFromScaled (401759945483/205579776000:ℚ) (41389563433022,41667813157205)⟩,⟨powerIntervalFromScaled (942995895931185063/500000000000000000:ℚ) (25403947463798,25439665773602), powerIntervalFromScaled (484840809586435077/250000000000000000:ℚ) (26467346770341,26506198234865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1603521625129/822319104000:ℚ) (41197704262417,41473755219218), powerIntervalFromScaled (3150337181/1612390400:ℚ) (41369482711906,41647502105458)⟩,⟨powerIntervalFromScaled (941493051985685063/500000000000000000:ℚ) (25344476157890,25380021204868), powerIntervalFromScaled (484333033292760077/250000000000000000:ℚ) (26426623598912,26465353872368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (264171/128000:ℚ) (46463440123267,46801321186659), powerIntervalFromScaled (26469/12800:ℚ) (46657174649138,46997386958498)⟩,⟨powerIntervalFromScaled (1204779845028185063/500000000000000000:ℚ) (36412555391888,36483540439277), powerIntervalFromScaled (618080154618760077/250000000000000000:ℚ) (37814732326771,37890608415965)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9834328028494,9835099382546), powerIntervalFromScaled (255/256:ℚ) (9916980475786,9917368624016)⟩ ![
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (41389563433022,41667813157205), powerIntervalFromScaled (15784374601/8061952000:ℚ) (41551700581345,41831811757935)⟩,⟨powerIntervalFromScaled (118305912558783731/62500000000000000:ℚ) (25540696644393,25576814154658), powerIntervalFromScaled (973241919174130057/500000000000000000:ℚ) (26610271203843,26649548756177)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (41369482711906,41647502105458), powerIntervalFromScaled (1609822299491/822319104000:ℚ) (41541638814975,41821634387198)⟩,⟨powerIntervalFromScaled (118180408051808731/62500000000000000:ℚ) (25500891228939,25536892424138), powerIntervalFromScaled (972733050637280057/500000000000000000:ℚ) (26589828162088,26629044698154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26469/12800:ℚ) (46657174649138,46997386958498), powerIntervalFromScaled (265209/128000:ℚ) (46851335098854,47193887632324)⟩,⟨powerIntervalFromScaled (151228482659508731/62500000000000000:ℚ) (36636972299982,36708734744914), powerIntervalFromScaled (1241345712893580057/500000000000000000:ℚ) (38048056994703,38124754672465)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (255/256:ℚ) (9916980475786,9917368624016), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (15784374601/8061952000:ℚ) (41551700581345,41831811757935), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41714172660409,41996152162590)⟩,⟨powerIntervalFromScaled (949895029067137231/500000000000000000:ℚ) (25677534129456,25714052205674), powerIntervalFromScaled (976798622492544283/500000000000000000:ℚ) (26753296558439,26793001661004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1609822299491/822319104000:ℚ) (41541638814975,41821634387198), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41714172660409,41996152162590)⟩,⟨powerIntervalFromScaled (949391940748637231/500000000000000000:ℚ) (25657552418821,25694011933485), powerIntervalFromScaled (976798622492544283/500000000000000000:ℚ) (26753296558439,26793001661004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265209/128000:ℚ) (46851335098854,47193887632324), powerIntervalFromScaled (519/250:ℚ) (47045921572544,47390823318898)⟩,⟨powerIntervalFromScaled (1214876754942587231/500000000000000000:ℚ) (36861868377164,36934411964995), powerIntervalFromScaled (1246532180307944283/500000000000000000:ℚ) (38281887702903,38359410922064)⟩⟩]))

private theorem secondRRRRRRRChecked : secondRRRRRRR.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split secondRRRRRRL secondRRRRRRR

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRRLChecked secondRRRRRRRChecked

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB2T0Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB2T0Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB2T0Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB2T0Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB2T0Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB2T0Pack4Fast.wy smallRowParametersB2T0Pack4Fast.wz smallRowParametersB2T0Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB2T1Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(78/25:ℚ), (313/100:ℚ)⟩ : RatInterval),⟨![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(5067217273129/8000000000000:ℚ),(4494961273129/8000000000000:ℚ),(193593/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (98927592611,101094864832), powerIntervalFromScaled (232871063/1606092000:ℚ) (163555471513,166744541675)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (263379335741044931/500000000000000000:ℚ) (3893108027391,3898638419910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (440539807952,447045188525)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (258324592499444931/500000000000000000:ℚ) (3783647982970,3789185488117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (500757921710,507846965733)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (258324592499444931/500000000000000000:ℚ) (3783647982970,3789185488117)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (163555471513,166744541675), powerIntervalFromScaled (882523/3212184:ℚ) (638133532686,646431201319)⟩,⟨powerIntervalFromScaled (112561419760851279/250000000000000000:ℚ) (3090169928592,3095635465501), powerIntervalFromScaled (696939777708142599/1000000000000000000:ℚ) (5878015798027,5882717594417)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (440539807952,447045188525), powerIntervalFromScaled (296642737/856582400:ℚ) (1044863455732,1056002373176)⟩,⟨powerIntervalFromScaled (102322140464426279/250000000000000000:ℚ) (2685497212292,2690815271572), powerIntervalFromScaled (669241344064242599/1000000000000000000:ℚ) (5537458456248,5542385577505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (500757921710,507846965733), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1187687566750,1199627274356)⟩,⟨powerIntervalFromScaled (98731517934926279/250000000000000000:ℚ) (2547962735701,2553210407522), powerIntervalFromScaled (663219532688442599/1000000000000000000:ℚ) (5464285684193,5469257172563)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (638133532686,646431201319), powerIntervalFromScaled (1090913437/3212184000:ℚ) (1002324710064,1013207832219)⟩,⟨powerIntervalFromScaled (610022287385550969/1000000000000000000:ℚ) (4831630067484,4836921474761), powerIntervalFromScaled (732783103650197619/1000000000000000000:ℚ) (6328264457369,6332623058334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1044863455732,1056002373176), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1450962545296,1464171969053)⟩,⟨powerIntervalFromScaled (564925873702150969/1000000000000000000:ℚ) (4315253449436,4320714142926), powerIntervalFromScaled (692110111345597619/1000000000000000000:ℚ) (5818166356504,5822909950674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1187687566750,1199627274356), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1649297011408,1663311251035)⟩,⟨powerIntervalFromScaled (545011945503950969/1000000000000000000:ℚ) (4093259125743,4098764626821), powerIntervalFromScaled (677827700243797619/1000000000000000000:ℚ) (5642331668408,5647192670788)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (1002324710064,1013207832219), powerIntervalFromScaled (649651937/1606092000:ℚ) (1454517594598,1467742520344)⟩,⟨powerIntervalFromScaled (20247241265637283/31250000000000000:ℚ) (5279687427725,5284764250741), powerIntervalFromScaled (192456970491617783/250000000000000000:ℚ) (6804649016202,6808592085517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1450962545296,1464171969053), powerIntervalFromScaled (296642737/642436800:ℚ) (1928319747990,1943278365975)⟩,⟨powerIntervalFromScaled (2345148968505051/3906250000000000:ℚ) (4719402350354,4724737934640), powerIntervalFromScaled (181241024610817783/250000000000000000:ℚ) (6229139496652,6233577913280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1649297011408,1663311251035), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2191904958339,2207580009957)⟩,⟨powerIntervalFromScaled (8967624555298329/15625000000000000:ℚ) (4416831973734,4422266379909), powerIntervalFromScaled (176282662958017783/250000000000000000:ℚ) (5979965072667,5984593564592)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB2T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1454517594598,1467742520344), powerIntervalFromScaled (561399637/1284873600:ℚ) (1714261087434,1728513794664)⟩,⟨powerIntervalFromScaled (173854254400026071/250000000000000000:ℚ) (5859124500871,5863839590019), powerIntervalFromScaled (47356109693533849/62500000000000000:ℚ) (6647440999098,6651526916800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1928319747990,1943278365975), powerIntervalFromScaled (296642737/604646400:ℚ) (2194116525221,2209796930055)⟩,⟨powerIntervalFromScaled (161822176015251071/250000000000000000:ℚ) (5272217574044,5277298457381), powerIntervalFromScaled (44394846234833849/62500000000000000:ℚ) (6044814549786,6049395050266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2191904958339,2207580009957), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2494033935927,2510347263814)⟩,⟨powerIntervalFromScaled (154308417671276071/250000000000000000:ℚ) (4915923152976,4921178795707), powerIntervalFromScaled (42747438670152599/62500000000000000:ℚ) (5717604103953,5722415839464)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1714261087434,1728513794664), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1996744228303,2011904254117)⟩,⟨powerIntervalFromScaled (43765707274160897/62500000000000000:ℚ) (5919165820206,5923838345981), powerIntervalFromScaled (762410683673318553/1000000000000000000:ℚ) (6708381220597,6712412420685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2194116525221,2209796930055), powerIntervalFromScaled (889928211/1713164800:ℚ) (2478186128510,2494470449022)⟩,⟨powerIntervalFromScaled (40749668556004647/62500000000000000:ℚ) (5328725372505,5333775146764), powerIntervalFromScaled (714425139894618553/1000000000000000000:ℚ) (6096328950022,6100870581488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2494033935927,2510347263814), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2816933482339,2833738693904)⟩,⟨powerIntervalFromScaled (38629242025492147/62500000000000000:ℚ) (4925704162227,4930955513509), powerIntervalFromScaled (684433398824018553/1000000000000000000:ℚ) (5723441245497,5728249098002)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1996744228303,2011904254117), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2302179864374,2318109263754)⟩,⟨powerIntervalFromScaled (70041668088019091/100000000000000000:ℚ) (5921223092407,5925894143499), powerIntervalFromScaled (762469224853663913/1000000000000000000:ℚ) (6709139303730,6713169817886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2478186128510,2494470449022), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2780664906445,2797423936126)⟩,⟨powerIntervalFromScaled (65248521364299091/100000000000000000:ℚ) (5334626417015,5339672890455), powerIntervalFromScaled (714325034832963913/1000000000000000000:ℚ) (6095071843492,6099614431293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2816933482339,2833738693904), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3160758583876,3177896316295)⟩,⟨powerIntervalFromScaled (61443797562609091/100000000000000000:ℚ) (4883189124765,4888458916417), powerIntervalFromScaled (680450299450063913/1000000000000000000:ℚ) (5674489430160,5679329568427)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2302179864374,2318109263754), powerIntervalFromScaled (429021187/803046000:ℚ) (2630768390646,2647312631666)⟩,⟨powerIntervalFromScaled (139182885737111407/200000000000000000:ℚ) (5865293217967,5870003976588), powerIntervalFromScaled (151574987006459081/200000000000000000:ℚ) (6649728786762,6653812665408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2780664906445,2797423936126), powerIntervalFromScaled (296642737/513949440:ℚ) (3101682763442,3118776429872)⟩,⟨powerIntervalFromScaled (129753609772991407/200000000000000000:ℚ) (5289960178741,5295031391933), powerIntervalFromScaled (142005286165039081/200000000000000000:ℚ) (6041169002599,6045752228798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3160758583876,3177896316295), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3525656901802,3542955359695)⟩,⟨powerIntervalFromScaled (121270031176531407/200000000000000000:ℚ) (4788886845625,4794195545534), powerIntervalFromScaled (134403412616419081/200000000000000000:ℚ) (5571291904396,5576198018516)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB2T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2630768390646,2647312631666), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2982699218642,2999687978952)⟩,⟨powerIntervalFromScaled (686748177782883611/1000000000000000000:ℚ) (5751951452140,5756740210508), powerIntervalFromScaled (748632202097007863/1000000000000000000:ℚ) (6530721965855,6534910332847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3101682763442,3118776429872), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3441363781089,3458641573035)⟩,⟨powerIntervalFromScaled (640852818374583611/1000000000000000000:ℚ) (5195251216045,5200373004285), powerIntervalFromScaled (701540764817407863/1000000000000000000:ℚ) (5935213704828,5939874698752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3525656901802,3542955359695), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3911769478625,3929044923220)⟩,⟨powerIntervalFromScaled (593812483356083611/1000000000000000000:ℚ) (4643870881941,4649233943896), powerIntervalFromScaled (659143350981407863/1000000000000000000:ℚ) (5414932214594,5419932796696)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2982699218642,2999687978952), powerIntervalFromScaled (384895037/642436800:ℚ) (3358151994784,3375399875445)⟩,⟨powerIntervalFromScaled (672923925655733143/1000000000000000000:ℚ) (5582360027815,5587259202591), powerIntervalFromScaled (4592177227488431/6250000000000000:ℚ) (6353257596324,6357595702786)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3441363781089,3458641573035), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3799826751999,3817128109876)⟩,⟨powerIntervalFromScaled (628751102212633143/1000000000000000000:ℚ) (5051514110195,5056707677703), powerIntervalFromScaled (269094492247441/390625000000000:ℚ) (5778271840458,5783042782606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3911769478625,3929044923220), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4319231344914,4336288541235)⟩,⟨powerIntervalFromScaled (576835059076733143/1000000000000000000:ℚ) (4449796617049,4455221733104), powerIntervalFromScaled (250719269687441/390625000000000:ℚ) (5207049174621,5212164803320)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3358151994784,3375399875445), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4180299130419,4197451908364)⟩,⟨powerIntervalFromScaled (612165483462791117/1000000000000000000:ℚ) (4856632836074,4861913863996), powerIntervalFromScaled (733017282030534071/1000000000000000000:ℚ) (6331240967975,6335597135959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3799826751999,3817128109876), powerIntervalFromScaled (296642737/428291200:ℚ) (4573549993145,4590378375356)⟩,⟨powerIntervalFromScaled (572872836763591117/1000000000000000000:ℚ) (4404886819915,4410324501271), powerIntervalFromScaled (688849806309034071/1000000000000000000:ℚ) (5777875663786,5782646875444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4319231344914,4336288541235), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5198716093446,5214707124314)⟩,⟨powerIntervalFromScaled (510439961867791117/1000000000000000000:ℚ) (3716915759212,3722455271218), powerIntervalFromScaled (636909347017534071/1000000000000000000:ℚ) (5148271082523,5153416997794)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB2T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB2T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4180299130419,4197451908364), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (55819880502552167/250000000000000000:ℚ) (1100784094045,1104445141465), powerIntervalFromScaled (354830043479162769/500000000000000000:ℚ) (6036582292713,6041168943626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4573549993145,4590378375356), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (55819880502552167/250000000000000000:ℚ) (1100784094045,1104445141465), powerIntervalFromScaled (335167500342862769/500000000000000000:ℚ) (5550781232762,5555700118927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5198716093446,5214707124314), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9594351158697,9596216634537)⟩,⟨powerIntervalFromScaled (27097299428752167/250000000000000000:ℚ) (380006232431,381880767326), powerIntervalFromScaled (303909195327812769/500000000000000000:ℚ) (4805962335274,4811264195496)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB2T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB2T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB2T1Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14279786340414,14303803284833)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85827469283447833/250000000000000000:ℚ) (2073339403232,2078254095716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (296642737/256974720:ℚ) (13557132299060,13576607645381)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85827469283447833/250000000000000000:ℚ) (2073339403232,2078254095716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9594351158697,9596216634537), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15401012423010,15432416561802)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2077758280901/5000000000000:ℚ) (2746193645426,2751539362106)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14279786340414,14303803284833), powerIntervalFromScaled (527096249/401523000:ℚ) (17804940879711,17853457372365)⟩,⟨powerIntervalFromScaled (159315609719483611/1000000000000000000:ℚ) (669830763193,672561068474), powerIntervalFromScaled (598798218745434071/1000000000000000000:ℚ) (4701366752699,4706709064530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13557132299060,13576607645381), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16592824766915,16632505922387)⟩,⟨powerIntervalFromScaled (87050205584083611/1000000000000000000:ℚ) (275208102984,276699990586), powerIntervalFromScaled (476703073747634071/1000000000000000000:ℚ) (3361074340892,3366593284779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15401012423010,15432416561802), powerIntervalFromScaled (34653708991/25697472000:ℚ) (18849583726922,18906030620119)⟩,⟨powerIntervalFromScaled (271438217979083611/1000000000000000000:ℚ) (1467353230602,1471596796329), powerIntervalFromScaled (704055543520834071/1000000000000000000:ℚ) (5966551521672,5971189808604)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (527096249/401523000:ℚ) (17804940879711,17853457372365), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21743059950897,21822866631440)⟩,⟨powerIntervalFromScaled (98345621259401071/250000000000000000:ℚ) (2533319865148,2538559395001), powerIntervalFromScaled (182999916922739081/200000000000000000:ℚ) (8774516738282,8776243046257)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16592824766915,16632505922387), powerIntervalFromScaled (296642737/214145600:ℚ) (19954096850733,20019227799605)⟩,⟨powerIntervalFromScaled (68042718439501071/250000000000000000:ℚ) (1473185782880,1477437396883), powerIntervalFromScaled (146927140286039081/200000000000000000:ℚ) (6351824051697,6356163337675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (18849583726922,18906030620119), powerIntervalFromScaled (3150337181/2141456000:ℚ) (22668016119412,22755689102810)⟩,⟨powerIntervalFromScaled (124461692439676071/250000000000000000:ℚ) (3582748342604,3588286399547), powerIntervalFromScaled (201656366350139081/200000000000000000:ℚ) (10121936407593,10122121286053)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB2T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21743059950897,21822866631440), powerIntervalFromScaled (4841941303/3212184000:ℚ) (23868465783597,23966614777845)⟩,⟨powerIntervalFromScaled (348443343566647/488281250000000:ℚ) (6086119641378,6090669028225), powerIntervalFromScaled (252835457689342783/250000000000000000:ℚ) (10167109185879,10167363118987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19954096850733,20019227799605), powerIntervalFromScaled (296642737/205579776:ℚ) (21757904277277,21837835744597)⟩,⟨powerIntervalFromScaled (4177466075063227/7812500000000000:ℚ) (3979962562390,3985484009482), powerIntervalFromScaled (199615981858142783/250000000000000000:ℚ) (7180411111631,7183990847512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (22668016119412,22755689102810), powerIntervalFromScaled (3150337181/2055797760:ℚ) (24717156009184,24822885570646)⟩,⟨powerIntervalFromScaled (25190862014874783/31250000000000000:ℚ) (7281800318313,7285276887971), powerIntervalFromScaled (274242227509367783/250000000000000000:ℚ) (11456841145991,11459189558036)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (23868465783597,23966614777845), powerIntervalFromScaled (252516587/160609200:ℚ) (26098847088386,26217212717914)⟩,⟨powerIntervalFromScaled (842809648967150969/1000000000000000000:ℚ) (7774925635399,7777870701605), powerIntervalFromScaled (1162937728710197619/1000000000000000000:ℚ) (12483436064612,12487609776375)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21757904277277,21837835744597), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23644369688309,23740540799988)⟩,⟨powerIntervalFromScaled (631753498335150969/1000000000000000000:ℚ) (5087054154153,5092230539486), powerIntervalFromScaled (915270536917597619/1000000000000000000:ℚ) (8778340970181,8780062273623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (24717156009184,24822885570646), powerIntervalFromScaled (40954383353/25697472000:ℚ) (26860196040806,26985674521760)⟩,⟨powerIntervalFromScaled (927678671525850969/1000000000000000000:ℚ) (8954040777239,8955529470907), powerIntervalFromScaled (1239783909094797619/1000000000000000000:ℚ) (13714197718674,13720727064715)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB2T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398)⟩ ![
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26098847088386,26217212717914), powerIntervalFromScaled (10309053917/6424368000:ℚ) (27253570646049,27382764650188)⟩,⟨powerIntervalFromScaled (510238421247634469/500000000000000000:ℚ) (10302345014564,10302807485403), powerIntervalFromScaled (1196191789878242599/1000000000000000000:ℚ) (13011489709394,13016652655075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23644369688309,23740540799988), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24618721541933,24723564676745)⟩,⟨powerIntervalFromScaled (387514551243784469/500000000000000000:ℚ) (6872417342626,6876297141985), powerIntervalFromScaled (930271792533942599/1000000000000000000:ℚ) (8990900247770,8992339482126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (26860196040806,26985674521760), powerIntervalFromScaled (166967870593/102789888000:ℚ) (27967067661664,28103069555377)⟩,⟨powerIntervalFromScaled (548305868868634469/500000000000000000:ℚ) (11451359892591,11453698921008), powerIntervalFromScaled (1268222280397142599/1000000000000000000:ℚ) (14178944849929,14186407939557)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (10309053917/6424368000:ℚ) (27253570646049,27382764650188), powerIntervalFromScaled (5258722177/3212184000:ℚ) (28434736165928,28575247528936)⟩,⟨powerIntervalFromScaled (27202309082853221/25000000000000000:ℚ) (11320868222551,11322985029623), powerIntervalFromScaled (1270057614201810783/1000000000000000000:ℚ) (14209107938167,14216632432941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24618721541933,24723564676745), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25613883117626,25727772942305)⟩,⟨powerIntervalFromScaled (20615186322563221/25000000000000000:ℚ) (7529068427560,7532284555046), powerIntervalFromScaled (985310155538710783/1000000000000000000:ℚ) (9784560794196,9784881465241)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (27967067661664,28103069555377), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29097579295840,29244544706880)⟩,⟨powerIntervalFromScaled (28986051621890721/25000000000000000:ℚ) (12428334318246,12432406723821), powerIntervalFromScaled (1336987331996210783/1000000000000000000:ℚ) (15322935855673,15332793904055)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746)⟩ ![
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (28434736165928,28575247528936), powerIntervalFromScaled (10725834791/6424368000:ℚ) (29642407229129,29794731514437)⟩,⟨powerIntervalFromScaled (577926130917224663/500000000000000000:ℚ) (12371829784097,12375798687473), powerIntervalFromScaled (672057110275421949/500000000000000000:ℚ) (15443113026954,15453230327755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25613883117626,25727772942305), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26629901147546,26753217139460)⟩,⟨powerIntervalFromScaled (436883478502124663/500000000000000000:ℚ) (8198832995945,8201283453899), powerIntervalFromScaled (519981391526571949/500000000000000000:ℚ) (10592717103977,10593636345845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29097579295840,29244544706880), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30251784031445,30410158564534)⟩,⟨powerIntervalFromScaled (611068287412824663/500000000000000000:ℚ) (13428299791143,13434266492476), powerIntervalFromScaled (702828462780271949/500000000000000000:ℚ) (16493250507465,16505692150208)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (29642407229129,29794731514437), powerIntervalFromScaled (2733556307/1606092000:ℚ) (30876646317523,31041285567656)⟩,⟨powerIntervalFromScaled (305937380522051279/250000000000000000:ℚ) (13454350568312,13460368159679), powerIntervalFromScaled (1418353278823469129/1000000000000000000:ℚ) (16712626466406,16725566642769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26629901147546,26753217139460), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27666821608319,27799947987092)⟩,⟨powerIntervalFromScaled (230624728482476279/250000000000000000:ℚ) (8880559480717,8882146092820), powerIntervalFromScaled (1094219520767069129/1000000000000000000:ℚ) (11414669957939,11416946277119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30251784031445,30410158564534), powerIntervalFromScaled (22052360267/12848736000:ℚ) (31429734098301,31599968780066)⟩,⟨powerIntervalFromScaled (321171800579951279/250000000000000000:ℚ) (14450270881608,14458289788945), powerIntervalFromScaled (1474221600064469129/1000000000000000000:ℚ) (17688875322727,17704086007405)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB2T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB2T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (30876646317523,31041285567656), powerIntervalFromScaled (2228523133/1284873600:ℚ) (32137514853566,32314977493462)⟩,⟨powerIntervalFromScaled (1291777520738806661/1000000000000000000:ℚ) (14567617562072,14575879248599), powerIntervalFromScaled (746383467172544931/500000000000000000:ℚ) (18016830580722,18032822499920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27666821608319,27799947987092), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28724689746668,28868015407970)⟩,⟨powerIntervalFromScaled (970795049818406661/1000000000000000000:ℚ) (9573167202688,9573795595533), powerIntervalFromScaled (574035362897944931/500000000000000000:ℚ) (12249629004838,12253375401748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (31429734098301,31599968780066), powerIntervalFromScaled (59856406439/34263296000:ℚ) (32631480897050,32814032100273)⟩,⟨powerIntervalFromScaled (1347086298816606661/1000000000000000000:ℚ) (15493318253003,15503544278032), powerIntervalFromScaled (771336197513094931/500000000000000000:ℚ) (18908850166892,18927012160079)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650)⟩ ![
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (32137514853566,32314977493462), powerIntervalFromScaled (22493621767/12848736000:ℚ) (32777954078597,32962021041592)⟩,⟨powerIntervalFromScaled (27784305012997183/20000000000000000:ℚ) (16210540532775,16222346222976), powerIntervalFromScaled (1501962470736113563/1000000000000000000:ℚ) (18180156478716,18196540836877)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28724689746668,28868015407970), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29261493140961,29410065723076)⟩,⟨powerIntervalFromScaled (20958654799201183/20000000000000000:ℚ) (10712223133876,10713333874221), powerIntervalFromScaled (1146766938884513563/1000000000000000000:ℚ) (12229192349041,12232901713482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (32631480897050,32814032100273), powerIntervalFromScaled (72457755163/41115955200:ℚ) (33241293913685,33430176167971)⟩,⟨powerIntervalFromScaled (28772237099965183/20000000000000000:ℚ) (17064578912553,17078327966856), powerIntervalFromScaled (1548777983374013563/1000000000000000000:ℚ) (19018924657234,19037358904400)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (22493621767/12848736000:ℚ) (32777954078597,32962021041592), powerIntervalFromScaled (5675503051/3212184000:ℚ) (33425073237951,33615873981505)⟩,⟨powerIntervalFromScaled (355993478714306493/250000000000000000:ℚ) (16810038814423,16823201759043), powerIntervalFromScaled (76931580489998409/50000000000000000:ℚ) (18836113285958,18854095905410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29261493140961,29410065723076), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29803550103728,29957468555138)⟩,⟨powerIntervalFromScaled (268081955273406493/250000000000000000:ℚ) (11080666176862,11082379886917), powerIntervalFromScaled (58639553358163409/50000000000000000:ℚ) (12639171502167,12643633518434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (33241293913685,33430176167971), powerIntervalFromScaled (91359778249/51394944000:ℚ) (33857075026785,34052404397006)⟩,⟨powerIntervalFromScaled (367576974591506493/250000000000000000:ℚ) (17619911861674,17634959429057), powerIntervalFromScaled (79114232567503409/50000000000000000:ℚ) (19626617902750,19646572370382)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB2T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860)⟩ ![
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (33425073237951,33615873981505), powerIntervalFromScaled (22910402641/12848736000:ℚ) (34078879727912,34276544481503)⟩,⟨powerIntervalFromScaled (72938147689092833/50000000000000000:ℚ) (17416980262289,17431550212578), powerIntervalFromScaled (1575339125725059363/1000000000000000000:ℚ) (19500149328353,19519785046980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29803550103728,29957468555138), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30350866096154,30510229932129)⟩,⟨powerIntervalFromScaled (54830532017977833/50000000000000000:ℚ) (11451343053256,11453682052851), powerIntervalFromScaled (1198707670787659363/1000000000000000000:ℚ) (13051723903416,13056963565716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (33857075026785,34052404397006), powerIntervalFromScaled (122863150059/68526592000:ℚ) (34478830440299,34680723639324)⟩,⟨powerIntervalFromScaled (75098156633262833/50000000000000000:ℚ) (18180168252466,18196552638997), powerIntervalFromScaled (1615757041507159363/1000000000000000000:ℚ) (20239752251192,20261269363290)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (22910402641/12848736000:ℚ) (34078879727912,34276544481503), powerIntervalFromScaled (11559396539/6424368000:ℚ) (34739380885254,34944040644912)⟩,⟨powerIntervalFromScaled (373395411962258097/250000000000000000:ℚ) (18031282038825,18047308592043), powerIntervalFromScaled (1612084202588593063/1000000000000000000:ℚ) (20172180705140,20193524211653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30350866096154,30510229932129), powerIntervalFromScaled (17501921483/10278988800:ℚ) (30903446538148,31068355836978)⟩,⟨powerIntervalFromScaled (280195071168308097/250000000000000000:ℚ) (11824139252410,11827125387593), powerIntervalFromScaled (1224515721795193063/1000000000000000000:ℚ) (13466731141110,13472772944558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (34478830440299,34680723639324), powerIntervalFromScaled (185869893679/102789888000:ℚ) (35106566311287,35315140695672)⟩,⟨powerIntervalFromScaled (383394179771933097/250000000000000000:ℚ) (18745248021380,18763007157700), powerIntervalFromScaled (1649194207664593063/1000000000000000000:ℚ) (20858224670626,20881346464791)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312)⟩ ![
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (34739380885254,34944040644912), powerIntervalFromScaled (4665436703/2569747200:ℚ) (35406583988258,35618370511181)⟩,⟨powerIntervalFromScaled (191053661945767259/125000000000000000:ℚ) (18652863800838,18670396400364), powerIntervalFromScaled (329773209013500247/200000000000000000:ℚ) (20852125945393,20875231779230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (30903446538148,31068355836978), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31461296809004,31631852208292)⟩,⟨powerIntervalFromScaled (143104482606942259/125000000000000000:ℚ) (12198943043280,12202597688797), powerIntervalFromScaled (250042842955720247/200000000000000000:ℚ) (13884077521179,13890945464078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (35106566311287,35315140695672), powerIntervalFromScaled (22052360267/12092928000:ℚ) (35740288750673,35955662316412)⟩,⟨powerIntervalFromScaled (195643479771179759/125000000000000000:ℚ) (19315053391221,19334224833830), powerIntervalFromScaled (336519045118120247/200000000000000000:ℚ) (21481934384258,21506702512702)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (35406583988258,35618370511181), powerIntervalFromScaled (367743343/200761500:ℚ) (36080496257699,36299542056961)⟩,⟨powerIntervalFromScaled (1563305212794044223/1000000000000000000:ℚ) (19281647561220,19300735496732), powerIntervalFromScaled (67427355104067037/40000000000000000:ℚ) (21539905877331,21564828428620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31461296809004,31631852208292), powerIntervalFromScaled (296642737/171316480:ℚ) (32024422248049,32200724941049)⟩,⟨powerIntervalFromScaled (1168776494868644223/1000000000000000000:ℚ) (12575645335673,12579989397516), powerIntervalFromScaled (51032086640419037/40000000000000000:ℚ) (14303649936164,14311367522363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (35740288750673,35955662316412), powerIntervalFromScaled (3150337181/1713164800:ℚ) (36380003823974,36602295202319)⟩,⟨powerIntervalFromScaled (1596675689035544223/1000000000000000000:ℚ) (19889488761685,19910109694262), powerIntervalFromScaled (68638367685499037/40000000000000000:ℚ) (22110782765306,22137238495913)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB2T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB2T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416)⟩ ![
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (36080496257699,36299542056961), powerIntervalFromScaled (23743964389/12848736000:ℚ) (36761124857804,36987563197142)⟩,⟨powerIntervalFromScaled (49944022876837253/31250000000000000:ℚ) (19917557561364,19938249969067), powerIntervalFromScaled (861268471801592781/500000000000000000:ℚ) (22235443507423,22262237017008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32024422248049,32200724941049), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32592828155269,32774979887288)⟩,⟨powerIntervalFromScaled (37268791596681003/31250000000000000:ℚ) (12954139552167,12959193470196), powerIntervalFromScaled (650639306308892781/500000000000000000:ℚ) (14725337744023,14733927985337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (36380003823974,36602295202319), powerIntervalFromScaled (381190798901/205579776000:ℚ) (37025717552018,37255046005356)⟩,⟨powerIntervalFromScaled (12719996005361657/7812500000000000:ℚ) (20468460607543,20490567842299), powerIntervalFromScaled (874642612212292781/500000000000000000:ℚ) (22744673239056,22772857456471)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (36761124857804,36987563197142), powerIntervalFromScaled (11976177413/6424368000:ℚ) (37448476897194,37682441785877)⟩,⟨powerIntervalFromScaled (326627840380059813/200000000000000000:ℚ) (20560520153199,20582866016102), powerIntervalFromScaled (351884900941972539/200000000000000000:ℚ) (22938663908395,22967382467908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32592828155269,32774979887288), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33166519791924,33354622856771)⟩,⟨powerIntervalFromScaled (243261906329359813/200000000000000000:ℚ) (13334321509634,13340105260246), powerIntervalFromScaled (265328522359852539/200000000000000000:ℚ) (15149032655729,15158518074418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (37025717552018,37255046005356), powerIntervalFromScaled (192170568041/102789888000:ℚ) (37677435911638,37913921329430)⟩,⟨powerIntervalFromScaled (331919694264339813/200000000000000000:ℚ) (21051877383808,21075507362871), powerIntervalFromScaled (356514491813032539/200000000000000000:ℚ) (23383511191460,23413464398220)⟩⟩])

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB2T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319)⟩ ![
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (37448476897194,37682441785877), powerIntervalFromScaled (24160745263/12848736000:ℚ) (38142559429798,38384185617573)⟩,⟨powerIntervalFromScaled (1668095986257692689/1000000000000000000:ℚ) (21210463689979,21234511838221), powerIntervalFromScaled (1796345840078782257/1000000000000000000:ℚ) (23649494115282,23680191667262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33166519791924,33354622856771), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33745502381147,33939659617634)⟩,⟨powerIntervalFromScaled (1239900275730692689/1000000000000000000:ℚ) (13716089309473,13722622408327), powerIntervalFromScaled (1351893240084882257/1000000000000000000:ℚ) (15574628630891,15585031262195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (37677435911638,37913921329430), powerIntervalFromScaled (129163824421/68526592000:ℚ) (38335164836358,38578927731135)⟩,⟨powerIntervalFromScaled (1690991887702092689/1000000000000000000:ℚ) (21639649437269,21664838234086), powerIntervalFromScaled (1815820051434982257/1000000000000000000:ℚ) (24027203883727,24058966201420)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319), powerIntervalFromScaled (119/128:ℚ) (8561656357754,8567900660919)⟩ ![
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (38142559429798,38384185617573), powerIntervalFromScaled (48529880963/25697472000:ℚ) (38492126820672,38737634419186)⟩,⟨powerIntervalFromScaled (1720372353348625289/1000000000000000000:ℚ) (22194395741307,22221077911534), powerIntervalFromScaled (1797783444851413283/1000000000000000000:ℚ) (23677311590578,23708087250936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33745502381147,33939659617634), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34036979404921,34234202461152)⟩,⟨powerIntervalFromScaled (1280666648483525289/1000000000000000000:ℚ) (14383864493542,14391746649204), powerIntervalFromScaled (1347440249048013283/1000000000000000000:ℚ) (15499300753487,15509539750594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (38335164836358,38578927731135), powerIntervalFromScaled (778133283707/411159552000:ℚ) (38666285103176,38913732122275)⟩,⟨powerIntervalFromScaled (1739632894004625289/1000000000000000000:ℚ) (22560488966834,22588168167217), powerIntervalFromScaled (1815393215160313283/1000000000000000000:ℚ) (24018904754729,24050643580198)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8561656357754,8567900660919), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (48529880963/25697472000:ℚ) (38492126820672,38737634419186), powerIntervalFromScaled (243691357/128487360:ℚ) (38843379455740,39092802427860)⟩,⟨powerIntervalFromScaled (869017601486763277/500000000000000000:ℚ) (22530048257074,22557644210029), powerIntervalFromScaled (908050408489219587/500000000000000000:ℚ) (24032663407122,24064441181369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34036979404921,34234202461152), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34329781108533,34530095897028)⟩,⟨powerIntervalFromScaled (646260230699213277/500000000000000000:ℚ) (14579930970725,14588218215483), powerIntervalFromScaled (679915081947619587/500000000000000000:ℚ) (15709180503328,15719876788190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (38666285103176,38913732122275), powerIntervalFromScaled (97660452611/51394944000:ℚ) (38998910217052,39250071720473)⟩,⟨powerIntervalFromScaled (877725515611963277/500000000000000000:ℚ) (22862578365174,22891087052437), powerIntervalFromScaled (915913873119869587/500000000000000000:ℚ) (24339107468857,24371755815282)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB2T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB2T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (121/128:ℚ) (8871061772782,8876052236118)⟩ ![
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (38843379455740,39092802427860), powerIntervalFromScaled (48946661837/25697472000:ℚ) (39196318201756,39449690601521)⟩,⟨powerIntervalFromScaled (877852205479604629/500000000000000000:ℚ) (22867427763011,22895949815315), powerIntervalFromScaled (1834426104555243939/1000000000000000000:ℚ) (24389856567901,24422649651432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34329781108533,34530095897028), powerIntervalFromScaled (24621347171/13705318400:ℚ) (34623908134409,34827340634853)⟩,⟨powerIntervalFromScaled (652172288119254629/500000000000000000:ℚ) (14776349084614,14785046137515), powerIntervalFromScaled (1372191107888443939/1000000000000000000:ℚ) (15919466071822,15930624776057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (38998910217052,39250071720473), powerIntervalFromScaled (261477986023/137053184000:ℚ) (39333040907787,39587947332315)⟩,⟨powerIntervalFromScaled (885628743545204629/500000000000000000:ℚ) (23165723955950,23195071093967), powerIntervalFromScaled (1848251777634643939/1000000000000000000:ℚ) (24660455885244,24694023407742)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8871061772782,8876052236118), powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877)⟩ ![
    ⟨⟨powerIntervalFromScaled (48946661837/25697472000:ℚ) (39196318201756,39449690601521), powerIntervalFromScaled (24577526137/12848736000:ℚ) (39550943922214,39808299894537)⟩,⟨powerIntervalFromScaled (1773379902404973587/1000000000000000000:ℚ) (23206525950933,23235986400025), powerIntervalFromScaled (926379612199423321/500000000000000000:ℚ) (24748882653895,24782704223736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (34623908134409,34827340634853), powerIntervalFromScaled (1483213685/822319104:ℚ) (34919361122703,35125937381733)⟩,⟨powerIntervalFromScaled (1316138895670273587/1000000000000000000:ℚ) (14973106823208,14982218346152), powerIntervalFromScaled (692261486559223321/500000000000000000:ℚ) (16130145041091,16141771237009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (39333040907787,39587947332315), powerIntervalFromScaled (3150337181/1644638208:ℚ) (39668677902599,39927359761563)⟩,⟨powerIntervalFromScaled (1787052173008073587/1000000000000000000:ℚ) (23469915133767,23500109640468), powerIntervalFromScaled (932332605550723321/500000000000000000:ℚ) (24982939109900,25017435416809)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877), powerIntervalFromScaled (123/128:ℚ) (9186300588151,9189961682435)⟩ ![
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (39550943922214,39808299894537), powerIntervalFromScaled (49363442711/25697472000:ℚ) (39907257477382,40168631257747)⟩,⟨powerIntervalFromScaled (358212320650977497/200000000000000000:ℚ) (23547334615787,23577745739953), powerIntervalFromScaled (1871100094263443707/1000000000000000000:ℚ) (25109733348350,25144596563174)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (34919361122703,35125937381733), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35216140711307,35425886842309)⟩,⟨powerIntervalFromScaled (265580664660757497/200000000000000000:ℚ) (15170192295145,15179722893067), powerIntervalFromScaled (1396825652719643707/1000000000000000000:ℚ) (16341205113340,16353303814118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (39668677902599,39927359761563), powerIntervalFromScaled (790734632431/411159552000:ℚ) (40005821926140,40268309809173)⟩,⟨powerIntervalFromScaled (360567000258677497/200000000000000000:ℚ) (23775141393590,23806192141057), powerIntervalFromScaled (1881067949406043707/1000000000000000000:ℚ) (25306546348881,25341981001838)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9186300588151,9189961682435), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (49363442711/25697472000:ℚ) (39907257477382,40168631257747), powerIntervalFromScaled (12392958287/6424368000:ℚ) (40265259724325,40530685638490)⟩,⟨powerIntervalFromScaled (28261710004427643/15625000000000000:ℚ) (23889845653231,23921219711634), powerIntervalFromScaled (1889448632823799881/1000000000000000000:ℚ) (25472400434403,25508318434547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35216140711307,35425886842309), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35514247535872,35727189718771)⟩,⟨powerIntervalFromScaled (41863680114870911/31250000000000000:ℚ) (15367593727241,15377547948287), powerIntervalFromScaled (1409099040851899881/1000000000000000000:ℚ) (16552634108464,16565210268303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (40005821926140,40268309809173), powerIntervalFromScaled (66157080801/34263296000:ℚ) (40344473700515,40610798273323)⟩,⟨powerIntervalFromScaled (14207858477806009/7812500000000000:ℚ) (24081392328706,24113308143261), powerIntervalFromScaled (1897459896307099881/1000000000000000000:ℚ) (25631266906297,25667649420314)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB2T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (125/128:ℚ) (9507385249719,9509640338679)⟩ ![
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (40265259724325,40530685638490), powerIntervalFromScaled (9956044717/5139494400:ℚ) (40624951516928,40894463980632)⟩,⟨powerIntervalFromScaled (1826443341080007849/1000000000000000000:ℚ) (24234051057277,24266400289985), powerIntervalFromScaled (953902379829275983/500000000000000000:ℚ) (25836875792780,25873861700259)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35514247535872,35727189718771), powerIntervalFromScaled (75050612461/41115955200:ℚ) (35813682229826,36029846710882)⟩,⟨powerIntervalFromScaled (1351342122234707849/1000000000000000000:ℚ) (15565299462114,15575681797825), powerIntervalFromScaled (710671516341775983/500000000000000000:ℚ) (16764419961719,16777478476022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (40344473700515,40610798273323), powerIntervalFromScaled (797035306793/411159552000:ℚ) (40684633945303,40954825949426)⟩,⟨powerIntervalFromScaled (1834364738699007849/1000000000000000000:ℚ) (24388657628739,24421447291037), powerIntervalFromScaled (956920478268975983/500000000000000000:ℚ) (25957090182354,25994430025896)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9507385249719,9509640338679), powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714)⟩ ![
    ⟨⟨powerIntervalFromScaled (9956044717/5139494400:ℚ) (40624951516928,40894463980632), powerIntervalFromScaled (24994307011/12848736000:ℚ) (40986333705924,41259967224594)⟩,⟨powerIntervalFromScaled (922071617017135967/500000000000000000:ℚ) (24579942918001,24613279546019), powerIntervalFromScaled (1926168395233838089/1000000000000000000:ℚ) (26203151399561,26241218318085)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (35813682229826,36029846710882), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36114445424388,36333858515992)⟩,⟨powerIntervalFromScaled (681508152662035967/500000000000000000:ℚ) (15763297955887,15774112841379), powerIntervalFromScaled (1433557524373638089/1000000000000000000:ℚ) (16976550721471,16990096427004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (40684633945303,40954825949426), powerIntervalFromScaled (400092821987/205579776000:ℚ) (41026303377573,41300393630154)⟩,⟨powerIntervalFromScaled (925055738435885967/500000000000000000:ℚ) (24696927077729,24730599322855), powerIntervalFromScaled (1930211035789838089/1000000000000000000:ℚ) (26284005671459,26322312266523)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714), powerIntervalFromScaled (127/128:ℚ) (9834328028494,9835099382546)⟩ ![
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (40986333705924,41259967224594), powerIntervalFromScaled (50197004459/25697472000:ℚ) (41349407138917,41627196307377)⟩,⟨powerIntervalFromScaled (930924524161035063/500000000000000000:ℚ) (24927513419359,24961849644656), powerIntervalFromScaled (486134865221882281/250000000000000000:ℚ) (26571219324020,26610380339014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36114445424388,36333858515992), powerIntervalFromScaled (296642737/161239040:ℚ) (36416537748585,36639225829058)⟩,⟨powerIntervalFromScaled (687330110084235063/500000000000000000:ℚ) (15961577775963,15972829590107), powerIntervalFromScaled (361435603263907281/250000000000000000:ℚ) (17189014547018,17203052222083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (41026303377573,41300393630154), powerIntervalFromScaled (3150337181/1612390400:ℚ) (41369482711906,41647502105458)⟩,⟨powerIntervalFromScaled (932923007743485063/500000000000000000:ℚ) (25006190552274,25040754069833), powerIntervalFromScaled (486642510173907281/250000000000000000:ℚ) (26612002960396,26651285682588)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9834328028494,9835099382546), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (41349407138917,41627196307377), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41714172660409,41996152162590)⟩,⟨powerIntervalFromScaled (939780356945737231/500000000000000000:ℚ) (25276754837045,25312102842588), powerIntervalFromScaled (981458939406880057/500000000000000000:ℚ) (26941071726545,26981339905161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (36416537748585,36639225829058), powerIntervalFromScaled (296642737/160609200:ℚ) (36719959829268,36945949342661)⟩,⟨powerIntervalFromScaled (693136887429137231/500000000000000000:ℚ) (16160127598873,16171820664477), powerIntervalFromScaled (728948798410430057/500000000000000000:ℚ) (17401799706478,17416334071083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (41369482711906,41647502105458), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41714172660409,41996152162590)⟩,⟨powerIntervalFromScaled (940784135595187231/500000000000000000:ℚ) (25316438019729,25351901453938), powerIntervalFromScaled (981458939406880057/500000000000000000:ℚ) (26941071726545,26981339905161)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB2T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB2T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB2T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB2T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB2T1Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB2T1Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB2T1Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (98927592611,101094864832), powerIntervalFromScaled (739617643/2141456000:ℚ) (1038902921794,1050006497715)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (253378212868894931/500000000000000000:ℚ) (3677508068672,3683047921189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (440539807952,447045188525)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (258324592499444931/500000000000000000:ℚ) (3783647982970,3789185488117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3150337181/12848736000:ℚ) (500757921710,507846965733)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (258324592499444931/500000000000000000:ℚ) (3783647982970,3789185488117)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (1038902921794,1050006497715), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1920066390352,1934999949742)⟩,⟨powerIntervalFromScaled (80347201050276279/250000000000000000:ℚ) (1881473369648,1886208850682), powerIntervalFromScaled (609405032680042599/1000000000000000000:ℚ) (4824436779592,4829731137001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (440539807952,447045188525), powerIntervalFromScaled (296642737/856582400:ℚ) (1044863455732,1056002373176)⟩,⟨powerIntervalFromScaled (102322140464426279/250000000000000000:ℚ) (2685497212292,2690815271572), powerIntervalFromScaled (669241344064242599/1000000000000000000:ℚ) (5537458456248,5542385577505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/12848736000:ℚ) (500757921710,507846965733), powerIntervalFromScaled (3150337181/8565824000:ℚ) (1187687566750,1199627274356)⟩,⟨powerIntervalFromScaled (98731517934926279/250000000000000000:ℚ) (2547962735701,2553210407522), powerIntervalFromScaled (663219532688442599/1000000000000000000:ℚ) (5464285684193,5469257172563)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1920066390352,1934999949742), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2468756644851,2485023479909)⟩,⟨powerIntervalFromScaled (462840722616550969/1000000000000000000:ℚ) (3218223949575,3223719003589), powerIntervalFromScaled (604589817883597619/1000000000000000000:ℚ) (4768439908625,4773756678158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1044863455732,1056002373176), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1450962545296,1464171969053)⟩,⟨powerIntervalFromScaled (564925873702150969/1000000000000000000:ℚ) (4315253449436,4320714142926), powerIntervalFromScaled (692110111345597619/1000000000000000000:ℚ) (5818166356504,5822909950674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/8565824000:ℚ) (1187687566750,1199627274356), powerIntervalFromScaled (22052360267/51394944000:ℚ) (1649297011408,1663311251035)⟩,⟨powerIntervalFromScaled (545011945503950969/1000000000000000000:ℚ) (4093259125743,4098764626821), powerIntervalFromScaled (677827700243797619/1000000000000000000:ℚ) (5642331668408,5647192670788)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2468756644851,2485023479909), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3091059993153,3108145177938)⟩,⟨powerIntervalFromScaled (15120982960656033/31250000000000000:ℚ) (3435719812142,3441247579334), powerIntervalFromScaled (155796172121942783/250000000000000000:ℚ) (4985834910968,4991059240038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1450962545296,1464171969053), powerIntervalFromScaled (296642737/642436800:ℚ) (1928319747990,1943278365975)⟩,⟨powerIntervalFromScaled (2345148968505051/3906250000000000:ℚ) (4719402350354,4724737934640), powerIntervalFromScaled (181241024610817783/250000000000000000:ℚ) (6229139496652,6233577913280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/51394944000:ℚ) (1649297011408,1663311251035), powerIntervalFromScaled (3150337181/6424368000:ℚ) (2191904958339,2207580009957)⟩,⟨powerIntervalFromScaled (8967624555298329/15625000000000000:ℚ) (4416831973734,4422266379909), powerIntervalFromScaled (176282662958017783/250000000000000000:ℚ) (5979965072667,5984593564592)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3091059993153,3108145177938), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3430138414904,3447412728283)⟩,⟨powerIntervalFromScaled (130881781059551071/250000000000000000:ℚ) (3858009855654,3863543039529), powerIntervalFromScaled (37127719702565099/62500000000000000:ℚ) (4646530145082,4651892270831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1928319747990,1943278365975), powerIntervalFromScaled (296642737/604646400:ℚ) (2194116525221,2209796930055)⟩,⟨powerIntervalFromScaled (161822176015251071/250000000000000000:ℚ) (5272217574044,5277298457381), powerIntervalFromScaled (44394846234833849/62500000000000000:ℚ) (6044814549786,6049395050266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6424368000:ℚ) (2191904958339,2207580009957), powerIntervalFromScaled (3150337181/6046464000:ℚ) (2494033935927,2510347263814)⟩,⟨powerIntervalFromScaled (154308417671276071/250000000000000000:ℚ) (4915923152976,4921178795707), powerIntervalFromScaled (42747438670152599/62500000000000000:ℚ) (5717604103953,5722415839464)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1991154354864,2006298346192), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3430138414904,3447412728283), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3787995043782,3805298243856)⟩,⟨powerIntervalFromScaled (32556994838292147/62500000000000000:ℚ) (3829680512727,3835215599440), powerIntervalFromScaled (590822950926318553/1000000000000000000:ℚ) (4609504296886,4614879251198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2194116525221,2209796930055), powerIntervalFromScaled (889928211/1713164800:ℚ) (2478186128510,2494470449022)⟩,⟨powerIntervalFromScaled (40749668556004647/62500000000000000:ℚ) (5328725372505,5333775146764), powerIntervalFromScaled (714425139894618553/1000000000000000000:ℚ) (6096328950022,6100870581488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/6046464000:ℚ) (2494033935927,2510347263814), powerIntervalFromScaled (9451011543/17131648000:ℚ) (2816933482339,2833738693904)⟩,⟨powerIntervalFromScaled (38629242025492147/62500000000000000:ℚ) (4925704162227,4930955513509), powerIntervalFromScaled (684433398824018553/1000000000000000000:ℚ) (5723441245497,5728249098002)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485)⟩ ![
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3787995043782,3805298243856), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4164743994424,4181906138389)⟩,⟨powerIntervalFromScaled (51403699341669091/100000000000000000:ℚ) (3755527674232,3761066242772), powerIntervalFromScaled (583344143305763913/1000000000000000000:ℚ) (4523889950208,4529292848501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2478186128510,2494470449022), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2780664906445,2797423936126)⟩,⟨powerIntervalFromScaled (65248521364299091/100000000000000000:ℚ) (5334626417015,5339672890455), powerIntervalFromScaled (714325034832963913/1000000000000000000:ℚ) (6095071843492,6099614431293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9451011543/17131648000:ℚ) (2816933482339,2833738693904), powerIntervalFromScaled (59856406439/102789888000:ℚ) (3160758583876,3177896316295)⟩,⟨powerIntervalFromScaled (61443797562609091/100000000000000000:ℚ) (4883189124765,4888458916417), powerIntervalFromScaled (680450299450063913/1000000000000000000:ℚ) (5674489430160,5679329568427)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1468012949623,1481296350485), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4164743994424,4181906138389), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4560494945486,4577336720990)⟩,⟨powerIntervalFromScaled (100582403950631407/200000000000000000:ℚ) (3636523198881,3642062731331), powerIntervalFromScaled (114323704405459081/200000000000000000:ℚ) (4390700251095,4396141758878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2780664906445,2797423936126), powerIntervalFromScaled (296642737/513949440:ℚ) (3101682763442,3118776429872)⟩,⟨powerIntervalFromScaled (129753609772991407/200000000000000000:ℚ) (5289960178741,5295031391933), powerIntervalFromScaled (142005286165039081/200000000000000000:ℚ) (6041169002599,6045752228798)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/102789888000:ℚ) (3160758583876,3177896316295), powerIntervalFromScaled (3150337181/5139494400:ℚ) (3525656901802,3542955359695)⟩,⟨powerIntervalFromScaled (121270031176531407/200000000000000000:ℚ) (4788886845625,4794195545534), powerIntervalFromScaled (134403412616419081/200000000000000000:ℚ) (5571291904396,5576198018516)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953)⟩ ![
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4560494945486,4577336720990), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4975353494613,4991686526285)⟩,⟨powerIntervalFromScaled (487548323049583611/1000000000000000000:ℚ) (3474210985217,3479742345034), powerIntervalFromScaled (555659546613007863/1000000000000000000:ℚ) (4211487959059,4216971790694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3101682763442,3118776429872), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3441363781089,3458641573035)⟩,⟨powerIntervalFromScaled (640852818374583611/1000000000000000000:ℚ) (5195251216045,5200373004285), powerIntervalFromScaled (701540764817407863/1000000000000000000:ℚ) (5935213704828,5939874698752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/5139494400:ℚ) (3525656901802,3542955359695), powerIntervalFromScaled (22052360267/34263296000:ℚ) (3911769478625,3929044923220)⟩,⟨powerIntervalFromScaled (593812483356083611/1000000000000000000:ℚ) (4643870881941,4649233943896), powerIntervalFromScaled (659143350981407863/1000000000000000000:ℚ) (5414932214594,5419932796696)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1028482640073,1039524042953), powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507)⟩ ![
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4975353494613,4991686526285), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5409421471571,5425048605519)⟩,⟨powerIntervalFromScaled (467959052648333143/1000000000000000000:ℚ) (3270736214915,3276241138250), powerIntervalFromScaled (836692076251639/1562500000000000:ℚ) (3988370134968,3993890563740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3441363781089,3458641573035), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3799826751999,3817128109876)⟩,⟨powerIntervalFromScaled (628751102212633143/1000000000000000000:ℚ) (5051514110195,5056707677703), powerIntervalFromScaled (269094492247441/390625000000000:ℚ) (5778271840458,5783042782606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/34263296000:ℚ) (3911769478625,3929044923220), powerIntervalFromScaled (34653708991/51394944000:ℚ) (4319231344914,4336288541235)⟩,⟨powerIntervalFromScaled (576835059076733143/1000000000000000000:ℚ) (4449796617049,4455221733104), powerIntervalFromScaled (250719269687441/390625000000000:ℚ) (5207049174621,5212164803320)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (839519032160,849340915507), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5409421471571,5425048605519), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6335575824675,6349165894069)⟩,⟨powerIntervalFromScaled (396994084892291117/1000000000000000000:ℚ) (2567622795381,2572881199790), powerIntervalFromScaled (527890334351834071/1000000000000000000:ℚ) (3905423199153,3910952499191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3799826751999,3817128109876), powerIntervalFromScaled (296642737/428291200:ℚ) (4573549993145,4590378375356)⟩,⟨powerIntervalFromScaled (572872836763591117/1000000000000000000:ℚ) (4404886819915,4410324501271), powerIntervalFromScaled (688849806309034071/1000000000000000000:ℚ) (5777875663786,5782646875444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/51394944000:ℚ) (4319231344914,4336288541235), powerIntervalFromScaled (3150337181/4282912000:ℚ) (5198716093446,5214707124314)⟩,⟨powerIntervalFromScaled (510439961867791117/1000000000000000000:ℚ) (3716915759212,3722455271218), powerIntervalFromScaled (636909347017534071/1000000000000000000:ℚ) (5148271082523,5153416997794)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6335575824675,6349165894069), powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (247066208766362769/500000000000000000:ℚ) (3543478736207,3549014949329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4573549993145,4590378375356), powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585)⟩,⟨powerIntervalFromScaled (55819880502552167/250000000000000000:ℚ) (1100784094045,1104445141465), powerIntervalFromScaled (335167500342862769/500000000000000000:ℚ) (5550781232762,5555700118927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/4282912000:ℚ) (5198716093446,5214707124314), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9594351158697,9596216634537)⟩,⟨powerIntervalFromScaled (27097299428752167/250000000000000000:ℚ) (380006232431,381880767326), powerIntervalFromScaled (303909195327812769/500000000000000000:ℚ) (4805962335274,4811264195496)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10822769010829,10826806200270), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16567102370496,16606600484307)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5329700484307/10000000000000:ℚ) (3960855798716,3966379460548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8440592616975,8447313391585), powerIntervalFromScaled (296642737/256974720:ℚ) (13557132299060,13576607645381)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85827469283447833/250000000000000000:ℚ) (2073339403232,2078254095716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9594351158697,9596216634537), powerIntervalFromScaled (3150337181/2569747200:ℚ) (15401012423010,15432416561802)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2077758280901/5000000000000:ℚ) (2746193645426,2751539362106)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (521929949641,529215820228), powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981)⟩ ![
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16567102370496,16606600484307), powerIntervalFromScaled (5928876341/4282912000:ℚ) (19925740558317,19990644854309)⟩,⟨powerIntervalFromScaled (388047212727683611/1000000000000000000:ℚ) (2482916959272,2488127484401), powerIntervalFromScaled (812516966939834071/1000000000000000000:ℚ) (7367167941304,7370556000290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13557132299060,13576607645381), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16592824766915,16632505922387)⟩,⟨powerIntervalFromScaled (87050205584083611/1000000000000000000:ℚ) (275208102984,276699990586), powerIntervalFromScaled (476703073747634071/1000000000000000000:ℚ) (3361074340892,3366593284779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2569747200:ℚ) (15401012423010,15432416561802), powerIntervalFromScaled (34653708991/25697472000:ℚ) (18849583726922,18906030620119)⟩,⟨powerIntervalFromScaled (271438217979083611/1000000000000000000:ℚ) (1467353230602,1471596796329), powerIntervalFromScaled (704055543520834071/1000000000000000000:ℚ) (5966551521672,5971189808604)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1237902956755,1250104410981), powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610)⟩ ![
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (19925740558317,19990644854309), powerIntervalFromScaled (37056471731/25697472000:ℚ) (21728220976637,21807902963574)⟩,⟨powerIntervalFromScaled (66942166308729091/100000000000000000:ℚ) (5539654371590,5544580138819), powerIntervalFromScaled (182700643565419081/200000000000000000:ℚ) (8753406578798,8755160467213)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16592824766915,16632505922387), powerIntervalFromScaled (6822782951/5139494400:ℚ) (18232543388581,18284271748214)⟩,⟨powerIntervalFromScaled (33613008394709091/100000000000000000:ℚ) (2009841504112,2014699975355), powerIntervalFromScaled (112228019258219081/200000000000000000:ℚ) (4272762064435,4278232691910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/25697472000:ℚ) (18849583726922,18906030620119), powerIntervalFromScaled (72457755163/51394944000:ℚ) (20712317401378,20783579044035)⟩,⟨powerIntervalFromScaled (56180597994779091/100000000000000000:ℚ) (4280226139538,4285695067849), powerIntervalFromScaled (162214165174639081/200000000000000000:ℚ) (7347878700981,7351286890048)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1719029233063,1733298980610), powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564)⟩ ![
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (21728220976637,21807902963574), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23613352990827,23709251141778)⟩,⟨powerIntervalFromScaled (196427623682551071/250000000000000000:ℚ) (7012261420250,7016007493631), powerIntervalFromScaled (1049381906594518553/1000000000000000000:ℚ) (10733998736628,10735144587981)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/5139494400:ℚ) (18232543388581,18284271748214), powerIntervalFromScaled (296642737/214145600:ℚ) (19954096850733,20019227799605)⟩,⟨powerIntervalFromScaled (109035683981151071/250000000000000000:ℚ) (2948778522569,2954202173547), powerIntervalFromScaled (680379572377218553/1000000000000000000:ℚ) (5673621421311,5678462126352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/51394944000:ℚ) (20712317401378,20783579044035), powerIntervalFromScaled (3150337181/2141456000:ℚ) (22668016119412,22755689102810)⟩,⟨powerIntervalFromScaled (171030034301076071/250000000000000000:ℚ) (5719586416918,5724396834752), powerIntervalFromScaled (954025702697718553/1000000000000000000:ℚ) (9330793999816,9331766569552)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2284578625572,2300469126564), powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23613352990827,23709251141778), powerIntervalFromScaled (13340966367/8565824000:ℚ) (25581526851590,25695119601846)⟩,⟨powerIntervalFromScaled (14072519869023329/15625000000000000:ℚ) (8572629123290,8574616045420), powerIntervalFromScaled (296048078289367783/250000000000000000:ℚ) (12820140115928,12824940786592)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19954096850733,20019227799605), powerIntervalFromScaled (296642737/205579776:ℚ) (21757904277277,21837835744597)⟩,⟨powerIntervalFromScaled (4177466075063227/7812500000000000:ℚ) (3979962562390,3985484009482), powerIntervalFromScaled (199615981858142783/250000000000000000:ℚ) (7180411111631,7183990847512)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2141456000:ℚ) (22668016119412,22755689102810), powerIntervalFromScaled (3150337181/2055797760:ℚ) (24717156009184,24822885570646)⟩,⟨powerIntervalFromScaled (25190862014874783/31250000000000000:ℚ) (7281800318313,7285276887971), powerIntervalFromScaled (274242227509367783/250000000000000000:ℚ) (11456841145991,11459189558036)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2936033334349,2952974908576), powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680)⟩ ![
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (25581526851590,25695119601846), powerIntervalFromScaled (81529011887/51394944000:ℚ) (26596872846436,26719879475314)⟩,⟨powerIntervalFromScaled (6606345698377613/6250000000000000:ℚ) (10848933396728,10850265670484), powerIntervalFromScaled (1213204404450197619/1000000000000000000:ℚ) (13284328361674,13290015195997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21757904277277,21837835744597), powerIntervalFromScaled (296642737/201548800:ℚ) (22690780042032,22778648916008)⟩,⟨powerIntervalFromScaled (1054145397357997/1562500000000000:ℚ) (5603483286171,5608369125833), powerIntervalFromScaled (819081348519597619/1000000000000000000:ℚ) (7454929887664,7458225403536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2055797760:ℚ) (24717156009184,24822885570646), powerIntervalFromScaled (3150337181/2015488000:ℚ) (25776910456156,25892300047905)⟩,⟨powerIntervalFromScaled (6066113921873863/6250000000000000:ℚ) (9570020701282,9570653621835), powerIntervalFromScaled (1130446461709297619/1000000000000000000:ℚ) (11974296241886,11977548079045)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3294395349507,3311613771680), powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199)⟩ ![
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (26596872846436,26719879475314), powerIntervalFromScaled (20753056393/12848736000:ℚ) (27633119803771,27765924379296)⟩,⟨powerIntervalFromScaled (1115650355251050969/1000000000000000000:ℚ) (11744695833679,11747542556304), powerIntervalFromScaled (1277396768761045117/1000000000000000000:ℚ) (14329928895061,14337700320956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (22690780042032,22778648916008), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23644369688309,23740540799988)⟩,⟨powerIntervalFromScaled (725041074810650969/1000000000000000000:ℚ) (6230112912869,6234550557170), powerIntervalFromScaled (874858410830245117/1000000000000000000:ℚ) (8213909769892,8216342019521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/2015488000:ℚ) (25776910456156,25892300047905), powerIntervalFromScaled (40954383353/25697472000:ℚ) (26860196040806,26985674521760)⟩,⟨powerIntervalFromScaled (1033654116223050969/1000000000000000000:ℚ) (10498425643966,10499195226808), powerIntervalFromScaled (1199371783007445117/1000000000000000000:ℚ) (13062351064682,13067611021629)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3674721555929,3692033532199), powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398)⟩ ![
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (27633119803771,27765924379296), powerIntervalFromScaled (28165146419/17131648000:ℚ) (28690312993423,28833304261767)⟩,⟨powerIntervalFromScaled (586952057016884469/500000000000000000:ℚ) (12656802336765,12661297175265), powerIntervalFromScaled (1341245751036142599/1000000000000000000:ℚ) (15394707389322,15404720096475)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23644369688309,23740540799988), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24618721541933,24723564676745)⟩,⟨powerIntervalFromScaled (387514551243784469/500000000000000000:ℚ) (6872417342626,6876297141985), powerIntervalFromScaled (930271792533942599/1000000000000000000:ℚ) (8990900247770,8992339482126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40954383353/25697472000:ℚ) (26860196040806,26985674521760), powerIntervalFromScaled (166967870593/102789888000:ℚ) (27967067661664,28103069555377)⟩,⟨powerIntervalFromScaled (548305868868634469/500000000000000000:ℚ) (11451359892591,11453698921008), powerIntervalFromScaled (1268222280397142599/1000000000000000000:ℚ) (14178944849929,14186407939557)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4077158959393,4094368721398), powerIntervalFromScaled (43/64:ℚ) (4286713570445,4303795042731)⟩ ![
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (28690312993423,28833304261767), powerIntervalFromScaled (170474092199/102789888000:ℚ) (29226778378408,29375010217285)⟩,⟨powerIntervalFromScaled (1256006636168567861/1000000000000000000:ℚ) (13978707593693,13985765512692), powerIntervalFromScaled (1350033883036710783/1000000000000000000:ℚ) (15543161107768,15553495315329)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24618721541933,24723564676745), powerIntervalFromScaled (31740772859/20557977600:ℚ) (25113698175744,25223017519854)⟩,⟨powerIntervalFromScaled (848847491019567861/1000000000000000000:ℚ) (7857036282184,7859888198478), powerIntervalFromScaled (934834613293610783/1000000000000000000:ℚ) (9055875374732,9057226870835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166967870593/102789888000:ℚ) (27967067661664,28103069555377), powerIntervalFromScaled (337086078367/205579776000:ℚ) (28529365138613,28670793432295)⟩,⟨powerIntervalFromScaled (1183682102992667861/1000000000000000000:ℚ) (12812024145697,12816809545577), powerIntervalFromScaled (1279612204537710783/1000000000000000000:ℚ) (14366464713584,14374311114077)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4286713570445,4303795042731), powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640)⟩ ![
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (29226778378408,29375010217285), powerIntervalFromScaled (42989326471/25697472000:ℚ) (29768496978874,29922068300148)⟩,⟨powerIntervalFromScaled (32135328413750721/25000000000000000:ℚ) (14462271349997,14470315019307), powerIntervalFromScaled (276221685477857559/200000000000000000:ℚ) (16071721999041,16083218136809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31740772859/20557977600:ℚ) (25113698175744,25223017519854), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25613883117626,25727772942305)⟩,⟨powerIntervalFromScaled (21852627907090721/25000000000000000:ℚ) (8203503202639,8205948024803), powerIntervalFromScaled (192335778320997559/200000000000000000:ℚ) (9441161050612,9441978054505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (337086078367/205579776000:ℚ) (28529365138613,28670793432295), powerIntervalFromScaled (28353034629/17131648000:ℚ) (29097579295840,29244544706880)⟩,⟨powerIntervalFromScaled (30391795314263221/25000000000000000:ℚ) (13324049214350,13329813028042), powerIntervalFromScaled (262671213612497559/200000000000000000:ℚ) (14926607616195,14935620834318)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4501848299558,4518748071640), powerIntervalFromScaled (45/64:ℚ) (4722579849909,4739243077124)⟩ ![
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (29768496978874,29922068300148), powerIntervalFromScaled (57813506523/34263296000:ℚ) (30315474258688,30474484541255)⟩,⟨powerIntervalFromScaled (328679998830800911/250000000000000000:ℚ) (14949392164090,14958453524150), powerIntervalFromScaled (706044761616321949/500000000000000000:ℚ) (16604281429778,16616974843993)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25613883117626,25727772942305), powerIntervalFromScaled (32334058333/20557977600:ℚ) (26119282184868,26237837360525)⟩,⟨powerIntervalFromScaled (224814652299600911/250000000000000000:ℚ) (8553267589228,8555279132071), powerIntervalFromScaled (494212402579821949/500000000000000000:ℚ) (9830114088675,9830367544768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28353034629/17131648000:ℚ) (29097579295840,29244544706880), powerIntervalFromScaled (343386752729/205579776000:ℚ) (29671716741833,29824330672634)⟩,⟨powerIntervalFromScaled (311907056754950911/250000000000000000:ℚ) (13841896916927,13848680492910), powerIntervalFromScaled (673537068185271949/500000000000000000:ℚ) (15493112695296,15503338274669)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4722579849909,4739243077124), powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746)⟩ ![
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (30315474258688,30474484541255), powerIntervalFromScaled (87461866627/51394944000:ℚ) (30867715640393,31032264926414)⟩,⟨powerIntervalFromScaled (671963035555224663/500000000000000000:ℚ) (15439936503488,15450046933506), powerIntervalFromScaled (1442975885547011979/1000000000000000000:ℚ) (17140701481856,17154626935617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (26119282184868,26237837360525), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26629901147546,26753217139460)⟩,⟨powerIntervalFromScaled (462153431864224663/500000000000000000:ℚ) (8906185443495,8907738010771), powerIntervalFromScaled (1015071106851611979/1000000000000000000:ℚ) (10222248874084,10222587508465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343386752729/205579776000:ℚ) (29671716741833,29824330672634), powerIntervalFromScaled (34653708991/20557977600:ℚ) (30251784031445,30410158564534)⟩,⟨powerIntervalFromScaled (639775159712474663/500000000000000000:ℚ) (14365443732897,14373288036343), powerIntervalFromScaled (1380765249359011979/1000000000000000000:ℚ) (16065853952983,16077337045339)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4948924597559,4965295025746), powerIntervalFromScaled (47/64:ℚ) (5180898604923,5196918594158)⟩ ![
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (30867715640393,31032264926414), powerIntervalFromScaled (176406946939/102789888000:ℚ) (31425226505880,31595415397061)⟩,⟨powerIntervalFromScaled (686515125547348249/500000000000000000:ℚ) (15933774009738,15944964330290), powerIntervalFromScaled (1473766261763969129/1000000000000000000:ℚ) (17680847368711,17696039044182)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26629901147546,26753217139460), powerIntervalFromScaled (10975781269/6852659200:ℚ) (27145745729340,27273918593450)⟩,⟨powerIntervalFromScaled (474624400904998249/500000000000000000:ℚ) (9262117229037,9263185612212), powerIntervalFromScaled (1041616581402869129/1000000000000000000:ℚ) (10617479856076,10618438611792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34653708991/20557977600:ℚ) (30251784031445,30410158564534), powerIntervalFromScaled (116562475697/68526592000:ℚ) (30837787666823,31002035560040)⟩,⟨powerIntervalFromScaled (655718545099948249/500000000000000000:ℚ) (14894569696478,14903515309896), powerIntervalFromScaled (1414428278061869129/1000000000000000000:ℚ) (16644708852210,16657494217726)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5180898604923,5196918594158), powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836)⟩ ![
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (31425226505880,31595415397061), powerIntervalFromScaled (3706045013/2141456000:ℚ) (31988012197030,32163941850965)⟩,⟨powerIntervalFromScaled (350507862440826279/250000000000000000:ℚ) (16430777340690,16443077816389), powerIntervalFromScaled (1504459430317938213/1000000000000000000:ℚ) (18224587283822,18241078784533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (27145745729340,27273918593450), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27666821608319,27799947987092)⟩,⟨powerIntervalFromScaled (243520843027326279/250000000000000000:ℚ) (9620927586076,9621487062851), powerIntervalFromScaled (1068060043930638213/1000000000000000000:ℚ) (11015922322584,11017528720036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116562475697/68526592000:ℚ) (30837787666823,31002035560040), powerIntervalFromScaled (22052360267/12848736000:ℚ) (31429734098301,31599968780066)⟩,⟨powerIntervalFromScaled (335821891464401279/250000000000000000:ℚ) (15429158187857,15439245311863), powerIntervalFromScaled (1448062123228038213/1000000000000000000:ℚ) (17229558119744,17243690127500)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5418517633402,5434128180836), powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109)⟩ ![
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (31988012197030,32163941850965), powerIntervalFromScaled (179373374309/102789888000:ℚ) (32556078016341,32737850142906)⟩,⟨powerIntervalFromScaled (1430928607728535179/1000000000000000000:ℚ) (16930822024607,16944262366842), powerIntervalFromScaled (767527099644744931/500000000000000000:ℚ) (18771792260336,18789616613560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27666821608319,27799947987092), powerIntervalFromScaled (33520629281/20557977600:ℚ) (28193134417715,28331311536070)⟩,⟨powerIntervalFromScaled (998809548857435179/1000000000000000000:ℚ) (9982485073017,9982511405635), powerIntervalFromScaled (547200169302944931/500000000000000000:ℚ) (11417441884721,11419722935377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12848736000:ℚ) (31429734098301,31599968780066), powerIntervalFromScaled (355988101453/205579776000:ℚ) (32027629725273,32203965289929)⟩,⟨powerIntervalFromScaled (1375100797855635179/1000000000000000000:ℚ) (15969095741957,15980364196155), powerIntervalFromScaled (740832856995894931/500000000000000000:ℚ) (17820285565239,17835808193790)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5661797155257,5676937917109), powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531)⟩ ![
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (32556078016341,32737850142906), powerIntervalFromScaled (90428293997/51394944000:ℚ) (33129429227550,33317146085349)⟩,⟨powerIntervalFromScaled (1459720690620606661/1000000000000000000:ℚ) (17433786325019,17448395694752), powerIntervalFromScaled (1565549405133723367/1000000000000000000:ℚ) (19322336040797,19341525699995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (28193134417715,28331311536070), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28724689746668,28868015407970)⟩,⟨powerIntervalFromScaled (1023426330758006661/1000000000000000000:ℚ) (10346131365165,10346661931801), powerIntervalFromScaled (1120636337395823367/1000000000000000000:ℚ) (11821907715122,11824889923231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355988101453/205579776000:ℚ) (32027629725273,32203965289929), powerIntervalFromScaled (59856406439/34263296000:ℚ) (32631480897050,32814032100273)⟩,⟨powerIntervalFromScaled (1406875861513806661/1000000000000000000:ℚ) (16514271872902,16526761096859), powerIntervalFromScaled (1515238006626123367/1000000000000000000:ℚ) (18416777914749,18433734752801)⟩⟩])

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5910752364773,5925361677531), powerIntervalFromScaled (101/128:ℚ) (6037363027211,6051683084800)⟩ ![
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (33129429227550,33317146085349), powerIntervalFromScaled (363196389673/205579776000:ℚ) (33418088489581,33608816230494)⟩,⟨powerIntervalFromScaled (939256670603243/625000000000000:ℚ) (18195245471201,18211666197300), powerIntervalFromScaled (1566641989626313563/1000000000000000000:ℚ) (19342155132766,19361394387803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28724689746668,28868015407970), powerIntervalFromScaled (67931186773/41115955200:ℚ) (28992435090710,29138371879432)⟩,⟨powerIntervalFromScaled (331980226524059/312500000000000:ℚ) (10929287851273,10930751551686), powerIntervalFromScaled (1119597554520113563/1000000000000000000:ℚ) (11805808012526,11808761907126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59856406439/34263296000:ℚ) (32631480897050,32814032100273), powerIntervalFromScaled (721427214449/411159552000:ℚ) (32935641782908,33121344044224)⟩,⟨powerIntervalFromScaled (908134899946993/625000000000000:ℚ) (17316240583664,17330574758421), powerIntervalFromScaled (1517894770999313563/1000000000000000000:ℚ) (18464249007281,18481321251514)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6037363027211,6051683084800), powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650)⟩ ![
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (33418088489581,33608816230494), powerIntervalFromScaled (3575290229/2015488000:ℚ) (33708071056226,33901835449092)⟩,⟨powerIntervalFromScaled (30345452285027183/20000000000000000:ℚ) (18453128803594,18470173997131), powerIntervalFromScaled (1581666153693642741/1000000000000000000:ℚ) (19615345310705,19635271317012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67931186773/41115955200:ℚ) (28992435090710,29138371879432), powerIntervalFromScaled (6822782951/4111595520:ℚ) (29261493140961,29410065723076)⟩,⟨powerIntervalFromScaled (21494145487285183/20000000000000000:ℚ) (11116816008656,11118589885520), powerIntervalFromScaled (1132489181092042741/1000000000000000000:ℚ) (12006105794726,12009414284812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (721427214449/411159552000:ℚ) (32935641782908,33121344044224), powerIntervalFromScaled (72457755163/41115955200:ℚ) (33241293913685,33430176167971)⟩,⟨powerIntervalFromScaled (29380558871681183/20000000000000000:ℚ) (17597376422218,17612370775483), powerIntervalFromScaled (1534500225581542741/1000000000000000000:ℚ) (18761838226380,18779638116752)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6165398188780,6179413089650), powerIntervalFromScaled (103/128:ℚ) (6294859675173,6308553358439)⟩ ![
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (33708071056226,33901835449092), powerIntervalFromScaled (366162817043/205579776000:ℚ) (33999377574814,34196204456089)⟩,⟨powerIntervalFromScaled (1531707851944792409/1000000000000000000:ℚ) (18711689364851,18729366131737), powerIntervalFromScaled (79833232862918409/50000000000000000:ℚ) (19889286824444,19909907243020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (29261493140961,29410065723076), powerIntervalFromScaled (22841490749/13705318400:ℚ) (29531864583986,29683097696675)⟩,⟨powerIntervalFromScaled (1087050060418292409/1000000000000000000:ℚ) (11304936051262,11307025881590), powerIntervalFromScaled (57267699065848409/50000000000000000:ℚ) (12207056773973,12210726085572)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72457755163/41115955200:ℚ) (33241293913685,33430176167971), powerIntervalFromScaled (242575962937/137053184000:ℚ) (33548438069322,33740529332865)⟩,⟨powerIntervalFromScaled (1485030137690692409/1000000000000000000:ℚ) (17879779293093,17895443630906), powerIntervalFromScaled (77554857246798409/50000000000000000:ℚ) (19060789081199,19079327127145)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6294859675173,6308553358439), powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212)⟩ ![
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (33999377574814,34196204456089), powerIntervalFromScaled (45955753841/25697472000:ℚ) (34292008690361,34491923963903)⟩,⟨powerIntervalFromScaled (386529066119731493/250000000000000000:ℚ) (18970912809595,18989228187442), powerIntervalFromScaled (1611637365680715963/1000000000000000000:ℚ) (20163964890361,20185287312005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (29531864583986,29683097696675), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29803550103728,29957468555138)⟩,⟨powerIntervalFromScaled (274841241349031493/250000000000000000:ℚ) (11493633255504,11496044756157), powerIntervalFromScaled (1158191824804215963/1000000000000000000:ℚ) (12408645844207,12412682141295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (242575962937/137053184000:ℚ) (33548438069322,33740529332865), powerIntervalFromScaled (91359778249/51394944000:ℚ) (33857075026785,34052404397006)⟩,⟨powerIntervalFromScaled (375255578482431493/250000000000000000:ℚ) (18163436345295,18179780426191), powerIntervalFromScaled (1567685408991015963/1000000000000000000:ℚ) (19361088445658,19380375108593)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6425749296573,6439105543212), powerIntervalFromScaled (105/128:ℚ) (6558068847938,6571071281957)⟩ ![
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (34292008690361,34491923963903), powerIntervalFromScaled (123043081471/68526592000:ℚ) (34585965045590,34788994682447)⟩,⟨powerIntervalFromScaled (1560497731641091067/1000000000000000000:ℚ) (19230784936453,19249745894757), powerIntervalFromScaled (1626584145819459363/1000000000000000000:ℚ) (20439364868444,20461396813920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29803550103728,29957468555138), powerIntervalFromScaled (69117757721/41115955200:ℚ) (30076550381530,30233179050537)⟩,⟨powerIntervalFromScaled (1111651872977791067/1000000000000000000:ℚ) (11682893082054,11685631909889), powerIntervalFromScaled (1171002582628459363/1000000000000000000:ℚ) (12610858081371,12615267466014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (91359778249/51394944000:ℚ) (33857075026785,34052404397006), powerIntervalFromScaled (734028563173/411159552000:ℚ) (34167205560084,34365802215268)⟩,⟨powerIntervalFromScaled (1517004365283491067/1000000000000000000:ℚ) (18448334879393,18465368414487), powerIntervalFromScaled (1584264899101559363/1000000000000000000:ℚ) (19662723343937,19682769037314)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6558068847938,6571071281957), powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860)⟩ ![
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (34585965045590,34788994682447), powerIntervalFromScaled (185306229049/102789888000:ℚ) (34881247280943,35087417319144)⟩,⟨powerIntervalFromScaled (78742606727287833/50000000000000000:ℚ) (19491291685022,19510905125354), powerIntervalFromScaled (820752433000639839/500000000000000000:ℚ) (20715472259284,20738221179486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (30076550381530,30233179050537), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30350866096154,30510229932129)⟩,⟨powerIntervalFromScaled (56195533406987833/50000000000000000:ℚ) (11872701171009,11875772923034), powerIntervalFromScaled (591893063649889839/500000000000000000:ℚ) (12813678738733,12818467251219)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734028563173/411159552000:ℚ) (34167205560084,34365802215268), powerIntervalFromScaled (122863150059/68526592000:ℚ) (34478830440299,34680723639324)⟩,⟨powerIntervalFromScaled (76648809299757833/50000000000000000:ℚ) (18734462343730,18752194996792), powerIntervalFromScaled (800417749009639839/500000000000000000:ℚ) (19965680946768,19986496036139)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6691820109273,6704452198860), powerIntervalFromScaled (107/128:ℚ) (6827004845893,6839249904553)⟩ ![
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (34881247280943,35087417319144), powerIntervalFromScaled (372095671783/205579776000:ℚ) (35177856034603,35387192578953)⟩,⟨powerIntervalFromScaled (1589179355607762743/1000000000000000000:ℚ) (19752419132925,19772691889114), powerIntervalFromScaled (1656399395992693063/1000000000000000000:ℚ) (20992272701211,21015745977331)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30350866096154,30510229932129), powerIntervalFromScaled (13942208639/8223191040:ℚ) (30626497923805,30788621946378)⟩,⟨powerIntervalFromScaled (1136141237128862743/1000000000000000000:ℚ) (12063043337263,12066453550795), powerIntervalFromScaled (1196542332735193063/1000000000000000000:ℚ) (13017093242397,13022266861379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122863150059/68526592000:ℚ) (34478830440299,34680723639324), powerIntervalFromScaled (148065847507/82231910400:ℚ) (34791950435603,34997169517675)⟩,⟨powerIntervalFromScaled (1548937671543362743/1000000000000000000:ℚ) (19021806330776,19040247718313), powerIntervalFromScaled (1617397089864893063/1000000000000000000:ℚ) (20269948567882,20291543370960)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6827004845893,6839249904553), powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348)⟩ ![
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (35177856034603,35387192578953), powerIntervalFromScaled (31131573789/17131648000:ℚ) (35475791942511,35688321164377)⟩,⟨powerIntervalFromScaled (400869819629533097/250000000000000000:ℚ) (20014153492993,20035092331313), powerIntervalFromScaled (1671267606971192283/1000000000000000000:ℚ) (21269751967484,21293956911178)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (30626497923805,30788621946378), powerIntervalFromScaled (17501921483/10278988800:ℚ) (30903446538148,31068355836978)⟩,⟨powerIntervalFromScaled (287085866859583097/250000000000000000:ℚ) (12253905566079,12257659718895), powerIntervalFromScaled (1209271074231292283/1000000000000000000:ℚ) (13221087187000,13226651829635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148065847507/82231910400:ℚ) (34791950435603,34997169517675), powerIntervalFromScaled (185869893679/102789888000:ℚ) (35106566311287,35315140695672)⟩,⟨powerIntervalFromScaled (391222179654533097/250000000000000000:ℚ) (19310354573634,19329514264972), powerIntervalFromScaled (1633949560100692283/1000000000000000000:ℚ) (20575513660574,20597898447296)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6963624808685,6975465996348), powerIntervalFromScaled (109/128:ℚ) (7101681734355,7113102058476)⟩ ![
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (35475791942511,35688321164377), powerIntervalFromScaled (375062099153/205579776000:ℚ) (35775055638378,35990803775493)⟩,⟨powerIntervalFromScaled (404437947054704989/250000000000000000:ℚ) (20276481110507,20298092729868), powerIntervalFromScaled (337221874299740247/200000000000000000:ℚ) (21547895963604,21572839817162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (30903446538148,31068355836978), powerIntervalFromScaled (23434776223/13705318400:ℚ) (31181712610331,31349432344876)⟩,⟨powerIntervalFromScaled (290129311945629989/250000000000000000:ℚ) (12445274008799,12449377519305), powerIntervalFromScaled (244394445687400247/200000000000000000:ℚ) (13425646331562,13431607853658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185869893679/102789888000:ℚ) (35106566311287,35315140695672), powerIntervalFromScaled (248876637299/137053184000:ℚ) (35422678829780,35634638015541)⟩,⟨powerIntervalFromScaled (395207306274104989/250000000000000000:ℚ) (19600094942641,19619982460011), powerIntervalFromScaled (330098559100700247/200000000000000000:ℚ) (20882363814384,20905548806974)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7101681734355,7113102058476), powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312)⟩ ![
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (35775055638378,35990803775493), powerIntervalFromScaled (188272656419/102789888000:ℚ) (36075647753707,36294641109958)⟩,⟨powerIntervalFromScaled (203999596359817259/125000000000000000:ℚ) (20539388460542,20561679492674), powerIntervalFromScaled (340184912698864201/200000000000000000:ℚ) (21826690724684,21852380661200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (31181712610331,31349432344876), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31461296809004,31631852208292)⟩,⟨powerIntervalFromScaled (146582808509229759/125000000000000000:ℚ) (12637134978761,12641593206150), powerIntervalFromScaled (246929134665544201/200000000000000000:ℚ) (13630756595509,13637120791673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (248876637299/137053184000:ℚ) (35422678829780,35634638015541), powerIntervalFromScaled (22052360267/12092928000:ℚ) (35740288750673,35955662316412)⟩,⟨powerIntervalFromScaled (199594886252342259/125000000000000000:ℚ) (19891015442109,19911640260727), powerIntervalFromScaled (333405336827944201/200000000000000000:ℚ) (21190486751919,21214482124954)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7241177345675,7252159662312), powerIntervalFromScaled (111/128:ℚ) (7382113351720,7392640366591)⟩ ![
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (36075647753707,36294641109958), powerIntervalFromScaled (126009508841/68526592000:ℚ) (36377568917806,36599833863038)⟩,⟨powerIntervalFromScaled (1646214113870599521/1000000000000000000:ℚ) (20802862145410,20825839155057), powerIntervalFromScaled (68628522328375037/40000000000000000:ℚ) (22106122412932,22132565536471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31461296809004,31631852208292), powerIntervalFromScaled (70897614143/41115955200:ℚ) (31742199800339,31915616162739)⟩,⟨powerIntervalFromScaled (1184779019400299521/1000000000000000000:ℚ) (12829474947356,12834293191772), powerIntervalFromScaled (49891651527179037/40000000000000000:ℚ) (13836404054837,13843176658623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22052360267/12092928000:ℚ) (35740288750673,35955662316412), powerIntervalFromScaled (752930586259/411159552000:ℚ) (36059396830743,36278214434337)⟩,⟨powerIntervalFromScaled (1612678213567199521/1000000000000000000:ℚ) (20183104207188,20204475755343), powerIntervalFromScaled (67342044613571037/40000000000000000:ℚ) (21499870325749,21524686206229)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7382113351720,7392640366591), powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633)⟩ ![
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (36377568917806,36599833863038), powerIntervalFromScaled (23719483763/12848736000:ℚ) (36680819757806,36906382727618)⟩,⟨powerIntervalFromScaled (1660403705748844223/1000000000000000000:ℚ) (21066888892146,21090558377252), powerIntervalFromScaled (43261868305042183/25000000000000000:ℚ) (22386177315182,22413380660958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (31742199800339,31915616162739), powerIntervalFromScaled (296642737/171316480:ℚ) (32024422248049,32200724941049)⟩,⟨powerIntervalFromScaled (1196866794002144223/1000000000000000000:ℚ) (13022280540225,13027464042932), powerIntervalFromScaled (31497723838619683/25000000000000000:ℚ) (14042574938432,14049761622494)⟩⟩,
    ⟨⟨powerIntervalFromScaled (752930586259/411159552000:ℚ) (36059396830743,36278214434337), powerIntervalFromScaled (3150337181/1713164800:ℚ) (36380003823974,36602295202319)⟩,⟨powerIntervalFromScaled (1628586497042544223/1000000000000000000:ℚ) (20476349500804,20498477159944), powerIntervalFromScaled (42501649491794683/25000000000000000:ℚ) (21810502515447,21836148982858)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7524491448102,7534545717633), powerIntervalFromScaled (113/128:ℚ) (7668313317192,7677877249541)⟩ ![
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (36680819757806,36906382727618), powerIntervalFromScaled (380994953893/205579776000:ℚ) (36985400898677,37214288394221)⟩,⟨powerIntervalFromScaled (1674565436227110971/1000000000000000000:ℚ) (21331455550120,21355823942021), powerIntervalFromScaled (872604731655542781/500000000000000000:ℚ) (22666841840520,22694812375062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (32024422248049,32200724941049), powerIntervalFromScaled (71490899617/41115955200:ℚ) (32307964813408,32487179273390)⟩,⟨powerIntervalFromScaled (1208925685251410971/1000000000000000000:ℚ) (13215538533628,13221092477174), powerIntervalFromScaled (636249275613992781/500000000000000000:ℚ) (14249255624513,14256862000753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1713164800:ℚ) (36380003823974,36602295202319), powerIntervalFromScaled (759231260621/411159552000:ℚ) (36702110481578,36927905450335)⟩,⟨powerIntervalFromScaled (1644483842843910971/1000000000000000000:ℚ) (20770739710755,20793632815574), powerIntervalFromScaled (858285584461242781/500000000000000000:ℚ) (22122371424697,22148858511087)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7668313317192,7677877249541), powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416)⟩ ![
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (36985400898677,37214288394221), powerIntervalFromScaled (63746361263/34263296000:ℚ) (37291312963240,37523551551027)⟩,⟨powerIntervalFromScaled (52771849879893503/31250000000000000:ℚ) (21596549088681,21621622752294), powerIntervalFromScaled (219989641329534419/125000000000000000:ℚ) (22948102517984,22976847139311)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (32307964813408,32487179273390), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32592828155269,32774979887288)⟩,⟨powerIntervalFromScaled (19077431056713939/15625000000000000:ℚ) (13409235850913,13415165359303), powerIntervalFromScaled (160632495532796919/125000000000000000:ℚ) (14456432637217,14464464256948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (759231260621/411159552000:ℚ) (36702110481578,36927905450335), powerIntervalFromScaled (381190798901/205579776000:ℚ) (37025717552018,37255046005356)⟩,⟨powerIntervalFromScaled (6485820915807391/3906250000000000:ℚ) (21066263346846,21089931185372), powerIntervalFromScaled (216633322008646919/125000000000000000:ℚ) (22435465278527,22462802968569)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7813580628345,7822636484416), powerIntervalFromScaled (115/128:ℚ) (7960295038112,7968824932549)⟩ ![
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (37291312963240,37523551551027), powerIntervalFromScaled (383961381263/205579776000:ℚ) (37598556572191,37834172883891)⟩,⟨powerIntervalFromScaled (1702804877505381819/1000000000000000000:ℚ) (21862156594895,21887941828909), powerIntervalFromScaled (354919522902252539/200000000000000000:ℚ) (23229945994324,23259471532120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32592828155269,32774979887288), powerIntervalFromScaled (24028061697/13705318400:ℚ) (32879012930084,33064127507647)⟩,⟨powerIntervalFromScaled (1232956396708281819/1000000000000000000:ℚ) (13603359559144,13609669698009), powerIntervalFromScaled (259518615377372539/200000000000000000:ℚ) (14664092643300,14672554997395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381190798901/205579776000:ℚ) (37025717552018,37255046005356), powerIntervalFromScaled (255177311661/137053184000:ℚ) (37350825781029,37583717691376)⟩,⟨powerIntervalFromScaled (1676245336383181819/1000000000000000000:ℚ) (21362909038173,21387360851855), powerIntervalFromScaled (349910419051952539/200000000000000000:ℚ) (22749772420613,22777970651682)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7960295038112,7968824932549), powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615)⟩ ![
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (37598556572191,37834172883891), powerIntervalFromScaled (96361148737/51394944000:ℚ) (37907132344108,38146153076354)⟩,⟨powerIntervalFromScaled (343376474667799813/200000000000000000:ℚ) (22128265271362,22154768308428), powerIntervalFromScaled (55914087390079621/31250000000000000:ℚ) (23512359031829,23542672247613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (32879012930084,33064127507647), powerIntervalFromScaled (18095206957/10278988800:ℚ) (33166519791924,33354622856771)⟩,⟨powerIntervalFromScaled (248985601825659813/200000000000000000:ℚ) (13797896865843,13804592642614), powerIntervalFromScaled (20470277726941373/15625000000000000:ℚ) (14872222448962,14881120968015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (255177311661/137053184000:ℚ) (37350825781029,37583717691376), powerIntervalFromScaled (192170568041/102789888000:ℚ) (37677435911638,37913921329430)⟩,⟨powerIntervalFromScaled (338421858844559813/200000000000000000:ℚ) (21660665530469,21685910514269), powerIntervalFromScaled (55188363180942121/31250000000000000:ℚ) (23065281310684,23094349972927)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8108458190447,8116444092615), powerIntervalFromScaled (117/128:ℚ) (8258071716916,8265495451868)⟩ ![
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (37907132344108,38146153076354), powerIntervalFromScaled (128975936211/68526592000:ℚ) (38217040895470,38459492809668)⟩,⟨powerIntervalFromScaled (432732894449774377/250000000000000000:ℚ) (22394862434059,22422089440983), powerIntervalFromScaled (1803876559288282257/1000000000000000000:ℚ) (23795328506238,23826436093543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (33166519791924,33354622856771), powerIntervalFromScaled (14535494113/8223191040:ℚ) (33455349392492,33646466654380)⟩,⟨powerIntervalFromScaled (314217580645174377/250000000000000000:ℚ) (13992835115842,13999921479920), powerIntervalFromScaled (1322573943759482257/1000000000000000000:ℚ) (15080808996784,15090149051271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192170568041/102789888000:ℚ) (37677435911638,37913921329430), powerIntervalFromScaled (154366521869/82231910400:ℚ) (38005548684189,38245657737620)⟩,⟨powerIntervalFromScaled (426990483638024377/250000000000000000:ℚ) (21959521683536,21985568986016), powerIntervalFromScaled (1782493052083482257/1000000000000000000:ℚ) (23381980522016,23411929458425)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8258071716916,8265495451868), powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319)⟩ ![
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (38217040895470,38459492809668), powerIntervalFromScaled (194205511159/102789888000:ℚ) (38528282840674,38774192762805)⟩,⟨powerIntervalFromScaled (1744952386085292689/1000000000000000000:ℚ) (22661935510290,22689892588223), powerIntervalFromScaled (454618696708899899/250000000000000000:ℚ) (24078841404681,24110749989226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (33455349392492,33646466654380), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33745502381147,33939659617634)⟩,⟨powerIntervalFromScaled (1268783235787492689/1000000000000000000:ℚ) (14188161788251,14195643631186), powerIntervalFromScaled (333755368079624899/250000000000000000:ℚ) (15289839362768,15299626263205)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154366521869/82231910400:ℚ) (38005548684189,38245657737620), powerIntervalFromScaled (129163824421/68526592000:ℚ) (38335164836358,38578927731135)⟩,⟨powerIntervalFromScaled (1723803164957192689/1000000000000000000:ℚ) (22259466468787,22286325192201), powerIntervalFromScaled (449737070917149899/250000000000000000:ℚ) (23699858738986,23730697745473)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8409137236893,8415980486319), powerIntervalFromScaled (119/128:ℚ) (8561656357754,8567900660919)⟩ ![
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (38528282840674,38774192762805), powerIntervalFromScaled (22934955059/12092928000:ℚ) (38840858792045,39090253612476)⟩,⟨powerIntervalFromScaled (1758944694436225289/1000000000000000000:ℚ) (22929472036677,22958165221307), powerIntervalFromScaled (1833045364180413283/1000000000000000000:ℚ) (24362884823702,24395600963569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33745502381147,33939659617634), powerIntervalFromScaled (73270756039/41115955200:ℚ) (34036979404921,34234202461152)⟩,⟨powerIntervalFromScaled (1280666648483525289/1000000000000000000:ℚ) (14383864493542,14391746649204), powerIntervalFromScaled (1347440249048013283/1000000000000000000:ℚ) (15499300753487,15509539750594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129163824421/68526592000:ℚ) (38335164836358,38578927731135), powerIntervalFromScaled (778133283707/411159552000:ℚ) (38666285103176,38913732122275)⟩,⟨powerIntervalFromScaled (1739632894004625289/1000000000000000000:ℚ) (22560488966834,22588168167217), powerIntervalFromScaled (1815393215160313283/1000000000000000000:ℚ) (24018904754729,24050643580198)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8561656357754,8567900660919), powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734)⟩ ![
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (38840858792045,39090253612476), powerIntervalFromScaled (16307393737/8565824000:ℚ) (39154769359855,39407676033151)⟩,⟨powerIntervalFromScaled (886454200055413277/500000000000000000:ℚ) (23197459657204,23226894918948), powerIntervalFromScaled (923794088753769587/500000000000000000:ℚ) (24647445967347,24680976153155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (34036979404921,34234202461152), powerIntervalFromScaled (9195924847/5139494400:ℚ) (34329781108533,34530095897028)⟩,⟨powerIntervalFromScaled (646260230699213277/500000000000000000:ℚ) (14579930970725,14588218215483), powerIntervalFromScaled (679915081947619587/500000000000000000:ℚ) (15709180503328,15719876788190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (778133283707/411159552000:ℚ) (38666285103176,38913732122275), powerIntervalFromScaled (97660452611/51394944000:ℚ) (38998910217052,39250071720473)⟩,⟨powerIntervalFromScaled (877725515611963277/500000000000000000:ℚ) (22862578365174,22891087052437), powerIntervalFromScaled (915913873119869587/500000000000000000:ℚ) (24339107468857,24371755815282)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8715630675069,8721257429734), powerIntervalFromScaled (121/128:ℚ) (8871061772782,8876052236118)⟩ ![
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (39154769359855,39407676033151), powerIntervalFromScaled (392860663373/205579776000:ℚ) (39470015152338,39726460697069)⟩,⟨powerIntervalFromScaled (893421700685354629/500000000000000000:ℚ) (23465886121326,23496069365522), powerIntervalFromScaled (1862103114110043939/1000000000000000000:ℚ) (24932512145272,24966862800356)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (34329781108533,34530095897028), powerIntervalFromScaled (24621347171/13705318400:ℚ) (34623908134409,34827340634853)⟩,⟨powerIntervalFromScaled (652172288119254629/500000000000000000:ℚ) (14776349084614,14785046137515), powerIntervalFromScaled (1372191107888443939/1000000000000000000:ℚ) (15919466071822,15930624776057)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97660452611/51394944000:ℚ) (38998910217052,39250071720473), powerIntervalFromScaled (261477986023/137053184000:ℚ) (39333040907787,39587947332315)⟩,⟨powerIntervalFromScaled (885628743545204629/500000000000000000:ℚ) (23165723955950,23195071093967), powerIntervalFromScaled (1848251777634643939/1000000000000000000:ℚ) (24660455885244,24694023407742)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8871061772782,8876052236118), powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877)⟩ ![
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (39470015152338,39726460697069), powerIntervalFromScaled (197171938529/102789888000:ℚ) (39786596775701,40046608274255)⟩,⟨powerIntervalFromScaled (1800749597463173587/1000000000000000000:ℚ) (23734739282143,23765676349240), powerIntervalFromScaled (938295031185323321/500000000000000000:ℚ) (25218070770945,25253248251531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (34623908134409,34827340634853), powerIntervalFromScaled (1483213685/822319104:ℚ) (34919361122703,35125937381733)⟩,⟨powerIntervalFromScaled (1316138895670273587/1000000000000000000:ℚ) (14973106823208,14982218346152), powerIntervalFromScaled (692261486559223321/500000000000000000:ℚ) (16130145041091,16141771237009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (261477986023/137053184000:ℚ) (39333040907787,39587947332315), powerIntervalFromScaled (3150337181/1644638208:ℚ) (39668677902599,39927359761563)⟩,⟨powerIntervalFromScaled (1787052173008073587/1000000000000000000:ℚ) (23469915133767,23500109640468), powerIntervalFromScaled (932332605550723321/500000000000000000:ℚ) (24982939109900,25017435416809)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9027951223397,9032286512877), powerIntervalFromScaled (123/128:ℚ) (9186300588151,9189961682435)⟩ ![
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (39786596775701,40046608274255), powerIntervalFromScaled (131942363581/68526592000:ℚ) (40104514834141,40368119432539)⟩,⟨powerIntervalFromScaled (362925377720717497/200000000000000000:ℚ) (24004007094597,24035703760350), powerIntervalFromScaled (1891048911742643707/1000000000000000000:ℚ) (25504109359871,25540119955255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (34919361122703,35125937381733), powerIntervalFromScaled (74457326987/41115955200:ℚ) (35216140711307,35425886842309)⟩,⟨powerIntervalFromScaled (265580664660757497/200000000000000000:ℚ) (15170192295145,15179722893067), powerIntervalFromScaled (1396825652719643707/1000000000000000000:ℚ) (16341205113340,16353303814118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1644638208:ℚ) (39668677902599,39927359761563), powerIntervalFromScaled (790734632431/411159552000:ℚ) (40005821926140,40268309809173)⟩,⟨powerIntervalFromScaled (360567000258677497/200000000000000000:ℚ) (23775141393590,23806192141057), powerIntervalFromScaled (1881067949406043707/1000000000000000000:ℚ) (25306546348881,25341981001838)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9186300588151,9189961682435), powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992)⟩ ![
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (40104514834141,40368119432539), powerIntervalFromScaled (99327576107/51394944000:ℚ) (40423769929858,40690994837570)⟩,⟨powerIntervalFromScaled (57139849248727161/31250000000000000:ℚ) (24273677613750,24306139589410), powerIntervalFromScaled (1905479552731799881/1000000000000000000:ℚ) (25790615527883,25827465460605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (35216140711307,35425886842309), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35514247535872,35727189718771)⟩,⟨powerIntervalFromScaled (41863680114870911/31250000000000000:ℚ) (15367593727241,15377547948287), powerIntervalFromScaled (1409099040851899881/1000000000000000000:ℚ) (16552634108464,16565210268303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (790734632431/411159552000:ℚ) (40005821926140,40268309809173), powerIntervalFromScaled (66157080801/34263296000:ℚ) (40344473700515,40610798273323)⟩,⟨powerIntervalFromScaled (14207858477806009/7812500000000000:ℚ) (24081392328706,24113308143261), powerIntervalFromScaled (1897459896307099881/1000000000000000000:ℚ) (25631266906297,25667649420314)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9346111417186,9349079156992), powerIntervalFromScaled (125/128:ℚ) (9507385249719,9509640338679)⟩ ![
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (40423769929858,40690994837570), powerIntervalFromScaled (398793518113/205579776000:ℚ) (40744362663070,41015235152827)⟩,⟨powerIntervalFromScaled (1842294361633307849/1000000000000000000:ℚ) (24543738993091,24576971925598), powerIntervalFromScaled (959940938439025983/500000000000000000:ℚ) (26077576989464,26115272415488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35514247535872,35727189718771), powerIntervalFromScaled (75050612461/41115955200:ℚ) (35813682229826,36029846710882)⟩,⟨powerIntervalFromScaled (1351342122234707849/1000000000000000000:ℚ) (15565299462114,15575681797825), powerIntervalFromScaled (710671516341775983/500000000000000000:ℚ) (16764419961719,16777478476022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66157080801/34263296000:ℚ) (40344473700515,40610798273323), powerIntervalFromScaled (797035306793/411159552000:ℚ) (40684633945303,40954825949426)⟩,⟨powerIntervalFromScaled (1834364738699007849/1000000000000000000:ℚ) (24388657628739,24421447291037), powerIntervalFromScaled (956920478268975983/500000000000000000:ℚ) (25957090182354,25994430025896)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9507385249719,9509640338679), powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714)⟩ ![
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (40744362663070,41015235152827), powerIntervalFromScaled (66712788633/34263296000:ℚ) (41066293632027,41340841039641)⟩,⟨powerIntervalFromScaled (928042174324235967/500000000000000000:ℚ) (24814179482893,24848188955067), powerIntervalFromScaled (1934255776738538089/1000000000000000000:ℚ) (26364981556134,26403528565025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (35813682229826,36029846710882), powerIntervalFromScaled (37673627599/20557977600:ℚ) (36114445424388,36333858515992)⟩,⟨powerIntervalFromScaled (681508152662035967/500000000000000000:ℚ) (15763297955887,15774112841379), powerIntervalFromScaled (1433557524373638089/1000000000000000000:ℚ) (16976550721471,16990096427004)⟩⟩,
    ⟨⟨powerIntervalFromScaled (797035306793/411159552000:ℚ) (40684633945303,40954825949426), powerIntervalFromScaled (400092821987/205579776000:ℚ) (41026303377573,41300393630154)⟩,⟨powerIntervalFromScaled (925055738435885967/500000000000000000:ℚ) (24696927077729,24730599322855), powerIntervalFromScaled (1930211035789838089/1000000000000000000:ℚ) (26284005671459,26322312266523)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9670123614204,9671646619714), powerIntervalFromScaled (127/128:ℚ) (9834328028494,9835099382546)⟩ ![
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (41066293632027,41340841039641), powerIntervalFromScaled (401759945483/205579776000:ℚ) (41389563433022,41667813157205)⟩,⟨powerIntervalFromScaled (934922520466185063/500000000000000000:ℚ) (25084987428625,25119778959359), powerIntervalFromScaled (487150286467582281/250000000000000000:ℚ) (26652817134865,26692221749967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (36114445424388,36333858515992), powerIntervalFromScaled (296642737/161239040:ℚ) (36416537748585,36639225829058)⟩,⟨powerIntervalFromScaled (687330110084235063/500000000000000000:ℚ) (15961577775963,15972829590107), powerIntervalFromScaled (361435603263907281/250000000000000000:ℚ) (17189014547018,17203052222083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (400092821987/205579776000:ℚ) (41026303377573,41300393630154), powerIntervalFromScaled (3150337181/1612390400:ℚ) (41369482711906,41647502105458)⟩,⟨powerIntervalFromScaled (932923007743485063/500000000000000000:ℚ) (25006190552274,25040754069833), powerIntervalFromScaled (486642510173907281/250000000000000000:ℚ) (26612002960396,26651285682588)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9834328028494,9835099382546), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (41389563433022,41667813157205), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41714172660409,41996152162590)⟩,⟨powerIntervalFromScaled (941788171650987231/500000000000000000:ℚ) (25356151269393,25391730313846), powerIntervalFromScaled (981458939406880057/500000000000000000:ℚ) (26941071726545,26981339905161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (36416537748585,36639225829058), powerIntervalFromScaled (296642737/160609200:ℚ) (36719959829268,36945949342661)⟩,⟨powerIntervalFromScaled (693136887429137231/500000000000000000:ℚ) (16160127598873,16171820664477), powerIntervalFromScaled (728948798410430057/500000000000000000:ℚ) (17401799706478,17416334071083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/1612390400:ℚ) (41369482711906,41647502105458), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41714172660409,41996152162590)⟩,⟨powerIntervalFromScaled (940784135595187231/500000000000000000:ℚ) (25316438019729,25351901453938), powerIntervalFromScaled (981458939406880057/500000000000000000:ℚ) (26941071726545,26981339905161)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB2T1Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB2T1Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB2T1Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB2T1Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB2T1Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB2T1Pack4Fast.wy smallRowParametersB2T1Pack4Fast.wz smallRowParametersB2T1Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((78/25:ℚ)):ℝ)≤p → p≤(((313/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(296642737/321218400:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((4958231273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3930543273129/8000000000000:ℚ)):ℝ)*|v|^p+(((70889/250000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((78/25:ℚ)):ℝ)≤p → p≤(((313/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(296642737/321218400:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5067217273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4494961273129/8000000000000:ℚ)):ℝ)*|v|^p+(((193593/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB2T0Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB2T1Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
