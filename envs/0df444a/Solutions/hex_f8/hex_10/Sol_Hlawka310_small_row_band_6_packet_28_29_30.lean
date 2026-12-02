-- Prove2me | solution 1 for Hlawka310.small_row_band_6_packet_28_29_30
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T14:35:26.438831+00:00
-- url     : https://prove2.me/submissions/bc6d29bd-a196-4386-a3c6-88245bd7f60a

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

def smallRowParametersB6T28Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(18788821/53536400:ℚ),(747574441/1606092000:ℚ)],![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(9180223273129/8000000000000:ℚ),(4781607273129/8000000000000:ℚ),(-169467/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4428524311776,4445178201051), powerIntervalFromScaled (28611583/66920500:ℚ) (1582094715442,1595594948851)⟩,⟨powerIntervalFromScaled (79104735771987231/500000000000000000:ℚ) (673762407865,676418052237), powerIntervalFromScaled (193631624618559511/200000000000000000:ℚ) (9537618527131,9538277015366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1837134703457,1851535555627), powerIntervalFromScaled (273875517/1070728000:ℚ) (518903607231,526026894620)⟩,⟨powerIntervalFromScaled (25945180361437231/500000000000000000:ℚ) (131892292330,132727446844), powerIntervalFromScaled (141758771710079511/200000000000000000:ℚ) (6043885346813,6048325123567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1837134703457,1851535555627), powerIntervalFromScaled (85843723/377904000:ℚ) (401078803644,407067509659)⟩,⟨powerIntervalFromScaled (20053940182087231/500000000000000000:ℚ) (90485043430,91108053160), powerIntervalFromScaled (141758771710079511/200000000000000000:ℚ) (6043885346813,6048325123567)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1582094715442,1595594948851), powerIntervalFromScaled (44982853/267682000:ℚ) (208534726768,212287346720)⟩,⟨powerIntervalFromScaled (108550706198292221/200000000000000000:ℚ) (4090096149681,4095432144886), powerIntervalFromScaled (207332948820815673/200000000000000000:ℚ) (10540104872172,10540914628148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273875517/1070728000:ℚ) (518903607231,526026894620), powerIntervalFromScaled (85987307/1606092000:ℚ) (17426121008,17943786211)⟩,⟨powerIntervalFromScaled (104728534083092221/200000000000000000:ℚ) (3881134143289,3886494735676), powerIntervalFromScaled (185941587736195673/200000000000000000:ℚ) (8988602174213,8989999988027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85843723/377904000:ℚ) (401078803644,407067509659), powerIntervalFromScaled (3978399/1070728000:ℚ) (53328983,56397913)⟩,⟨powerIntervalFromScaled (104378883704672221/200000000000000000:ℚ) (3862192179791,3867554203791), powerIntervalFromScaled (183562400036975673/200000000000000000:ℚ) (8820842933361,8822457049550)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB6T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (208534726768,212287346720), powerIntervalFromScaled (12240313/133841000:ℚ) (55694366802,57042590128)⟩,⟨powerIntervalFromScaled (869658035428388151/1000000000000000000:ℚ) (8152092942838,8154522222267), powerIntervalFromScaled (1093236129236230903/1000000000000000000:ℚ) (11390807634684,11392974170108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (17426121008,17943786211), powerIntervalFromScaled (477677323/3212184000:ℚ) (159942999089,163020376988)⟩,⟨powerIntervalFromScaled (859060256742388151/1000000000000000000:ℚ) (8007169289010,8009764902543), powerIntervalFromScaled (1073801773185330903/1000000000000000000:ℚ) (11096214969869,11097900774953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (53328983,56397913), powerIntervalFromScaled (1507084079/6424368000:ℚ) (430096933024,436378429485)⟩,⟨powerIntervalFromScaled (831724451492688151/1000000000000000000:ℚ) (7637178254442,7640181023432), powerIntervalFromScaled (1072002061665930903/1000000000000000000:ℚ) (11069057746064,11070699806089)⟩⟩]

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (55694366802,57042590128), powerIntervalFromScaled (167385983/1070728000:ℚ) (178265229337,181604348294)⟩,⟨powerIntervalFromScaled (210613931905848469/200000000000000000:ℚ) (10784648489140,10785838321657), powerIntervalFromScaled (13653675623484963/12500000000000000:ℚ) (11376471195256,11378614075439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (159942999089,163020376988), powerIntervalFromScaled (853453743/4282912000:ℚ) (301846826866,306755392771)⟩,⟨powerIntervalFromScaled (208110911016308469/200000000000000000:ℚ) (10597929080098,10598827965979), powerIntervalFromScaled (13523364833126213/12500000000000000:ℚ) (11218207919721,11220091427905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (430096933024,436378429485), powerIntervalFromScaled (7511550001/25697472000:ℚ) (693219832889,701798745723)⟩,⟨powerIntervalFromScaled (200210043957268469/200000000000000000:ℚ) (10015345632211,10015368060970), powerIntervalFromScaled (13185672415707463/12500000000000000:ℚ) (10811350580545,10812582408722)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (5/32:ℚ) (178069466051,181405836660)⟩ ![
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (178265229337,181604348294), powerIntervalFromScaled (80847089/428291200:ℚ) (268384705072,272896841957)⟩,⟨powerIntervalFromScaled (214014062230446097/200000000000000000:ℚ) (11039931455423,11041526706928), powerIntervalFromScaled (1089782761449194781/1000000000000000000:ℚ) (11338282580427,11340362578138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (301846826866,306755392771), powerIntervalFromScaled (1154074879/5139494400:ℚ) (391156445985,397042828071)⟩,⟨powerIntervalFromScaled (211531142508166097/200000000000000000:ℚ) (10853327293158,10854625335058), powerIntervalFromScaled (1077424601696294781/1000000000000000000:ℚ) (11150946214842,11152720476602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (693219832889,701798745723), powerIntervalFromScaled (16506313687/51394944000:ℚ) (850361212565,860074646419)⟩,⟨powerIntervalFromScaled (202270506141206097/200000000000000000:ℚ) (10166274041123,10166518886923), powerIntervalFromScaled (1038287301093994781/1000000000000000000:ℚ) (10564212953186,10565059812967)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (178069466051,181405836660), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (80847089/428291200:ℚ) (268384705072,272896841957), powerIntervalFromScaled (118424731/535364000:ℚ) (378618069512,384373469956)⟩,⟨powerIntervalFromScaled (53439784910504423/50000000000000000:ℚ) (11020726527711,11022290976677), powerIntervalFromScaled (272119565103852149/250000000000000000:ℚ) (11318461310658,11320508744231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1154074879/5139494400:ℚ) (391156445985,397042828071), powerIntervalFromScaled (1605006583/6424368000:ℚ) (493051977499,499938106392)⟩,⟨powerIntervalFromScaled (52861961728324423/50000000000000000:ℚ) (10847084617975,10848372797675), powerIntervalFromScaled (269050271581027149/250000000000000000:ℚ) (11132452672018,11134197000448)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16506313687/51394944000:ℚ) (850361212565,860074646419), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1024933299356,1035749207611)⟩,⟨powerIntervalFromScaled (50182906222229423/50000000000000000:ℚ) (10053483974149,10053562293692), powerIntervalFromScaled (257570152416527149/250000000000000000:ℚ) (10445417779657,10446082588673)⟩⟩]))) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (378618069512,384373469956), powerIntervalFromScaled (18788821/53536400:ℚ) (1030844816835,1041695499738)⟩,⟨powerIntervalFromScaled (1010887192263227943/1000000000000000000:ℚ) (10159441509374,10159676215160), powerIntervalFromScaled (544914096524512769/500000000000000000:ℚ) (11338973088997,11341054222051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (493051977499,499938106392), powerIntervalFromScaled (18788821/53536400:ℚ) (1030844816835,1041695499738)⟩,⟨powerIntervalFromScaled (1010887192263227943/1000000000000000000:ℚ) (10159441509374,10159676215160), powerIntervalFromScaled (539192401125162769/500000000000000000:ℚ) (11165466510879,11167264306386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1024933299356,1035749207611), powerIntervalFromScaled (747574441/1606092000:ℚ) (1902428468322,1917032589500)⟩,⟨powerIntervalFromScaled (923353483287027943/1000000000000000000:ℚ) (8898865746067,8900379835323), powerIntervalFromScaled (512598335032312769/500000000000000000:ℚ) (10370207761689,10370758333350)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T28Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1030844816835,1041695499738), powerIntervalFromScaled (257351689/535364000:ℚ) (2040210382960,2055209860115)⟩,⟨powerIntervalFromScaled (1844338027977/2000000000000:ℚ) (8882170424304,8883706001410), powerIntervalFromScaled (1037238776079472057/1000000000000000000:ℚ) (10548631898770,10549454769150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1030844816835,1041695499738), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1785711944012,1799945175753)⟩,⟨powerIntervalFromScaled (9476954824247/10000000000000:ℚ) (9244157445279,9245217019322), powerIntervalFromScaled (1037238776079472057/1000000000000000000:ℚ) (10548631898770,10549454769150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1902428468322,1917032589500), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3076785842532,3093543785330)⟩,⟨powerIntervalFromScaled (818335621467/1000000000000:ℚ) (7457992546327,7461183190057), powerIntervalFromScaled (950080410930772057/1000000000000000000:ℚ) (9278210809550,9279224529152)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/535364000:ℚ) (2040210382960,2055209860115), powerIntervalFromScaled (10212974/16730125:ℚ) (3426629092696,3443583097024)⟩,⟨powerIntervalFromScaled (198926239843747851/250000000000000000:ℚ) (7158201951121,7161692819757), powerIntervalFromScaled (196025773469071531/200000000000000000:ℚ) (9710634677536,9711050508836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1785711944012,1799945175753), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2767291102409,2783723030782)⟩,⟨powerIntervalFromScaled (215422741499797851/250000000000000000:ℚ) (8043067197617,8045621963166), powerIntervalFromScaled (201115742248031531/200000000000000000:ℚ) (10081600109999,10081719768583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3076785842532,3093543785330), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4559480579645,4576012359783)⟩,⟨powerIntervalFromScaled (170615508274772851/250000000000000000:ℚ) (5718247967860,5722910747284), powerIntervalFromScaled (175294264277631531/200000000000000000:ℚ) (8245697361344,8248017208595)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3426629092696,3443583097024), powerIntervalFromScaled (396278647/535364000:ℚ) (5205863433819,5221547774582)⟩,⟨powerIntervalFromScaled (661217827977569097/1000000000000000000:ℚ) (5459724610441,5464545253607), powerIntervalFromScaled (920576387111617087/1000000000000000000:ℚ) (8859737688667,8861302066029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2767291102409,2783723030782), powerIntervalFromScaled (1401204777/2141456000:ℚ) (3983544056725,4000476284196)⟩,⟨powerIntervalFromScaled (783324977016169097/1000000000000000000:ℚ) (6995858825617,6999504685036), powerIntervalFromScaled (986510186140317087/1000000000000000000:ℚ) (9803266771868,9803550835389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4559480579645,4576012359783), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6360206922102,6373484113400)⟩,⟨powerIntervalFromScaled (546024194095769097/1000000000000000000:ℚ) (4126204257967,4131534402669), powerIntervalFromScaled (807291238416717087/1000000000000000000:ℚ) (7311200316233,7314540203278)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (396278647/535364000:ℚ) (5205863433819,5221547774582), powerIntervalFromScaled (232871063/267682000:ℚ) (7391066248365,7401370272350)⟩,⟨powerIntervalFromScaled (104355852165488281/200000000000000000:ℚ) (3860945498786,3866307612265), powerIntervalFromScaled (859431362176911849/1000000000000000000:ℚ) (8012230208770,8014820077689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (3983544056725,4000476284196), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5441292195740,5456573517653)⟩,⟨powerIntervalFromScaled (143251787259428281/200000000000000000:ℚ) (6137236452957,6141607523376), powerIntervalFromScaled (981663299886311849/1000000000000000000:ℚ) (9732883287372,9733267587310)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6360206922102,6373484113400), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8487395034141,8493812011589)⟩,⟨powerIntervalFromScaled (82507017380708281/200000000000000000:ℚ) (2738000526070,2743177625566), powerIntervalFromScaled (743997013348611849/1000000000000000000:ℚ) (6488038386768,6492133020621)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB6T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7391066248365,7401370272350), powerIntervalFromScaled (107041121/107072800:ℚ) (9993580859745,9993610431587)⟩,⟨powerIntervalFromScaled (75782741524464327/200000000000000000:ℚ) (2417798439069,2422809480537), powerIntervalFromScaled (79717604087505791/100000000000000000:ℚ) (7177570973717,7181042989946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5441292195740,5456573517653), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7146525451329,7157598251677)⟩,⟨powerIntervalFromScaled (132502985122664327/200000000000000000:ℚ) (5475400394703,5480211965463), powerIntervalFromScaled (99215344613755791/100000000000000000:ℚ) (9885416617569,9885582757324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8487395034141,8493812011589), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10943955450605,10948526631065)⟩,⟨powerIntervalFromScaled (56684417534904327/200000000000000000:ℚ) (1580996005513,1585254478857), powerIntervalFromScaled (68754316229745791/100000000000000000:ℚ) (5780639392794,5785261492309)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (107041121/107072800:ℚ) (9993580859745,9993610431587), powerIntervalFromScaled (1139874689/1070728000:ℚ) (11447334485896,11454500417530)⟩,⟨powerIntervalFromScaled (7778334590282861/20000000000000000:ℚ) (2511744343522,2516810177182), powerIntervalFromScaled (630326191814017887/1000000000000000000:ℚ) (5090630039185,5095644917070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7146525451329,7157598251677), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8093643086623,8101535666191)⟩,⟨powerIntervalFromScaled (14484264092960861/20000000000000000:ℚ) (6237201727652,6241496930179), powerIntervalFromScaled (915031732655617887/1000000000000000000:ℚ) (8781779404646,8783443224072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10943955450605,10948526631065), powerIntervalFromScaled (28276541591/25697472000:ℚ) (12294688273154,12306452528019)⟩,⟨powerIntervalFromScaled (6074430369304861/20000000000000000:ℚ) (1749366942518,1753820080580), powerIntervalFromScaled (535288732728017887/1000000000000000000:ℚ) (4008062135013,4013409687899)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/1070728000:ℚ) (11447334485896,11454500417530), powerIntervalFromScaled (151167271/133841000:ℚ) (13007570132844,13023414468912)⟩,⟨powerIntervalFromScaled (325465410703362363/1000000000000000000:ℚ) (1935586731906,1940227664712), powerIntervalFromScaled (117749298619147779/200000000000000000:ℚ) (4606951844713,4612161685651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8093643086623,8101535666191), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9104597990639,9108534609517)⟩,⟨powerIntervalFromScaled (716953396642862363/1000000000000000000:ℚ) (6145943703277,6150308259176), powerIntervalFromScaled (184823126604607779/200000000000000000:ℚ) (8909613637172,8911113869124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28276541591/25697472000:ℚ) (12294688273154,12306452528019), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13730177151401,13750342953251)⟩,⟨powerIntervalFromScaled (252772562269462363/1000000000000000000:ℚ) (1337260479085,1341189879170), powerIntervalFromScaled (100802222873987779/200000000000000000:ℚ) (3670125429306,3675494201189)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB6T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (13007570132844,13023414468912), powerIntervalFromScaled (1278801647/1070728000:ℚ) (14675330767261,14701415053855)⟩,⟨powerIntervalFromScaled (52319638325360489/200000000000000000:ℚ) (1406116129399,1410144600322), powerIntervalFromScaled (547058516453398481/1000000000000000000:ℚ) (4137644057339,4142972252183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9104597990639,9108534609517), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10179144963326,10179981757500)⟩,⟨powerIntervalFromScaled (142748304252460489/200000000000000000:ℚ) (6105705488494,6110099998676), powerIntervalFromScaled (937355730673898481/1000000000000000000:ℚ) (9096979889541,9098235535262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13730177151401,13750342953251), powerIntervalFromScaled (10414322987/8565824000:ℚ) (15251118481838,15280948566923)⟩,⟨powerIntervalFromScaled (40728968064000489/200000000000000000:ℚ) (974781767713,978096928988), powerIntervalFromScaled (474797814597698481/1000000000000000000:ℚ) (3363134419827,3368483192556)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (1278801647/1070728000:ℚ) (14675330767261,14701415053855), powerIntervalFromScaled (674132563/535364000:ℚ) (16451581965676,16489543282373)⟩,⟨powerIntervalFromScaled (6167734022786929/31250000000000000:ℚ) (931138590341,934367737225), powerIntervalFromScaled (50529393944176589/100000000000000000:ℚ) (3683799481943,3689168249215)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10179144963326,10179981757500), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11313892720557,11320360579917)⟩,⟨powerIntervalFromScaled (22321429967961929/31250000000000000:ℚ) (6112517784225,6116907250276), powerIntervalFromScaled (95491251983526589/100000000000000000:ℚ) (9347327741805,9348247833298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10414322987/8565824000:ℚ) (15251118481838,15280948566923), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16858180070148,16898989570102)⟩,⟨powerIntervalFromScaled (1222053593408451/7812500000000000:ℚ) (662660472128,665288477600), powerIntervalFromScaled (44771516798406589/100000000000000000:ℚ) (3086232006326,3091527741923)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16451581965676,16489543282373), powerIntervalFromScaled (283545721/214145600:ℚ) (18337246169451,18388794296616)⟩,⟨powerIntervalFromScaled (6640990820491413/50000000000000000:ℚ) (521634201633,523885708321), powerIntervalFromScaled (231741821881757473/500000000000000000:ℚ) (3246539675707,3251870335158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11313892720557,11320360579917), powerIntervalFromScaled (950273073/856582400:ℚ) (12513282148280,12526277537111)⟩,⟨powerIntervalFromScaled (35953574618016413/50000000000000000:ℚ) (6172524825089,6176869382648), powerIntervalFromScaled (488626284137707473/500000000000000000:ℚ) (9668973021191,9669447696788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16858180070148,16898989570102), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18552003583995,18605158304231)⟩,⟨powerIntervalFromScaled (5559170782416413/50000000000000000:ℚ) (402153515122,404042559902), powerIntervalFromScaled (211411916658157473/500000000000000000:ℚ) (2838475400367,2843693022032)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (283545721/214145600:ℚ) (18337246169451,18388794296616), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (16999200126677027/250000000000000000:ℚ) (195872688592,196999323712), powerIntervalFromScaled (210827691527562769/500000000000000000:ℚ) (2827007307577,2832220569913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12513282148280,12526277537111), powerIntervalFromScaled (232871063/200761500:ℚ) (13777797662348,13798254578794)⟩,⟨powerIntervalFromScaled (182045873722652027/250000000000000000:ℚ) (6287289207859,6291545516543), powerIntervalFromScaled (502025892586112769/500000000000000000:ℚ) (10059244891563,10059331672002)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18552003583995,18605158304231), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (16999200126677027/250000000000000000:ℚ) (195872688592,196999323712), powerIntervalFromScaled (200089820800362769/500000000000000000:ℚ) (2618869049239,2623991114214)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB6T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB6T28Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T28Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T28Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4428524311776,4445178201051), powerIntervalFromScaled (829583349/1070728000:ℚ) (5748075723228,5762761845250)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (288138092262612769/500000000000000000:ℚ) (4464897967620,4470151333049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1837134703457,1851535555627), powerIntervalFromScaled (1753110803/3212184000:ℚ) (2687258372082,2703580684974)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67985366528399511/200000000000000000:ℚ) (2062691438472,2067445362362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1837134703457,1851535555627), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3002539901050,3019233303204)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67985366528399511/200000000000000000:ℚ) (2062691438472,2067445362362)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5748075723228,5762761845250), powerIntervalFromScaled (461763727/535364000:ℚ) (7254747670852,7265484912073)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (60459535379235673/200000000000000000:ℚ) (1737382208180,1741822300258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1753110803/3212184000:ℚ) (2687258372082,2703580684974), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3713654829204,3730645791029)⟩,⟨powerIntervalFromScaled (29767095842352221/200000000000000000:ℚ) (616169512866,618678768108), powerIntervalFromScaled (121675882402155673/200000000000000000:ℚ) (4833428515220,4838555836021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3002539901050,3019233303204), powerIntervalFromScaled (739617643/1070728000:ℚ) (4480659921297,4497267304277)⟩,⟨powerIntervalFromScaled (14434665577392221/200000000000000000:ℚ) (213721119144,214923081414), powerIntervalFromScaled (115370251822795673/200000000000000000:ℚ) (4471417833586,4476669344058)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB6T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7254747670852,7265484912073), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8079343356270,8087287894943)⟩,⟨powerIntervalFromScaled (66633504946888151/1000000000000000000:ℚ) (190154201404,191256208398), powerIntervalFromScaled (53597788970471719/200000000000000000:ℚ) (1456653224337,1460751261079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3713654829204,3730645791029), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4294394566553,4311155033198)⟩,⟨powerIntervalFromScaled (444246791121388151/1000000000000000000:ℚ) (3051317509132,3056604048893), powerIntervalFromScaled (124419645803431719/200000000000000000:ℚ) (4993709801160,4998769327640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4480659921297,4497267304277), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5340172890749,5355633176338)⟩,⟨powerIntervalFromScaled (339798976807388151/1000000000000000000:ℚ) (2061556519425,2066309486081), powerIntervalFromScaled (109079543961571719/200000000000000000:ℚ) (4119280210495,4124611512911)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8079343356270,8087287894943), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8509635553643,8515966644240)⟩,⟨powerIntervalFromScaled (140544039194782913/1000000000000000000:ℚ) (566605973596,568982966709), powerIntervalFromScaled (28673468304727113/125000000000000000:ℚ) (1160213479476,1163863667650)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4294394566553,4311155033198), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4601881319539,4618369828030)⟩,⟨powerIntervalFromScaled (530303720815782913/1000000000000000000:ℚ) (3953573356356,3958927235985), powerIntervalFromScaled (75985328176189613/125000000000000000:ℚ) (4827655510856,4832785130428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5340172890749,5355633176338), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5800544823974,5815121493827)⟩,⟨powerIntervalFromScaled (410628554236082913/1000000000000000000:ℚ) (2719508479497,2724677540659), powerIntervalFromScaled (62913099123739613/125000000000000000:ℚ) (3662603391108,3667972133868)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8509635553643,8515966644240), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8951989565992,8956557866649)⟩,⟨powerIntervalFromScaled (70304521716371109/500000000000000000:ℚ) (566989407236,569367447203), powerIntervalFromScaled (221043839199930903/1000000000000000000:ℚ) (1098996222729,1102540966564)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4601881319539,4618369828030), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873)⟩,⟨powerIntervalFromScaled (271283957505171109/500000000000000000:ℚ) (4088049963381,4093386276246), powerIntervalFromScaled (611819262610330903/1000000000000000000:ℚ) (4873461795148,4878572899093)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5800544823974,5815121493827), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6281505813724,6294979900733)⟩,⟨powerIntervalFromScaled (203383420012171109/500000000000000000:ℚ) (2682174295201,2687326567132), powerIntervalFromScaled (491952912166830903/1000000000000000000:ℚ) (3542383228817,3547748416831)⟩⟩]))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8951989565992,8956557866649), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9177704784116,9181334626029)⟩,⟨powerIntervalFromScaled (30619326351148469/200000000000000000:ℚ) (642147671229,644723890069), powerIntervalFromScaled (190815907651470461/1000000000000000000:ℚ) (886269432595,889407030075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5084682869534,5100555692782)⟩,⟨powerIntervalFromScaled (112234905016088469/200000000000000000:ℚ) (4294766829058,4300063630356), powerIntervalFromScaled (593928593052570461/1000000000000000000:ℚ) (4666395709383,4671585430336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6281505813724,6294979900733), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6529747641053,6542585535477)⟩,⟨powerIntervalFromScaled (83394308162188469/200000000000000000:ℚ) (2781184206540,2786379370134), powerIntervalFromScaled (457864282878270461/1000000000000000000:ℚ) (3189117013795,3194436521103)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9177704784116,9181334626029), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9406453378294,9409106160159)⟩,⟨powerIntervalFromScaled (144466021103463691/1000000000000000000:ℚ) (589886362401,592326237394), powerIntervalFromScaled (2251162601842463/12500000000000000:ℚ) (814365691775,817349580621)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5084682869534,5100555692782), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5251399261014,5267009404787)⟩,⟨powerIntervalFromScaled (558675696640663691/1000000000000000000:ℚ) (4266818028481,4272121035815), powerIntervalFromScaled (7367439995069963/12500000000000000:ℚ) (4614379943327,4619587330913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6529747641053,6542585535477), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6783184771441,6795328413342)⟩,⟨powerIntervalFromScaled (405843795785163691/1000000000000000000:ℚ) (2673274725231,2678422883499), powerIntervalFromScaled (5561109030671213/12500000000000000:ℚ) (3057770041791,3063058324732)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (5/32:ℚ) (178069466051,181405836660)⟩ ![
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9406453378294,9409106160159), powerIntervalFromScaled (8421604787/8565824000:ℚ) (9638241204640,9639877910230)⟩,⟨powerIntervalFromScaled (26674440864986097/200000000000000000:ℚ) (524811063073,527071614908), powerIntervalFromScaled (166963946553494781/1000000000000000000:ℚ) (728997106078,731786368537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5251399261014,5267009404787), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5421019215934,5436337115524)⟩,⟨powerIntervalFromScaled (110745256759106097/200000000000000000:ℚ) (4211630823918,4216945300007), powerIntervalFromScaled (582469358281494781/1000000000000000000:ℚ) (4535270706345,4540503320694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6783184771441,6795328413342), powerIntervalFromScaled (8744993143/10278988800:ℚ) (7041832726811,7053222978674)⟩,⟨powerIntervalFromScaled (78407539496106097/200000000000000000:ℚ) (2541286778492,2546368773310), powerIntervalFromScaled (429290807238794781/1000000000000000000:ℚ) (2902212284212,2907452909659)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (178069466051,181405836660), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (8421604787/8565824000:ℚ) (9638241204640,9639877910230), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9873074064689,9873655266111)⟩,⟨powerIntervalFromScaled (5993375929729423/50000000000000000:ℚ) (448925669079,450962055310), powerIntervalFromScaled (37873152614652149/250000000000000000:ℚ) (632328921575,634880014800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5421019215934,5436337115524), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5593549974567,5608545569490)⟩,⟨powerIntervalFromScaled (27318924412834423/50000000000000000:ℚ) (4130121689195,4135451171390), powerIntervalFromScaled (143303702332302149/250000000000000000:ℚ) (4430240576818,4435503569084)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8744993143/10278988800:ℚ) (7041832726811,7053222978674), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7305706806562,7316283466267)⟩,⟨powerIntervalFromScaled (18780234928949423/50000000000000000:ℚ) (2386971467156,2391963378562), powerIntervalFromScaled (102783364560377149/250000000000000000:ℚ) (2724401837449,2729573043510)⟩⟩]))

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB6T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (1/16:ℚ) (24381456032,25066912063)⟩ ![
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9873074064689,9873655266111), powerIntervalFromScaled (4351718551/4282912000:ℚ) (10350248104436,10351897825756)⟩,⟨powerIntervalFromScaled (79866959661427943/1000000000000000000:ℚ) (247858488405,249198580071), powerIntervalFromScaled (2150517517434803/15625000000000000:ℚ) (549520106395,551850062507)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5593549974567,5608545569490), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5947372431947,5961631277759)⟩,⟨powerIntervalFromScaled (518893614461127943/1000000000000000000:ℚ) (3829747523373,3835111684396), powerIntervalFromScaled (2209318477062607/3906250000000000:ℚ) (4344243550078,4349528715905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7305706806562,7316283466267), powerIntervalFromScaled (22983844519/25697472000:ℚ) (7849193465339,7857958138621)⟩,⟨powerIntervalFromScaled (329260928374927943/1000000000000000000:ℚ) (1968698358176,1973369868096), powerIntervalFromScaled (12324057716516481/31250000000000000:ℚ) (2563433658286,2568527439568)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (24381456032,25066912063), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/4282912000:ℚ) (10350248104436,10351897825756), powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462)⟩,⟨powerIntervalFromScaled (40566227047367553/1000000000000000000:ℚ) (92001812683,92633020006), powerIntervalFromScaled (46332594778312769/500000000000000000:ℚ) (308061393200,309628784195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5947372431947,5961631277759), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (492231340825567553/1000000000000000000:ℚ) (3545316661739,3550682006506), powerIntervalFromScaled (266476378402762769/500000000000000000:ℚ) (3982499315225,3987849971640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/25697472000:ℚ) (7849193465339,7857958138621), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (282816993506567553/1000000000000000000:ℚ) (1576060420764,1580312805715), powerIntervalFromScaled (171385326733162769/500000000000000000:ℚ) (2087985778641,2092760801147)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB6T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T28Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462), powerIntervalFromScaled (2316775433/2141456000:ℚ) (11852706572137,11862037178826)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (292568589413/5000000000000:ℚ) (157232986186,158188053190)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7079426147247,7090703224920)⟩,⟨powerIntervalFromScaled (104654919377/250000000000:ℚ) (2797281275394,2802482921422), powerIntervalFromScaled (509030971968272057/1000000000000000000:ℚ) (3723725315416,3729093646640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9606607607190,9608384504236)⟩,⟨powerIntervalFromScaled (417128873941/2500000000000:ℚ) (728279273150,731066839383), powerIntervalFromScaled (298946963039672057/1000000000000000000:ℚ) (1709281758324,1713690786916)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/2141456000:ℚ) (11852706572137,11862037178826), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12915316982587,12930622855254)⟩,⟨powerIntervalFromScaled (224150314468469/200000000000000000:ℚ) (482549050,489594185), powerIntervalFromScaled (38249754112002149/250000000000000000:ℚ) (641548768318,644123460921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7079426147247,7090703224920), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7893485021601,7902094243076)⟩,⟨powerIntervalFromScaled (87463461192447851/250000000000000000:ℚ) (2151409408417,2156235379255), powerIntervalFromScaled (95241458183331531/200000000000000000:ℚ) (3377750294273,3383100917485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9606607607190,9608384504236), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10880872995138,10885126503874)⟩,⟨powerIntervalFromScaled (12887654672497851/250000000000000000:ℚ) (130630883527,131459893000), powerIntervalFromScaled (44697828984471531/200000000000000000:ℚ) (1116827924855,1120403885307)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB6T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12915316982587,12930622855254), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13465031459610,13483590509117)⟩,⟨powerIntervalFromScaled (36208264178171109/500000000000000000:ℚ) (214775522719,215981864819), powerIntervalFromScaled (164986445475930903/1000000000000000000:ℚ) (716400362003,719159707626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7893485021601,7902094243076), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8318475761470,8325536275851)⟩,⟨powerIntervalFromScaled (350818977850669097/1000000000000000000:ℚ) (2160097693310,2164930429122), powerIntervalFromScaled (214883333871128891/500000000000000000:ℚ) (2906919910496,2912162153472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10880872995138,10885126503874), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11549075770760,11556778808885)⟩,⟨powerIntervalFromScaled (27694724547269097/1000000000000000000:ℚ) (52636205418,53040507660), powerIntervalFromScaled (65513935194278891/500000000000000000:ℚ) (511370602273,513592692219)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13465031459610,13483590509117), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13744507740520,13764761067595)⟩,⟨powerIntervalFromScaled (53244389970040517/500000000000000000:ℚ) (377556159852,379364578526), powerIntervalFromScaled (19802273603039613/125000000000000000:ℚ) (675063172164,677722037274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8318475761470,8325536275851), powerIntervalFromScaled (23889017449/25697472000:ℚ) (8535483220528,8541714159241)⟩,⟨powerIntervalFromScaled (45485812751385387/125000000000000000:ℚ) (2278816943077,2283737092232), powerIntervalFromScaled (204083394936959483/500000000000000000:ℚ) (2695689819785,2700848256671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11549075770760,11556778808885), powerIntervalFromScaled (18562052257/17131648000:ℚ) (11891208465076,11900748061552)⟩,⟨powerIntervalFromScaled (3497888972497887/125000000000000000:ℚ) (53439991577,53849277613), powerIntervalFromScaled (42553394472459483/500000000000000000:ℚ) (272005235230,273438807917)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13744507740520,13764761067595), powerIntervalFromScaled (2504663643/2141456000:ℚ) (14027069651579,14049062872083)⟩,⟨powerIntervalFromScaled (111211477670782913/1000000000000000000:ℚ) (402302016174,404191540891), powerIntervalFromScaled (166084985058179593/1000000000000000000:ℚ) (723389516404,726165500654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23889017449/25697472000:ℚ) (8535483220528,8541714159241), powerIntervalFromScaled (355453673/377904000:ℚ) (8755506864743,8760870840937)⟩,⟨powerIntervalFromScaled (362734218056420407/1000000000000000000:ℚ) (2268267787437,2273180541700), powerIntervalFromScaled (409690974328417087/1000000000000000000:ℚ) (2710429162085,2715594209473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18562052257/17131648000:ℚ) (11891208465076,11900748061552), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12238710874623,12250162758702)⟩,⟨powerIntervalFromScaled (13805026279920407/1000000000000000000:ℚ) (19008303879,19182779770), powerIntervalFromScaled (74118449873617087/1000000000000000000:ℚ) (222200008999,223436978753)⟩⟩]))

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB6T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621)⟩ ![
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (14027069651579,14049062872083), powerIntervalFromScaled (20131253249/17131648000:ℚ) (14169509174473,14192389561569)⟩,⟨powerIntervalFromScaled (126972762874191451/1000000000000000000:ℚ) (488384373261,490539479543), powerIntervalFromScaled (31464533618891719/200000000000000000:ℚ) (668244549276,670886490332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8755506864743,8760870840937), powerIntervalFromScaled (48623531843/51394944000:ℚ) (8866651639792,8871567981811)⟩,⟨powerIntervalFromScaled (74951897976268281/200000000000000000:ℚ) (2379117535301,2384104480287), powerIntervalFromScaled (400183515809408549/1000000000000000000:ℚ) (2618906140885,2624028224208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12238710874623,12250162758702), powerIntervalFromScaled (7574335791/6852659200:ℚ) (12414479311898,12426916016554)⟩,⟨powerIntervalFromScaled (3844937281408281/200000000000000000:ℚ) (30856713236,31117951462), powerIntervalFromScaled (51863114821408549/1000000000000000000:ℚ) (131790991164,132625652837)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (20131253249/17131648000:ℚ) (14169509174473,14192389561569), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14312721847587,14336500941655)⟩,⟨powerIntervalFromScaled (64064158307249379/500000000000000000:ℚ) (494900464219,497074716439), powerIntervalFromScaled (3186019957635881/20000000000000000:ℚ) (680573770930,683246239918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48623531843/51394944000:ℚ) (8866651639792,8871567981811), powerIntervalFromScaled (24452682079/25697472000:ℚ) (8978552714045,8983011916196)⟩,⟨powerIntervalFromScaled (7520958093282119/20000000000000000:ℚ) (2391093143074,2396087645719), powerIntervalFromScaled (201078718426800621/500000000000000000:ℚ) (2637826048071,2642957390402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7574335791/6852659200:ℚ) (12414479311898,12426916016554), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12591594469145,12605035259624)⟩,⟨powerIntervalFromScaled (276911406426119/20000000000000000:ℚ) (19090030114,19265135629), powerIntervalFromScaled (23687334821500621/500000000000000000:ℚ) (115444470579,116198044334)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14312721847587,14336500941655), powerIntervalFromScaled (20319141459/17131648000:ℚ) (14456708247067,14481397633649)⟩,⟨powerIntervalFromScaled (128763955859308079/1000000000000000000:ℚ) (498496423608,500681187836), powerIntervalFromScaled (160762105623964319/1000000000000000000:ℚ) (689725262262,692420179449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24452682079/25697472000:ℚ) (8978552714045,8983011916196), powerIntervalFromScaled (49187196473/51394944000:ℚ) (9091210830943,9095203334987)⟩,⟨powerIntervalFromScaled (377857324242235681/1000000000000000000:ℚ) (2407943495004,2412948483585), powerIntervalFromScaled (404652957494891921/1000000000000000000:ℚ) (2661807045212,2666949838997)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12591594469145,12605035259624), powerIntervalFromScaled (115110185747/102789888000:ℚ) (12770057760273,12784522011732)⟩,⟨powerIntervalFromScaled (8925456567735681/1000000000000000000:ℚ) (10042647930,10144263137), powerIntervalFromScaled (43348781984891921/1000000000000000000:ℚ) (101378925949,102060021280)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (20319141459/17131648000:ℚ) (14456708247067,14481397633649), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14601468946820,14627080256472)⟩,⟨powerIntervalFromScaled (128876120246709201/1000000000000000000:ℚ) (499131818333,501318436048), powerIntervalFromScaled (161702066892408349/1000000000000000000:ℚ) (695633017897,698342332111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49187196473/51394944000:ℚ) (9091210830943,9095203334987), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9204626730380,9208142925741)⟩,⟨powerIntervalFromScaled (380191666180691651/1000000000000000000:ℚ) (2429737456939,2434755752832), powerIntervalFromScaled (407673621365690799/1000000000000000000:ℚ) (2690926174553,2696082449863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115110185747/102789888000:ℚ) (12770057760273,12784522011732), powerIntervalFromScaled (567930197/503872000:ℚ) (12949870591450,12965377788451)⟩,⟨powerIntervalFromScaled (4468179909691651/1000000000000000000:ℚ) (3649456364,3691828779), powerIntervalFromScaled (39788928432690799/1000000000000000000:ℚ) (89434281531,90051590449)⟩⟩]))

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB6T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (29/64:ℚ) (1794705161780,1808968196785)⟩ ![
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14601468946820,14627080256472), powerIntervalFromScaled (20507029669/17131648000:ℚ) (14747004518525,14773549426670)⟩,⟨powerIntervalFromScaled (25692272019750467/200000000000000000:ℚ) (496783541414,498963303151), powerIntervalFromScaled (20264635295659323/125000000000000000:ℚ) (698246503181,700962162944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9204626730380,9208142925741), powerIntervalFromScaled (49750861103/51394944000:ℚ) (9318801148740,9321831372717)⟩,⟨powerIntervalFromScaled (47881840378753177/125000000000000000:ℚ) (2456552311139,2461586588951), powerIntervalFromScaled (82244572309049533/200000000000000000:ℚ) (2725268593939,2730440178587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12949870591450,12965377788451), powerIntervalFromScaled (116605334629/102789888000:ℚ) (13131034361191,13147604097207)⟩,⟨powerIntervalFromScaled (59681322628177/125000000000000000:ℚ) (138482624,140760468), powerIntervalFromScaled (7339695087649533/200000000000000000:ℚ) (79457192982,80019438337)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1794705161780,1808968196785), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (20507029669/17131648000:ℚ) (14747004518525,14773549426670), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14893315531656,14920805758441)⟩,⟨powerIntervalFromScaled (31879082308775783/250000000000000000:ℚ) (491446103489,493610221650), powerIntervalFromScaled (8100173472766559/50000000000000000:ℚ) (697530738050,700244661358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49750861103/51394944000:ℚ) (9318801148740,9321831372717), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9433734818930,9436269356903)⟩,⟨powerIntervalFromScaled (19322508534923441/50000000000000000:ℚ) (2488473890456,2493526637360), powerIntervalFromScaled (103826001935849217/250000000000000000:ℚ) (2764927648003,2770116126980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116605334629/102789888000:ℚ) (13131034361191,13147604097207), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13313550460452,13331202437374)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (8520171624574217/250000000000000000:ℚ) (71304024812,71819916178)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (31/64:ℚ) (2074169921543,2089260121869)⟩ ![
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14893315531656,14920805758441), powerIntervalFromScaled (20694917879/17131648000:ℚ) (15040402553501,15068849863651)⟩,⟨powerIntervalFromScaled (126037778482554739/1000000000000000000:ℚ) (483132103872,485271685167), powerIntervalFromScaled (80678827385295103/500000000000000000:ℚ) (693466500811,696170543836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9433734818930,9436269356903), powerIntervalFromScaled (50314525733/51394944000:ℚ) (9549428470424,9551457556059)⟩,⟨powerIntervalFromScaled (195190787994304897/500000000000000000:ℚ) (2525596662329,2530670136654), powerIntervalFromScaled (419920292790045261/1000000000000000000:ℚ) (2810004896838,2815211571119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13313550460452,13331202437374), powerIntervalFromScaled (39366827837/34263296000:ℚ) (13497420272720,13516174300368)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (31938728637845261/1000000000000000000:ℚ) (64844340897,65322541518)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2074169921543,2089260121869), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (20694917879/17131648000:ℚ) (15040402553501,15068849863651), powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857)⟩,⟨powerIntervalFromScaled (124022549791288151/1000000000000000000:ℚ) (471872897039,473978915071), powerIntervalFromScaled (160176167303217433/1000000000000000000:ℚ) (686050655455,688736580457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50314525733/51394944000:ℚ) (9549428470424,9551457556059), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9665882829288,9667396644742)⟩,⟨powerIntervalFromScaled (394852403408282567/1000000000000000000:ℚ) (2568023765509,2573119954617), powerIntervalFromScaled (425074858516411849/1000000000000000000:ℚ) (2860610105079,2865835949836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39366827837/34263296000:ℚ) (13497420272720,13516174300368), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (30275678286811849/1000000000000000000:ℚ) (59964829715,60413937952)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB6T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB6T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB6T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB6T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857), powerIntervalFromScaled (616963241/503872000:ℚ) (15486325311766,15517714904028)⟩,⟨powerIntervalFromScaled (103505777120447921/1000000000000000000:ℚ) (362184348354,363941199316), powerIntervalFromScaled (34699347924355673/200000000000000000:ℚ) (771101188390,773988167736)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9665882829288,9667396644742), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9901076556602,9901530173123)⟩,⟨powerIntervalFromScaled (77624346693744327/200000000000000000:ℚ) (2504236564436,2509298210413), powerIntervalFromScaled (448732554868552079/1000000000000000000:ℚ) (3096497374327,3101795703735)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13682645174096,13702521169741), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14057165712175,14079345823047)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (47056320387752079/1000000000000000000:ℚ) (114311321061,115059153189)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15486325311766,15517714904028), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15787497497667,15820908245888)⟩,⟨powerIntervalFromScaled (47757464168078563/500000000000000000:ℚ) (322019387778,323636881131), powerIntervalFromScaled (6743343000119971/40000000000000000:ℚ) (739365804744,742179453516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9901076556602,9901530173123), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10138675275755,10139321742678)⟩,⟨powerIntervalFromScaled (15983003012720029/40000000000000000:ℚ) (2613082973659,2618202167176), powerIntervalFromScaled (231504973590121437/500000000000000000:ℚ) (3241686599528,3247016374137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14057165712175,14079345823047), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14437122939059,14461688111816)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (23700515811471437/500000000000000000:ℚ) (115538463302,116292512580)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836)⟩ ![
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15787497497667,15820908245888), powerIntervalFromScaled (10676263307/8565824000:ℚ) (16091787151565,16127267172583)⟩,⟨powerIntervalFromScaled (21329707199070279/250000000000000000:ℚ) (272997240925,274434584933), powerIntervalFromScaled (161476131937359183/1000000000000000000:ℚ) (694211537576,696917394408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10138675275755,10139321742678), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10378837237221,10380624077046)⟩,⟨powerIntervalFromScaled (413188177616340817/1000000000000000000:ℚ) (2744344166419,2749523981404), powerIntervalFromScaled (119890848348729721/250000000000000000:ℚ) (3412632752085,3417987419655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14437122939059,14461688111816), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14822527606310,14849559630384)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (12429656766129721/250000000000000000:ℚ) (123895565011,124691456461)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676263307/8565824000:ℚ) (16091787151565,16127267172583), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16399198685117,16436796444059)⟩,⟨powerIntervalFromScaled (7289604944494209/100000000000000000:ℚ) (216859305855,218074281412), powerIntervalFromScaled (38037589678932789/250000000000000000:ℚ) (636349426156,638910834377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10378837237221,10380624077046), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10622021293936,10624989198009)⟩,⟨powerIntervalFromScaled (107257591472317211/250000000000000000:ℚ) (2899636794289,2904876530091), powerIntervalFromScaled (49839894198945791/100000000000000000:ℚ) (3610493066300,3615860986130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14822527606310,14849559630384), powerIntervalFromScaled (1040238779/856582400:ℚ) (15213390355227,15242971855583)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5402990508055791/100000000000000000:ℚ) (139923538938,140797410512)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16399198685117,16436796444059), powerIntervalFromScaled (5479047811/4282912000:ℚ) (17023404875891,17065384888491)⟩,⟨powerIntervalFromScaled (10235590723182113/1000000000000000000:ℚ) (12270687324,12391225315), powerIntervalFromScaled (3443434351639139/20000000000000000:ℚ) (762501019460,765368318438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10622021293936,10624989198009), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11117476403678,11122930102767)⟩,⟨powerIntervalFromScaled (8441475219808861/20000000000000000:ℚ) (2831111910087,2836326740477), powerIntervalFromScaled (567482148394917887/1000000000000000000:ℚ) (4365572325479,4370852221436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15213390355227,15242971855583), powerIntervalFromScaled (31954737811/25697472000:ℚ) (16011532126504,16046463761165)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (108345242265817887/1000000000000000000:ℚ) (387224253370,389064633975)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (17023404875891,17065384888491), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17660150722727,17706710975791)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (142864239984537637/1000000000000000000:ℚ) (580342573235,582756835390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11117476403678,11122930102767), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11625081568614,11633188576191)⟩,⟨powerIntervalFromScaled (464487999975462363/1000000000000000000:ℚ) (3256837017134,3262169519034), powerIntervalFromScaled (124346460263507779/200000000000000000:ℚ) (4989413113264,4994474556030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (16011532126504,16046463761165), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16831631268860,16872253389570)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (26465345806987779/200000000000000000:ℚ) (518803547737,521046971167)⟩⟩])

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17660150722727,17706710975791), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18309470382770,18360811574050)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (20868292078539511/200000000000000000:ℚ) (366470325692,368241649073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11625081568614,11633188576191), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12144877039837,12155807979148)⟩,⟨powerIntervalFromScaled (103231779819500489/200000000000000000:ℚ) (3800255360246,3805621116144), powerIntervalFromScaled (685307372876398481/1000000000000000000:ℚ) (5753159634219,5757799772408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16831631268860,16872253389570), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17673769182317,17720428579012)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (164652402851798481/1000000000000000000:ℚ) (714279369736,717033646381)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18309470382770,18360811574050), powerIntervalFromScaled (2880440063/2141456000:ℚ) (18971397532838,19027723039041)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14187997789086589/100000000000000000:ℚ) (574502598505,576901074869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12144877039837,12155807979148), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12676902382506,12690830942301)⟩,⟨powerIntervalFromScaled (18038710085511929/31250000000000000:ℚ) (4475812371216,4481062623584), powerIntervalFromScaled (75833931218416589/100000000000000000:ℚ) (6671828172627,6675766845737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17673769182317,17720428579012), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18538025718298,18591075516330)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (20545009793616589/100000000000000000:ℚ) (987449397605,990788984510)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (18971397532838,19027723039041), powerIntervalFromScaled (5854824231/4282912000:ℚ) (19645965383972,19707481229655)⟩,⟨powerIntervalFromScaled (47556155296413/50000000000000000:ℚ) (379552848,385229112), powerIntervalFromScaled (105751043523657473/500000000000000000:ℚ) (1030292010079,1033712463815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12676902382506,12690830942301), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13221196500945,13238299392680)⟩,⟨powerIntervalFromScaled (32393465340171413/50000000000000000:ℚ) (5299233498891,5304143219051), powerIntervalFromScaled (420475801040257473/500000000000000000:ℚ) (7761448186430,7764317053955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18538025718298,18591075516330), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19424479242741,19484278803933)⟩,⟨powerIntervalFromScaled (1163568283906413/50000000000000000:ℚ) (40805704920,41134405129), powerIntervalFromScaled (127419634250657473/500000000000000000:ℚ) (1353286220956,1357239131970)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (5854824231/4282912000:ℚ) (19645965383972,19707481229655), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (16999200126677027/250000000000000000:ℚ) (195872688592,196999323712), powerIntervalFromScaled (145391730801512769/500000000000000000:ℚ) (1641429907571,1645761127131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13221196500945,13238299392680), powerIntervalFromScaled (232871063/200761500:ℚ) (13777797662348,13798254578794)⟩,⟨powerIntervalFromScaled (182045873722652027/250000000000000000:ℚ) (6287289207859,6291545516543), powerIntervalFromScaled (466630174952862769/500000000000000000:ℚ) (9038892665984,9040224744842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19424479242741,19484278803933), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (16999200126677027/250000000000000000:ℚ) (195872688592,196999323712), powerIntervalFromScaled (156466037863062769/500000000000000000:ℚ) (1827520070977,1832055379462)⟩⟩]))

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T28Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T28Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T28Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T28Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T28Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T28Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T28Pack4Fast.wy smallRowParametersB6T28Pack4Fast.wz smallRowParametersB6T28Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB6T29Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(379754819/1606092000:ℚ),(18788821/53536400:ℚ),(18788821/53536400:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(519/500:ℚ)]⟩,(9371108273129/8000000000000:ℚ),(4677844273129/8000000000000:ℚ),(-170379/500000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4428524311776,4445178201051), powerIntervalFromScaled (2930621779/6424368000:ℚ) (1821003232654,1835352227059)⟩,⟨powerIntervalFromScaled (91050161632587231/500000000000000000:ℚ) (827679072729,830692098156), powerIntervalFromScaled (193631624618559511/200000000000000000:ℚ) (9537618527131,9538277015366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1837134703457,1851535555627), powerIntervalFromScaled (273875517/1070728000:ℚ) (518903607231,526026894620)⟩,⟨powerIntervalFromScaled (25945180361437231/500000000000000000:ℚ) (131892292330,132727446844), powerIntervalFromScaled (141758771710079511/200000000000000000:ℚ) (6043885346813,6048325123567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4428524311776,4445178201051), powerIntervalFromScaled (28611583/66920500:ℚ) (1582094715442,1595594948851)⟩,⟨powerIntervalFromScaled (79104735771987231/500000000000000000:ℚ) (673762407865,676418052237), powerIntervalFromScaled (193631624618559511/200000000000000000:ℚ) (9537618527131,9538277015366)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (2930621779/6424368000:ℚ) (1821003232654,1835352227059), powerIntervalFromScaled (723704047/3212184000:ℚ) (393994784726,399910555450)⟩,⟨powerIntervalFromScaled (112259907357452221/200000000000000000:ℚ) (4296166571246,4301463054744), powerIntervalFromScaled (212128094384975673/200000000000000000:ℚ) (10898099612936,10899468540035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273875517/1070728000:ℚ) (518903607231,526026894620), powerIntervalFromScaled (85987307/1606092000:ℚ) (17426121008,17943786211)⟩,⟨powerIntervalFromScaled (104728534083092221/200000000000000000:ℚ) (3881134143289,3886494735676), powerIntervalFromScaled (185941587736195673/200000000000000000:ℚ) (8988602174213,8989999988027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1582094715442,1595594948851), powerIntervalFromScaled (44982853/267682000:ℚ) (208534726768,212287346720)⟩,⟨powerIntervalFromScaled (108550706198292221/200000000000000000:ℚ) (4090096149681,4095432144886), powerIntervalFromScaled (207332948820815673/200000000000000000:ℚ) (10540104872172,10540914628148)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB6T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (723704047/3212184000:ℚ) (393994784726,399910555450), powerIntervalFromScaled (11935197/2141456000:ℚ) (128552741,135400462)⟩,⟨powerIntervalFromScaled (875348754394988151/1000000000000000000:ℚ) (8230251701232,8232589712982), powerIntervalFromScaled (1111998450109230903/1000000000000000000:ℚ) (11677512711804,11680157811558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (17426121008,17943786211), powerIntervalFromScaled (477677323/3212184000:ℚ) (159942999089,163020376988)⟩,⟨powerIntervalFromScaled (859060256742388151/1000000000000000000:ℚ) (8007169289010,8009764902543), powerIntervalFromScaled (1073801773185330903/1000000000000000000:ℚ) (11096214969869,11097900774953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (208534726768,212287346720), powerIntervalFromScaled (12240313/133841000:ℚ) (55694366802,57042590128)⟩,⟨powerIntervalFromScaled (869658035428388151/1000000000000000000:ℚ) (8152092942838,8154522222267), powerIntervalFromScaled (1093236129236230903/1000000000000000000:ℚ) (11390807634684,11392974170108)⟩⟩]

private theorem firstLRLChecked : firstLRL.check smallRowParametersB6T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (11935197/2141456000:ℚ) (128552741,135400462), powerIntervalFromScaled (1626436049/25697472000:ℚ) (25056597718,25757792165)⟩,⟨powerIntervalFromScaled (213730863028428469/200000000000000000:ℚ) (11018596921913,11020157958245), powerIntervalFromScaled (13723132891061213/12500000000000000:ℚ) (11461112725009,11463395645892)⟩⟩,
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (159942999089,163020376988), powerIntervalFromScaled (853453743/4282912000:ℚ) (301846826866,306755392771)⟩,⟨powerIntervalFromScaled (208110911016308469/200000000000000000:ℚ) (10597929080098,10598827965979), powerIntervalFromScaled (13523364833126213/12500000000000000:ℚ) (11218207919721,11220091427905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (55694366802,57042590128), powerIntervalFromScaled (167385983/1070728000:ℚ) (178265229337,181604348294)⟩,⟨powerIntervalFromScaled (210613931905848469/200000000000000000:ℚ) (10784648489140,10785838321657), powerIntervalFromScaled (13653675623484963/12500000000000000:ℚ) (11376471195256,11378614075439)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (1626436049/25697472000:ℚ) (25056597718,25757792165), powerIntervalFromScaled (1554824867/12848736000:ℚ) (102263752840,104446409622)⟩,⟨powerIntervalFromScaled (217383070877146097/200000000000000000:ℚ) (11294728111616,11296736620993), powerIntervalFromScaled (278202767787702149/250000000000000000:ℚ) (11689981001088,11692647148247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (301846826866,306755392771), powerIntervalFromScaled (1605006583/6424368000:ℚ) (493051977499,499938106392)⟩,⟨powerIntervalFromScaled (209473236941746097/200000000000000000:ℚ) (10699427786399,10700484236244), powerIntervalFromScaled (271283012059002149/250000000000000000:ℚ) (11267667274232,11269631490863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (178265229337,181604348294), powerIntervalFromScaled (118424731/535364000:ℚ) (378618069512,384373469956)⟩,⟨powerIntervalFromScaled (211784529670466097/200000000000000000:ℚ) (10872324622292,10873652708536), powerIntervalFromScaled (274372551997227149/250000000000000000:ℚ) (11455616518337,11457890317829)⟩⟩])

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB6T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (3/32:ℚ) (58772974346,60180800055)⟩ ![
    ⟨⟨powerIntervalFromScaled (1554824867/12848736000:ℚ) (102263752840,104446409622), powerIntervalFromScaled (453089009/3023232000:ℚ) (162665387301,165782250559)⟩,⟨powerIntervalFromScaled (1098478517181127943/1000000000000000000:ℚ) (11470689537975,11472988361552), powerIntervalFromScaled (555417927585987963/500000000000000000:ℚ) (11659681967619,11662297001589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (493051977499,499938106392), powerIntervalFromScaled (2356559423/8565824000:ℚ) (607764136784,615658637651)⟩,⟨powerIntervalFromScaled (1053490878471927943/1000000000000000000:ℚ) (10790950749454,10792150485129), powerIntervalFromScaled (535878516353037963/500000000000000000:ℚ) (11065361940600,11066998054923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (378618069512,384373469956), powerIntervalFromScaled (543162403/2141456000:ℚ) (509516888565,516554772458)⟩,⟨powerIntervalFromScaled (1063401264991227943/1000000000000000000:ℚ) (10939564093956,10940998909161), powerIntervalFromScaled (541600211752387963/500000000000000000:ℚ) (11238378885041,11240295270042)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (58772974346,60180800055), powerIntervalFromScaled (1/16:ℚ) (24381456032,25066912063)⟩ ![
    ⟨⟨powerIntervalFromScaled (453089009/3023232000:ℚ) (162665387301,165782250559), powerIntervalFromScaled (1530954473/8565824000:ℚ) (238374113165,242514192181)⟩,⟨powerIntervalFromScaled (219330410428099541/200000000000000000:ℚ) (11442838436013,11445091044174), powerIntervalFromScaled (17323031075853553/15625000000000000:ℚ) (11626548238399,11629107509031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2356559423/8565824000:ℚ) (607764136784,615658637651), powerIntervalFromScaled (3859665103/12848736000:ℚ) (735504953155,744404019681)⟩,⟨powerIntervalFromScaled (209292613878099541/200000000000000000:ℚ) (10685953107244,10686988557977), powerIntervalFromScaled (33255128559572731/31250000000000000:ℚ) (10951030113456,10952483189067)⟩⟩,
    ⟨⟨powerIntervalFromScaled (543162403/2141456000:ℚ) (509516888565,516554772458), powerIntervalFromScaled (306312941/1070728000:ℚ) (661568810167,669900281443)⟩,⟨powerIntervalFromScaled (210782688642859541/200000000000000000:ℚ) (10797274312464,10798483990182), powerIntervalFromScaled (16781075605128553/15625000000000000:ℚ) (11099038949136,11100729308692)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (24381456032,25066912063), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1530954473/8565824000:ℚ) (238374113165,242514192181), powerIntervalFromScaled (379754819/1606092000:ℚ) (437522445982,443877375534)⟩,⟨powerIntervalFromScaled (1080475491840167553/1000000000000000000:ℚ) (11197102840567,11198952006214), powerIntervalFromScaled (551926294341862769/500000000000000000:ℚ) (11552760548739,11555196133239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3859665103/12848736000:ℚ) (735504953155,744404019681), powerIntervalFromScaled (18788821/53536400:ℚ) (1030844816835,1041695499738)⟩,⟨powerIntervalFromScaled (1020693679419767553/1000000000000000000:ℚ) (10303735456005,10304185726116), powerIntervalFromScaled (527069752342362769/500000000000000000:ℚ) (10800657738838,10801872738277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306312941/1070728000:ℚ) (661568810167,669900281443), powerIntervalFromScaled (18788821/53536400:ℚ) (1030844816835,1041695499738)⟩,⟨powerIntervalFromScaled (1020693679419767553/1000000000000000000:ℚ) (10303735456005,10304185726116), powerIntervalFromScaled (530766559491762769/500000000000000000:ℚ) (10911500886797,10912891083661)⟩⟩])

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB6T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB6T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB6T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T29Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (379754819/1606092000:ℚ) (437522445982,443877375534), powerIntervalFromScaled (1507084079/4282912000:ℚ) (1036774669128,1047660076662)⟩,⟨powerIntervalFromScaled (5114619961669/5000000000000:ℚ) (10336642064091,10337141909574), powerIntervalFromScaled (1096571013164772057/1000000000000000000:ℚ) (11441603197036,11443853757767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1030844816835,1041695499738), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1785711944012,1799945175753)⟩,⟨powerIntervalFromScaled (9476954824247/10000000000000:ℚ) (9244157445279,9245217019322), powerIntervalFromScaled (1037238776079472057/1000000000000000000:ℚ) (10548631898770,10549454769150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1030844816835,1041695499738), powerIntervalFromScaled (257351689/535364000:ℚ) (2040210382960,2055209860115)⟩,⟨powerIntervalFromScaled (1844338027977/2000000000000:ℚ) (8882170424304,8883706001410), powerIntervalFromScaled (1037238776079472057/1000000000000000000:ℚ) (10548631898770,10549454769150)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (1507084079/4282912000:ℚ) (1036774669128,1047660076662), powerIntervalFromScaled (3002232961/6424368000:ℚ) (1918944142744,1933598023853)⟩,⟨powerIntervalFromScaled (236675866673022851/250000000000000000:ℚ) (9230004554684,9231083132548), powerIntervalFromScaled (216094487745711531/200000000000000000:ℚ) (11197056620277,11198905710776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1785711944012,1799945175753), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2767291102409,2783723030782)⟩,⟨powerIntervalFromScaled (215422741499797851/250000000000000000:ℚ) (8043067197617,8045621963166), powerIntervalFromScaled (201115742248031531/200000000000000000:ℚ) (10081600109999,10081719768583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/535364000:ℚ) (2040210382960,2055209860115), powerIntervalFromScaled (10212974/16730125:ℚ) (3426629092696,3443583097024)⟩,⟨powerIntervalFromScaled (198926239843747851/250000000000000000:ℚ) (7158201951121,7161692819757), powerIntervalFromScaled (196025773469071531/200000000000000000:ℚ) (9710634677536,9711050508836)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB6T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (3002232961/6424368000:ℚ) (1918944142744,1933598023853), powerIntervalFromScaled (7487679607/12848736000:ℚ) (3098178659608,3114953656406)⟩,⟨powerIntervalFromScaled (871877239795169097/1000000000000000000:ℚ) (8182544365131,8184938214989), powerIntervalFromScaled (1071344882106817087/1000000000000000000:ℚ) (11059146294774,11060772413623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2767291102409,2783723030782), powerIntervalFromScaled (1401204777/2141456000:ℚ) (3983544056725,4000476284196)⟩,⟨powerIntervalFromScaled (783324977016169097/1000000000000000000:ℚ) (6995858825617,6999504685036), powerIntervalFromScaled (986510186140317087/1000000000000000000:ℚ) (9803266771868,9803550835389)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3426629092696,3443583097024), powerIntervalFromScaled (396278647/535364000:ℚ) (5205863433819,5221547774582)⟩,⟨powerIntervalFromScaled (661217827977569097/1000000000000000000:ℚ) (5459724610441,5464545253607), powerIntervalFromScaled (920576387111617087/1000000000000000000:ℚ) (8859737688667,8861302066029)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (7487679607/12848736000:ℚ) (3098178659608,3114953656406), powerIntervalFromScaled (968151347/1511616000:ℚ) (3802846969774,3819828208853)⟩,⟨powerIntervalFromScaled (175986693435428281/200000000000000000:ℚ) (8293391500009,8295654992076), powerIntervalFromScaled (1006976838499190799/1000000000000000000:ℚ) (10102083352303,10102233199542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (3983544056725,4000476284196), powerIntervalFromScaled (9056880599/12848736000:ℚ) (4681840056615,4698242083645)⟩,⟨powerIntervalFromScaled (158418415939588281/200000000000000000:ℚ) (7110703260239,7114240037024), powerIntervalFromScaled (918440298787490799/1000000000000000000:ℚ) (8829678300252,8831281139612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/535364000:ℚ) (5205863433819,5221547774582), powerIntervalFromScaled (862020773/1070728000:ℚ) (6246974033807,6260533085577)⟩,⟨powerIntervalFromScaled (127172595900948281/200000000000000000:ℚ) (5156180865793,5161164018180), powerIntervalFromScaled (796208361078090799/1000000000000000000:ℚ) (7164828134990,7168312562760)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (968151347/1511616000:ℚ) (3802846969774,3819828208853), powerIntervalFromScaled (747574441/1070728000:ℚ) (4585918880920,4602423891701)⟩,⟨powerIntervalFromScaled (106874433891453177/125000000000000000:ℚ) (7951802413662,7954460568780), powerIntervalFromScaled (999733008581411849/1000000000000000000:ℚ) (9996094255846,9996099950567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/12848736000:ℚ) (4681840056615,4698242083645), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5441292195740,5456573517653)⟩,⟨powerIntervalFromScaled (96197563567053177/125000000000000000:ℚ) (6817009544316,6820819793283), powerIntervalFromScaled (911833699897311849/1000000000000000000:ℚ) (8736914072293,8738634664668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/1070728000:ℚ) (6246974033807,6260533085577), powerIntervalFromScaled (232871063/267682000:ℚ) (7391066248365,7401370272350)⟩,⟨powerIntervalFromScaled (71887604133340677/125000000000000000:ℚ) (4451581875656,4456838986480), powerIntervalFromScaled (755320302178111849/1000000000000000000:ℚ) (6633006121835,6636978360131)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB6T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB6T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/1070728000:ℚ) (4585918880920,4602423891701), powerIntervalFromScaled (19425000269/25697472000:ℚ) (5448554148824,5463822283715)⟩,⟨powerIntervalFromScaled (166378504481904327/200000000000000000:ℚ) (7639436128284,7642436490535), powerIntervalFromScaled (497262857374221437/500000000000000000:ℚ) (9920014819545,9920130996573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5441292195740,5456573517653), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6262625430756,6276146081010)⟩,⟨powerIntervalFromScaled (150132028536004327/200000000000000000:ℚ) (6573221158593,6577244438229), powerIntervalFromScaled (454494191633221437/500000000000000000:ℚ) (8697058195322,8698828940243)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7391066248365,7401370272350), powerIntervalFromScaled (1000947731/1070728000:ℚ) (8639506982382,8645331238798)⟩,⟨powerIntervalFromScaled (102748325380244327/200000000000000000:ℚ) (3774246771288,3779613656807), powerIntervalFromScaled (357005489001971437/500000000000000000:ℚ) (6109078013855,6113470028251)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (19425000269/25697472000:ℚ) (5448554148824,5463822283715), powerIntervalFromScaled (10454106977/12848736000:ℚ) (6391835344807,6405032143474)⟩,⟨powerIntervalFromScaled (810747370973540817/1000000000000000000:ℚ) (7357036875848,7360330618002), powerIntervalFromScaled (99142725082915791/100000000000000000:ℚ) (9874833117820,9875014505851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6262625430756,6276146081010), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7146525451329,7157598251677)⟩,⟨powerIntervalFromScaled (735490760153240817/1000000000000000000:ℚ) (6379805168480,6383988111381), powerIntervalFromScaled (91002012263595791/100000000000000000:ℚ) (8711503657656,8713256255837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1000947731/1070728000:ℚ) (8639506982382,8645331238798), powerIntervalFromScaled (107041121/107072800:ℚ) (9993580859745,9993610431587)⟩,⟨powerIntervalFromScaled (451889542162240817/1000000000000000000:ℚ) (3128419743234,3133725822186), powerIntervalFromScaled (67233196747335791/100000000000000000:ℚ) (5594501935586,5599242452874)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (10454106977/12848736000:ℚ) (6391835344807,6405032143474), powerIntervalFromScaled (7463809213/8565824000:ℚ) (7416778356067,7426999366423)⟩,⟨powerIntervalFromScaled (15833336692496861/20000000000000000:ℚ) (7105119130157,7108661273774), powerIntervalFromScaled (990500743307817887/1000000000000000000:ℚ) (9861335497127,9861536308012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7146525451329,7157598251677), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8093643086623,8101535666191)⟩,⟨powerIntervalFromScaled (14484264092960861/20000000000000000:ℚ) (6237201727652,6241496930179), powerIntervalFromScaled (915031732655617887/1000000000000000000:ℚ) (8781779404646,8783443224072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/107072800:ℚ) (9993580859745,9993610431587), powerIntervalFromScaled (1139874689/1070728000:ℚ) (11447334485896,11454500417530)⟩,⟨powerIntervalFromScaled (7778334590282861/20000000000000000:ℚ) (2511744343522,2516810177182), powerIntervalFromScaled (630326191814017887/1000000000000000000:ℚ) (5090630039185,5095644917070)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (7463809213/8565824000:ℚ) (7416778356067,7426999366423), powerIntervalFromScaled (5968660331/6424368000:ℚ) (8524340827174,8530614983412)⟩,⟨powerIntervalFromScaled (774745359253362363/1000000000000000000:ℚ) (6884044959953,6887794384735), powerIntervalFromScaled (198360421215727779/200000000000000000:ℚ) (9880295773760,9880469293479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8093643086623,8101535666191), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9104597990639,9108534609517)⟩,⟨powerIntervalFromScaled (716953396642862363/1000000000000000000:ℚ) (6145943703277,6150308259176), powerIntervalFromScaled (184823126604607779/200000000000000000:ℚ) (8909613637172,8911113869124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/1070728000:ℚ) (11447334485896,11454500417530), powerIntervalFromScaled (151167271/133841000:ℚ) (13007570132844,13023414468912)⟩,⟨powerIntervalFromScaled (325465410703362363/1000000000000000000:ℚ) (1935586731906,1940227664712), powerIntervalFromScaled (117749298619147779/200000000000000000:ℚ) (4606951844713,4612161685651)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB6T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (5968660331/6424368000:ℚ) (8524340827174,8530614983412), powerIntervalFromScaled (25357855009/25697472000:ℚ) (9715429054240,9716721688387)⟩,⟨powerIntervalFromScaled (152013505634720489/200000000000000000:ℚ) (6694083889328,6698003171795), powerIntervalFromScaled (995381447020398481/1000000000000000000:ℚ) (9932504577602,9932602675165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9104597990639,9108534609517), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10179144963326,10179981757500)⟩,⟨powerIntervalFromScaled (142748304252460489/200000000000000000:ℚ) (6105705488494,6110099998676), powerIntervalFromScaled (937355730673898481/1000000000000000000:ℚ) (9096979889541,9098235535262)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (13007570132844,13023414468912), powerIntervalFromScaled (1278801647/1070728000:ℚ) (14675330767261,14701415053855)⟩,⟨powerIntervalFromScaled (52319638325360489/200000000000000000:ℚ) (1406116129399,1410144600322), powerIntervalFromScaled (547058516453398481/1000000000000000000:ℚ) (4137644057339,4142972252183)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (25357855009/25697472000:ℚ) (9715429054240,9716721688387), powerIntervalFromScaled (4473511449/4282912000:ℚ) (10986119239045,10990903692600)⟩,⟨powerIntervalFromScaled (11675491370413777/15625000000000000:ℚ) (6529344124131,6533404360012), powerIntervalFromScaled (100128411074386589/100000000000000000:ℚ) (10018764217467,10018791647422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10179144963326,10179981757500), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11313892720557,11320360579917)⟩,⟨powerIntervalFromScaled (22321429967961929/31250000000000000:ℚ) (6112517784225,6116907250276), powerIntervalFromScaled (95491251983526589/100000000000000000:ℚ) (9347327741805,9348247833298)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1278801647/1070728000:ℚ) (14675330767261,14701415053855), powerIntervalFromScaled (674132563/535364000:ℚ) (16451581965676,16489543282373)⟩,⟨powerIntervalFromScaled (6167734022786929/31250000000000000:ℚ) (931138590341,934367737225), powerIntervalFromScaled (50529393944176589/100000000000000000:ℚ) (3683799481943,3689168249215)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (4473511449/4282912000:ℚ) (10986119239045,10990903692600), powerIntervalFromScaled (28324282379/25697472000:ℚ) (12339568978700,12351584538733)⟩,⟨powerIntervalFromScaled (36827039609906413/50000000000000000:ℚ) (6393134536032,6397306746862), powerIntervalFromScaled (505014958213307473/500000000000000000:ℚ) (10146857982869,10147074031302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11313892720557,11320360579917), powerIntervalFromScaled (950273073/856582400:ℚ) (12513282148280,12526277537111)⟩,⟨powerIntervalFromScaled (35953574618016413/50000000000000000:ℚ) (6172524825089,6176869382648), powerIntervalFromScaled (488626284137707473/500000000000000000:ℚ) (9668973021191,9669447696788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16451581965676,16489543282373), powerIntervalFromScaled (283545721/214145600:ℚ) (18337246169451,18388794296616)⟩,⟨powerIntervalFromScaled (6640990820491413/50000000000000000:ℚ) (521634201633,523885708321), powerIntervalFromScaled (231741821881757473/500000000000000000:ℚ) (3246539675707,3251870335158)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (28324282379/25697472000:ℚ) (12339568978700,12351584538733), powerIntervalFromScaled (232871063/200761500:ℚ) (13777797662348,13798254578794)⟩,⟨powerIntervalFromScaled (182045873722652027/250000000000000000:ℚ) (6287289207859,6291545516543), powerIntervalFromScaled (510711551065112769/500000000000000000:ℚ) (10314493902901,10314960364236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12513282148280,12526277537111), powerIntervalFromScaled (232871063/200761500:ℚ) (13777797662348,13798254578794)⟩,⟨powerIntervalFromScaled (182045873722652027/250000000000000000:ℚ) (6287289207859,6291545516543), powerIntervalFromScaled (502025892586112769/500000000000000000:ℚ) (10059244891563,10059331672002)⟩⟩,
    ⟨⟨powerIntervalFromScaled (283545721/214145600:ℚ) (18337246169451,18388794296616), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (16999200126677027/250000000000000000:ℚ) (195872688592,196999323712), powerIntervalFromScaled (210827691527562769/500000000000000000:ℚ) (2827007307577,2832220569913)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB6T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB6T29Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T29Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T29Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4428524311776,4445178201051), powerIntervalFromScaled (281975899/377904000:ℚ) (5297148980235,5312682749099)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (265634137455062769/500000000000000000:ℚ) (3964098009758,3969450752223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1837134703457,1851535555627), powerIntervalFromScaled (1753110803/3212184000:ℚ) (2687258372082,2703580684974)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67985366528399511/200000000000000000:ℚ) (2062691438472,2067445362362)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4428524311776,4445178201051), powerIntervalFromScaled (829583349/1070728000:ℚ) (5748075723228,5762761845250)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (288138092262612769/500000000000000000:ℚ) (4464897967620,4470151333049)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (281975899/377904000:ℚ) (5297148980235,5312682749099), powerIntervalFromScaled (2586672551/3212184000:ℚ) (6250173263145,6263724480083)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (69478070239095673/200000000000000000:ℚ) (2129282954643,2134091465372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1753110803/3212184000:ℚ) (2687258372082,2703580684974), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3713654829204,3730645791029)⟩,⟨powerIntervalFromScaled (29767095842352221/200000000000000000:ℚ) (616169512866,618678768108), powerIntervalFromScaled (121675882402155673/200000000000000000:ℚ) (4833428515220,4838555836021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5748075723228,5762761845250), powerIntervalFromScaled (461763727/535364000:ℚ) (7254747670852,7265484912073)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (60459535379235673/200000000000000000:ℚ) (1737382208180,1741822300258)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/3212184000:ℚ) (6250173263145,6263724480083), powerIntervalFromScaled (10726445023/12848736000:ℚ) (6758682255825,6770894945290)⟩,⟨powerIntervalFromScaled (198272799912188151/1000000000000000000:ℚ) (937393635285,940635290255), powerIntervalFromScaled (73689277124611719/200000000000000000:ℚ) (2320714212214,2325663030701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3713654829204,3730645791029), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4294394566553,4311155033198)⟩,⟨powerIntervalFromScaled (444246791121388151/1000000000000000000:ℚ) (3051317509132,3056604048893), powerIntervalFromScaled (124419645803431719/200000000000000000:ℚ) (4993709801160,4998769327640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7254747670852,7265484912073), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8079343356270,8087287894943)⟩,⟨powerIntervalFromScaled (66633504946888151/1000000000000000000:ℚ) (190154201404,191256208398), powerIntervalFromScaled (53597788970471719/200000000000000000:ℚ) (1456653224337,1460751261079)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (10726445023/12848736000:ℚ) (6758682255825,6770894945290), powerIntervalFromScaled (4366528973/5139494400:ℚ) (7020994119049,7032446708182)⟩,⟨powerIntervalFromScaled (288896032800582913/1000000000000000000:ℚ) (1625866568971,1630179369921), powerIntervalFromScaled (45181732060289613/125000000000000000:ℚ) (2256564266331,2261468732706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4294394566553,4311155033198), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4601881319539,4618369828030)⟩,⟨powerIntervalFromScaled (530303720815782913/1000000000000000000:ℚ) (3953573356356,3958927235985), powerIntervalFromScaled (75985328176189613/125000000000000000:ℚ) (4827655510856,4832785130428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8079343356270,8087287894943), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8509635553643,8515966644240)⟩,⟨powerIntervalFromScaled (140544039194782913/1000000000000000000:ℚ) (566605973596,568982966709), powerIntervalFromScaled (28673468304727113/125000000000000000:ℚ) (1160213479476,1163863667650)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (4366528973/5139494400:ℚ) (7020994119049,7032446708182), powerIntervalFromScaled (44045044549/51394944000:ℚ) (7154171459259,7165220797867)⟩,⟨powerIntervalFromScaled (159871375155471109/500000000000000000:ℚ) (1886000371760,1890593963012), powerIntervalFromScaled (35369197355106269/100000000000000000:ℚ) (2186026344828,2190878967094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4601881319539,4618369828030), powerIntervalFromScaled (18252371149/25697472000:ℚ) (4759931367143,4776242863959)⟩,⟨powerIntervalFromScaled (279320271850871109/500000000000000000:ℚ) (4266425263293,4271728355943), powerIntervalFromScaled (59560325350206269/100000000000000000:ℚ) (4685657233604,4690840197614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8509635553643,8515966644240), powerIntervalFromScaled (8045828367/8565824000:ℚ) (8729301812083,8734770388425)⟩,⟨powerIntervalFromScaled (81393895627571109/500000000000000000:ℚ) (702476721625,705202622088), powerIntervalFromScaled (20482783009166269/100000000000000000:ℚ) (983077052567,986408235738)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (44045044549/51394944000:ℚ) (7154171459259,7165220797867), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7288699058344,7299329494670)⟩,⟨powerIntervalFromScaled (64988116940867291/200000000000000000:ℚ) (1931022220660,1935658873814), powerIntervalFromScaled (356590248638330903/1000000000000000000:ℚ) (2212282124957,2217154427220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18252371149/25697472000:ℚ) (4759931367143,4776242863959), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873)⟩,⟨powerIntervalFromScaled (112235323816807291/200000000000000000:ℚ) (4294790274195,4300087070175), powerIntervalFromScaled (596014257849930903/1000000000000000000:ℚ) (4690388338321,4695569624984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8045828367/8565824000:ℚ) (8729301812083,8734770388425), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8951989565992,8956557866649)⟩,⟨powerIntervalFromScaled (31843549501287291/200000000000000000:ℚ) (680053507024,682724694445), powerIntervalFromScaled (199077213355930903/1000000000000000000:ℚ) (942962656738,946215396630)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (15/64:ℚ) (429247217480,435520273002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7288699058344,7299329494670), powerIntervalFromScaled (17845870711/20557977600:ℚ) (7356469821792,7366884894536)⟩,⟨powerIntervalFromScaled (66908320981008469/200000000000000000:ℚ) (2015060834402,2019773795035), powerIntervalFromScaled (8760357867439947/25000000000000000:ℚ) (2156453500838,2161283405387)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4920862711981,4936969150873), powerIntervalFromScaled (37350239243/51394944000:ℚ) (5002411223163,5018404455704)⟩,⟨powerIntervalFromScaled (113877929757648469/200000000000000000:ℚ) (4387056790113,4392331224138), powerIntervalFromScaled (14679948733347447/25000000000000000:ℚ) (4589235361059,4594450982859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8951989565992,8956557866649), powerIntervalFromScaled (16373489049/17131648000:ℚ) (9064468371217,9068572241604)⟩,⟨powerIntervalFromScaled (32874574039648469/200000000000000000:ℚ) (712506016900,715256048327), powerIntervalFromScaled (4602131598319947/25000000000000000:ℚ) (840911040370,843952714066)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (429247217480,435520273002), powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661)⟩ ![
    ⟨⟨powerIntervalFromScaled (17845870711/20557977600:ℚ) (7356469821792,7366884894536), powerIntervalFromScaled (2635562011/3023232000:ℚ) (7424578888400,7434774633087)⟩,⟨powerIntervalFromScaled (167549675512568731/500000000000000000:ℚ) (2019977553965,2024694818480), powerIntervalFromScaled (350367882071470461/1000000000000000000:ℚ) (2156035476550,2160865055752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37350239243/51394944000:ℚ) (5002411223163,5018404455704), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5084682869534,5100555692782)⟩,⟨powerIntervalFromScaled (284260622527818731/500000000000000000:ℚ) (4377271689224,4382548629954), powerIntervalFromScaled (585773741934370461/1000000000000000000:ℚ) (4572960459714,4578181304132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16373489049/17131648000:ℚ) (9064468371217,9068572241604), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9177704784116,9181334626029)⟩,⟨powerIntervalFromScaled (80221675865468731/500000000000000000:ℚ) (687725484062,690415511121), powerIntervalFromScaled (179568027128970461/1000000000000000000:ℚ) (810895078341,813871319624)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (369561987331,375221584661), powerIntervalFromScaled (13/64:ℚ) (314663617340,319719332196)⟩ ![
    ⟨⟨powerIntervalFromScaled (2635562011/3023232000:ℚ) (7424578888400,7434774633087), powerIntervalFromScaled (29996287731/34263296000:ℚ) (7493026502503,7502998937587)⟩,⟨powerIntervalFromScaled (335076743360663691/1000000000000000000:ℚ) (2019778186079,2024495276416), powerIntervalFromScaled (17487390484809277/50000000000000000:ℚ) (2150455539243,2155280764252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5084682869534,5100555692782), powerIntervalFromScaled (37913903873/51394944000:ℚ) (5167678575819,5183423723734)⟩,⟨powerIntervalFromScaled (567034264745963691/1000000000000000000:ℚ) (4360532585148,4365813740049), powerIntervalFromScaled (29186870579139277/50000000000000000:ℚ) (4549722431410,4554950586477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9177704784116,9181334626029), powerIntervalFromScaled (16561377259/17131648000:ℚ) (9291699541898,9294845704961)⟩,⟨powerIntervalFromScaled (155892066623263691/1000000000000000000:ℚ) (659373408143,661993178312), powerIntervalFromScaled (8721761006229277/50000000000000000:ℚ) (777210912077,780111787458)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (314663617340,319719332196), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (29996287731/34263296000:ℚ) (7493026502503,7502998937587), powerIntervalFromScaled (22592154503/25697472000:ℚ) (7561812907579,7571558034490)⟩,⟨powerIntervalFromScaled (83619941794647319/250000000000000000:ℚ) (2014515947602,2019228430187), powerIntervalFromScaled (4357010453858713/12500000000000000:ℚ) (2139786919063,2144603760156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37913903873/51394944000:ℚ) (5167678575819,5183423723734), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5251399261014,5267009404787)⟩,⟨powerIntervalFromScaled (141233657537222319/250000000000000000:ℚ) (4336931355672,4342218293076), powerIntervalFromScaled (7263695362213713/12500000000000000:ℚ) (4519631044378,4524868408916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16561377259/17131648000:ℚ) (9291699541898,9294845704961), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9406453378294,9409106160159)⟩,⟨powerIntervalFromScaled (37681238652922319/250000000000000000:ℚ) (627646814857,630185848558), powerIntervalFromScaled (2108669154614963/12500000000000000:ℚ) (740071418956,742886719516)⟩⟩]))

private theorem secondLRRLLChecked : secondLRRLL.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  by decide +kernel

private def secondLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (11/64:ℚ) (218983596033,222874024921)⟩ ![
    ⟨⟨powerIntervalFromScaled (22592154503/25697472000:ℚ) (7561812907579,7571558034490), powerIntervalFromScaled (90748372831/102789888000:ℚ) (7630938346254,7640452149450)⟩,⟨powerIntervalFromScaled (66662956080586097/200000000000000000:ℚ) (2004259317898,2008962761804), powerIntervalFromScaled (346814148101054623/1000000000000000000:ℚ) (2124118104622,2128922491559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5251399261014,5267009404787), powerIntervalFromScaled (38477568503/51394944000:ℚ) (5335845838464,5351313586838)⟩,⟨powerIntervalFromScaled (112445727332826097/200000000000000000:ℚ) (4306574120774,4311868220482), powerIntervalFromScaled (577855512757554623/1000000000000000000:ℚ) (4482810702081,4488058937928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9406453378294,9409106160159), powerIntervalFromScaled (16749265469/17131648000:ℚ) (9521967023584,9524116670145)⟩,⟨powerIntervalFromScaled (28989665666686097/200000000000000000:ℚ) (592769697020,595217265492), powerIntervalFromScaled (162350101029554623/1000000000000000000:ℚ) (699715255169,702434474786)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/64:ℚ) (218983596033,222874024921), powerIntervalFromScaled (5/32:ℚ) (178069466051,181405836660)⟩ ![
    ⟨⟨powerIntervalFromScaled (90748372831/102789888000:ℚ) (7630938346254,7640452149450), powerIntervalFromScaled (607520851/685265920:ℚ) (7700403060308,7709681507326)⟩,⟨powerIntervalFromScaled (331588568351083751/1000000000000000000:ℚ) (1989092119237,1993782056486), powerIntervalFromScaled (344515449757494781/1000000000000000000:ℚ) (2103553065548,2108340850431)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38477568503/51394944000:ℚ) (5335845838464,5351313586838), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5421019215934,5436337115524)⟩,⟨powerIntervalFromScaled (558923007531283751/1000000000000000000:ℚ) (4269581566297,4274883971849), powerIntervalFromScaled (574024700536494781/1000000000000000000:ℚ) (4439400923377,4444661409464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16749265469/17131648000:ℚ) (9521967023584,9524116670145), powerIntervalFromScaled (8421604787/8565824000:ℚ) (9638241204640,9639877910230)⟩,⟨powerIntervalFromScaled (138568928060683751/1000000000000000000:ℚ) (554994832520,557339943870), powerIntervalFromScaled (155412582024494781/1000000000000000000:ℚ) (656408536348,659020857879)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (178069466051,181405836660), powerIntervalFromScaled (9/64:ℚ) (141675809227,144482443077)⟩ ![
    ⟨⟨powerIntervalFromScaled (607520851/685265920:ℚ) (7700403060308,7709681507326), powerIntervalFromScaled (91507882469/102789888000:ℚ) (7770207290684,7779246332187)⟩,⟨powerIntervalFromScaled (16465420599349423/50000000000000000:ℚ) (1969113723806,1973785612106), powerIntervalFromScaled (341673054638480437/1000000000000000000:ℚ) (2078211636484,2082978559462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5421019215934,5436337115524), powerIntervalFromScaled (39041233133/51394944000:ℚ) (5506920295690,5522080831297)⟩,⟨powerIntervalFromScaled (27751248103799423/50000000000000000:ℚ) (4226089405265,4231400978011), powerIntervalFromScaled (569611439075880437/1000000000000000000:ℚ) (4389557012843,4394830801265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8421604787/8565824000:ℚ) (9638241204640,9639877910230), powerIntervalFromScaled (16937153679/17131648000:ℚ) (9755276644958,9756390552553)⟩,⟨powerIntervalFromScaled (6579699497519423/50000000000000000:ℚ) (514606146731,516837542381), powerIntervalFromScaled (147889240205280437/1000000000000000000:ℚ) (610446989495,612941280932)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/64:ℚ) (141675809227,144482443077), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (91507882469/102789888000:ℚ) (7770207290684,7779246332187), powerIntervalFromScaled (11485954661/12848736000:ℚ) (7840351277494,7849146847321)⟩,⟨powerIntervalFromScaled (326482174644549787/1000000000000000000:ℚ) (1944439417435,1949088605699), powerIntervalFromScaled (84574000463552149/250000000000000000:ℚ) (2048230114333,2052971772633)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39041233133/51394944000:ℚ) (5506920295690,5522080831297), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5593549974567,5608545569490)⟩,⟨powerIntervalFromScaled (550542302427649787/1000000000000000000:ℚ) (4176249020948,4181570296097), powerIntervalFromScaled (141156175338402149/250000000000000000:ℚ) (4333450993425,4338738767729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16937153679/17131648000:ℚ) (9755276644958,9756390552553), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9873074064689,9873655266111)⟩,⟨powerIntervalFromScaled (124031332765549787/1000000000000000000:ℚ) (471921785508,474027950118), powerIntervalFromScaled (34947266606702149/250000000000000000:ℚ) (562158714344,564523537719)⟩⟩]))

private theorem secondLRRLRChecked : secondLRRLR.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split secondLRRLL secondLRRLR

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split secondLRRLLChecked secondLRRLRChecked

private def secondLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (3/32:ℚ) (58772974346,60180800055)⟩ ![
    ⟨⟨powerIntervalFromScaled (11485954661/12848736000:ℚ) (7840351277494,7849146847321), powerIntervalFromScaled (46323573463/51394944000:ℚ) (7981659476732,7989955837673)⟩,⟨powerIntervalFromScaled (316061158469727943/1000000000000000000:ℚ) (1854315748242,1858878095798), powerIntervalFromScaled (168513551353287963/500000000000000000:ℚ) (2037000500449,2041732531444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5593549974567,5608545569490), powerIntervalFromScaled (19943365039/25697472000:ℚ) (5768998690310,5783641429285)⟩,⟨powerIntervalFromScaled (536692599308527943/1000000000000000000:ℚ) (4023449666813,4028795236812), powerIntervalFromScaled (280853616499637963/500000000000000000:ℚ) (4300732503254,4306027945472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9873074064689,9873655266111), powerIntervalFromScaled (8609492997/8565824000:ℚ) (10110443567397,10110957706507)⟩,⟨powerIntervalFromScaled (103960971586327943/1000000000000000000:ℚ) (364516930427,366281666946), powerIntervalFromScaled (66877411993537963/500000000000000000:ℚ) (527015138380,529281949114)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (58772974346,60180800055), powerIntervalFromScaled (1/16:ℚ) (24381456032,25066912063)⟩ ![
    ⟨⟨powerIntervalFromScaled (46323573463/51394944000:ℚ) (7981659476732,7989955837673), powerIntervalFromScaled (7783888047/8565824000:ℚ) (8124329562509,8132110249240)⟩,⟨powerIntervalFromScaled (61538489286919541/200000000000000000:ℚ) (1782928339142,1787417375230), powerIntervalFromScaled (10211705622235231/31250000000000000:ℚ) (1946987675920,1951639229612)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19943365039/25697472000:ℚ) (5768998690310,5783641429285), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5947372431947,5961631277759)⟩,⟨powerIntervalFromScaled (104948068716539541/200000000000000000:ℚ) (3893042192200,3898401815534), powerIntervalFromScaled (17126270579803981/31250000000000000:ℚ) (4148516006003,4153842305033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8609492997/8565824000:ℚ) (10110443567397,10110957706507), powerIntervalFromScaled (4351718551/4282912000:ℚ) (10350248104436,10351897825756)⟩,⟨powerIntervalFromScaled (17142737756599541/200000000000000000:ℚ) (274847593380,276291957811), powerIntervalFromScaled (1779627669453553/15625000000000000:ℚ) (416588993762,418524321604)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (24381456032,25066912063), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (7783888047/8565824000:ℚ) (8124329562509,8132110249240), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (282816993506567553/1000000000000000000:ℚ) (1576060420764,1580312805715), powerIntervalFromScaled (157628521874662769/500000000000000000:ℚ) (1847417990420,1851973431919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5947372431947,5961631277759), powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680)⟩,⟨powerIntervalFromScaled (492231340825567553/1000000000000000000:ℚ) (3545316661739,3550682006506), powerIntervalFromScaled (266476378402762769/500000000000000000:ℚ) (3982499315225,3987849971640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/4282912000:ℚ) (10350248104436,10351897825756), powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462)⟩,⟨powerIntervalFromScaled (40566227047367553/1000000000000000000:ℚ) (92001812683,92633020006), powerIntervalFromScaled (46332594778312769/500000000000000000:ℚ) (308061393200,309628784195)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (4081821433/4282912000:ℚ) (9009054742112,9013388223450)⟩,⟨powerIntervalFromScaled (45270235531/200000000000:ℚ) (1137813474143,1141425640125), powerIntervalFromScaled (298946963039672057/1000000000000000000:ℚ) (1709281758324,1713690786916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6312922857947,6326318885680), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7079426147247,7090703224920)⟩,⟨powerIntervalFromScaled (104654919377/250000000000:ℚ) (2797281275394,2802482921422), powerIntervalFromScaled (509030971968272057/1000000000000000000:ℚ) (3723725315416,3729093646640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462), powerIntervalFromScaled (2316775433/2141456000:ℚ) (11852706572137,11862037178826)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (292568589413/5000000000000:ℚ) (157232986186,158188053190)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/4282912000:ℚ) (9009054742112,9013388223450), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9626344171592,9628033657549)⟩,⟨powerIntervalFromScaled (44314975830622851/250000000000000000:ℚ) (795692020101,798634504060), powerIntervalFromScaled (56648886286031531/200000000000000000:ℚ) (1579546406578,1583803094076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7079426147247,7090703224920), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7893485021601,7902094243076)⟩,⟨powerIntervalFromScaled (87463461192447851/250000000000000000:ℚ) (2151409408417,2156235379255), powerIntervalFromScaled (95241458183331531/200000000000000000:ℚ) (3377750294273,3383100917485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/2141456000:ℚ) (11852706572137,11862037178826), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12915316982587,12930622855254)⟩,⟨powerIntervalFromScaled (224150314468469/200000000000000000:ℚ) (482549050,489594185), powerIntervalFromScaled (38249754112002149/250000000000000000:ℚ) (641548768318,644123460921)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305)⟩ ![
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9626344171592,9628033657549), powerIntervalFromScaled (50880631291/51394944000:ℚ) (9784117143164,9785101227834)⟩,⟨powerIntervalFromScaled (204862482652369097/1000000000000000000:ℚ) (983320376185,986652027775), powerIntervalFromScaled (47574409733892709/200000000000000000:ℚ) (1223526870414,1227281150549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7893485021601,7902094243076), powerIntervalFromScaled (23325352819/25697472000:ℚ) (8104478408399,8112331539778)⟩,⟨powerIntervalFromScaled (372139451457969097/1000000000000000000:ℚ) (2354823483153,2359794825765), powerIntervalFromScaled (82231592733712709/200000000000000000:ℚ) (2724639406544,2729810716412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12915316982587,12930622855254), powerIntervalFromScaled (9736822257/8565824000:ℚ) (13188636116891,13205546137986)⟩,⟨powerIntervalFromScaled (18205046486007291/200000000000000000:ℚ) (300118148095,301656616063), powerIntervalFromScaled (137182008362830903/1000000000000000000:ℚ) (546887116206,549209755270)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (637574284990,645713501305), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (50880631291/51394944000:ℚ) (9784117143164,9785101227834), powerIntervalFromScaled (100510561/100774400:ℚ) (9943273899550,9943534570724)⟩,⟨powerIntervalFromScaled (20523515747163731/100000000000000000:ℚ) (985938431216,989275117219), powerIntervalFromScaled (120351727792978891/500000000000000000:ℚ) (1244891637898,1248679950685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23325352819/25697472000:ℚ) (8104478408399,8112331539778), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8318475761470,8325536275851)⟩,⟨powerIntervalFromScaled (36703498695893731/100000000000000000:ℚ) (2307720152532,2312660198508), powerIntervalFromScaled (204333664531228891/500000000000000000:ℚ) (2700527385830,2705688005265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9736822257/8565824000:ℚ) (13188636116891,13205546137986), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13465031459610,13483590509117)⟩,⟨powerIntervalFromScaled (49874220893371109/500000000000000000:ℚ) (343112650945,344804190203), powerIntervalFromScaled (14877043636766269/100000000000000000:ℚ) (615775615886,618283843626)⟩⟩])

private theorem secondRLRLLChecked : secondRLRLL.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) false)=true :=
  by decide +kernel

private def secondRLRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (100510561/100774400:ℚ) (9943273899550,9943534570724), powerIntervalFromScaled (51640140929/51394944000:ℚ) (10103335312122,10103816191124)⟩,⟨powerIntervalFromScaled (25959537352847887/125000000000000000:ℚ) (1003141894243,1006511410369), powerIntervalFromScaled (122843488032959483/500000000000000000:ℚ) (1282778410344,1286625762983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8318475761470,8325536275851), powerIntervalFromScaled (23889017449/25697472000:ℚ) (8535483220528,8541714159241)⟩,⟨powerIntervalFromScaled (45485812751385387/125000000000000000:ℚ) (2278816943077,2283737092232), powerIntervalFromScaled (204083394936959483/500000000000000000:ℚ) (2695689819785,2700848256671)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13465031459610,13483590509117), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13744507740520,13764761067595)⟩,⟨powerIntervalFromScaled (53244389970040517/500000000000000000:ℚ) (377556159852,379364578526), powerIntervalFromScaled (19802273603039613/125000000000000000:ℚ) (675063172164,677722037274)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (23/64:ℚ) (1085272655341,1096436240894)⟩ ![
    ⟨⟨powerIntervalFromScaled (51640140929/51394944000:ℚ) (10103335312122,10103816191124), powerIntervalFromScaled (34553345559/34263296000:ℚ) (10183748962598,10184607456657)⟩,⟨powerIntervalFromScaled (220360556484420407/1000000000000000000:ℚ) (1094029836290,1097565810885), powerIntervalFromScaled (120500243618587743/500000000000000000:ℚ) (1247139705141,1250931567647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23889017449/25697472000:ℚ) (8535483220528,8541714159241), powerIntervalFromScaled (48059867213/51394944000:ℚ) (8645117641872,8650919799305)⟩,⟨powerIntervalFromScaled (373729322219620407/1000000000000000000:ℚ) (2369555993431,2374536841113), powerIntervalFromScaled (198892848198287743/500000000000000000:ℚ) (2595981258669,2601091855674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13744507740520,13764761067595), powerIntervalFromScaled (19943365039/17131648000:ℚ) (13885402700492,13906520249475)⟩,⟨powerIntervalFromScaled (61558377801312257/500000000000000000:ℚ) (466839613129,468930500589), powerIntervalFromScaled (151830722797379593/1000000000000000000:ℚ) (634394635483,636951033151)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1085272655341,1096436240894), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (34553345559/34263296000:ℚ) (10183748962598,10184607456657), powerIntervalFromScaled (13004973937/12848736000:ℚ) (10264505067852,10265745757523)⟩,⟨powerIntervalFromScaled (223500536317849229/1000000000000000000:ℚ) (1116911205717,1120487310983), powerIntervalFromScaled (244864400121417087/1000000000000000000:ℚ) (1276500112341,1280337795655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48059867213/51394944000:ℚ) (8645117641872,8650919799305), powerIntervalFromScaled (355453673/377904000:ℚ) (8755506864743,8760870840937)⟩,⟨powerIntervalFromScaled (373988027976449229/1000000000000000000:ℚ) (2371956035217,2376938418666), powerIntervalFromScaled (398727532194017087/1000000000000000000:ℚ) (2604978280536,2610093420493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19943365039/17131648000:ℚ) (13885402700492,13906520249475), powerIntervalFromScaled (2504663643/2141456000:ℚ) (14027069651579,14049062872083)⟩,⟨powerIntervalFromScaled (125300973667982913/1000000000000000000:ℚ) (479005790253,481133116198), powerIntervalFromScaled (154831175138150771/1000000000000000000:ℚ) (652819110058,655422387675)⟩⟩]))

private theorem secondRLRLRChecked : secondRLRLR.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) true)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split secondRLRLL secondRLRLR

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRLRLLChecked secondRLRLRChecked

private def secondRLRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621)⟩ ![
    ⟨⟨powerIntervalFromScaled (13004973937/12848736000:ℚ) (10264505067852,10265745757523), powerIntervalFromScaled (20883909263/20557977600:ℚ) (10345603828309,10347231309522)⟩,⟨powerIntervalFromScaled (45438631422048281/200000000000000000:ℚ) (1144010690889,1147633440067), powerIntervalFromScaled (249283695498508549/1000000000000000000:ℚ) (1310344477427,1314233756872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8755506864743,8760870840937), powerIntervalFromScaled (48623531843/51394944000:ℚ) (8866651639792,8871567981811)⟩,⟨powerIntervalFromScaled (74951897976268281/200000000000000000:ℚ) (2379117535301,2384104480287), powerIntervalFromScaled (400183515809408549/1000000000000000000:ℚ) (2618906140885,2624028224208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (14027069651579,14049062872083), powerIntervalFromScaled (20131253249/17131648000:ℚ) (14169509174473,14192389561569)⟩,⟨powerIntervalFromScaled (126972762874191451/1000000000000000000:ℚ) (488384373261,490539479543), powerIntervalFromScaled (31464533618891719/200000000000000000:ℚ) (668244549276,670886490332)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1300526707550,1312809391621), powerIntervalFromScaled (51/128:ℚ) (1357630693458,1370181331189)⟩ ![
    ⟨⟨powerIntervalFromScaled (20883909263/20557977600:ℚ) (10345603828309,10347231309522), powerIntervalFromScaled (209218847449/205579776000:ℚ) (10386281766703,10388104371957)⟩,⟨powerIntervalFromScaled (4710773181760119/20000000000000000:ℚ) (1206008178801,1209734146630), powerIntervalFromScaled (247643595705952341/1000000000000000000:ℚ) (1297751381610,1301621613667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48623531843/51394944000:ℚ) (8866651639792,8871567981811), powerIntervalFromScaled (97528896001/102789888000:ℚ) (8922507592969,8927196556556)⟩,⟨powerIntervalFromScaled (7632588812562119/20000000000000000:ℚ) (2443191741374,2448218109835), powerIntervalFromScaled (395538814557652341/1000000000000000000:ℚ) (2574557426356,2579657022175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20131253249/17131648000:ℚ) (14169509174473,14192389561569), powerIntervalFromScaled (2373908859/2015488000:ℚ) (14241018831191,14264347126399)⟩,⟨powerIntervalFromScaled (134746938910447659/1000000000000000000:ℚ) (532743797834,535026813293), powerIntervalFromScaled (3041712327123881/20000000000000000:ℚ) (635953328979,638513722626)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/128:ℚ) (1357630693458,1370181331189), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (209218847449/205579776000:ℚ) (10386281766703,10388104371957), powerIntervalFromScaled (17466550189/17131648000:ℚ) (10427045443778,10429064327805)⟩,⟨powerIntervalFromScaled (118941111445032601/500000000000000000:ℚ) (1223603431640,1227357834699), powerIntervalFromScaled (125097212081250621/500000000000000000:ℚ) (1317353877186,1321253681848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97528896001/102789888000:ℚ) (8922507592969,8927196556556), powerIntervalFromScaled (24452682079/25697472000:ℚ) (8978552714045,8983011916196)⟩,⟨powerIntervalFromScaled (191243732025482601/500000000000000000:ℚ) (2451232074303,2456263215314), powerIntervalFromScaled (198285920767950621/500000000000000000:ℚ) (2584400275424,2589504957739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2373908859/2015488000:ℚ) (14241018831191,14264347126399), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14312721847587,14336500941655)⟩,⟨powerIntervalFromScaled (67639641143149379/500000000000000000:ℚ) (535825718009,538117414000), powerIntervalFromScaled (76430719247467399/500000000000000000:ℚ) (640704981398,643277522315)⟩⟩]))

private theorem secondRLRRLLChecked : secondRLRRLL.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) false)=true :=
  by decide +kernel

private def secondRLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (53/128:ℚ) (1475818679398,1488889077353)⟩ ![
    ⟨⟨powerIntervalFromScaled (17466550189/17131648000:ℚ) (10427045443778,10429064327805), powerIntervalFromScaled (209978357087/205579776000:ℚ) (10467894884416,10470111203860)⟩,⟨powerIntervalFromScaled (240366537354935681/1000000000000000000:ℚ) (1242343245541,1246127527221), powerIntervalFromScaled (252885987986220457/1000000000000000000:ℚ) (1338138441750,1342069137101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24452682079/25697472000:ℚ) (8978552714045,8983011916196), powerIntervalFromScaled (98092560631/102789888000:ℚ) (9034787095837,9039014146991)⟩,⟨powerIntervalFromScaled (383476243041835681/1000000000000000000:ℚ) (2460508047275,2465544646481), powerIntervalFromScaled (397735260959520457/1000000000000000000:ℚ) (2595499744841,2600610097430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14312721847587,14336500941655), powerIntervalFromScaled (40544338813/34263296000:ℚ) (14384618295610,14408851084925)⟩,⟨powerIntervalFromScaled (135681652394679543/1000000000000000000:ℚ) (538158907761,540457158160), powerIntervalFromScaled (153507450751564319/1000000000000000000:ℚ) (644670121865,647252759937)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/128:ℚ) (1475818679398,1488889077353), powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009)⟩ ![
    ⟨⟨powerIntervalFromScaled (209978357087/205579776000:ℚ) (10467894884416,10470111203860), powerIntervalFromScaled (105179055953/102789888000:ℚ) (10508830113460,10511245026873)⟩,⟨powerIntervalFromScaled (121496046984866531/500000000000000000:ℚ) (1262246170761,1266061733521), powerIntervalFromScaled (255718740457791921/1000000000000000000:ℚ) (1360124160022,1364087018237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98092560631/102789888000:ℚ) (9034787095837,9039014146991), powerIntervalFromScaled (49187196473/51394944000:ℚ) (9091210830943,9095203334987)⟩,⟨powerIntervalFromScaled (192298131579166531/500000000000000000:ℚ) (2471028607080,2476071335078), powerIntervalFromScaled (399029519315691921/1000000000000000000:ℚ) (2607865140775,2612981728807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40544338813/34263296000:ℚ) (14384618295610,14408851084925), powerIntervalFromScaled (20319141459/17131648000:ℚ) (14456708247067,14481397633649)⟩,⟨powerIntervalFromScaled (135953600661608079/1000000000000000000:ℚ) (539737647035,542040324041), powerIntervalFromScaled (77011583353933469/500000000000000000:ℚ) (647841071826,650431758993)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1536911374179,1550233033009), powerIntervalFromScaled (55/128:ℚ) (1599342220042,1612909035636)⟩ ![
    ⟨⟨powerIntervalFromScaled (105179055953/102789888000:ℚ) (10508830113460,10511245026873), powerIntervalFromScaled (2809838223/2741063680:ℚ) (10549851155716,10552465823557)⟩,⟨powerIntervalFromScaled (245759376399091651/1000000000000000000:ℚ) (1283331471332,1287179673598), powerIntervalFromScaled (64673281923409021/250000000000000000:ℚ) (1383330795236,1387327039478)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49187196473/51394944000:ℚ) (9091210830943,9095203334987), powerIntervalFromScaled (98656225261/102789888000:ℚ) (9147824011739,9151579566026)⟩,⟨powerIntervalFromScaled (385848002152191651/1000000000000000000:ℚ) (2482803221912,2487852731762), powerIntervalFromScaled (100113763986334021/250000000000000000:ℚ) (2621506278307,2626629645871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20319141459/17131648000:ℚ) (14456708247067,14481397633649), powerIntervalFromScaled (40732227023/34263296000:ℚ) (14528991773628,14554140665117)⟩,⟨powerIntervalFromScaled (34023671416765979/250000000000000000:ℚ) (540557263136,542862235590), powerIntervalFromScaled (154408107756908349/1000000000000000000:ℚ) (650211141173,652807829665)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/128:ℚ) (1599342220042,1612909035636), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (2809838223/2741063680:ℚ) (10549851155716,10552465823557), powerIntervalFromScaled (26389702693/25697472000:ℚ) (10590958035951,10593773620583)⟩,⟨powerIntervalFromScaled (124334430376808149/500000000000000000:ℚ) (1305619114052,1309501267073), powerIntervalFromScaled (261809588888390799/1000000000000000000:ℚ) (1407778777578,1411809578870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98656225261/102789888000:ℚ) (9147824011739,9151579566026), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9204626730380,9208142925741)⟩,⟨powerIntervalFromScaled (193615965118908149/500000000000000000:ℚ) (2495841885949,2500898810652), powerIntervalFromScaled (402012303286090799/1000000000000000000:ℚ) (2636433484705,2641564152312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40732227023/34263296000:ℚ) (14528991773628,14554140665117), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14601468946820,14627080256472)⟩,⟨powerIntervalFromScaled (136104472902809201/1000000000000000000:ℚ) (540614135483,542919267148), powerIntervalFromScaled (77330901417641851/500000000000000000:ℚ) (651774629970,654375270503)⟩⟩]))

private theorem secondRLRRLRChecked : secondRLRRLR.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) true)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split secondRLRRLL secondRLRRLR

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRLRRLLChecked secondRLRRLRChecked

private def secondRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (57/128:ℚ) (1728235025894,1742272788979)⟩ ![
    ⟨⟨powerIntervalFromScaled (26389702693/25697472000:ℚ) (10590958035951,10593773620583), powerIntervalFromScaled (12441022139/12092928000:ℚ) (10632150778895,10635168444583)⟩,⟨powerIntervalFromScaled (31465126980428177/125000000000000000:ℚ) (1329129756679,1333047121358), powerIntervalFromScaled (265068556545272851/1000000000000000000:ℚ) (1433489192006,1437555666071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9204626730380,9208142925741), powerIntervalFromScaled (99219889891/102789888000:ℚ) (9261619078807,9264893499563)⟩,⟨powerIntervalFromScaled (48593563793178177/125000000000000000:ℚ) (2510155123114,2515220073076), powerIntervalFromScaled (403701687102372851/1000000000000000000:ℚ) (2652657601974,2657796064044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14601468946820,14627080256472), powerIntervalFromScaled (40920115233/34263296000:ℚ) (14674139838035,14700216484706)⟩,⟨powerIntervalFromScaled (135982534541627149/1000000000000000000:ℚ) (539905702793,542208850611), powerIntervalFromScaled (19347973521109323/125000000000000000:ℚ) (652526832182,655129372107)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/128:ℚ) (1728235025894,1742272788979), powerIntervalFromScaled (29/64:ℚ) (1794705161780,1808968196785)⟩ ![
    ⟨⟨powerIntervalFromScaled (12441022139/12092928000:ℚ) (10632150778895,10635168444583), powerIntervalFromScaled (35312855197/34263296000:ℚ) (10673429409243,10676650322150)⟩,⟨powerIntervalFromScaled (127458151710020243/500000000000000000:ℚ) (1353884735430,1357838519118), powerIntervalFromScaled (53694091338749533/200000000000000000:ℚ) (1460483765501,1464586969571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99219889891/102789888000:ℚ) (9261619078807,9264893499563), powerIntervalFromScaled (49750861103/51394944000:ℚ) (9318801148740,9321831372717)⟩,⟨powerIntervalFromScaled (195199099181670243/500000000000000000:ℚ) (2525753990090,2530827550556), powerIntervalFromScaled (81104725340509533/200000000000000000:ℚ) (2670189988697,2675336711021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40920115233/34263296000:ℚ) (14674139838035,14700216484706), powerIntervalFromScaled (20507029669/17131648000:ℚ) (14747004518525,14773549426670)⟩,⟨powerIntervalFromScaled (27145689844050467/200000000000000000:ℚ) (538430472766,540729485085), powerIntervalFromScaled (77386803515979757/500000000000000000:ℚ) (652464041399,655066422819)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1794705161780,1808968196785), powerIntervalFromScaled (59/128:ℚ) (1862529804506,1877010969521)⟩ ![
    ⟨⟨powerIntervalFromScaled (35312855197/34263296000:ℚ) (10673429409243,10676650322150), powerIntervalFromScaled (212256886001/205579776000:ℚ) (10714793951649,10718219279837)⟩,⟨powerIntervalFromScaled (12912758920253441/50000000000000000:ℚ) (1379906051870,1383897405128), powerIntervalFromScaled (272015709097613649/1000000000000000000:ℚ) (1488784853847,1492925783453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49750861103/51394944000:ℚ) (9318801148740,9321831372717), powerIntervalFromScaled (99783554521/102789888000:ℚ) (9376173031684,9378956630223)⟩,⟨powerIntervalFromScaled (19609072168323441/50000000000000000:ℚ) (2542650078571,2547732807040), powerIntervalFromScaled (407478535147913649/1000000000000000000:ℚ) (2689042521222,2694197938404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20507029669/17131648000:ℚ) (14747004518525,14773549426670), powerIntervalFromScaled (41108003443/34263296000:ℚ) (14820063059406,14847079159062)⟩,⟨powerIntervalFromScaled (135341801830586351/1000000000000000000:ℚ) (536188034293,538480749077), powerIntervalFromScaled (7731540475871559/50000000000000000:ℚ) (651583558591,654183716446)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/128:ℚ) (1862529804506,1877010969521), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (212256886001/205579776000:ℚ) (10714793951649,10718219279837), powerIntervalFromScaled (10631832041/10278988800:ℚ) (10756244430732,10759875344158)⟩,⟨powerIntervalFromScaled (130869044554268557/500000000000000000:ℚ) (1407216359277,1411246372605), powerIntervalFromScaled (68926181863124217/250000000000000000:ℚ) (1518415428025,1522595013757)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99783554521/102789888000:ℚ) (9376173031684,9378956630223), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9433734818930,9436269356903)⟩,⟨powerIntervalFromScaled (197049343917018557/500000000000000000:ℚ) (2560855516783,2565947940396), powerIntervalFromScaled (102391704862249217/250000000000000000:ℚ) (2709227594176,2714392107056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41108003443/34263296000:ℚ) (14820063059406,14847079159062), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14893315531656,14920805758441)⟩,⟨powerIntervalFromScaled (33705545830800783/250000000000000000:ℚ) (533179072320,535463315351), powerIntervalFromScaled (77177476159881443/500000000000000000:ℚ) (649883701936,652479562062)⟩⟩]))

private theorem secondRLRRRLChecked : secondRLRRRL.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (31/64:ℚ) (2074169921543,2089260121869)⟩ ![
    ⟨⟨powerIntervalFromScaled (10631832041/10278988800:ℚ) (10756244430732,10759875344158), powerIntervalFromScaled (106698075229/102789888000:ℚ) (10839403297223,10843448898554)⟩,⟨powerIntervalFromScaled (130591220869554897/500000000000000000:ℚ) (1402848053917,1406871935933), powerIntervalFromScaled (287669331609845261/1000000000000000000:ℚ) (1615776641739,1620077385558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9433734818930,9436269356903), powerIntervalFromScaled (50314525733/51394944000:ℚ) (9549428470424,9551457556059)⟩,⟨powerIntervalFromScaled (195190787994304897/500000000000000000:ℚ) (2525596662329,2530670136654), powerIntervalFromScaled (419920292790045261/1000000000000000000:ℚ) (2810004896838,2815211571119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14893315531656,14920805758441), powerIntervalFromScaled (20694917879/17131648000:ℚ) (15040402553501,15068849863651)⟩,⟨powerIntervalFromScaled (126037778482554739/1000000000000000000:ℚ) (483132103872,485271685167), powerIntervalFromScaled (80678827385295103/500000000000000000:ℚ) (693466500811,696170543836)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2074169921543,2089260121869), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (106698075229/102789888000:ℚ) (10839403297223,10843448898554), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10922906204927,10927371196662)⟩,⟨powerIntervalFromScaled (268854948216282567/1000000000000000000:ℚ) (1463544771973,1467652094735), powerIntervalFromScaled (296077375836511849/1000000000000000000:ℚ) (1685331812690,1689713833977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50314525733/51394944000:ℚ) (9549428470424,9551457556059), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9665882829288,9667396644742)⟩,⟨powerIntervalFromScaled (394852403408282567/1000000000000000000:ℚ) (2568023765509,2573119954617), powerIntervalFromScaled (425074858516411849/1000000000000000000:ℚ) (2860610105079,2865835949836)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20694917879/17131648000:ℚ) (15040402553501,15068849863651), powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857)⟩,⟨powerIntervalFromScaled (124022549791288151/1000000000000000000:ℚ) (471872897039,473978915071), powerIntervalFromScaled (160176167303217433/1000000000000000000:ℚ) (686050655455,688736580457)⟩⟩])

private theorem secondRLRRRRChecked : secondRLRRRR.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split secondRLRRRL secondRLRRRR

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRRLChecked secondRLRRRRChecked

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (33/64:ℚ) (2375552900219,2391340209056)⟩ ![
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10922906204927,10927371196662), powerIntervalFromScaled (107457584867/102789888000:ℚ) (11006753349472,11011642449181)⟩,⟨powerIntervalFromScaled (55422101172584327/200000000000000000:ℚ) (1529755307026,1533949462491), powerIntervalFromScaled (4766694117849001/15625000000000000:ℚ) (1760728056457,1765193450972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9665882829288,9667396644742), powerIntervalFromScaled (50878190363/51394944000:ℚ) (9783098618225,9784087294344)⟩,⟨powerIntervalFromScaled (79973204269324327/200000000000000000:ℚ) (2615867002693,2620987580172), powerIntervalFromScaled (13461586284569877/31250000000000000:ℚ) (2916861194524,2922106816783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857), powerIntervalFromScaled (20882806089/17131648000:ℚ) (15336906881655,15367303830319)⟩,⟨powerIntervalFromScaled (3795861590086373/31250000000000000:ℚ) (457719479954,459782748528), powerIntervalFromScaled (31691126450175673/200000000000000000:ℚ) (675296610430,677956053153)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2375552900219,2391340209056), powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991)⟩ ![
    ⟨⟨powerIntervalFromScaled (107457584867/102789888000:ℚ) (11006753349472,11011642449181), powerIntervalFromScaled (53918669843/51394944000:ℚ) (11090944925904,11096262866189)⟩,⟨powerIntervalFromScaled (285952438385896411/1000000000000000000:ℚ) (1601688188256,1605971942802), powerIntervalFromScaled (314645502850152079/1000000000000000000:ℚ) (1842177594677,1846727764350)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50878190363/51394944000:ℚ) (9783098618225,9784087294344), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9901076556602,9901530173123)⟩,⟨powerIntervalFromScaled (405425707692496411/1000000000000000000:ℚ) (2669246792436,2674393074665), powerIntervalFromScaled (437010975974852079/1000000000000000000:ℚ) (2978884163470,2984149759261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20882806089/17131648000:ℚ) (15336906881655,15367303830319), powerIntervalFromScaled (616963241/503872000:ℚ) (15486325311766,15517714904028)⟩,⟨powerIntervalFromScaled (118369850368147921/1000000000000000000:ℚ) (440743637567,442754785437), powerIntervalFromScaled (156192765398003589/1000000000000000000:ℚ) (661234921717,663859358596)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2534537413525,2550619742991), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (53918669843/51394944000:ℚ) (11090944925904,11096262866189), powerIntervalFromScaled (27149212331/25697472000:ℚ) (11260362151722,11266552030922)⟩,⟨powerIntervalFromScaled (11474081859744029/40000000000000000:ℚ) (1609065308114,1613357981198), powerIntervalFromScaled (172011555125021437/500000000000000000:ℚ) (2099156646705,2103940844406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9901076556602,9901530173123), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10138675275755,10139321742678)⟩,⟨powerIntervalFromScaled (15983003012720029/40000000000000000:ℚ) (2613082973659,2618202167176), powerIntervalFromScaled (231504973590121437/500000000000000000:ℚ) (3241686599528,3247016374137)⟩⟩,
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15486325311766,15517714904028), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15787497497667,15820908245888)⟩,⟨powerIntervalFromScaled (47757464168078563/500000000000000000:ℚ) (322019387778,323636881131), powerIntervalFromScaled (6743343000119971/40000000000000000:ℚ) (739365804744,742179453516)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836)⟩ ![
    ⟨⟨powerIntervalFromScaled (27149212331/25697472000:ℚ) (11260362151722,11266552030922), powerIntervalFromScaled (18226059827/17131648000:ℚ) (11431159431250,11438240359261)⟩,⟨powerIntervalFromScaled (307426549394840817/1000000000000000000:ℚ) (1780674738336,1785161393002), powerIntervalFromScaled (91848676449554721/250000000000000000:ℚ) (2311029715829,2315972006258)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10138675275755,10139321742678), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10378837237221,10380624077046)⟩,⟨powerIntervalFromScaled (413188177616340817/1000000000000000000:ℚ) (2744344166419,2749523981404), powerIntervalFromScaled (119890848348729721/250000000000000000:ℚ) (3412632752085,3417987419655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15787497497667,15820908245888), powerIntervalFromScaled (10676263307/8565824000:ℚ) (16091787151565,16127267172583)⟩,⟨powerIntervalFromScaled (21329707199070279/250000000000000000:ℚ) (272997240925,274434584933), powerIntervalFromScaled (161476131937359183/1000000000000000000:ℚ) (694211537576,696917394408)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3226412273676,3243275376836), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (18226059827/17131648000:ℚ) (11431159431250,11438240359261), powerIntervalFromScaled (550579343/513949440:ℚ) (11603338304281,11611329509951)⟩,⟨powerIntervalFromScaled (82599083673767211/250000000000000000:ℚ) (1978637981673,1983318511130), powerIntervalFromScaled (39316672258655791/100000000000000000:ℚ) (2552000788583,2557088520361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10378837237221,10380624077046), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10622021293936,10624989198009)⟩,⟨powerIntervalFromScaled (107257591472317211/250000000000000000:ℚ) (2899636794289,2904876530091), powerIntervalFromScaled (49839894198945791/100000000000000000:ℚ) (3610493066300,3615860986130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676263307/8565824000:ℚ) (16091787151565,16127267172583), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16399198685117,16436796444059)⟩,⟨powerIntervalFromScaled (7289604944494209/100000000000000000:ℚ) (216859305855,218074281412), powerIntervalFromScaled (38037589678932789/250000000000000000:ℚ) (636349426156,638910834377)⟩⟩])

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (550579343/513949440:ℚ) (11603338304281,11611329509951), powerIntervalFromScaled (9302907323/8565824000:ℚ) (11951846945361,11961716865807)⟩,⟨powerIntervalFromScaled (6763901693728861/20000000000000000:ℚ) (2047336293908,2052077189221), powerIntervalFromScaled (469350447360417887/1000000000000000000:ℚ) (3306835743470,3312176519029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10622021293936,10624989198009), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11117476403678,11122930102767)⟩,⟨powerIntervalFromScaled (8441475219808861/20000000000000000:ℚ) (2831111910087,2836326740477), powerIntervalFromScaled (567482148394917887/1000000000000000000:ℚ) (4365572325479,4370852221436)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16399198685117,16436796444059), powerIntervalFromScaled (5479047811/4282912000:ℚ) (17023404875891,17065384888491)⟩,⟨powerIntervalFromScaled (10235590723182113/1000000000000000000:ℚ) (12270687324,12391225315), powerIntervalFromScaled (3443434351639139/20000000000000000:ℚ) (762501019460,765368318438)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (9302907323/8565824000:ℚ) (11951846945361,11961716865807), powerIntervalFromScaled (7072119197/6424368000:ℚ) (12305900216202,12317727179894)⟩,⟨powerIntervalFromScaled (396034139605162363/1000000000000000000:ℚ) (2579275480751,2584377521561), powerIntervalFromScaled (107659049429847779/200000000000000000:ℚ) (4041038795972,4046381994295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11117476403678,11122930102767), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11625081568614,11633188576191)⟩,⟨powerIntervalFromScaled (464487999975462363/1000000000000000000:ℚ) (3256837017134,3262169519034), powerIntervalFromScaled (124346460263507779/200000000000000000:ℚ) (4989413113264,4994474556030)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (17023404875891,17065384888491), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17660150722727,17706710975791)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (142864239984537637/1000000000000000000:ℚ) (580342573235,582756835390)⟩⟩])

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (7072119197/6424368000:ℚ) (12305900216202,12317727179894), powerIntervalFromScaled (28668231607/25697472000:ℚ) (12665510120044,12679373386694)⟩,⟨powerIntervalFromScaled (92760471668580489/200000000000000000:ℚ) (3249806236012,3255137485084), powerIntervalFromScaled (617225508117598481/1000000000000000000:ℚ) (4936590886411,4941675445270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11625081568614,11633188576191), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12144877039837,12155807979148)⟩,⟨powerIntervalFromScaled (103231779819500489/200000000000000000:ℚ) (3800255360246,3805621116144), powerIntervalFromScaled (685307372876398481/1000000000000000000:ℚ) (5753159634219,5757799772408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17660150722727,17706710975791), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18309470382770,18360811574050)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (20868292078539511/200000000000000000:ℚ) (366470325692,368241649073)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (28668231607/25697472000:ℚ) (12665510120044,12679373386694), powerIntervalFromScaled (4841331071/4282912000:ℚ) (13030688525522,13046668277354)⟩,⟨powerIntervalFromScaled (2115839801683913/3906250000000000:ℚ) (4077990804874,4083328657647), powerIntervalFromScaled (70627600416346589/100000000000000000:ℚ) (6012501749627,6016964154346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12144877039837,12155807979148), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12676902382506,12690830942301)⟩,⟨powerIntervalFromScaled (18038710085511929/31250000000000000:ℚ) (4475812371216,4481062623584), powerIntervalFromScaled (75833931218416589/100000000000000000:ℚ) (6671828172627,6675766845737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18309470382770,18360811574050), powerIntervalFromScaled (2880440063/2141456000:ℚ) (18971397532838,19027723039041)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14187997789086589/100000000000000000:ℚ) (574502598505,576901074869)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (4841331071/4282912000:ℚ) (13030688525522,13046668277354), powerIntervalFromScaled (5885548249/5139494400:ℚ) (13401447169927,13419624503146)⟩,⟨powerIntervalFromScaled (31486839787841413/50000000000000000:ℚ) (5083667739535,5088685915053), powerIntervalFromScaled (402786493889457473/500000000000000000:ℚ) (7288445979384,7291808618492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12676902382506,12690830942301), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13221196500945,13238299392680)⟩,⟨powerIntervalFromScaled (32393465340171413/50000000000000000:ℚ) (5299233498891,5304143219051), powerIntervalFromScaled (420475801040257473/500000000000000000:ℚ) (7761448186430,7764317053955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (18971397532838,19027723039041), powerIntervalFromScaled (5854824231/4282912000:ℚ) (19645965383972,19707481229655)⟩,⟨powerIntervalFromScaled (47556155296413/50000000000000000:ℚ) (379552848,385229112), powerIntervalFromScaled (105751043523657473/500000000000000000:ℚ) (1030292010079,1033712463815)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (5885548249/5139494400:ℚ) (13401447169927,13419624503146), powerIntervalFromScaled (232871063/200761500:ℚ) (13777797662348,13798254578794)⟩,⟨powerIntervalFromScaled (182045873722652027/250000000000000000:ℚ) (6287289207859,6291545516543), powerIntervalFromScaled (457617641503762769/500000000000000000:ℚ) (8784637481607,8786297673071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13221196500945,13238299392680), powerIntervalFromScaled (232871063/200761500:ℚ) (13777797662348,13798254578794)⟩,⟨powerIntervalFromScaled (182045873722652027/250000000000000000:ℚ) (6287289207859,6291545516543), powerIntervalFromScaled (466630174952862769/500000000000000000:ℚ) (9038892665984,9040224744842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5854824231/4282912000:ℚ) (19645965383972,19707481229655), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (16999200126677027/250000000000000000:ℚ) (195872688592,196999323712), powerIntervalFromScaled (145391730801512769/500000000000000000:ℚ) (1641429907571,1645761127131)⟩⟩]))

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T29Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T29Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T29Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T29Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T29Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T29Pack4Fast.wy smallRowParametersB6T29Pack4Fast.wz smallRowParametersB6T29Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB6T30Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(79/25:ℚ), (317/100:ℚ)⟩ : RatInterval),⟨![(12240313/100380750:ℚ),(379754819/1606092000:ℚ),(18788821/53536400:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(9786147273129/8000000000000:ℚ),(3034835273129/8000000000000:ℚ),(-203869/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/200761500:ℚ) (8267535942568,8274787447935), powerIntervalFromScaled (1262888051/1606092000:ℚ) (5935262406698,5949548102319)⟩,⟨powerIntervalFromScaled (296763120334787231/500000000000000000:ℚ) (4661771695577,4666963021400), powerIntervalFromScaled (55557974936103587/50000000000000000:ℚ) (11664644832514,11667268230747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4428524311776,4445178201051), powerIntervalFromScaled (7344457243/12848736000:ℚ) (2971019369307,2987682822506)⟩,⟨powerIntervalFromScaled (148550968465237231/500000000000000000:ℚ) (1693870653483,1698262360281), powerIntervalFromScaled (36409928701683587/50000000000000000:ℚ) (6287479681411,6291735841077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4428524311776,4445178201051), powerIntervalFromScaled (298356143/535364000:ℚ) (2811941164161,2828429584966)⟩,⟨powerIntervalFromScaled (140597058207937231/500000000000000000:ℚ) (1562847206700,1567083180942), powerIntervalFromScaled (36409928701683587/50000000000000000:ℚ) (6287479681411,6291735841077)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (1262888051/1606092000:ℚ) (5935262406698,5949548102319), powerIntervalFromScaled (527248807/803046000:ℚ) (4013166202408,4030086746190)⟩,⟨powerIntervalFromScaled (68386960407293411/100000000000000000:ℚ) (5735510135947,5740161759058), powerIntervalFromScaled (223719022643919511/200000000000000000:ℚ) (11778848440080,11781665164383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7344457243/12848736000:ℚ) (2971019369307,2987682822506), powerIntervalFromScaled (2930621779/6424368000:ℚ) (1821003232654,1835352227059)⟩,⟨powerIntervalFromScaled (46465330709753411/100000000000000000:ℚ) (3258532846681,3263865647449), powerIntervalFromScaled (164481717047659511/200000000000000000:ℚ) (7512359373896,7515493670391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (298356143/535364000:ℚ) (2811941164161,2828429584966), powerIntervalFromScaled (28611583/66920500:ℚ) (1582094715442,1595594948851)⟩,⟨powerIntervalFromScaled (44076245537633411/100000000000000000:ℚ) (3016369204701,3021645956093), powerIntervalFromScaled (161296652296859511/200000000000000000:ℚ) (7300497696596,7303848298062)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (527248807/803046000:ℚ) (4013166202408,4030086746190), powerIntervalFromScaled (846107177/1606092000:ℚ) (2488807250473,2504809568870)⟩,⟨powerIntervalFromScaled (154156156672392221/200000000000000000:ℚ) (6832569580135,6836365796046), powerIntervalFromScaled (22480438067037139/20000000000000000:ℚ) (11862419757874,11865378980625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2930621779/6424368000:ℚ) (1821003232654,1835352227059), powerIntervalFromScaled (85843723/251936000:ℚ) (966824713254,977290236092)⟩,⟨powerIntervalFromScaled (123716505928012221/200000000000000000:ℚ) (4952477239880,4957554932776), powerIntervalFromScaled (18090969028775139/20000000000000000:ℚ) (8634981023014,8636829352290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1582094715442,1595594948851), powerIntervalFromScaled (31885837/107072800:ℚ) (721777760183,730574163694)⟩,⟨powerIntervalFromScaled (118815566866592221/200000000000000000:ℚ) (4668111225836,4673300349680), powerIntervalFromScaled (17611454472359139/20000000000000000:ℚ) (8302207341923,8304460373413)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (846107177/1606092000:ℚ) (2488807250473,2504809568870), powerIntervalFromScaled (31885837/80304600:ℚ) (1347474498220,1359978305951)⟩,⟨powerIntervalFromScaled (85384478411044209/100000000000000000:ℚ) (7936150877843,7938826611057), powerIntervalFromScaled (225517241221195673/200000000000000000:ℚ) (11917410508699,11920463967064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85843723/251936000:ℚ) (966824713254,977290236092), powerIntervalFromScaled (723704047/3212184000:ℚ) (393994784726,399910555450)⟩,⟨powerIntervalFromScaled (75849681276104209/100000000000000000:ℚ) (6673855470857,6677792382123), powerIntervalFromScaled (194966854565635673/200000000000000000:ℚ) (9633989198504,9634513084531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31885837/107072800:ℚ) (721777760183,730574163694), powerIntervalFromScaled (44982853/267682000:ℚ) (208534726768,212287346720)⟩,⟨powerIntervalFromScaled (73995080696524209/100000000000000000:ℚ) (6436482772370,6440619802042), powerIntervalFromScaled (190032533117675673/200000000000000000:ℚ) (9279385995000,9280398128907)⟩⟩]))

private theorem firstLLChecked : firstLL.check smallRowParametersB6T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/80304600:ℚ) (1347474498220,1359978305951), powerIntervalFromScaled (429326303/1606092000:ℚ) (570988102178,578571301827)⟩,⟨powerIntervalFromScaled (932461104658988151/1000000000000000000:ℚ) (9027570234763,9028917148855), powerIntervalFromScaled (225892308506531719/200000000000000000:ℚ) (11946375753831,11949478998235)⟩⟩,
    ⟨⟨powerIntervalFromScaled (723704047/3212184000:ℚ) (393994784726,399910555450), powerIntervalFromScaled (1411602503/12848736000:ℚ) (82918009907,84769642194)⟩,⟨powerIntervalFromScaled (883654095431888151/1000000000000000000:ℚ) (8344743396858,8346945765160), powerIntervalFromScaled (206690953496511719/200000000000000000:ℚ) (10492462007938,10493198676016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (208534726768,212287346720), powerIntervalFromScaled (20502227/535364000:ℚ) (8422471800,8701778954)⟩,⟨powerIntervalFromScaled (876204541621188151/1000000000000000000:ℚ) (8242025846413,8244350015283), powerIntervalFromScaled (202938489321911719/200000000000000000:ℚ) (10215356289868,10215674174734)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (429326303/1606092000:ℚ) (570988102178,578571301827), powerIntervalFromScaled (110467933/803046000:ℚ) (135062845788,137768819814)⟩,⟨powerIntervalFromScaled (1005646988197582913/1000000000000000000:ℚ) (10082600095905,10082721226877), powerIntervalFromScaled (1129864524746930903/1000000000000000000:ℚ) (11952602853679,11955716814772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1411602503/12848736000:ℚ) (82918009907,84769642194), powerIntervalFromScaled (11935197/2141456000:ℚ) (128552741,135400462)⟩,⟨powerIntervalFromScaled (992127163572582913/1000000000000000000:ℚ) (9885033515456,9885200207457), powerIntervalFromScaled (1080484358783630903/1000000000000000000:ℚ) (11197237075341,11199086459233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20502227/535364000:ℚ) (8422471800,8701778954), powerIntervalFromScaled (12240313/133841000:ℚ) (55694366802,57042590128)⟩,⟨powerIntervalFromScaled (986436444605982913/1000000000000000000:ℚ) (9802194741141,9802480336923), powerIntervalFromScaled (1072877572459630903/1000000000000000000:ℚ) (11082266375973,11083929700398)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (110467933/803046000:ℚ) (135062845788,137768819814), powerIntervalFromScaled (12240313/100380750:ℚ) (103974856391,106185913688)⟩,⟨powerIntervalFromScaled (212122300597968469/200000000000000000:ℚ) (10897664790541,10899033027918), powerIntervalFromScaled (570733440990812769/500000000000000000:ℚ) (12132326970037,12135752267482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11935197/2141456000:ℚ) (128552741,135400462), powerIntervalFromScaled (379754819/1606092000:ℚ) (437522445982,443877375534)⟩,⟨powerIntervalFromScaled (205368471361048469/200000000000000000:ℚ) (10394534704029,10395122139143), powerIntervalFromScaled (563838572363062769/500000000000000000:ℚ) (11918814576577,11921870445908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (55694366802,57042590128), powerIntervalFromScaled (18788821/53536400:ℚ) (1030844816835,1041695499738)⟩,⟨powerIntervalFromScaled (193412108876968469/200000000000000000:ℚ) (9521804275258,9522484716406), powerIntervalFromScaled (561060281660012769/500000000000000000:ℚ) (11833118350552,11836027512757)⟩⟩])

private theorem firstLRChecked : firstLR.check smallRowParametersB6T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  by decide +kernel

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB6T30Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/100380750:ℚ) (103974856391,106185913688), powerIntervalFromScaled (80847089/321218400:ℚ) (501042794260,508002887684)⟩,⟨powerIntervalFromScaled (2692224278079/2500000000000:ℚ) (11142860106961,11144621275161), powerIntervalFromScaled (1129925772123872057/1000000000000000000:ℚ) (11953549370994,11956664961437)⟩⟩,
    ⟨⟨powerIntervalFromScaled (379754819/1606092000:ℚ) (437522445982,443877375534), powerIntervalFromScaled (1507084079/4282912000:ℚ) (1036774669128,1047660076662)⟩,⟨powerIntervalFromScaled (5114619961669/5000000000000:ℚ) (10336642064091,10337141909574), powerIntervalFromScaled (1096571013164772057/1000000000000000000:ℚ) (11441603197036,11443853757767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1030844816835,1041695499738), powerIntervalFromScaled (257351689/535364000:ℚ) (2040210382960,2055209860115)⟩,⟨powerIntervalFromScaled (1844338027977/2000000000000:ℚ) (8882170424304,8883706001410), powerIntervalFromScaled (1037238776079472057/1000000000000000000:ℚ) (10548631898770,10549454769150)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (80847089/321218400:ℚ) (501042794260,508002887684), powerIntervalFromScaled (306312941/803046000:ℚ) (1235071444001,1247032669903)⟩,⟨powerIntervalFromScaled (253840000521772851/250000000000000000:ℚ) (10225175392604,10225507930689), powerIntervalFromScaled (226809125243071531/200000000000000000:ℚ) (12017271869734,12020497404785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/4282912000:ℚ) (1036774669128,1047660076662), powerIntervalFromScaled (3002232961/6424368000:ℚ) (1918944142744,1933598023853)⟩,⟨powerIntervalFromScaled (236675866673022851/250000000000000000:ℚ) (9230004554684,9231083132548), powerIntervalFromScaled (216094487745711531/200000000000000000:ℚ) (11197056620277,11198905710776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/535364000:ℚ) (2040210382960,2055209860115), powerIntervalFromScaled (10212974/16730125:ℚ) (3426629092696,3443583097024)⟩,⟨powerIntervalFromScaled (198926239843747851/250000000000000000:ℚ) (7158201951121,7161692819757), powerIntervalFromScaled (196025773469071531/200000000000000000:ℚ) (9710634677536,9711050508836)⟩⟩])

private theorem firstRLLChecked : firstRLL.check smallRowParametersB6T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/803046000:ℚ) (1235071444001,1247032669903), powerIntervalFromScaled (1433642201/3212184000:ℚ) (1736679130534,1750746157472)⟩,⟨powerIntervalFromScaled (1008297989688569097/1000000000000000000:ℚ) (10121450905279,10121629352721), powerIntervalFromScaled (547804012751128891/500000000000000000:ℚ) (11426928049653,11429154301011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3002232961/6424368000:ℚ) (1918944142744,1933598023853), powerIntervalFromScaled (4497381843/8565824000:ℚ) (2470663705610,2486633208547)⟩,⟨powerIntervalFromScaled (934709284581069097/1000000000000000000:ℚ) (9059430307080,9060735423762), powerIntervalFromScaled (513610377813978891/500000000000000000:ℚ) (10400130829656,10400726756561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3426629092696,3443583097024), powerIntervalFromScaled (144618763/214145600:ℚ) (4266272647723,4283053033090)⟩,⟨powerIntervalFromScaled (755067302126769097/1000000000000000000:ℚ) (6629756001030,6633731034359), powerIntervalFromScaled (438226130316378891/500000000000000000:ℚ) (8245435023506,8247755179626)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (1433642201/3212184000:ℚ) (1736679130534,1750746157472), powerIntervalFromScaled (821016319/1606092000:ℚ) (2331425671786,2347122520848)⟩,⟨powerIntervalFromScaled (122918208231297887/125000000000000000:ℚ) (9757295377689,9757644994911), powerIntervalFromScaled (1089571383327817087/1000000000000000000:ℚ) (11335070048191,11337144764625)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4497381843/8565824000:ℚ) (2470663705610,2486633208547), powerIntervalFromScaled (7487679607/12848736000:ℚ) (3098178659608,3114953656406)⟩,⟨powerIntervalFromScaled (113320319036822887/125000000000000000:ℚ) (8663123855004,8664937091494), powerIntervalFromScaled (1016172925820217087/1000000000000000000:ℚ) (10237136741109,10237487147955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/214145600:ℚ) (4266272647723,4283053033090), powerIntervalFromScaled (396278647/535364000:ℚ) (5205863433819,5221547774582)⟩,⟨powerIntervalFromScaled (86987892559622887/125000000000000000:ℚ) (5883756900259,5888309619607), powerIntervalFromScaled (836612031608917087/1000000000000000000:ℚ) (7702924419158,7705856710282)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/1606092000:ℚ) (2331425671786,2347122520848), powerIntervalFromScaled (74016923/128487360:ℚ) (3021490600189,3038201272471)⟩,⟨powerIntervalFromScaled (191619232163068281/200000000000000000:ℚ) (9392954135004,9393812011276), powerIntervalFromScaled (1083652137281390799/1000000000000000000:ℚ) (11245225871009,11247153428011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7487679607/12848736000:ℚ) (3098178659608,3114953656406), powerIntervalFromScaled (968151347/1511616000:ℚ) (3802846969774,3819828208853)⟩,⟨powerIntervalFromScaled (175986693435428281/200000000000000000:ℚ) (8293391500009,8295654992076), powerIntervalFromScaled (1006976838499190799/1000000000000000000:ℚ) (10102083352303,10102233199542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/535364000:ℚ) (5205863433819,5221547774582), powerIntervalFromScaled (862020773/1070728000:ℚ) (6246974033807,6260533085577)⟩,⟨powerIntervalFromScaled (127172595900948281/200000000000000000:ℚ) (5156180865793,5161164018180), powerIntervalFromScaled (796208361078090799/1000000000000000000:ℚ) (7164828134990,7168312562760)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/128487360:ℚ) (3021490600189,3038201272471), powerIntervalFromScaled (257351689/401523000:ℚ) (3808833707126,3825813945845)⟩,⟨powerIntervalFromScaled (116582058214653177/125000000000000000:ℚ) (9030337383747,9031680674086), powerIntervalFromScaled (1077868645539911849/1000000000000000000:ℚ) (11157660371205,11159445511489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (968151347/1511616000:ℚ) (3802846969774,3819828208853), powerIntervalFromScaled (747574441/1070728000:ℚ) (4585918880920,4602423891701)⟩,⟨powerIntervalFromScaled (106874433891453177/125000000000000000:ℚ) (7951802413662,7954460568780), powerIntervalFromScaled (999733008581411849/1000000000000000000:ℚ) (9996094255846,9996099950567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/1070728000:ℚ) (6246974033807,6260533085577), powerIntervalFromScaled (232871063/267682000:ℚ) (7391066248365,7401370272350)⟩,⟨powerIntervalFromScaled (71887604133340677/125000000000000000:ℚ) (4451581875656,4456838986480), powerIntervalFromScaled (755320302178111849/1000000000000000000:ℚ) (6633006121835,6636978360131)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB6T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB6T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/401523000:ℚ) (3808833707126,3825813945845), powerIntervalFromScaled (2267203949/3212184000:ℚ) (4695238734817,4711625652285)⟩,⟨powerIntervalFromScaled (181422437110504327/200000000000000000:ℚ) (8670808857671,8672612488160), powerIntervalFromScaled (536117116063921437/500000000000000000:ℚ) (11072559964237,11074207660192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1070728000:ℚ) (4585918880920,4602423891701), powerIntervalFromScaled (19425000269/25697472000:ℚ) (5448554148824,5463822283715)⟩,⟨powerIntervalFromScaled (166378504481904327/200000000000000000:ℚ) (7639436128284,7642436490535), powerIntervalFromScaled (497262857374221437/500000000000000000:ℚ) (9920014819545,9920130996573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7391066248365,7401370272350), powerIntervalFromScaled (1000947731/1070728000:ℚ) (8639506982382,8645331238798)⟩,⟨powerIntervalFromScaled (102748325380244327/200000000000000000:ℚ) (3774246771288,3779613656807), powerIntervalFromScaled (357005489001971437/500000000000000000:ℚ) (6109078013855,6113470028251)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/3212184000:ℚ) (4695238734817,4711625652285), powerIntervalFromScaled (1237797193/1606092000:ℚ) (5682344919271,5697165047363)⟩,⟨powerIntervalFromScaled (881534080584640817/1000000000000000000:ℚ) (8315470778792,8317708046655), powerIntervalFromScaled (106675879222985791/100000000000000000:ℚ) (10990057837822,10991573199212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19425000269/25697472000:ℚ) (5448554148824,5463822283715), powerIntervalFromScaled (10454106977/12848736000:ℚ) (6391835344807,6405032143474)⟩,⟨powerIntervalFromScaled (810747370973540817/1000000000000000000:ℚ) (7357036875848,7360330618002), powerIntervalFromScaled (99142725082915791/100000000000000000:ℚ) (9874833117820,9875014505851)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1000947731/1070728000:ℚ) (8639506982382,8645331238798), powerIntervalFromScaled (107041121/107072800:ℚ) (9993580859745,9993610431587)⟩,⟨powerIntervalFromScaled (451889542162240817/1000000000000000000:ℚ) (3128419743234,3133725822186), powerIntervalFromScaled (67233196747335791/100000000000000000:ℚ) (5594501935586,5599242452874)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/1606092000:ℚ) (5682344919271,5697165047363), powerIntervalFromScaled (2683984823/3212184000:ℚ) (6771670555940,6783846695399)⟩,⟨powerIntervalFromScaled (17119642034544861/20000000000000000:ℚ) (7965230237831,7967873276514), powerIntervalFromScaled (1061449785861417887/1000000000000000000:ℚ) (10910249590182,10911637800038)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10454106977/12848736000:ℚ) (6391835344807,6405032143474), powerIntervalFromScaled (7463809213/8565824000:ℚ) (7416778356067,7426999366423)⟩,⟨powerIntervalFromScaled (15833336692496861/20000000000000000:ℚ) (7105119130157,7108661273774), powerIntervalFromScaled (990500743307817887/1000000000000000000:ℚ) (9861335497127,9861536308012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/107072800:ℚ) (9993580859745,9993610431587), powerIntervalFromScaled (1139874689/1070728000:ℚ) (11447334485896,11454500417530)⟩,⟨powerIntervalFromScaled (7778334590282861/20000000000000000:ℚ) (2511744343522,2516810177182), powerIntervalFromScaled (630326191814017887/1000000000000000000:ℚ) (5090630039185,5095644917070)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (2683984823/3212184000:ℚ) (6771670555940,6783846695399), powerIntervalFromScaled (144618763/160609200:ℚ) (7964631098909,7972988229960)⟩,⟨powerIntervalFromScaled (830508034598562363/1000000000000000000:ℚ) (7620843141557,7623863293683), powerIntervalFromScaled (211262577218267779/200000000000000000:ℚ) (10833203451134,10834469720159)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/8565824000:ℚ) (7416778356067,7426999366423), powerIntervalFromScaled (5968660331/6424368000:ℚ) (8524340827174,8530614983412)⟩,⟨powerIntervalFromScaled (774745359253362363/1000000000000000000:ℚ) (6884044959953,6887794384735), powerIntervalFromScaled (198360421215727779/200000000000000000:ℚ) (9880295773760,9880469293479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/1070728000:ℚ) (11447334485896,11454500417530), powerIntervalFromScaled (151167271/133841000:ℚ) (13007570132844,13023414468912)⟩,⟨powerIntervalFromScaled (325465410703362363/1000000000000000000:ℚ) (1935586731906,1940227664712), powerIntervalFromScaled (117749298619147779/200000000000000000:ℚ) (4606951844713,4612161685651)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB6T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/160609200:ℚ) (7964631098909,7972988229960), powerIntervalFromScaled (3100765697/3212184000:ℚ) (9262553382157,9265823825950)⟩,⟨powerIntervalFromScaled (161031462883460489/200000000000000000:ℚ) (7282944700175,7286312824488), powerIntervalFromScaled (1051352419846898481/1000000000000000000:ℚ) (10758967243840,10760116777459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5968660331/6424368000:ℚ) (8524340827174,8530614983412), powerIntervalFromScaled (25357855009/25697472000:ℚ) (9715429054240,9716721688387)⟩,⟨powerIntervalFromScaled (152013505634720489/200000000000000000:ℚ) (6694083889328,6698003171795), powerIntervalFromScaled (995381447020398481/1000000000000000000:ℚ) (9932504577602,9932602675165)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (13007570132844,13023414468912), powerIntervalFromScaled (1278801647/1070728000:ℚ) (14675330767261,14701415053855)⟩,⟨powerIntervalFromScaled (52319638325360489/200000000000000000:ℚ) (1406116129399,1410144600322), powerIntervalFromScaled (547058516453398481/1000000000000000000:ℚ) (4137644057339,4142972252183)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (3100765697/3212184000:ℚ) (9262553382157,9265823825950), powerIntervalFromScaled (1654578067/1606092000:ℚ) (10663514981099,10666687009586)⟩,⟨powerIntervalFromScaled (761379996101447/976562500000000:ℚ) (6947935523860,6951626092563), powerIntervalFromScaled (104657167795216589/100000000000000000:ℚ) (10687573287493,10688611261823)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25357855009/25697472000:ℚ) (9715429054240,9716721688387), powerIntervalFromScaled (4473511449/4282912000:ℚ) (10986119239045,10990903692600)⟩,⟨powerIntervalFromScaled (11675491370413777/15625000000000000:ℚ) (6529344124131,6533404360012), powerIntervalFromScaled (100128411074386589/100000000000000000:ℚ) (10018764217467,10018791647422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1278801647/1070728000:ℚ) (14675330767261,14701415053855), powerIntervalFromScaled (674132563/535364000:ℚ) (16451581965676,16489543282373)⟩,⟨powerIntervalFromScaled (6167734022786929/31250000000000000:ℚ) (931138590341,934367737225), powerIntervalFromScaled (50529393944176589/100000000000000000:ℚ) (3683799481943,3689168249215)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654578067/1606092000:ℚ) (10663514981099,10666687009586), powerIntervalFromScaled (3517546571/3212184000:ℚ) (12167159286475,12178213627312)⟩,⟨powerIntervalFromScaled (37693894167011413/50000000000000000:ℚ) (6614483098804,6618471235387), powerIntervalFromScaled (521145171110607473/500000000000000000:ℚ) (10623764706381,10624703564457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4473511449/4282912000:ℚ) (10986119239045,10990903692600), powerIntervalFromScaled (28324282379/25697472000:ℚ) (12339568978700,12351584538733)⟩,⟨powerIntervalFromScaled (36827039609906413/50000000000000000:ℚ) (6393134536032,6397306746862), powerIntervalFromScaled (505014958213307473/500000000000000000:ℚ) (10146857982869,10147074031302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16451581965676,16489543282373), powerIntervalFromScaled (283545721/214145600:ℚ) (18337246169451,18388794296616)⟩,⟨powerIntervalFromScaled (6640990820491413/50000000000000000:ℚ) (521634201633,523885708321), powerIntervalFromScaled (231741821881757473/500000000000000000:ℚ) (3246539675707,3251870335158)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3517546571/3212184000:ℚ) (12167159286475,12178213627312), powerIntervalFromScaled (232871063/200761500:ℚ) (13777797662348,13798254578794)⟩,⟨powerIntervalFromScaled (182045873722652027/250000000000000000:ℚ) (6287289207859,6291545516543), powerIntervalFromScaled (519332035676362769/500000000000000000:ℚ) (10569813520932,10570669011853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28324282379/25697472000:ℚ) (12339568978700,12351584538733), powerIntervalFromScaled (232871063/200761500:ℚ) (13777797662348,13798254578794)⟩,⟨powerIntervalFromScaled (182045873722652027/250000000000000000:ℚ) (6287289207859,6291545516543), powerIntervalFromScaled (510711551065112769/500000000000000000:ℚ) (10314493902901,10314960364236)⟩⟩,
    ⟨⟨powerIntervalFromScaled (283545721/214145600:ℚ) (18337246169451,18388794296616), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (16999200126677027/250000000000000000:ℚ) (195872688592,196999323712), powerIntervalFromScaled (210827691527562769/500000000000000000:ℚ) (2827007307577,2832220569913)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB6T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB6T30Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB6T30Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB6T30Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/200761500:ℚ) (8267535942568,8274787447935), powerIntervalFromScaled (747879557/803046000:ℚ) (8568957491998,8575058194228)⟩,⟨powerIntervalFromScaled (27153642016411413/50000000000000000:ℚ) (4093616897693,4098952342825), powerIntervalFromScaled (428752909711512769/500000000000000000:ℚ) (7985981778815,7988601391521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4428524311776,4445178201051), powerIntervalFromScaled (9207425747/12848736000:ℚ) (4852358368034,4868555102653)⟩,⟨powerIntervalFromScaled (7958583862451413/50000000000000000:ℚ) (679765650227,682436128322), powerIntervalFromScaled (243427755132762769/500000000000000000:ℚ) (3488814744335,3494176443785)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4428524311776,4445178201051), powerIntervalFromScaled (1565222593/2141456000:ℚ) (5065138056295,5081040042981)⟩,⟨powerIntervalFromScaled (7958583862451413/50000000000000000:ℚ) (679765650227,682436128322), powerIntervalFromScaled (254052002149162769/500000000000000000:ℚ) (3713809049177,3719177547233)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (747879557/803046000:ℚ) (8568957491998,8575058194228), powerIntervalFromScaled (25337329/26768200:ℚ) (8876206697839,8881084257344)⟩,⟨powerIntervalFromScaled (66651089242420489/200000000000000000:ℚ) (2003737378839,2008440360740), powerIntervalFromScaled (60555544190226589/100000000000000000:ℚ) (4800641118637,4805781361232)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9207425747/12848736000:ℚ) (4852358368034,4868555102653), powerIntervalFromScaled (281975899/377904000:ℚ) (5297148980235,5312682749099)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (24871529107776589/100000000000000000:ℚ) (1305975769541,1309858461312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565222593/2141456000:ℚ) (5065138056295,5081040042981), powerIntervalFromScaled (829583349/1070728000:ℚ) (5748075723228,5762761845250)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (29372320069286589/100000000000000000:ℚ) (1665763603945,1670123190475)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (25337329/26768200:ℚ) (8876206697839,8881084257344), powerIntervalFromScaled (49037531/50190375:ℚ) (9508252289091,9510462009932)⟩,⟨powerIntervalFromScaled (2103084112984327/200000000000000000:ℚ) (12764554155,12889201808), powerIntervalFromScaled (85829228535707779/200000000000000000:ℚ) (2900781615138,2906021746805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (281975899/377904000:ℚ) (5297148980235,5312682749099), powerIntervalFromScaled (2586672551/3212184000:ℚ) (6250173263145,6263724480083)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (69478070239095673/200000000000000000:ℚ) (2129282954643,2134091465372)⟩⟩,
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5748075723228,5762761845250), powerIntervalFromScaled (461763727/535364000:ℚ) (7254747670852,7265484912073)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (60459535379235673/200000000000000000:ℚ) (1737382208180,1741822300258)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB6T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (49037531/50190375:ℚ) (9508252289091,9510462009932), powerIntervalFromScaled (265613603/267682000:ℚ) (9833080251168,9833843040305)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (108022009589311849/1000000000000000000:ℚ) (385535364353,387370187340)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/3212184000:ℚ) (6250173263145,6263724480083), powerIntervalFromScaled (10726445023/12848736000:ℚ) (6758682255825,6770894945290)⟩,⟨powerIntervalFromScaled (198272799912188151/1000000000000000000:ℚ) (937393635285,940635290255), powerIntervalFromScaled (73689277124611719/200000000000000000:ℚ) (2320714212214,2325663030701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7254747670852,7265484912073), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8079343356270,8087287894943)⟩,⟨powerIntervalFromScaled (66633504946888151/1000000000000000000:ℚ) (190154201404,191256208398), powerIntervalFromScaled (53597788970471719/200000000000000000:ℚ) (1456653224337,1460751261079)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (265613603/267682000:ℚ) (9833080251168,9833843040305), powerIntervalFromScaled (404540561/401523000:ℚ) (10163038080697,10163799035052)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (88699369447430903/1000000000000000000:ℚ) (288965972498,290463311813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10726445023/12848736000:ℚ) (6758682255825,6770894945290), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7288699058344,7299329494670)⟩,⟨powerIntervalFromScaled (262207754151782913/1000000000000000000:ℚ) (1410912051662,1414947236763), powerIntervalFromScaled (396139168981730903/1000000000000000000:ℚ) (2580276254449,2585378812260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8079343356270,8087287894943), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8951989565992,8956557866649)⟩,⟨powerIntervalFromScaled (96484916953882913/1000000000000000000:ℚ) (326814829559,328449329846), powerIntervalFromScaled (264073058937230903/1000000000000000000:ℚ) (1425619970206,1429675597934)⟩⟩])

private theorem secondLRLChecked : secondLRL.check smallRowParametersB6T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435)⟩ ![
    ⟨⟨powerIntervalFromScaled (404540561/401523000:ℚ) (10163038080697,10163799035052), powerIntervalFromScaled (543467519/535364000:ℚ) (10329820298785,10331372269714)⟩,⟨powerIntervalFromScaled (7618573477448469/200000000000000000:ℚ) (83912535310,84499583877), powerIntervalFromScaled (1019495981116213/12500000000000000:ℚ) (255581244015,256951592662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7288699058344,7299329494670), powerIntervalFromScaled (22592154503/25697472000:ℚ) (7561812907579,7571558034490)⟩,⟨powerIntervalFromScaled (62814858181928469/200000000000000000:ℚ) (1837287041648,1841832271807), powerIntervalFromScaled (4612419759057463/12500000000000000:ℚ) (2325758177993,2330710373109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8951989565992,8956557866649), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9406453378294,9409106160159)⟩,⟨powerIntervalFromScaled (26063895668548469/200000000000000000:ℚ) (507331036341,509541466101), powerIntervalFromScaled (2533306624497463/12500000000000000:ℚ) (967924576133,971226415275)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (264492133840,268956935435), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (543467519/535364000:ℚ) (10329820298785,10331372269714), powerIntervalFromScaled (164264287/160609200:ℚ) (10498061329736,10500423927238)⟩,⟨powerIntervalFromScaled (9463520524826097/200000000000000000:ℚ) (115241083051,115993627454), powerIntervalFromScaled (20583675261027149/250000000000000000:ℚ) (259142094857,260526278845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22592154503/25697472000:ℚ) (7561812907579,7571558034490), powerIntervalFromScaled (11485954661/12848736000:ℚ) (7840351277494,7849146847321)⟩,⟨powerIntervalFromScaled (62489062123166097/200000000000000000:ℚ) (1823362799361,1827893861629), powerIntervalFromScaled (89783860041177149/250000000000000000:ℚ) (2235420928127,2240310196891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9406453378294,9409106160159), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9873074064689,9873655266111)⟩,⟨powerIntervalFromScaled (21998893747366097/200000000000000000:ℚ) (395877713436,397746401857), powerIntervalFromScaled (43667848273302149/250000000000000000:ℚ) (778750853813,781655220560)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (164264287/160609200:ℚ) (10498061329736,10500423927238), powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462)⟩,⟨powerIntervalFromScaled (30759739890827943/1000000000000000000:ℚ) (61372615273,61830174723), powerIntervalFromScaled (38941933513312769/500000000000000000:ℚ) (238906936668,240211515406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11485954661/12848736000:ℚ) (7840351277494,7849146847321), powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870)⟩,⟨powerIntervalFromScaled (273010506350027943/1000000000000000000:ℚ) (1496756960951,1500908374959), powerIntervalFromScaled (171827436125412769/500000000000000000:ℚ) (2095870314045,2100651821545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9873074064689,9873655266111), powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462)⟩,⟨powerIntervalFromScaled (30759739890827943/1000000000000000000:ℚ) (61372615273,61830174723), powerIntervalFromScaled (70191296765662769/500000000000000000:ℚ) (565654026283,568028418740)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB6T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB6T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB6T30Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462), powerIntervalFromScaled (845802061/803046000:ℚ) (11185648356524,11191452233851)⟩,⟨powerIntervalFromScaled (85447766149/10000000000000:ℚ) (9422252696,9518475619), powerIntervalFromScaled (56430577090972057/1000000000000000000:ℚ) (149111775500,150029115088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8413762947233,8420462358870), powerIntervalFromScaled (4081821433/4282912000:ℚ) (9009054742112,9013388223450)⟩,⟨powerIntervalFromScaled (45270235531/200000000000:ℚ) (1137813474143,1141425640125), powerIntervalFromScaled (298946963039672057/1000000000000000000:ℚ) (1709281758324,1713690786916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10838926806720,10842970023462), powerIntervalFromScaled (2316775433/2141456000:ℚ) (11852706572137,11862037178826)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (292568589413/5000000000000:ℚ) (157232986186,158188053190)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (109722255916,112027753753), powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495)⟩ ![
    ⟨⟨powerIntervalFromScaled (845802061/803046000:ℚ) (11185648356524,11191452233851), powerIntervalFromScaled (429021187/401523000:ℚ) (11538239654274,11545885287893)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (13117013997791531/200000000000000000:ℚ) (185793072600,186876128368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/4282912000:ℚ) (9009054742112,9013388223450), powerIntervalFromScaled (6312609559/6424368000:ℚ) (9626344171592,9628033657549)⟩,⟨powerIntervalFromScaled (44314975830622851/250000000000000000:ℚ) (795692020101,798634504060), powerIntervalFromScaled (56648886286031531/200000000000000000:ℚ) (1579546406578,1583803094076)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/2141456000:ℚ) (11852706572137,11862037178826), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12915316982587,12930622855254)⟩,⟨powerIntervalFromScaled (224150314468469/200000000000000000:ℚ) (482549050,489594185), powerIntervalFromScaled (38249754112002149/250000000000000000:ℚ) (641548768318,644123460921)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB6T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (493775819913,500668673495), powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11538239654274,11545885287893), powerIntervalFromScaled (1728325061/1606092000:ℚ) (11716740686802,11725337936029)⟩,⟨powerIntervalFromScaled (10838811832869097/1000000000000000000:ℚ) (13342922747,13472347585), powerIntervalFromScaled (32645602237478891/500000000000000000:ℚ) (184576451227,185654193584)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6312609559/6424368000:ℚ) (9626344171592,9628033657549), powerIntervalFromScaled (100510561/100774400:ℚ) (9943273899550,9943534570724)⟩,⟨powerIntervalFromScaled (189019148363369097/1000000000000000000:ℚ) (874087248316,877199423579), powerIntervalFromScaled (128240376371578891/500000000000000000:ℚ) (1366057655443,1370029104465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12915316982587,12930622855254), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13465031459610,13483590509117)⟩,⟨powerIntervalFromScaled (36208264178171109/500000000000000000:ℚ) (214775522719,215981864819), powerIntervalFromScaled (164986445475930903/1000000000000000000:ℚ) (716400362003,719159707626)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (801354254584,810729632278), powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814)⟩ ![
    ⟨⟨powerIntervalFromScaled (1728325061/1606092000:ℚ) (11716740686802,11725337936029), powerIntervalFromScaled (693778087/642436800:ℚ) (11806543282802,11815624080955)⟩,⟨powerIntervalFromScaled (4561938729960387/125000000000000000:ℚ) (78815120507,79373761666), powerIntervalFromScaled (34170148670359483/500000000000000000:ℚ) (197321956152,198454793790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100510561/100774400:ℚ) (9943273899550,9943534570724), powerIntervalFromScaled (51640140929/51394944000:ℚ) (10103335312122,10103816191124)⟩,⟨powerIntervalFromScaled (25959537352847887/125000000000000000:ℚ) (1003141894243,1006511410369), powerIntervalFromScaled (122843488032959483/500000000000000000:ℚ) (1282778410344,1286625762983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13465031459610,13483590509117), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13744507740520,13764761067595)⟩,⟨powerIntervalFromScaled (53244389970040517/500000000000000000:ℚ) (377556159852,379364578526), powerIntervalFromScaled (19802273603039613/125000000000000000:ℚ) (675063172164,677722037274)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (985477410903,996057125814), powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623)⟩ ![
    ⟨⟨powerIntervalFromScaled (693778087/642436800:ℚ) (11806543282802,11815624080955), powerIntervalFromScaled (290094229/267682000:ℚ) (11896714209847,11906283739189)⟩,⟨powerIntervalFromScaled (48192928231220407/1000000000000000000:ℚ) (118373194619,119141532979), powerIntervalFromScaled (82584968101017087/1000000000000000000:ℚ) (260295275581,261683924737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51640140929/51394944000:ℚ) (10103335312122,10103816191124), powerIntervalFromScaled (13004973937/12848736000:ℚ) (10264505067852,10265745757523)⟩,⟨powerIntervalFromScaled (212246726397820407/1000000000000000000:ℚ) (1035603037749,1039033332637), powerIntervalFromScaled (252905765169017087/1000000000000000000:ℚ) (1338291544116,1342222465254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13744507740520,13764761067595), powerIntervalFromScaled (2504663643/2141456000:ℚ) (14027069651579,14049062872083)⟩,⟨powerIntervalFromScaled (111211477670782913/1000000000000000000:ℚ) (402302016174,404191540891), powerIntervalFromScaled (166084985058179593/1000000000000000000:ℚ) (723389516404,726165500654)⟩⟩]))

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB6T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1190276477245,1202008498623), powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618)⟩ ![
    ⟨⟨powerIntervalFromScaled (290094229/267682000:ℚ) (11896714209847,11906283739189), powerIntervalFromScaled (3493371061/3212184000:ℚ) (11987253675580,11997317134458)⟩,⟨powerIntervalFromScaled (12436914923328281/200000000000000000:ℚ) (171870927811,172892463751), powerIntervalFromScaled (49575589924050621/500000000000000000:ℚ) (340111237880,341792359561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13004973937/12848736000:ℚ) (10264505067852,10265745757523), powerIntervalFromScaled (17466550189/17131648000:ℚ) (10427045443778,10429064327805)⟩,⟨powerIntervalFromScaled (43801971056388281/200000000000000000:ℚ) (1084233343993,1087751924033), powerIntervalFromScaled (131186047023800621/500000000000000000:ℚ) (1412205930911,1416242923332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (14027069651579,14049062872083), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14312721847587,14336500941655)⟩,⟨powerIntervalFromScaled (56942182162549379/500000000000000000:ℚ) (416525819020,418460945924), powerIntervalFromScaled (34346761220611719/200000000000000000:ℚ) (759665436297,762526215410)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1416059890049,1428873190618), powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871)⟩ ![
    ⟨⟨powerIntervalFromScaled (3493371061/3212184000:ℚ) (11987253675580,11997317134458), powerIntervalFromScaled (1752805687/1606092000:ℚ) (12078161887031,12088724489840)⟩,⟨powerIntervalFromScaled (78505208756935681/1000000000000000000:ℚ) (241700414599,243016127590), powerIntervalFromScaled (118069336901990799/1000000000000000000:ℚ) (439107624357,441113699242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17466550189/17131648000:ℚ) (10427045443778,10429064327805), powerIntervalFromScaled (26389702693/25697472000:ℚ) (10590958035951,10593773620583)⟩,⟨powerIntervalFromScaled (228000295682635681/1000000000000000000:ℚ) (1149961459302,1153594324650), powerIntervalFromScaled (274090160082190799/1000000000000000000:ℚ) (1505424321204,1509587063627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14312721847587,14336500941655), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14601468946820,14627080256472)⟩,⟨powerIntervalFromScaled (114477480298709201/1000000000000000000:ℚ) (419703231131,421648446995), powerIntervalFromScaled (175330367906264319/1000000000000000000:ℚ) (783052728419,785966824844)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1663115397864,1676921001871), powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572)⟩ ![
    ⟨⟨powerIntervalFromScaled (1752805687/1606092000:ℚ) (12078161887031,12088724489840), powerIntervalFromScaled (1172617229/1070728000:ℚ) (12169439050625,12180506027764)⟩,⟨powerIntervalFromScaled (12148407190665677/125000000000000000:ℚ) (330301040363,331947839693), powerIntervalFromScaled (34841983478574217/250000000000000000:ℚ) (559682805145,562040831031)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26389702693/25697472000:ℚ) (10590958035951,10593773620583), powerIntervalFromScaled (10631832041/10278988800:ℚ) (10756244430732,10759875344158)⟩,⟨powerIntervalFromScaled (29906290735740677/125000000000000000:ℚ) (1233912229369,1237683120168), powerIntervalFromScaled (72022079755574217/250000000000000000:ℚ) (1619220683653,1623525553302)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14601468946820,14627080256472), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14893315531656,14920805758441)⟩,⟨powerIntervalFromScaled (28240693016150783/250000000000000000:ℚ) (411603899650,413523328306), powerIntervalFromScaled (22105339442796823/125000000000000000:ℚ) (792953836048,795890195175)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1931712896226,1946404797572), powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172617229/1070728000:ℚ) (12169439050625,12180506027764), powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016)⟩,⟨powerIntervalFromScaled (59130567296454897/500000000000000000:ℚ) (440151560153,442160873123), powerIntervalFromScaled (163073800496311849/1000000000000000000:ℚ) (704283063876,707013325853)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10631832041/10278988800:ℚ) (10756244430732,10759875344158), powerIntervalFromScaled (1115394063/1070728000:ℚ) (10922906204927,10927371196662)⟩,⟨powerIntervalFromScaled (126395105964154897/500000000000000000:ℚ) (1337397082874,1341326684547), powerIntervalFromScaled (304393262485611849/1000000000000000000:ℚ) (1755030178969,1759489439992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14893315531656,14920805758441), powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857)⟩,⟨powerIntervalFromScaled (109313847606788151/1000000000000000000:ℚ) (392299174358,394156190316), powerIntervalFromScaled (88120451795595103/500000000000000000:ℚ) (789009150323,791936661582)⟩⟩]))

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB6T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB6T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB6T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2222106702915,2237562677321), powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12261085372178,12272661970016), powerIntervalFromScaled (592428771/535364000:ℚ) (12445486309435,12458097951453)⟩,⟨powerIntervalFromScaled (26492991127144327/200000000000000000:ℚ) (519596569856,521842260124), powerIntervalFromScaled (113504532811321437/500000000000000000:ℚ) (1142654813568,1146275251469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1115394063/1070728000:ℚ) (10922906204927,10927371196662), powerIntervalFromScaled (27149212331/25697472000:ℚ) (11260362151722,11266552030922)⟩,⟨powerIntervalFromScaled (50323909537764327/200000000000000000:ℚ) (1328346019462,1332262220192), powerIntervalFromScaled (180413491173871437/500000000000000000:ℚ) (2250841130091,2255741511386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15188266149178,15217682351857), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15787497497667,15820908245888)⟩,⟨powerIntervalFromScaled (32854506038678563/500000000000000000:ℚ) (186306958319,187392254896), powerIntervalFromScaled (40763214761555673/200000000000000000:ℚ) (975981102777,979298586860)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2869233435793,2885789559546), powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390)⟩ ![
    ⟨⟨powerIntervalFromScaled (592428771/535364000:ℚ) (12445486309435,12458097951453), powerIntervalFromScaled (894763313/803046000:ℚ) (12631366333404,12645034195717)⟩,⟨powerIntervalFromScaled (186747165749240817/1000000000000000000:ℚ) (858759631155,861839467276), powerIntervalFromScaled (29173403476805791/100000000000000000:ℚ) (1649285878036,1653626312879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27149212331/25697472000:ℚ) (11260362151722,11266552030922), powerIntervalFromScaled (550579343/513949440:ℚ) (11603338304281,11611329509951)⟩,⟨powerIntervalFromScaled (290117634325840817/1000000000000000000:ℚ) (1635934281112,1640259021523), powerIntervalFromScaled (41024645053935791/100000000000000000:ℚ) (2715807111472,2720974541686)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15787497497667,15820908245888), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16399198685117,16436796444059)⟩,⟨powerIntervalFromScaled (4246708405514209/100000000000000000:ℚ) (98376538018,99041804401), powerIntervalFromScaled (192429059084959183/1000000000000000000:ℚ) (897252090092,900412396727)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3606281613450,3623271162390), powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823)⟩ ![
    ⟨⟨powerIntervalFromScaled (894763313/803046000:ℚ) (12631366333404,12645034195717), powerIntervalFromScaled (1801766939/1606092000:ℚ) (12818727069254,12833472454334)⟩,⟨powerIntervalFromScaled (5020390516674861/20000000000000000:ℚ) (1323714458945,1327623767419), powerIntervalFromScaled (366547644448117887/1000000000000000000:ℚ) (2303238793183,2308175788986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (550579343/513949440:ℚ) (11603338304281,11611329509951), powerIntervalFromScaled (9302907323/8565824000:ℚ) (11951846945361,11961716865807)⟩,⟨powerIntervalFromScaled (6763901693728861/20000000000000000:ℚ) (2047336293908,2052077189221), powerIntervalFromScaled (469350447360417887/1000000000000000000:ℚ) (3306835743470,3312176519029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16399198685117,16436796444059), powerIntervalFromScaled (5479047811/4282912000:ℚ) (17023404875891,17065384888491)⟩,⟨powerIntervalFromScaled (10235590723182113/1000000000000000000:ℚ) (12270687324,12391225315), powerIntervalFromScaled (3443434351639139/20000000000000000:ℚ) (762501019460,765368318438)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4434878890427,4451527261823), powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455)⟩ ![
    ⟨⟨powerIntervalFromScaled (1801766939/1606092000:ℚ) (12818727069254,12833472454334), powerIntervalFromScaled (151167271/133841000:ℚ) (13007570132844,13023414468912)⟩,⟨powerIntervalFromScaled (325465410703362363/1000000000000000000:ℚ) (1935586731906,1940227664712), powerIntervalFromScaled (90321446951987779/200000000000000000:ℚ) (3125560931813,3130866336196)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9302907323/8565824000:ℚ) (11951846945361,11961716865807), powerIntervalFromScaled (7072119197/6424368000:ℚ) (12305900216202,12317727179894)⟩,⟨powerIntervalFromScaled (396034139605162363/1000000000000000000:ℚ) (2579275480751,2584377521561), powerIntervalFromScaled (107659049429847779/200000000000000000:ℚ) (4041038795972,4046381994295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (17023404875891,17065384888491), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17660150722727,17706710975791)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (142864239984537637/1000000000000000000:ℚ) (580342573235,582756835390)⟩⟩]))

private theorem secondRRLChecked : secondRRL.check smallRowParametersB6T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5356522599405,5371954541455), powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (13007570132844,13023414468912), powerIntervalFromScaled (365249513/321218400:ℚ) (13197897130839,13214861971268)⟩,⟨powerIntervalFromScaled (82050699977100489/200000000000000000:ℚ) (2715875382743,2721042843106), powerIntervalFromScaled (547058516453398481/1000000000000000000:ℚ) (4137644057339,4142972252183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7072119197/6424368000:ℚ) (12305900216202,12317727179894), powerIntervalFromScaled (28668231607/25697472000:ℚ) (12665510120044,12679373386694)⟩,⟨powerIntervalFromScaled (92760471668580489/200000000000000000:ℚ) (3249806236012,3255137485084), powerIntervalFromScaled (617225508117598481/1000000000000000000:ℚ) (4936590886411,4941675445270)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17660150722727,17706710975791), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18309470382770,18360811574050)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (20868292078539511/200000000000000000:ℚ) (366470325692,368241649073)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6372600776512,6385846551249), powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810)⟩ ![
    ⟨⟨powerIntervalFromScaled (365249513/321218400:ℚ) (13197897130839,13214861971268), powerIntervalFromScaled (919243939/803046000:ℚ) (13389709660823,13407816683547)⟩,⟨powerIntervalFromScaled (15798129644118179/31250000000000000:ℚ) (3686425746221,3691794504126), powerIntervalFromScaled (65303730308396589/100000000000000000:ℚ) (5361189192521,5366065353552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28668231607/25697472000:ℚ) (12665510120044,12679373386694), powerIntervalFromScaled (4841331071/4282912000:ℚ) (13030688525522,13046668277354)⟩,⟨powerIntervalFromScaled (2115839801683913/3906250000000000:ℚ) (4077990804874,4083328657647), powerIntervalFromScaled (70627600416346589/100000000000000000:ℚ) (6012501749627,6016964154346)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18309470382770,18360811574050), powerIntervalFromScaled (2880440063/2141456000:ℚ) (18971397532838,19027723039041)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (14187997789086589/100000000000000000:ℚ) (574502598505,576901074869)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7484408357540,7494409067810), powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234)⟩ ![
    ⟨⟨powerIntervalFromScaled (919243939/803046000:ℚ) (13389709660823,13407816683547), powerIntervalFromScaled (616909397/535364000:ℚ) (13583009311407,13602280318338)⟩,⟨powerIntervalFromScaled (30573560711881413/50000000000000000:ℚ) (4869406428180,4874519196778), powerIntervalFromScaled (384835437124407473/500000000000000000:ℚ) (6818180629954,6821989824558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4841331071/4282912000:ℚ) (13030688525522,13046668277354), powerIntervalFromScaled (5885548249/5139494400:ℚ) (13401447169927,13419624503146)⟩,⟨powerIntervalFromScaled (31486839787841413/50000000000000000:ℚ) (5083667739535,5088685915053), powerIntervalFromScaled (402786493889457473/500000000000000000:ℚ) (7288445979384,7291808618492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (18971397532838,19027723039041), powerIntervalFromScaled (5854824231/4282912000:ℚ) (19645965383972,19707481229655)⟩,⟨powerIntervalFromScaled (47556155296413/50000000000000000:ℚ) (379552848,385229112), powerIntervalFromScaled (105751043523657473/500000000000000000:ℚ) (1030292010079,1033712463815)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8693159935532,8698772183234), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (616909397/535364000:ℚ) (13583009311407,13602280318338), powerIntervalFromScaled (232871063/200761500:ℚ) (13777797662348,13798254578794)⟩,⟨powerIntervalFromScaled (182045873722652027/250000000000000000:ℚ) (6287289207859,6291545516543), powerIntervalFromScaled (448539534429762769/500000000000000000:ℚ) (8530865516308,8532842507944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5885548249/5139494400:ℚ) (13401447169927,13419624503146), powerIntervalFromScaled (232871063/200761500:ℚ) (13777797662348,13798254578794)⟩,⟨powerIntervalFromScaled (182045873722652027/250000000000000000:ℚ) (6287289207859,6291545516543), powerIntervalFromScaled (457617641503762769/500000000000000000:ℚ) (8784637481607,8786297673071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5854824231/4282912000:ℚ) (19645965383972,19707481229655), powerIntervalFromScaled (371798021/267682000:ℚ) (20333206695326,20400121522633)⟩,⟨powerIntervalFromScaled (16999200126677027/250000000000000000:ℚ) (195872688592,196999323712), powerIntervalFromScaled (145391730801512769/500000000000000000:ℚ) (1641429907571,1645761127131)⟩⟩]))

private theorem secondRRRChecked : secondRRR.check smallRowParametersB6T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB6T30Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB6T30Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB6T30Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB6T30Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB6T30Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB6T30Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB6T30Pack4Fast.wy smallRowParametersB6T30Pack4Fast.wz smallRowParametersB6T30Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(18788821/53536400:ℚ),(747574441/1606092000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9180223273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4781607273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-169467/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(379754819/1606092000:ℚ),(18788821/53536400:ℚ),(18788821/53536400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9371108273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4677844273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-170379/500000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((79/25:ℚ)):ℝ)≤p → p≤(((317/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(12240313/100380750:ℚ),(379754819/1606092000:ℚ),(18788821/53536400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9786147273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3034835273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-203869/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB6T28Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB6T29Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB6T30Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
