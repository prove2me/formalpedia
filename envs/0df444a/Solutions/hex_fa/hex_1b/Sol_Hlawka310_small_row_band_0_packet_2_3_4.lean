-- Prove2me | solution 1 for Hlawka310.small_row_band_0_packet_2_3_4
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T07:39:20.034779+00:00
-- url     : https://prove2.me/submissions/b15a29a1-dda0-4fa1-9f48-4e089d71f5be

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

def smallRowParametersB0T2Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(31/10:ℚ), (311/100:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(6222953273129/8000000000000:ℚ),(3342873273129/8000000000000:ℚ),(192333/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (12240313/401523000:ℚ) (6330138645,6554995553)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (55838343008077577/100000000000000000:ℚ) (4230816597685,4236384095703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (103309616914,105572889041), powerIntervalFromScaled (559686231/4282912000:ℚ) (136519140468,139325782400)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (52368063065047577/100000000000000000:ℚ) (3848474905694,3854097324061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (103309616914,105572889041), powerIntervalFromScaled (232871063/1606092000:ℚ) (169995793600,173310439744)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (52368063065047577/100000000000000000:ℚ) (3848474905694,3854097324061)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (6330138645,6554995553), powerIntervalFromScaled (232871063/803046000:ℚ) (733857042165,742998120388)⟩,⟨powerIntervalFromScaled (437052986061033111/1000000000000000000:ℚ) (2946862347758,2952372164903), powerIntervalFromScaled (216457740814357311/250000000000000000:ℚ) (8084242954804,8086871820799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (136519140468,139325782400), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1268581477071,1281055784546)⟩,⟨powerIntervalFromScaled (383247219645233111/1000000000000000000:ℚ) (2427368353782,2432628000886), powerIntervalFromScaled (213203015768782311/250000000000000000:ℚ) (7905445544438,7908286664314)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (169995793600,173310439744), powerIntervalFromScaled (649651937/1606092000:ℚ) (1481087691215,1494554200532)⟩,⟨powerIntervalFromScaled (361897378046633111/1000000000000000000:ℚ) (2230427060655,2235549146057), powerIntervalFromScaled (212366099440482311/250000000000000000:ℚ) (7859678688872,7862573152362)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB0T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (733857042165,742998120388), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1123620432172,1135322019253)⟩,⟨powerIntervalFromScaled (187778701129485241/250000000000000000:ℚ) (6554187423969,6558422118587), powerIntervalFromScaled (857219359952369547/1000000000000000000:ℚ) (7965829463581,7968599584222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1268581477071,1281055784546), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1744840136735,1759337735960)⟩,⟨powerIntervalFromScaled (172178308211810241/250000000000000000:ℚ) (5766520884339,5771376256962), powerIntervalFromScaled (803746916461769547/1000000000000000000:ℚ) (7243326193160,7246898402002)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1481087691215,1494554200532), powerIntervalFromScaled (1507694311/3212184000:ℚ) (2027179380487,2042570481311)⟩,⟨powerIntervalFromScaled (165097489578035241/250000000000000000:ℚ) (5419898538659,5424976181234), powerIntervalFromScaled (782496295047369547/1000000000000000000:ℚ) (6962409624327,6966264545774)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1123620432172,1135322019253), powerIntervalFromScaled (497627963/1284873600:ℚ) (1351367972926,1364247536853)⟩,⟨powerIntervalFromScaled (15850885971696403/20000000000000000:ℚ) (7094789594727,7098513404803), powerIntervalFromScaled (105846517307895701/125000000000000000:ℚ) (7822934313694,7825871310222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1744840136735,1759337735960), powerIntervalFromScaled (9617235707/20557977600:ℚ) (2013016938601,2028367907400)⟩,⟨powerIntervalFromScaled (14522645230602403/20000000000000000:ℚ) (6234946741081,6239451475279), powerIntervalFromScaled (98081271000858201/125000000000000000:ℚ) (6990718600253,6994545804688)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (2027179380487,2042570481311), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2334148882910,2350299484495)⟩,⟨powerIntervalFromScaled (13878782076412403/20000000000000000:ℚ) (5831229095440,5836039388962), powerIntervalFromScaled (94552030453958201/125000000000000000:ℚ) (6622590720909,6626764424142)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1351367972926,1364247536853), powerIntervalFromScaled (674132563/1606092000:ℚ) (1601315881959,1615277940939)⟩,⟨powerIntervalFromScaled (398040600212998771/500000000000000000:ℚ) (7141578430333,7145254993969), powerIntervalFromScaled (425095335257049861/500000000000000000:ℚ) (7869600481500,7872483415100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (2013016938601,2028367907400), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2301429112447,2317508365787)⟩,⟨powerIntervalFromScaled (362929078970598771/500000000000000000:ℚ) (6231472698806,6235980236554), powerIntervalFromScaled (392012886973299861/500000000000000000:ℚ) (6982508194748,6986343455960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2334148882910,2350299484495), powerIntervalFromScaled (429021187/803046000:ℚ) (2663960915252,2680713895714)⟩,⟨powerIntervalFromScaled (344768802474248771/500000000000000000:ℚ) (5776713011991,5781561357535), powerIntervalFromScaled (375956289757849861/500000000000000000:ℚ) (6564466288624,6568691887495)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB0T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1601315881959,1615277940939), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1873661636139,1888591913719)⟩,⟨powerIntervalFromScaled (795065072806932831/1000000000000000000:ℚ) (7128126163843,7131816359399), powerIntervalFromScaled (849073829817981887/1000000000000000000:ℚ) (7854344712894,7857245366972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2301429112447,2317508365787), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2610218487476,2626887209891)⟩,⟨powerIntervalFromScaled (721235543189732831/1000000000000000000:ℚ) (6172978974153,6177533270709), powerIntervalFromScaled (779062506769181887/1000000000000000000:ℚ) (6917355054456,6921253725508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2663960915252,2680713895714), powerIntervalFromScaled (3640559933/6424368000:ℚ) (3016773503279,3033956342780)⟩,⟨powerIntervalFromScaled (680528629900832831/1000000000000000000:ℚ) (5665646172024,5670569601849), powerIntervalFromScaled (742809326488681887/1000000000000000000:ℚ) (6447485451098,6451813104379)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1873661636139,1888591913719), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2168589544018,2184356092932)⟩,⟨powerIntervalFromScaled (789497802802682227/1000000000000000000:ℚ) (7054567838629,7058331887262), powerIntervalFromScaled (421711974201030749/500000000000000000:ℚ) (7777315258497,7780304693987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2610218487476,2626887209891), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2939519324638,2956625628146)⟩,⟨powerIntervalFromScaled (712270849281282227/1000000000000000000:ℚ) (6060049954570,6064692122050), powerIntervalFromScaled (384884131634180749/500000000000000000:ℚ) (6795880236080,6799894621935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (3016773503279,3033956342780), powerIntervalFromScaled (384895037/642436800:ℚ) (3392736343332,3410161853450)⟩,⟨powerIntervalFromScaled (666917226750882227/1000000000000000000:ℚ) (5499163937709,5504193662991), powerIntervalFromScaled (364556380844030749/500000000000000000:ℚ) (6272762470815,6277236496813)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2168589544018,2184356092932), powerIntervalFromScaled (882523/1606092:ℚ) (2826873307364,2843850676334)⟩,⟨powerIntervalFromScaled (745271372173067579/1000000000000000000:ℚ) (6479056857402,6483357284686), powerIntervalFromScaled (212579704258712333/250000000000000000:ℚ) (7871351542008,7874232438756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2939519324638,2956625628146), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3660159321115,3677635732221)⟩,⟨powerIntervalFromScaled (661892866584367579/1000000000000000000:ℚ) (5438116540305,5443183325615), powerIntervalFromScaled (193306459743212333/250000000000000000:ℚ) (6840989283792,6844961083524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3392736343332,3410161853450), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4214675068297,4231968899026)⟩,⟨powerIntervalFromScaled (606459549903867579/1000000000000000000:ℚ) (4779408412676,4784805871504), powerIntervalFromScaled (181976034275862333/250000000000000000:ℚ) (6257418898869,6261905426692)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB0T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB0T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2826873307364,2843850676334), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (212801820012135161/500000000000000000:ℚ) (2833617374947,2839085538733), powerIntervalFromScaled (422501334631912769/500000000000000000:ℚ) (7798814590517,7801779363354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3660159321115,3677635732221), powerIntervalFromScaled (927505853/1070728000:ℚ) (7386098976669,7396712661445)⟩,⟨powerIntervalFromScaled (163330893030035161/500000000000000000:ℚ) (1917417053921,1922264660070), powerIntervalFromScaled (380837033944362769/500000000000000000:ℚ) (6690657127843,6694769068826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4214675068297,4231968899026), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (110127976142335161/500000000000000000:ℚ) (1071608279363,1075273539886), powerIntervalFromScaled (353111246585262769/500000000000000000:ℚ) (5984239251844,5988938608332)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB0T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB0T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB0T2Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (429021187/401523000:ℚ) (11492472056308,11500087362745)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (274837142477714839/500000000000000000:ℚ) (4133767975030,4139354613391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7386098976669,7396712661445), powerIntervalFromScaled (14280407417/12848736000:ℚ) (12483846022626,12497041306593)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (225218525064264839/500000000000000000:ℚ) (3081044461304,3086595035709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14231873361548,14255809721893)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171821498019264839/500000000000000000:ℚ) (2066361515135,2071348765439)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11492472056308,11500087362745), powerIntervalFromScaled (1066432811/803046000:ℚ) (18142847841012,18194385365599)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (157809076999137333/250000000000000000:ℚ) (5070435827811,5075703244200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14280407417/12848736000:ℚ) (12483846022626,12497041306593), powerIntervalFromScaled (8715372299/6424368000:ℚ) (18973900579606,19031857441452)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (178745878895462333/250000000000000000:ℚ) (6094150645201,6098766614775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14231873361548,14255809721893), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21584321086607,21663545125063)⟩,⟨powerIntervalFromScaled (8113585649510241/250000000000000000:ℚ) (63438821995,63931502245), powerIntervalFromScaled (244538070985737333/250000000000000000:ℚ) (9679170214722,9679652763457)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB0T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18142847841012,18194385365599), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22066062321191,22149382616959)⟩,⟨powerIntervalFromScaled (133157855544110337/500000000000000000:ℚ) (1418326479163,1422567854929), powerIntervalFromScaled (206505559704457311/250000000000000000:ℚ) (7541608733178,7544862548635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (18973900579606,19031857441452), powerIntervalFromScaled (38011826377/25697472000:ℚ) (22754091717521,22843349668952)⟩,⟨powerIntervalFromScaled (174710492473810337/500000000000000000:ℚ) (2117854492850,2122886136537), powerIntervalFromScaled (223854736004282311/250000000000000000:ℚ) (8495357294374,8497475426926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21584321086607,21663545125063), powerIntervalFromScaled (252516587/160609200:ℚ) (25863716610202,25981015856721)⟩,⟨powerIntervalFromScaled (305231517823860337/500000000000000000:ℚ) (4826056546953,4831434942409), powerIntervalFromScaled (302296390698507311/250000000000000000:ℚ) (13230892461946,13236565465028)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22066062321191,22149382616959), powerIntervalFromScaled (978180511/642436800:ℚ) (24178872814146,24280741018433)⟩,⟨powerIntervalFromScaled (282754250300788767/500000000000000000:ℚ) (4310751743720,4316300917422), powerIntervalFromScaled (441037860468365257/500000000000000000:ℚ) (8309143929558,8311497252080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (22754091717521,22843349668952), powerIntervalFromScaled (15834797987/10278988800:ℚ) (24779382646605,24886688020183)⟩,⟨powerIntervalFromScaled (317155720117288767/500000000000000000:ℚ) (5106941683799,5112190955126), powerIntervalFromScaled (471335210555865257/500000000000000000:ℚ) (9165376275664,9166597549979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (25863716610202,25981015856721), powerIntervalFromScaled (5258722177/3212184000:ℚ) (28155782826932,28294915731084)⟩,⟨powerIntervalFromScaled (472636964751338767/500000000000000000:ℚ) (9202768142874,9203937110334), powerIntervalFromScaled (641746596100915257/500000000000000000:ℚ) (14446576091770,14454715722540)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (978180511/642436800:ℚ) (24178872814146,24280741018433), powerIntervalFromScaled (79676453/50190375:ℚ) (26393079037025,26515337159467)⟩,⟨powerIntervalFromScaled (673860079514433111/1000000000000000000:ℚ) (5583882441553,5588859023685), powerIntervalFromScaled (1012356090066916347/1000000000000000000:ℚ) (10182652665264,10182934878182)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (24779382646605,24886688020183), powerIntervalFromScaled (6860360593/4282912000:ℚ) (26895298220660,27022308146744)⟩,⟨powerIntervalFromScaled (733911062760333111/1000000000000000000:ℚ) (6333796666330,6338220395894), powerIntervalFromScaled (1063053188794616347/1000000000000000000:ℚ) (10943098289810,10944608475746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (28155782826932,28294915731084), powerIntervalFromScaled (2733556307/1606092000:ℚ) (30549982866195,30712880294204)⟩,⟨powerIntervalFromScaled (1071551080793033111/1000000000000000000:ℚ) (11072278264552,11074005265004), powerIntervalFromScaled (1432110403540616347/1000000000000000000:ℚ) (16978487974331,16992255254101)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB0T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (26393079037025,26515337159467), powerIntervalFromScaled (10406976421/6424368000:ℚ) (27538338681333,27671498513463)⟩,⟨powerIntervalFromScaled (840113611478882837/1000000000000000000:ℚ) (7732296650931,7735337434590), powerIntervalFromScaled (102489319309267577/100000000000000000:ℚ) (10369064136321,10369639550059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (26895298220660,27022308146744), powerIntervalFromScaled (167798991413/102789888000:ℚ) (27987351472019,28124848475728)⟩,⟨powerIntervalFromScaled (890335529842382837/1000000000000000000:ℚ) (8424258006817,8426466681747), powerIntervalFromScaled (107022818931917577/100000000000000000:ℚ) (11052136423445,11053829465212)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (30549982866195,30712880294204), powerIntervalFromScaled (2228523133/1284873600:ℚ) (31785507911480,31961026776897)⟩,⟨powerIntervalFromScaled (1255803994395882837/1000000000000000000:ℚ) (13989566538897,13996759738320), powerIntervalFromScaled (145384601943607577/100000000000000000:ℚ) (17359665622734,17374332621810)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406976421/6424368000:ℚ) (27538338681333,27671498513463), powerIntervalFromScaled (5307683429/3212184000:ℚ) (28709105058882,28853646088086)⟩,⟨powerIntervalFromScaled (8969906355135721/10000000000000000:ℚ) (8517378773165,8519468677520), powerIntervalFromScaled (271956487054203119/250000000000000000:ℚ) (11321035452603,11323186453393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167798991413/102789888000:ℚ) (27987351472019,28124848475728), powerIntervalFromScaled (85474664297/51394944000:ℚ) (29102192818263,29250607069624)⟩,⟨powerIntervalFromScaled (9418919145821721/10000000000000000:ℚ) (9154204822708,9155441679441), powerIntervalFromScaled (281880511592653119/250000000000000000:ℚ) (11935176722136,11938410037261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (31785507911480,31961026776897), powerIntervalFromScaled (5675503051/3212184000:ℚ) (33046714508725,33235355462639)⟩,⟨powerIntervalFromScaled (13217075585282721/10000000000000000:ℚ) (15085006557995,15094505322556), powerIntervalFromScaled (381499221418028119/250000000000000000:ℚ) (18644292048005,18662084262080)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396)⟩ ![
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (28709105058882,28853646088086), powerIntervalFromScaled (2164751459/1284873600:ℚ) (29905428793149,30061836621554)⟩,⟨powerIntervalFromScaled (238481681858971119/250000000000000000:ℚ) (9327392736676,9328385699350), powerIntervalFromScaled (575426433962163171/500000000000000000:ℚ) (12300963868475,12304865019377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (29102192818263,29250607069624), powerIntervalFromScaled (2321328877/1370531840:ℚ) (30239864687819,30399631485112)⟩,⟨powerIntervalFromScaled (248308875843496119/250000000000000000:ℚ) (9900304164385,9900455820056), powerIntervalFromScaled (592316177140063171/500000000000000000:ℚ) (12836816379225,12841725856728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (33046714508725,33235355462639), powerIntervalFromScaled (11559396539/6424368000:ℚ) (34333650290815,34535919773968)⟩,⟨powerIntervalFromScaled (346921918105046119/250000000000000000:ℚ) (16207967949043,16219956943023), powerIntervalFromScaled (799130591582863171/500000000000000000:ℚ) (19960125800653,19981260041494)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (2164751459/1284873600:ℚ) (29905428793149,30061836621554), powerIntervalFromScaled (2758036933/1606092000:ℚ) (31127359620862,31296125869182)⟩,⟨powerIntervalFromScaled (1010917526407708391/1000000000000000000:ℚ) (10161332608955,10161581619935), powerIntervalFromScaled (18968260507233497/15625000000000000:ℚ) (13308105577260,13313930308204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (30239864687819,30399631485112), powerIntervalFromScaled (44312500739/25697472000:ℚ) (31400408811088,31571968505097)⟩,⟨powerIntervalFromScaled (1044361115874708391/1000000000000000000:ℚ) (10660674212268,10661718565025), powerIntervalFromScaled (38798529251701369/31250000000000000:ℚ) (13756201572190,13762920279763)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (34333650290815,34535919773968), powerIntervalFromScaled (367743343/200761500:ℚ) (35646362109926,35862772267464)⟩,⟨powerIntervalFromScaled (1453739676174308391/1000000000000000000:ℚ) (17357794064578,17372456614475), powerIntervalFromScaled (13051822752274561/7812500000000000:ℚ) (21306494757701,21331186446068)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB0T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (31127359620862,31296125869182), powerIntervalFromScaled (11240538169/6424368000:ℚ) (32374946424174,32556568638846)⟩,⟨powerIntervalFromScaled (1067958892078109759/1000000000000000000:ℚ) (11017612446511,11019247412648), powerIntervalFromScaled (1277168352929416861/1000000000000000000:ℚ) (14341768941761,14349689538973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (31400408811088,31571968505097), powerIntervalFromScaled (180400340137/102789888000:ℚ) (32583866244247,32767664164962)⟩,⟨powerIntervalFromScaled (1095263811100709759/1000000000000000000:ℚ) (11435311466962,11437660069911), powerIntervalFromScaled (1298277905541016861/1000000000000000000:ℚ) (14692524310268,14701182507905)⟩⟩,
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (35646362109926,35862772267464), powerIntervalFromScaled (11976177413/6424368000:ℚ) (36984896064052,37215964663031)⟩,⟨powerIntervalFromScaled (1519859140984509759/1000000000000000000:ℚ) (18533867766398,18551385867222), powerIntervalFromScaled (1743107955347916861/1000000000000000000:ℚ) (22682764509601,22711227681313)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289), powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546)⟩ ![
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (32374946424174,32556568638846), powerIntervalFromScaled (907578671/513949440:ℚ) (33008375866198,33196614471134)⟩,⟨powerIntervalFromScaled (579598820820802063/500000000000000000:ℚ) (12432654982463,12436800679646), powerIntervalFromScaled (1275786714081653687/1000000000000000000:ℚ) (14318906865167,14326779839395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (32583866244247,32767664164962), powerIntervalFromScaled (72790203491/41115955200:ℚ) (33184200103319,33374285672666)⟩,⟨powerIntervalFromScaled (590044811824452063/500000000000000000:ℚ) (12764327135447,12769098168795), powerIntervalFromScaled (1293553834234853687/1000000000000000000:ℚ) (14613792859225,14622284363829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (36984896064052,37215964663031), powerIntervalFromScaled (24160745263/12848736000:ℚ) (37663860547371,37902454264651)⟩,⟨powerIntervalFromScaled (810096302814702063/500000000000000000:ℚ) (20365136763672,20387326898003), powerIntervalFromScaled (1746370693433353687/1000000000000000000:ℚ) (22745371722689,22774009570683)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (907578671/513949440:ℚ) (33008375866198,33196614471134), powerIntervalFromScaled (5724464303/3212184000:ℚ) (33648237261080,33843218824543)⟩,⟨powerIntervalFromScaled (1188389831335844583/1000000000000000000:ℚ) (12896874830984,12901899487427), powerIntervalFromScaled (1306797844593826159/1000000000000000000:ℚ) (14834861125144,14843822324083)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (33184200103319,33374285672666), powerIntervalFromScaled (30591779553/17131648000:ℚ) (33790277391850,33986763777492)⟩,⟨powerIntervalFromScaled (1205972255047944583/1000000000000000000:ℚ) (13179101647137,13184673265632), powerIntervalFromScaled (1321152339888726159/1000000000000000000:ℚ) (15075667375452,15085145954952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (37663860547371,37902454264651), powerIntervalFromScaled (243691357/128487360:ℚ) (38349297522188,38595547871687)⟩,⟨powerIntervalFromScaled (1653938299453144583/1000000000000000000:ℚ) (20993408437565,21017260904702), powerIntervalFromScaled (1782030749308226159/1000000000000000000:ℚ) (23433240347605,23463814639843)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB0T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346)⟩ ![
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (33648237261080,33843218824543), powerIntervalFromScaled (23106247649/12848736000:ℚ) (34294536492017,34496388298240)⟩,⟨powerIntervalFromScaled (608796665703029963/500000000000000000:ℚ) (13366714110021,13372654468889), powerIntervalFromScaled (133782641758985469/100000000000000000:ℚ) (15356946478077,15367036862768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (33790277391850,33986763777492), powerIntervalFromScaled (370251691817/205579776000:ℚ) (34402103062114,34605104034515)⟩,⟨powerIntervalFromScaled (615898672241529963/500000000000000000:ℚ) (13597180634327,13603579484376), powerIntervalFromScaled (134869799121735469/100000000000000000:ℚ) (15541239869858,15551735403826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (38349297522188,38595547871687), powerIntervalFromScaled (24577526137/12848736000:ℚ) (39041212549647,39295251725960)⟩,⟨powerIntervalFromScaled (843849678758429963/500000000000000000:ℚ) (21628075362309,21653636393236), powerIntervalFromScaled (181771276036185469/100000000000000000:ℚ) (24128093526531,24160655405605)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346), powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001)⟩ ![
    ⟨⟨powerIntervalFromScaled (23106247649/12848736000:ℚ) (34294536492017,34496388298240), powerIntervalFromScaled (11657319043/6424368000:ℚ) (34947279394215,35156129438152)⟩,⟨powerIntervalFromScaled (1246807684803771231/1000000000000000000:ℚ) (13842102570060,13848995235771), powerIntervalFromScaled (136887190501897789/100000000000000000:ℚ) (15885091992928,15896352384626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (34402103062114,34605104034515), powerIntervalFromScaled (186701014499/102789888000:ℚ) (35019682028280,35229311956543)⟩,⟨powerIntervalFromScaled (1257564341813471231/1000000000000000000:ℚ) (14018480188980,14025732595289), powerIntervalFromScaled (137619015685807789/100000000000000000:ℚ) (16010423869073,16021965900034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (39041212549647,39295251725960), powerIntervalFromScaled (12392958287/6424368000:ℚ) (39739611148252,40001572021963)⟩,⟨powerIntervalFromScaled (1721475290566771231/1000000000000000000:ℚ) (22269071888615,22296387547352), powerIntervalFromScaled (185341616340007789/100000000000000000:ℚ) (24829864090622,24864464533001)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001), powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368)⟩ ![
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (34947279394215,35156129438152), powerIntervalFromScaled (23523028523/12848736000:ℚ) (35606471755707,35822448737875)⟩,⟨powerIntervalFromScaled (9969003476514461/7812500000000000:ℚ) (14322972134622,14330853572942), powerIntervalFromScaled (1399933791013378729/1000000000000000000:ℚ) (16419228827561,16431699907804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (35019682028280,35229311956543), powerIntervalFromScaled (7383379729/4030976000:ℚ) (35643019167028,35859393014792)⟩,⟨powerIntervalFromScaled (40102272137510969/31250000000000000:ℚ) (14442918389919,14451050356862), powerIntervalFromScaled (1403628218705078729/1000000000000000000:ℚ) (16483134843269,16495752577973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (39739611148252,40001572021963), powerIntervalFromScaled (24994307011/12848736000:ℚ) (40444498794555,40714514907619)⟩,⟨powerIntervalFromScaled (54852050637423469/31250000000000000:ℚ) (22916334009495,22945450193832), powerIntervalFromScaled (1889140407987778729/1000000000000000000:ℚ) (25538486493257,25575176309873)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (23523028523/12848736000:ℚ) (35606471755707,35822448737875), powerIntervalFromScaled (296642737/160609200:ℚ) (36272119318146,36495352639548)⟩,⟨powerIntervalFromScaled (652633587785237231/500000000000000000:ℚ) (14809256777373,14818163315571), powerIntervalFromScaled (286202314287805927/200000000000000000:ℚ) (16959290115112,16973012425841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (35643019167028,35859393014792), powerIntervalFromScaled (296642737/160609200:ℚ) (36272119318146,36495352639548)⟩,⟨powerIntervalFromScaled (654460958351287231/500000000000000000:ℚ) (14870415206460,14879452419486), powerIntervalFromScaled (286202314287805927/200000000000000000:ℚ) (16959290115112,16973012425841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (40444498794555,40714514907619), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41155880923823,41434086485016)⟩,⟨powerIntervalFromScaled (894534939727637231/500000000000000000:ℚ) (23569799283884,23600761726134), powerIntervalFromScaled (384976991197165927/200000000000000000:ℚ) (26253896736540,26292726573391)⟩⟩]))

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB0T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB0T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB0T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB0T2Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB0T2Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB0T2Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (461763727/1070728000:ℚ) (1695519472392,1709839616336)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (46852547947547577/100000000000000000:ℚ) (3265423441227,3271015516025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (103309616914,105572889041), powerIntervalFromScaled (4253796047/12848736000:ℚ) (970562044026,981350483301)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (50279238005497577/100000000000000000:ℚ) (3624038677188,3629666624465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (103309616914,105572889041), powerIntervalFromScaled (739617643/2141456000:ℚ) (1061228746314,1072570935951)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (50279238005497577/100000000000000000:ℚ) (3624038677188,3629666624465)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1695519472392,1709839616336), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2644452037637,2661175032360)⟩,⟨powerIntervalFromScaled (245235294863833111/1000000000000000000:ℚ) (1255764499253,1259754176491), powerIntervalFromScaled (269914835927115257/500000000000000000:ℚ) (4024945157401,4030549111814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (970562044026,981350483301), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1763292540544,1777854816662)⟩,⟨powerIntervalFromScaled (333567316433633111/1000000000000000000:ℚ) (1977552448218,1982458491671), powerIntervalFromScaled (306162707345415257/500000000000000000:ℚ) (4847806518177,4853175789279)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (1061228746314,1072570935951), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1950049656775,1965216414815)⟩,⟨powerIntervalFromScaled (314831156618333111/1000000000000000000:ℚ) (1815796138341,1820538383625), powerIntervalFromScaled (301629372231015257/500000000000000000:ℚ) (4742218309424,4747630468320)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2644452037637,2661175032360), powerIntervalFromScaled (499341369/856582400:ℚ) (3202402570337,3219731390028)⟩,⟨powerIntervalFromScaled (192718893992110337/500000000000000000:ℚ) (2447877421693,2453149953313), powerIntervalFromScaled (264159630231175019/500000000000000000:ℚ) (3898902448898,3904520829197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1763292540544,1777854816662), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2253262384027,2269232576005)⟩,⟨powerIntervalFromScaled (240243834693260337/500000000000000000:ℚ) (3389240321923,3394851272038), powerIntervalFromScaled (308217605085825019/500000000000000000:ℚ) (4895914624263,4901263184732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1950049656775,1965216414815), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2501397498439,2517879406694)⟩,⟨powerIntervalFromScaled (227811493158810337/500000000000000000:ℚ) (3133551789377,3139115857855), powerIntervalFromScaled (298879749274275019/500000000000000000:ℚ) (4678541937861,4683978229147)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3202402570337,3219731390028), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3816773810817,3834236569501)⟩,⟨powerIntervalFromScaled (50926026428783131/125000000000000000:ℚ) (2656621434826,2662010521629), powerIntervalFromScaled (136555930022057311/250000000000000000:ℚ) (4095518721895,4101111951626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2253262384027,2269232576005), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2806744558896,2823696669496)⟩,⟨powerIntervalFromScaled (63557775178845631/125000000000000000:ℚ) (3684527915569,3690156411363), powerIntervalFromScaled (160284434679807311/250000000000000000:ℚ) (5188280028313,5193487440954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2501397498439,2517879406694), powerIntervalFromScaled (1851033307/3212184000:ℚ) (3125324797487,3142599373779)⟩,⟨powerIntervalFromScaled (59571491375308131/125000000000000000:ℚ) (3348546219491,3354151741598), powerIntervalFromScaled (154081056819507311/250000000000000000:ℚ) (4894613477685,4899962607837)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3816773810817,3834236569501), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4145280881169,4162617481881)⟩,⟨powerIntervalFromScaled (112096314563785241/250000000000000000:ℚ) (3060349342753,3065894223959), powerIntervalFromScaled (518043599264669039/1000000000000000000:ℚ) (3787479320220,3793105271788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2806744558896,2823696669496), powerIntervalFromScaled (59073026407/102789888000:ℚ) (3107534275145,3124795058750)⟩,⟨powerIntervalFromScaled (138041875142060241/250000000000000000:ℚ) (4161476366041,4167057891321), powerIntervalFromScaled (619046524456769039/1000000000000000000:ℚ) (4926561445233,4931896435060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (3125324797487,3142599373779), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3464774035784,3482222775526)⟩,⟨powerIntervalFromScaled (129106182222660241/250000000000000000:ℚ) (3770020495571,3775647183069), powerIntervalFromScaled (587188500597669039/1000000000000000000:ℚ) (4556922151892,4562400839058)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4145280881169,4162617481881), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4488084886506,4505158368059)⟩,⟨powerIntervalFromScaled (223735647303018441/500000000000000000:ℚ) (3051145268729,3056687549236), powerIntervalFromScaled (516076976051969547/1000000000000000000:ℚ) (3766273526400,3771900355752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (3107534275145,3124795058750), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3424471699205,3441908327475)⟩,⟨powerIntervalFromScaled (276898149332218441/500000000000000000:ℚ) (4179610257068,4185188283280), powerIntervalFromScaled (619851636654369547/1000000000000000000:ℚ) (4936022811419,4941353552744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3464774035784,3482222775526), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3822680483292,3840142123145)⟩,⟨powerIntervalFromScaled (256986459548718441/500000000000000000:ℚ) (3743628377518,3749255942671), powerIntervalFromScaled (584127660590469547/1000000000000000000:ℚ) (4521900449162,4527390430489)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682)⟩ ![
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4488084886506,4505158368059), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4845245183388,4861912661668)⟩,⟨powerIntervalFromScaled (8855555722066403/20000000000000000:ℚ) (3004020442419,3009548739349), powerIntervalFromScaled (63790711628720701/125000000000000000:ℚ) (3704479232982,3710107575501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3424471699205,3441908327475), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3757638820170,3775110381327)⟩,⟨powerIntervalFromScaled (11029160282748403/20000000000000000:ℚ) (4153585400087,4159168410303), powerIntervalFromScaled (77085876469983201/125000000000000000:ℚ) (4898867121474,4904214387287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3822680483292,3840142123145), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4199139004386,4216442883861)⟩,⟨powerIntervalFromScaled (10146495277680403/20000000000000000:ℚ) (3672367128899,3677995637157), powerIntervalFromScaled (72108266668895701/125000000000000000:ℚ) (4439164657515,4444679668011)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4845245183388,4861912661668), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5216819206382,5232932047015)⟩,⟨powerIntervalFromScaled (217157894909198771/500000000000000000:ℚ) (2919658815557,2925159244019), powerIntervalFromScaled (250401474733949861/500000000000000000:ℚ) (3602890852208,3608518244861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3757638820170,3775110381327), powerIntervalFromScaled (16855144771/25697472000:ℚ) (4107114405912,4124472190341)⟩,⟨powerIntervalFromScaled (272580887742898771/500000000000000000:ℚ) (4083770247534,4089365392461), powerIntervalFromScaled (304781792894849861/500000000000000000:ℚ) (4815563539740,4820946283605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4199139004386,4216442883861), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4594240692676,4611207090246)⟩,⟨powerIntervalFromScaled (248244142747648771/500000000000000000:ℚ) (3557163034989,3562788578050), powerIntervalFromScaled (282706783684049861/500000000000000000:ℚ) (4309683532371,4315232965979)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5216819206382,5232932047015), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5602862595629,5618266575777)⟩,⟨powerIntervalFromScaled (422097606601132831/1000000000000000000:ℚ) (2799226720506,2804680877077), powerIntervalFromScaled (487523497375681887/1000000000000000000:ℚ) (3462756920815,3468375789044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (4107114405912,4124472190341), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4472974260595,4490062024808)⟩,⟨powerIntervalFromScaled (534918061698032831/1000000000000000000:ℚ) (3971003266169,3976614144120), powerIntervalFromScaled (598493977422681887/1000000000000000000:ℚ) (4687030473116,4692463623495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4594240692676,4611207090246), powerIntervalFromScaled (37032601337/51394944000:ℚ) (5008073175834,5024513619289)⟩,⟨powerIntervalFromScaled (481472902249932831/1000000000000000000:ℚ) (3399504243052,3405116443891), powerIntervalFromScaled (549781348746281887/1000000000000000000:ℚ) (4134956602687,4140543027523)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5602862595629,5618266575777), powerIntervalFromScaled (10088728283/12848736000:ℚ) (6003429311894,6017964772213)⟩,⟨powerIntervalFromScaled (406136934874582227/1000000000000000000:ℚ) (2644393323745,2649776294595), powerIntervalFromScaled (235251926226530749/500000000000000000:ℚ) (3285798222197,3291393889365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4472974260595,4490062024808), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4855291451973,4871945663380)⟩,⟨powerIntervalFromScaled (520738845757882227/1000000000000000000:ℚ) (3816604056940,3822228507300), powerIntervalFromScaled (291746342978230749/500000000000000000:ℚ) (4514646081542,4520138350610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (5008073175834,5024513619289), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5440720884273,5456438438262)⟩,⟨powerIntervalFromScaled (462289568269682227/1000000000000000000:ℚ) (3201469555019,3207049085409), powerIntervalFromScaled (264991397216280749/500000000000000000:ℚ) (3917038606754,3922655290319)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (6003429311894,6017964772213), powerIntervalFromScaled (536919011/642436800:ℚ) (6848340786942,6860639190504)⟩,⟨powerIntervalFromScaled (343592520756067579/1000000000000000000:ℚ) (2065913487527,2070900343029), powerIntervalFromScaled (116708710061812333/250000000000000000:ℚ) (3248044387992,3253633245035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4855291451973,4871945663380), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5669577621927,5684846096569)⟩,⟨powerIntervalFromScaled (461171830149567579/1000000000000000000:ℚ) (3190049516872,3195626602794), powerIntervalFromScaled (145412156559837333/250000000000000000:ℚ) (4493599644936,4499098450299)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5440720884273,5456438438262), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6362785114712,6376433549147)⟩,⟨powerIntervalFromScaled (392013084891767579/1000000000000000000:ℚ) (2509771394739,2515081225519), powerIntervalFromScaled (130776420752337333/250000000000000000:ℚ) (3842239290872,3847862138658)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6848340786942,6860639190504), powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (221427960653012769/500000000000000000:ℚ) (3004803014676,3010331553005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5669577621927,5684846096569), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9598082473086,9599948674424)⟩,⟨powerIntervalFromScaled (53169092381085161/500000000000000000:ℚ) (365769871159,367624564668), powerIntervalFromScaled (280366118903762769/500000000000000000:ℚ) (4257114188745,4262675910990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6362785114712,6376433549147), powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (245705744264512769/500000000000000000:ℚ) (3503599845805,3509222078543)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15716888944907,15750765417907)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4473865417907/10000000000000:ℚ) (3050292218407,3055834255728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9598082473086,9599948674424), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14595893640481,14622200710806)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1672650355403/5000000000000:ℚ) (1985983868467,1990897879594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16488387753338,16527698201325)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (210031928053/400000000000:ℚ) (3863663484529,3869284792348)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15716888944907,15750765417907), powerIntervalFromScaled (574496653/428291200:ℚ) (18528981110897,18583479037012)⟩,⟨powerIntervalFromScaled (300233158669532831/1000000000000000000:ℚ) (1692892744385,1697495880500), powerIntervalFromScaled (167536418784462333/250000000000000000:ℚ) (5538506335835,5543511628134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14595893640481,14622200710806), powerIntervalFromScaled (15788353/12092928:ℚ) (17506174678785,17552917483259)⟩,⟨powerIntervalFromScaled (188133628226932831/1000000000000000000:ℚ) (849130137928,852337623155), powerIntervalFromScaled (141772379940637333/250000000000000000:ℚ) (4328554295613,4334099078294)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16488387753338,16527698201325), powerIntervalFromScaled (5928876341/4282912000:ℚ) (19796563463017,19861046989282)⟩,⟨powerIntervalFromScaled (377383039512632831/1000000000000000000:ℚ) (2372740138723,2377964166899), powerIntervalFromScaled (199475617591212333/250000000000000000:ℚ) (7165710244233,7169362256845)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18528981110897,18583479037012), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20026131409048,20092465815538)⟩,⟨powerIntervalFromScaled (10529743267196403/20000000000000000:ℚ) (3878960028555,3884580125681), powerIntervalFromScaled (369597024680249861/500000000000000000:ℚ) (6401216140693,6405583267923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17506174678785,17552917483259), powerIntervalFromScaled (69883017809/51394944000:ℚ) (19065475155442,19124150197319)⟩,⟨powerIntervalFromScaled (8484130402972403/20000000000000000:ℚ) (2819896804267,2825359456677), powerIntervalFromScaled (321181243769299861/500000000000000000:ℚ) (5202917258882,5208116931086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (19796563463017,19861046989282), powerIntervalFromScaled (37056471731/25697472000:ℚ) (21569729368090,21648830132740)⟩,⟨powerIntervalFromScaled (13064907971436403/20000000000000000:ℚ) (5333563655550,5338691472857), powerIntervalFromScaled (447415240540349861/500000000000000000:ℚ) (8487116882577,8489245555690)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20026131409048,20092465815538), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21584321086607,21663545125063)⟩,⟨powerIntervalFromScaled (152970036837010241/250000000000000000:ℚ) (4842603551702,4847975019101), powerIntervalFromScaled (841579576675169547/1000000000000000000:ℚ) (7752222502356,7755240607848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69883017809/51394944000:ℚ) (19065475155442,19124150197319), powerIntervalFromScaled (9083191921/6424368000:ℚ) (20694596778090,20766392089501)⟩,⟨powerIntervalFromScaled (128953630496860241/250000000000000000:ℚ) (3763446430888,3769073363497), powerIntervalFromScaled (751864273118969547/1000000000000000000:ℚ) (6563843741155,6568069891617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (21569729368090,21648830132740), powerIntervalFromScaled (4817460677/3212184000:ℚ) (23422718774081,23517842724565)⟩,⟨powerIntervalFromScaled (191559985813060241/250000000000000000:ℚ) (6749947588193,6754004867755), powerIntervalFromScaled (1027009336625369547/1000000000000000000:ℚ) (10400635720075,10401261303260)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21584321086607,21663545125063), powerIntervalFromScaled (443741869/302323200:ℚ) (22386374157411,22472446099742)⟩,⟨powerIntervalFromScaled (182996376927682519/250000000000000000:ℚ) (6309280784837,6313724825645), powerIntervalFromScaled (214582146774032311/250000000000000000:ℚ) (7981050200269,7983802313904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (20694596778090,20766392089501), powerIntervalFromScaled (29622717659/20557977600:ℚ) (21535426266613,21614237418448)⟩,⟨powerIntervalFromScaled (160753269214757519/250000000000000000:ℚ) (5210697996564,5215893528547), powerIntervalFromScaled (193126929741682311/250000000000000000:ℚ) (6831612456514,6835593146136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (23422718774081,23517842724565), powerIntervalFromScaled (4621328501/3023232000:ℚ) (24379245829203,24482920382084)⟩,⟨powerIntervalFromScaled (228956319114532519/250000000000000000:ℚ) (8782702294259,8784445324776), powerIntervalFromScaled (264844003832582311/250000000000000000:ℚ) (10887351352851,10888768694455)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22386374157411,22472446099742), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23203768366303,23296961195322)⟩,⟨powerIntervalFromScaled (96761160515183131/125000000000000000:ℚ) (6852269180820,6856230260411), powerIntervalFromScaled (905133257661588703/1000000000000000000:ℚ) (8631761621611,8633703511060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29622717659/20557977600:ℚ) (21535426266613,21614237418448), powerIntervalFromScaled (75448052927/51394944000:ℚ) (22393812755691,22479948862237)⟩,⟨powerIntervalFromScaled (86124311880208131/125000000000000000:ℚ) (5769997618024,5774850596663), powerIntervalFromScaled (823432024353088703/1000000000000000000:ℚ) (7506724768967,7510016764644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4621328501/3023232000:ℚ) (24379245829203,24482920382084), powerIntervalFromScaled (13340966367/8565824000:ℚ) (25355845640476,25468436271133)⟩,⟨powerIntervalFromScaled (121672056412583131/125000000000000000:ℚ) (9609488703727,9610073930392), powerIntervalFromScaled (1122280765242688703/1000000000000000000:ℚ) (11853492128510,11856578638519)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780)⟩ ![
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23203768366303,23296961195322), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24036529935253,24137119771721)⟩,⟨powerIntervalFromScaled (40766277812529309/50000000000000000:ℚ) (7397887939421,7401297459762), powerIntervalFromScaled (475548220699075019/500000000000000000:ℚ) (9286569173318,9287620071920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (22393812755691,22479948862237), powerIntervalFromScaled (153678623413/102789888000:ℚ) (23269788954703,23363563038053)⟩,⟨powerIntervalFromScaled (36716499759469309/50000000000000000:ℚ) (6339134512785,6343553800742), powerIntervalFromScaled (436870384015675019/500000000000000000:ℚ) (8193501780025,8195997961691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (25355845640476,25468436271133), powerIntervalFromScaled (81529011887/51394944000:ℚ) (26352555787858,26474432486239)⟩,⟨powerIntervalFromScaled (51526664183394309/50000000000000000:ℚ) (10453279318661,10453988882833), powerIntervalFromScaled (592413856424975019/500000000000000000:ℚ) (12839936713423,12844852164444)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780), powerIntervalFromScaled (39/64:ℚ) (3516467239286,3533928263758)⟩ ![
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24036529935253,24137119771721), powerIntervalFromScaled (5245625161/3426329600:ℚ) (24458681565318,24563074419730)⟩,⟨powerIntervalFromScaled (438722718574787049/500000000000000000:ℚ) (8244837146097,8247270215878), powerIntervalFromScaled (476609107915893767/500000000000000000:ℚ) (9317167866673,9318175365915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (23269788954703,23363563038053), powerIntervalFromScaled (62027952877/41115955200:ℚ) (23714383269371,23812094929772)⟩,⟨powerIntervalFromScaled (400385669547287049/500000000000000000:ℚ) (7203775951684,7207388985179), powerIntervalFromScaled (439060133417993767/500000000000000000:ℚ) (8254199348983,8256620856127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (26352555787858,26474432486239), powerIntervalFromScaled (54847079153/34263296000:ℚ) (26858463810758,26985123681654)⟩,⟨powerIntervalFromScaled (554524011205037049/500000000000000000:ℚ) (11648066354914,11650787499344), powerIntervalFromScaled (597711571012093767/500000000000000000:ℚ) (13009535237790,13014777107940)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3516467239286,3533928263758), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (24458681565318,24563074419730), powerIntervalFromScaled (9916753669/6424368000:ℚ) (24884684689601,24992950749662)⟩,⟨powerIntervalFromScaled (448949541759410337/500000000000000000:ℚ) (8530115716591,8532189254420), powerIntervalFromScaled (487528290429578533/500000000000000000:ℚ) (9633984017646,9634533237315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62027952877/41115955200:ℚ) (23714383269371,23812094929772), powerIntervalFromScaled (39115285243/25697472000:ℚ) (24163387034565,24265115966932)⟩,⟨powerIntervalFromScaled (411734626962060337/500000000000000000:ℚ) (7507225792178,7510517241239), powerIntervalFromScaled (451136551293078533/500000000000000000:ℚ) (8591527748254,8593521967006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54847079153/34263296000:ℚ) (26858463810758,26985123681654), powerIntervalFromScaled (20753056393/12848736000:ℚ) (27369413229675,27500950433297)⟩,⟨powerIntervalFromScaled (568938654031410337/500000000000000000:ℚ) (12097091112463,12100617952190), powerIntervalFromScaled (612928274611328533/500000000000000000:ℚ) (13500634457594,13506840502889)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (41/64:ℚ) (3907816772519,3925257515074)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (24884684689601,24992950749662), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25314542476342,25426752310232)⟩,⟨powerIntervalFromScaled (459065552121360047/500000000000000000:ℚ) (8815364458319,8817063933992), powerIntervalFromScaled (498338425058315257/500000000000000000:ℚ) (9950982814869,9951057569554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (24163387034565,24265115966932), powerIntervalFromScaled (18570870559/12092928000:ℚ) (24616804190532,24722630562335)⟩,⟨powerIntervalFromScaled (423000669369560047/500000000000000000:ℚ) (7812424550706,7815373664274), powerIntervalFromScaled (463132337663465257/500000000000000000:ℚ) (8930888639101,8932432585964)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (27369413229675,27500950433297), powerIntervalFromScaled (167507664829/102789888000:ℚ) (27885408570768,28021917813160)⟩,⟨powerIntervalFromScaled (583301979125060047/500000000000000000:ℚ) (12549913095395,12554278338852), powerIntervalFromScaled (628096700204715257/500000000000000000:ℚ) (13995960866677,14003167151965)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3907816772519,3925257515074), powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182)⟩ ![
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25314542476342,25426752310232), powerIntervalFromScaled (13438888871/8565824000:ℚ) (25748258070513,25864482624389)⟩,⟨powerIntervalFromScaled (469070157935278021/500000000000000000:ℚ) (9100431609245,9101743179473), powerIntervalFromScaled (1018077672818704889/1000000000000000000:ℚ) (10267590742317,10268005908374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18570870559/12092928000:ℚ) (24616804190532,24722630562335), powerIntervalFromScaled (159243658531/102789888000:ℚ) (25074638646105,25184643093996)⟩,⟨powerIntervalFromScaled (434183243644778021/500000000000000000:ℚ) (8119214830334,8121801470255), powerIntervalFromScaled (950093719779404889/1000000000000000000:ℚ) (9272119951144,9273191290188)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167507664829/102789888000:ℚ) (27885408570768,28021917813160), powerIntervalFromScaled (28165146419/17131648000:ℚ) (28406454323947,28548030853066)⟩,⟨powerIntervalFromScaled (597613462656578021/500000000000000000:ℚ) (13006387944939,13011623726601), powerIntervalFromScaled (1286432495686404889/1000000000000000000:ℚ) (14495365915013,14503607908764)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182), powerIntervalFromScaled (43/64:ℚ) (4320944580369,4338162454595)⟩ ![
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (25748258070513,25864482624389), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26185834594179,26306145189701)⟩,⟨powerIntervalFromScaled (191585113041815289/200000000000000000:ℚ) (9385169653587,9386080154568), powerIntervalFromScaled (207851546625847513/200000000000000000:ℚ) (10583979321764,10584899141788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (25074638646105,25184643093996), powerIntervalFromScaled (321269834621/205579776000:ℚ) (25536894279236,25651157905721)⟩,⟨powerIntervalFromScaled (178112724553655289/200000000000000000:ℚ) (8427444101359,8429648738464), powerIntervalFromScaled (194751800946247513/200000000000000000:ℚ) (9615064341864,9615641380965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (28406454323947,28548030853066), powerIntervalFromScaled (170474092199/102789888000:ℚ) (28932554943485,29079294545338)⟩,⟨powerIntervalFromScaled (244749038110495289/200000000000000000:ℚ) (13466375264207,13472513147405), powerIntervalFromScaled (263314533738587513/200000000000000000:ℚ) (14998704944776,15008017521548)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4320944580369,4338162454595), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26185834594179,26306145189701), powerIntervalFromScaled (819326371/513949440:ℚ) (26627275146848,26751743478750)⟩,⟨powerIntervalFromScaled (488742863950188767/500000000000000000:ℚ) (9669435118575,9669932058432), powerIntervalFromScaled (1060215748491368239/1000000000000000000:ℚ) (10900073865669,10901512357644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (25536894279236,25651157905721), powerIntervalFromScaled (16202617609/10278988800:ℚ) (26003574937502,26122179307670)⟩,⟨powerIntervalFromScaled (456295848203038767/500000000000000000:ℚ) (8736964409284,8738768119220), powerIntervalFromScaled (997259331383368239/1000000000000000000:ℚ) (9959568923678,9959630610514)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (28932554943485,29079294545338), powerIntervalFromScaled (42989326471/25697472000:ℚ) (29463714848604,29615713843453)⟩,⟨powerIntervalFromScaled (626078881415488767/500000000000000000:ℚ) (13929738397195,13936809377054), powerIntervalFromScaled (1346612784961668239/1000000000000000000:ℚ) (15505836979484,15516254422522)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (45/64:ℚ) (4755965099134,4772746123403)⟩ ![
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (26627275146848,26751743478750), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27072582805813,27201280939499)⟩,⟨powerIntervalFromScaled (996819707094767093/1000000000000000000:ℚ) (9953088387777,9953159938878), powerIntervalFromScaled (1080950468070116347/1000000000000000000:ℚ) (11215728744013,11217699218081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (26003574937502,26122179307670), powerIntervalFromScaled (326834869739/205579776000:ℚ) (26474684438603,26597711576904)⟩,⟨powerIntervalFromScaled (934449686160167093/1000000000000000000:ℚ) (9047632109866,9049016568712), powerIntervalFromScaled (1020593531810616347/1000000000000000000:ℚ) (10305010933340,10305485015496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (29463714848604,29615713843453), powerIntervalFromScaled (57813506523/34263296000:ℚ) (29999938424058,30157293662677)⟩,⟨powerIntervalFromScaled (1280463677270367093/1000000000000000000:ℚ) (14396344226062,14404378732543), powerIntervalFromScaled (1376551740387916347/1000000000000000000:ℚ) (16016624530153,16028180534101)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4755965099134,4772746123403), powerIntervalFromScaled (91/128:ℚ) (4868153927370,4884791009290)⟩ ![
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27072582805813,27201280939499), powerIntervalFromScaled (165814230011/102789888000:ℚ) (27296687755817,27427527930111)⟩,⟨powerIntervalFromScaled (102871528325467599/100000000000000000:ℚ) (10426109871836,10426776042384), powerIntervalFromScaled (539368682373428977/500000000000000000:ℚ) (11181899639724,11183812441896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (26474684438603,26597711576904), powerIntervalFromScaled (656452257037/411159552000:ℚ) (26711901190199,26837170614418)⟩,⟨powerIntervalFromScaled (96892544653367599/100000000000000000:ℚ) (9544692967349,9545372980588), powerIntervalFromScaled (509850816588778977/500000000000000000:ℚ) (10291740071800,10292193235805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (29999938424058,30157293662677), powerIntervalFromScaled (348364252823/205579776000:ℚ) (30269950449108,30430020293430)⟩,⟨powerIntervalFromScaled (132145084507917599/100000000000000000:ℚ) (15080688219365,15090177649466), powerIntervalFromScaled (689493300539378977/500000000000000000:ℚ) (16058399144264,16070049381881)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4868153927370,4884791009290), powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273)⟩ ![
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (27296687755817,27427527930111), powerIntervalFromScaled (41615970487/25697472000:ℚ) (27521760626482,27654760995668)⟩,⟨powerIntervalFromScaled (1038336927212879063/1000000000000000000:ℚ) (10570160196760,10571057668532), powerIntervalFromScaled (108880924933121247/100000000000000000:ℚ) (11336121803391,11338298789995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (656452257037/411159552000:ℚ) (26711901190199,26837170614418), powerIntervalFromScaled (164808693649/102789888000:ℚ) (26950226570850,27077758957925)⟩,⟨powerIntervalFromScaled (979858270651079063/1000000000000000000:ℚ) (9704100655035,9704546281679), powerIntervalFromScaled (103110904555691247/100000000000000000:ℚ) (10461888639031,10462611976169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348364252823/205579776000:ℚ) (30269950449108,30430020293430), powerIntervalFromScaled (87461866627/51394944000:ℚ) (30541230020689,30704038880685)⟩,⟨powerIntervalFromScaled (1335663196541979063/1000000000000000000:ℚ) (15320360265781,15330370622065), powerIntervalFromScaled (139373703783291247/100000000000000000:ℚ) (16312217129553,16324443489958)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273), powerIntervalFromScaled (93/128:ℚ) (5096663789109,5112970131409)⟩ ![
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (27521760626482,27654760995668), powerIntervalFromScaled (11140902259/6852659200:ℚ) (27747801796368,27882980560404)⟩,⟨powerIntervalFromScaled (1047901533899338479/1000000000000000000:ℚ) (10713984986221,10715116400829), powerIntervalFromScaled (137353064734185229/125000000000000000:ℚ) (11490148968153,11492593017253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (26950226570850,27077758957925), powerIntervalFromScaled (132403458431/82231910400:ℚ) (27189661049580,27319477132985)⟩,⟨powerIntervalFromScaled (990748128336138479/1000000000000000000:ℚ) (9863726090934,9863933005098), powerIntervalFromScaled (130309271891447729/125000000000000000:ℚ) (10632296058864,10633294233863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (30541230020689,30704038880685), powerIntervalFromScaled (117110226731/68526592000:ℚ) (30813777677449,30979350028379)⟩,⟨powerIntervalFromScaled (1349848473320038479/1000000000000000000:ℚ) (15560784007837,15571322704878), powerIntervalFromScaled (176057683083872729/125000000000000000:ℚ) (16566860500425,16579670947806)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5096663789109,5112970131409), powerIntervalFromScaled (47/64:ℚ) (5212988119207,5229107333251)⟩ ![
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (27747801796368,27882980560404), powerIntervalFromScaled (83881592911/51394944000:ℚ) (27974811642708,28112187047085)⟩,⟨powerIntervalFromScaled (1057408974773417981/1000000000000000000:ℚ) (10857568098014,10858936016061), powerIntervalFromScaled (1108783025874467179/1000000000000000000:ℚ) (11643964342009,11646678246960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (132403458431/82231910400:ℚ) (27189661049580,27319477132985), powerIntervalFromScaled (332399904857/205579776000:ℚ) (27430205093635,27562325663189)⟩,⟨powerIntervalFromScaled (1001594900094617981/1000000000000000000:ℚ) (10023516651171,10023552701279), powerIntervalFromScaled (1053796887484867179/1000000000000000000:ℚ) (10802945313323,10804222913953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117110226731/68526592000:ℚ) (30813777677449,30979350028379), powerIntervalFromScaled (176406946939/102789888000:ℚ) (31087593955983,31255954338170)⟩,⟨powerIntervalFromScaled (1364006562881517981/1000000000000000000:ℚ) (15801943940909,15813018323220), powerIntervalFromScaled (1423159754982967179/1000000000000000000:ℚ) (16822313317461,16835715744119)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5212988119207,5229107333251), powerIntervalFromScaled (95/128:ℚ) (5330694220264,5346611582137)⟩ ![
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (27974811642708,28112187047085), powerIntervalFromScaled (168412837759/102789888000:ℚ) (28202790541418,28342380877013)⟩,⟨powerIntervalFromScaled (1066859122764792647/1000000000000000000:ℚ) (11000893593643,11002500495218), powerIntervalFromScaled (1118684630486445817/1000000000000000000:ℚ) (11797551336608,11800537806534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (27430205093635,27562325663189), powerIntervalFromScaled (667582327273/411159552000:ℚ) (27671859168496,27806305070172)⟩,⟨powerIntervalFromScaled (1012398467857492647/1000000000000000000:ℚ) (10183280937955,10183564130327), powerIntervalFromScaled (1065077049802345817/1000000000000000000:ℚ) (10973819600568,10975381137936)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (31087593955983,31255954338170), powerIntervalFromScaled (354297107563/205579776000:ℚ) (31362679390853,31533852409465)⟩,⟨powerIntervalFromScaled (1378137354092292647/1000000000000000000:ℚ) (16043824741748,16055442083988), powerIntervalFromScaled (1437831783731645817/1000000000000000000:ℚ) (17078559821834,17092562048366)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5330694220264,5346611582137), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (28202790541418,28342380877013), powerIntervalFromScaled (1761067601/1070728000:ℚ) (28431738867105,28573562470044)⟩,⟨powerIntervalFromScaled (1076251852241633111/1000000000000000000:ℚ) (11143945734252,11145794019436), powerIntervalFromScaled (141066148809931123/125000000000000000:ℚ) (11950893563290,11954155223578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (667582327273/411159552000:ℚ) (27671859168496,27806305070172), powerIntervalFromScaled (20948901401/12848736000:ℚ) (27914623737896,28051415873627)⟩,⟨powerIntervalFromScaled (1023158714949433111/1000000000000000000:ℚ) (10343209795764,10343744234926), powerIntervalFromScaled (134539316354718623/125000000000000000:ℚ) (11144902329600,11146752238446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354297107563/205579776000:ℚ) (31362679390853,31533852409465), powerIntervalFromScaled (3706045013/2141456000:ℚ) (31639034514601,31813044839429)⟩,⟨powerIntervalFromScaled (1392240737185133111/1000000000000000000:ℚ) (16286411264111,16298578771301), powerIntervalFromScaled (181559678427243623/125000000000000000:ℚ) (17335584431023,17350194206512)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (97/128:ℚ) (5570258157805,5585726997051)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (28431738867105,28573562470044), powerIntervalFromScaled (169712141633/102789888000:ℚ) (28661656993079,28805732244592)⟩,⟨powerIntervalFromScaled (1085587038980055781/1000000000000000000:ℚ) (11286708976734,11288800966099), powerIntervalFromScaled (113831656620557577/100000000000000000:ℚ) (12103974829236,12107514222014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (27914623737896,28051415873627), powerIntervalFromScaled (673147362391/411159552000:ℚ) (28158499263830,28297658591326)⟩,⟨powerIntervalFromScaled (1033875526059155781/1000000000000000000:ℚ) (10503287361964,10504077079284), powerIntervalFromScaled (108750920087897577/100000000000000000:ℚ) (11316177115168,11318319754170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (31639034514601,31813044839429), powerIntervalFromScaled (357263534933/205579776000:ℚ) (31916659857767,32093532223007)⟩,⟨powerIntervalFromScaled (1406316603729655781/1000000000000000000:ℚ) (16529688534557,16542413342285), powerIntervalFromScaled (146709656404707577/100000000000000000:ℚ) (17593371734687,17608596736890)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5570258157805,5585726997051), powerIntervalFromScaled (49/64:ℚ) (5692119168337,5707341017231)⟩ ![
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (28661656993079,28805732244592), powerIntervalFromScaled (17036179357/10278988800:ℚ) (28892545291360,29038890617645)⟩,⟨powerIntervalFromScaled (1094864560135777361/1000000000000000000:ℚ) (11429167969977,11431505905092), powerIntervalFromScaled (229609323913397591/200000000000000000:ℚ) (12256779133781,12260598718415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (28158499263830,28297658591326), powerIntervalFromScaled (13518597599/8223191040:ℚ) (28403486206569,28545033739130)⟩,⟨powerIntervalFromScaled (1044548787210877361/1000000000000000000:ℚ) (10663497975964,10664546929974), powerIntervalFromScaled (219732186343097591/200000000000000000:ℚ) (11487627772888,11490067424962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (31916659857767,32093532223007), powerIntervalFromScaled (179373374309/102789888000:ℚ) (32195555948903,32375315152940)⟩,⟨powerIntervalFromScaled (1420364846604577361/1000000000000000000:ℚ) (16773641748412,16786930923048), powerIntervalFromScaled (296337814619297591/200000000000000000:ℚ) (17851906490692,17867754326235)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5692119168337,5707341017231), powerIntervalFromScaled (99/128:ℚ) (5815368298505,5830327793289)⟩ ![
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (28892545291360,29038890617645), powerIntervalFromScaled (57003815169/34263296000:ℚ) (29124404132689,29273038004771)⟩,⟨powerIntervalFromScaled (1104084294214592759/1000000000000000000:ℚ) (11571307551232,11573893595168), powerIntervalFromScaled (1157719213982904847/1000000000000000000:ℚ) (12409290664838,12413392818418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (28403486206569,28545033739130), powerIntervalFromScaled (39924258677/24185856000:ℚ) (28649585024677,28793541831008)⟩,⟨powerIntervalFromScaled (1055178385735492759/1000000000000000000:ℚ) (10823826174391,10825138251109), powerIntervalFromScaled (1109769596606604847/1000000000000000000:ℚ) (11659238314543,11661979187150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (32195555948903,32375315152940), powerIntervalFromScaled (120076654101/68526592000:ℚ) (32475723314591,32658394219785)⟩,⟨powerIntervalFromScaled (1434385359968892759/1000000000000000000:ℚ) (17018256265852,17032116804760), powerIntervalFromScaled (1496254835484304847/1000000000000000000:ℚ) (18111173621279,18127651825848)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5815368298505,5830327793289), powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627)⟩ ![
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (29124404132689,29273038004771), powerIntervalFromScaled (42915274361/25697472000:ℚ) (29357233886538,29508174820130)⟩,⟨powerIntervalFromScaled (1113246121045282837/1000000000000000000:ℚ) (11713112742620,11715948980455), powerIntervalFromScaled (233466842871777931/200000000000000000:ℚ) (12561493795461,12565880813296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (28649585024677,28793541831008), powerIntervalFromScaled (170373728767/102789888000:ℚ) (28896796175023,29043183379045)⟩,⟨powerIntervalFromScaled (1065764210244082837/1000000000000000000:ℚ) (10984256686479,10985835699732), powerIntervalFromScaled (224167014050077931/200000000000000000:ℚ) (11830992943563,11834039169021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (32475723314591,32658394219785), powerIntervalFromScaled (90428293997/51394944000:ℚ) (32757162479457,32942770011927)⟩,⟨powerIntervalFromScaled (1448378039235482837/1000000000000000000:ℚ) (17263517608147,17277956439901), powerIntervalFromScaled (302158746707717931/200000000000000000:ℚ) (18371158209359,18388274247894)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627), powerIntervalFromScaled (101/128:ℚ) (6066037108214,6080425178028)⟩ ![
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (29357233886538,29508174820130), powerIntervalFromScaled (172310749381/102789888000:ℚ) (29591034921116,29744301476486)⟩,⟨powerIntervalFromScaled (280587480438190117/250000000000000000:ℚ) (11854568747759,11857657187087), powerIntervalFromScaled (294222871764203119/250000000000000000:ℚ) (12713373080525,12718047176634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (28896796175023,29043183379045), powerIntervalFromScaled (684277432627/411159552000:ℚ) (29145120112790,29293958893466)⟩,⟨powerIntervalFromScaled (269076537650315117/250000000000000000:ℚ) (11144774429622,11146624121372), powerIntervalFromScaled (282964307188703119/250000000000000000:ℚ) (12002876050706,12006231686497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (32757162479457,32942770011927), powerIntervalFromScaled (363196389673/205579776000:ℚ) (33039873966185,33228443115602)⟩,⟨powerIntervalFromScaled (365585695261165117/250000000000000000:ℚ) (17509411454031,17524435438628), powerIntervalFromScaled (381326412742103119/250000000000000000:ℚ) (18631845494958,18649606761849)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6066037108214,6080425178028), powerIntervalFromScaled (51/64:ℚ) (6193459848544,6207538537893)⟩ ![
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (29591034921116,29744301476486), powerIntervalFromScaled (1695690209/1007744000:ℚ) (29825807603380,29981418385213)⟩,⟨powerIntervalFromScaled (1131395578731944283/1000000000000000000:ℚ) (11995660948503,11999003519942), powerIntervalFromScaled (593195449932557717/500000000000000000:ℚ) (12864913253509,12869876561118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (29145120112790,29293958893466), powerIntervalFromScaled (343529975093/205579776000:ℚ) (29394557291494,29545868882641)⟩,⟨powerIntervalFromScaled (1086804097899344283/1000000000000000000:ℚ) (11305364505094,11307488545769), powerIntervalFromScaled (571417974803957717/500000000000000000:ℚ) (12174872209859,12178541238944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (33039873966185,33228443115602), powerIntervalFromScaled (3575290229/2015488000:ℚ) (33323858295536,33515414114907)⟩,⟨powerIntervalFromScaled (1476279483238844283/1000000000000000000:ℚ) (17755923636197,17771539565274), powerIntervalFromScaled (769895236417257717/500000000000000000:ℚ) (18893220871756,18911634691040)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6193459848544,6207538537893), powerIntervalFromScaled (103/128:ℚ) (6322276830601,6336030156474)⟩ ![
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (29825807603380,29981418385213), powerIntervalFromScaled (34722010651/20557977600:ℚ) (30061552299046,30219525956308)⟩,⟨powerIntervalFromScaled (570191487811291747/500000000000000000:ℚ) (12136374901799,12139973459501), powerIntervalFromScaled (37369760061573177/31250000000000000:ℚ) (13016099223394,13021353795435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (29394557291494,29545868882641), powerIntervalFromScaled (137968493549/82231910400:ℚ) (29645108162994,29798913853105)⟩,⟨powerIntervalFromScaled (548628972216991747/500000000000000000:ℚ) (11466012193950,11468414182770), powerIntervalFromScaled (18027673619531901/15625000000000000:ℚ) (12346966174029,12350952505163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (33323858295536,33515414114907), powerIntervalFromScaled (366162817043/205579776000:ℚ) (33609115986359,33803683591824)⟩,⟨powerIntervalFromScaled (745094022419091747/500000000000000000:ℚ) (18003040137921,18019254734971), powerIntervalFromScaled (48570252672560677/31250000000000000:ℚ) (19155269883772,19174343509330)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6322276830601,6336030156474), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (30061552299046,30219525956308), powerIntervalFromScaled (21782463149/12848736000:ℚ) (30298269372594,30458624598399)⟩,⟨powerIntervalFromScaled (11493119972848721/10000000000000000:ℚ) (12276696336651,12280552658810), powerIntervalFromScaled (1205215623929855831/1000000000000000000:ℚ) (13166916071677,13172463881281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (29645108162994,29798913853105), powerIntervalFromScaled (86578123163/51394944000:ℚ) (29896773177504,30053094309573)⟩,⟨powerIntervalFromScaled (11076675836796721/10000000000000000:ℚ) (11626702953061,11629386418373), powerIntervalFromScaled (1164662595047255831/1000000000000000000:ℚ) (12519142871477,12523450339528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (33609115986359,33803683591824), powerIntervalFromScaled (45955753841/25697472000:ℚ) (33895647555607,34093252126227)⟩,⟨powerIntervalFromScaled (15040683660161721/10000000000000000:ℚ) (18250747089788,18267567010376), powerIntervalFromScaled (1568678376712655831/1000000000000000000:ℚ) (19417978222138,19437718837892)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (105/128:ℚ) (6584099495401,6597153539396)⟩ ![
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (30298269372594,30458624598399), powerIntervalFromScaled (58303119043/34263296000:ℚ) (30535959187279,30698714718756)⟩,⟨powerIntervalFromScaled (289545632443813119/250000000000000000:ℚ) (12416611151173,12420726940541), powerIntervalFromScaled (607270338822263171/500000000000000000:ℚ) (13317349049460,13323191990458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (29896773177504,30053094309573), powerIntervalFromScaled (695407502863/411159552000:ℚ) (30149552783608,30308410754948)⟩,⟨powerIntervalFromScaled (279508227566563119/250000000000000000:ℚ) (11787422411302,11790390810910), powerIntervalFromScaled (587755140631863171/500000000000000000:ℚ) (12691387401974,12696019768237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (33895647555607,34093252126227), powerIntervalFromScaled (123043081471/68526592000:ℚ) (34183453518353,34384120295908)⟩,⟨powerIntervalFromScaled (379480087019138119/250000000000000000:ℚ) (18499030766537,18516462598518), powerIntervalFromScaled (791540617679863171/500000000000000000:ℚ) (19681331722000,19701746442114)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6584099495401,6597153539396), powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493)⟩ ![
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (30535959187279,30698714718756), powerIntervalFromScaled (87779504533/51394944000:ℚ) (30774622105140,30939796723300)⟩,⟨powerIntervalFromScaled (1166994460323833883/1000000000000000000:ℚ) (12556105409763,12560482294156), powerIntervalFromScaled (1223807356333124631/1000000000000000000:ℚ) (13467383574656,13473523462081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (30149552783608,30308410754948), powerIntervalFromScaled (349095010211/205579776000:ℚ) (30403447428269,30564863690339)⟩,⟨powerIntervalFromScaled (1128353819956733883/1000000000000000000:ℚ) (11948156365892,11951413087391), powerIntervalFromScaled (1186314053037024631/1000000000000000000:ℚ) (12863685033214,12868645985737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (34183453518353,34384120295908), powerIntervalFromScaled (185306229049/102789888000:ℚ) (34472534387802,34676288676586)⟩,⟨powerIntervalFromScaled (1531743893431233883/1000000000000000000:ℚ) (18747877584020,18765927847756), powerIntervalFromScaled (1597456551661724631/1000000000000000000:ℚ) (19945316359511,19966412228590)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493), powerIntervalFromScaled (107/128:ℚ) (6851516926199,6863805950238)⟩ ![
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (30774622105140,30939796723300), powerIntervalFromScaled (176208661003/102789888000:ℚ) (31014258487005,31181871016611)⟩,⟨powerIntervalFromScaled (587873838655805489/500000000000000000:ℚ) (12695165340351,12699804873163), powerIntervalFromScaled (49320621380260467/40000000000000000:ℚ) (13617005229277,13623443799861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (30403447428269,30564863690339), powerIntervalFromScaled (700972537981/411159552000:ℚ) (30658457556845,30822453615073)⟩,⟨powerIntervalFromScaled (569315104812255489/500000000000000000:ℚ) (12108890778843,12112439139956), powerIntervalFromScaled (47882951774108467/40000000000000000:ℚ) (13036021197348,13041314351251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (34472534387802,34676288676586), powerIntervalFromScaled (372095671783/205579776000:ℚ) (34762890675307,34969757841924)⟩,⟨powerIntervalFromScaled (772769452788905489/500000000000000000:ℚ) (18997274096243,19015949244822), powerIntervalFromScaled (64472168681512467/40000000000000000:ℚ) (20209918248920,20231702242211)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6851516926199,6863805950238), powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396)⟩ ![
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (31014258487005,31181871016611), powerIntervalFromScaled (2947638549/1713164800:ℚ) (31254868692507,31424938001941)⟩,⟨powerIntervalFromScaled (296110517562046119/250000000000000000:ℚ) (12833777331735,12838680992453), powerIntervalFromScaled (1242165087943564969/1000000000000000000:ℚ) (13766199756812,13772938669489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (30658457556845,30822453615073), powerIntervalFromScaled (35187752777/20557977600:ℚ) (30914583613100,31081181026712)⟩,⟨powerIntervalFromScaled (287215494308046119/250000000000000000:ℚ) (12269611773556,12273455022468), powerIntervalFromScaled (1207789390420664969/1000000000000000000:ℚ) (13208381487645,13214010385442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (34762890675307,34969757841924), powerIntervalFromScaled (31131573789/17131648000:ℚ) (35054522890382,35264528363547)⟩,⟨powerIntervalFromScaled (389826322269596119/250000000000000000:ℚ) (19247206992516,19266513411968), powerIntervalFromScaled (1626124124104164969/1000000000000000000:ℚ) (20475123639769,20497602663362)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396), powerIntervalFromScaled (109/128:ℚ) (7124540747791,7135997831845)⟩ ![
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (31254868692507,31424938001941), powerIntervalFromScaled (177507964877/102789888000:ℚ) (31496453080083,31668998081218)⟩,⟨powerIntervalFromScaled (238615505950274239/200000000000000000:ℚ) (12971927931026,12977097125741), powerIntervalFromScaled (19550873338539747/15625000000000000:ℚ) (13914953059680,13921993896091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (30914583613100,31081181026712), powerIntervalFromScaled (706537573099/411159552000:ℚ) (31171826039213,31341046421061)⟩,⟨powerIntervalFromScaled (231809804362134239/200000000000000000:ℚ) (12430305631528,12434446947225), powerIntervalFromScaled (38076897739088869/31250000000000000:ℚ) (13380751655250,13386719767175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (35054522890382,35264528363547), powerIntervalFromScaled (375062099153/205579776000:ℚ) (35347431540717,35560600811054)⟩,⟨powerIntervalFromScaled (314608589907774239/200000000000000000:ℚ) (19497663094692,19517607104210), powerIntervalFromScaled (25631502603908497/15625000000000000:ℚ) (20740918914165,20764099805192)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7124540747791,7135997831845), powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764)⟩ ![
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (31496453080083,31668998081218), powerIntervalFromScaled (89078808407/51394944000:ℚ) (31739012006989,31914051655062)⟩,⟨powerIntervalFromScaled (300413486881475871/250000000000000000:ℚ) (13109603841151,13115039903073), powerIntervalFromScaled (1260287829918556721/1000000000000000000:ℚ) (14063251196786,14070595461777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (31171826039213,31341046421061), powerIntervalFromScaled (354660045329/205579776000:ℚ) (31430185275794,31602050292182)⟩,⟨powerIntervalFromScaled (292297810859725871/250000000000000000:ℚ) (12590958789177,12595401281784), powerIntervalFromScaled (1229087693630556721/1000000000000000000:ℚ) (13553117606077,13559428330409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (35347431540717,35560600811054), powerIntervalFromScaled (188272656419/102789888000:ℚ) (35641617132192,35857975752037)⟩,⟨powerIntervalFromScaled (396687948397325871/250000000000000000:ℚ) (19748629354505,19769217206661), powerIntervalFromScaled (1654680239616056721/1000000000000000000:ℚ) (21007290584148,21031180110990)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764), powerIntervalFromScaled (111/128:ℚ) (7403182393152,7413739452822)⟩ ![
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (31739012006989,31914051655062), powerIntervalFromScaled (59602422917/34263296000:ℚ) (31982545829307,32160099122786)⟩,⟨powerIntervalFromScaled (605085608171807941/500000000000000000:ℚ) (13246791918448,13252496108418), powerIntervalFromScaled (5077043104560371/4000000000000000:ℚ) (14211080381121,14218729503254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (31430185275794,31602050292182), powerIntervalFromScaled (712102608217/411159552000:ℚ) (31689661761894,31864193132411)⟩,⟨powerIntervalFromScaled (589644271612057941/500000000000000000:ℚ) (12751557834782,12756304545899), powerIntervalFromScaled (4958680708410371/4000000000000000:ℚ) (13725465397805,13732122061194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (35641617132192,35857975752037), powerIntervalFromScaled (126009508841/68526592000:ℚ) (35937080168887,36156653752092)⟩,⟨powerIntervalFromScaled (800215864431957941/500000000000000000:ℚ) (20000092850973,20021330731941), powerIntervalFromScaled (6675664956282771/4000000000000000:ℚ) (21274225289136,21298830151620)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7403182393152,7413739452822), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (59602422917/34263296000:ℚ) (31982545829307,32160099122786), powerIntervalFromScaled (11216057543/6424368000:ℚ) (32227054901952,32407140882413)⟩,⟨powerIntervalFromScaled (1218629230023508391/1000000000000000000:ℚ) (13383479170327,13389452677333), powerIntervalFromScaled (39942956654623191/31250000000000000:ℚ) (14358426977474,14366382309526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (31689661761894,31864193132411), powerIntervalFromScaled (44680320361/25697472000:ℚ) (31950255935017,32127475432366)⟩,⟨powerIntervalFromScaled (1189340823282208391/1000000000000000000:ℚ) (12912089505507,12917143408553), powerIntervalFromScaled (9767250530806579/7812500000000000:ℚ) (13897781236960,13904787094755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (35937080168887,36156653752092), powerIntervalFromScaled (23719483763/12848736000:ℚ) (36233821153101,36456635374836)⟩,⟨powerIntervalFromScaled (1614082663981508391/1000000000000000000:ℚ) (20252040787891,20273934817658), powerIntervalFromScaled (26298813471722533/15625000000000000:ℚ) (21541709793457,21567036623063)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (113/128:ℚ) (7687453110036,7697040913564)⟩ ![
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (32227054901952,32407140882413), powerIntervalFromScaled (1440852581/822319104:ℚ) (32472539578678,32655177330678)⟩,⟨powerIntervalFromScaled (306756970853375321/250000000000000000:ℚ) (13519652753025,13525896694717), powerIntervalFromScaled (1287029222112616861/1000000000000000000:ℚ) (14505277500177,14513540319647)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (31950255935017,32127475432366), powerIntervalFromScaled (143533528667/82231910400:ℚ) (32211968231129,32391897680965)⟩,⟨powerIntervalFromScaled (299836996680000321/250000000000000000:ℚ) (13072540684564,13077904685114), powerIntervalFromScaled (1260701257141316861/1000000000000000000:ℚ) (14070051476114,14077409712691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (36233821153101,36456635374836), powerIntervalFromScaled (380994953893/205579776000:ℚ) (36531840585360,36757921181921)⟩,⟨powerIntervalFromScaled (406926127132100321/250000000000000000:ℚ) (20504460491421,20527016724015), powerIntervalFromScaled (1697303607236916861/1000000000000000000:ℚ) (21809730983944,21835786344007)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7687453110036,7697040913564), powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637)⟩ ![
    ⟨⟨powerIntervalFromScaled (1440852581/822319104:ℚ) (32472539578678,32655177330678), powerIntervalFromScaled (30126037427/17131648000:ℚ) (32719000212091,32904208863041)⟩,⟨powerIntervalFromScaled (1235367072370511147/1000000000000000000:ℚ) (13655299969390,13661815392596), powerIntervalFromScaled (323956121634612579/250000000000000000:ℚ) (14651618610952,14660190120570)⟩⟩,
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (32211968231129,32391897680965), powerIntervalFromScaled (360225080447/205579776000:ℚ) (32474799084674,32657460365430)⟩,⟨powerIntervalFromScaled (1209309937615611147/1000000000000000000:ℚ) (13232898398423,13238575334548), powerIntervalFromScaled (317787409194337579/250000000000000000:ℚ) (14242262611157,14249976340248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (36531840585360,36757921181921), powerIntervalFromScaled (63746361263/34263296000:ℚ) (36831138964435,37060511733050)⟩,⟨powerIntervalFromScaled (1641297173038711147/1000000000000000000:ℚ) (20757339407716,20780563831416), powerIntervalFromScaled (427863693384837579/250000000000000000:ℚ) (22078275867627,22105066253539)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637), powerIntervalFromScaled (115/128:ℚ) (7977363967232,7985912151966)⟩ ![
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (32719000212091,32904208863041), powerIntervalFromScaled (181405876499/102789888000:ℚ) (32966437153653,33154235873696)⟩,⟨powerIntervalFromScaled (621823346872023073/500000000000000000:ℚ) (13790408266791,13797196148027), powerIntervalFromScaled (652280145121479091/500000000000000000:ℚ) (14797437116807,14806318445035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (32474799084674,32657460365430), powerIntervalFromScaled (723232678453/411159552000:ℚ) (32738748928581,32924163971310)⟩,⟨powerIntervalFromScaled (609613290501173073/500000000000000000:ℚ) (13393149814167,13399142456776), powerIntervalFromScaled (640776550002179091/500000000000000000:ℚ) (14414401278686,14422473543710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (36831138964435,37060511733050), powerIntervalFromScaled (383961381263/205579776000:ℚ) (37131716787349,37364407585990)⟩,⟨powerIntervalFromScaled (827430284489223073/500000000000000000:ℚ) (21010665100667,21034563638228), powerIntervalFromScaled (862788730736179091/500000000000000000:ℚ) (22347331569467,22374863408881)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7977363967232,7985912151966), powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289)⟩ ![
    ⟨⟨powerIntervalFromScaled (181405876499/102789888000:ℚ) (32966437153653,33154235873696), powerIntervalFromScaled (45513882109/25697472000:ℚ) (33214850753692,33405258755575)⟩,⟨powerIntervalFromScaled (1251866645357209759/1000000000000000000:ℚ) (13924965235029,13932026481022), powerIntervalFromScaled (41038641198022331/31250000000000000:ℚ) (14942719967990,14951912169533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (32738748928581,32924163971310), powerIntervalFromScaled (10676694059/6046464000:ℚ) (33003818194278,33192008982484)⟩,⟨powerIntervalFromScaled (1229097822850009759/1000000000000000000:ℚ) (13553282236881,13559593290065), powerIntervalFromScaled (10093058914278239/7812500000000000:ℚ) (14586454253446,14594888027837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (37131716787349,37364407585990), powerIntervalFromScaled (96361148737/51394944000:ℚ) (37433574549398,37669609296584)⟩,⟨powerIntervalFromScaled (1668394608726809759/1000000000000000000:ℚ) (21264425249663,21289003758531), powerIntervalFromScaled (106181126247413/61035156250000:ℚ) (22616885330175,22645164983210)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289), powerIntervalFromScaled (117/128:ℚ) (8272925860508,8280362948847)⟩ ![
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (33214850753692,33405258755575), powerIntervalFromScaled (60901726791/34263296000:ℚ) (33464241361407,33657277900362)⟩,⟨powerIntervalFromScaled (1260026825990672657/1000000000000000000:ℚ) (14058958604369,14066294052567), powerIntervalFromScaled (1321853057004453687/1000000000000000000:ℚ) (15087454256018,15096958312332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (33003818194278,33192008982484), powerIntervalFromScaled (728797713571/411159552000:ℚ) (33270007311701,33460995881180)⟩,⟨powerIntervalFromScaled (1238923570049272657/1000000000000000000:ℚ) (13713283107175,13719915208545), powerIntervalFromScaled (1302224855086253687/1000000000000000000:ℚ) (14758408445880,14767206633421)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (37433574549398,37669609296584), powerIntervalFromScaled (128975936211/68526592000:ℚ) (37736712744154,37976117418770)⟩,⟨powerIntervalFromScaled (1681899205561272657/1000000000000000000:ℚ) (21518607647478,21543871920009), powerIntervalFromScaled (1753737008845253687/1000000000000000000:ℚ) (22886924504094,22915958263537)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8272925860508,8280362948847), powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546)⟩ ![
    ⟨⟨powerIntervalFromScaled (60901726791/34263296000:ℚ) (33464241361407,33657277900362), powerIntervalFromScaled (18335483231/10278988800:ℚ) (33714609324878,33910293698498)⟩,⟨powerIntervalFromScaled (634063567682452063/500000000000000000:ℚ) (14192376243578,14199986662667), powerIntervalFromScaled (332602448371543337/250000000000000000:ℚ) (15231627211761,15241444031555)⟩⟩,
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (33270007311701,33460995881180), powerIntervalFromScaled (73158023113/41115955200:ℚ) (33537316709305,33731125147981)⟩,⟨powerIntervalFromScaled (624351865197152063/500000000000000000:ℚ) (13873139998745,13880095719776), powerIntervalFromScaled (328123234608618337/250000000000000000:ℚ) (14930250899738,14939416334891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (37736712744154,37976117418770), powerIntervalFromScaled (194205511159/102789888000:ℚ) (38041131863487,38283932504590)⟩,⟨powerIntervalFromScaled (847687136819802063/500000000000000000:ℚ) (21773200198155,21799155961834), powerIntervalFromScaled (441943418523843337/250000000000000000:ℚ) (23157436557137,23187230648649)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546), powerIntervalFromScaled (119/128:ℚ) (8574149518257,8580402933102)⟩ ![
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (33714609324878,33910293698498), powerIntervalFromScaled (10823793191/6046464000:ℚ) (33965954991074,34164306539191)⟩,⟨powerIntervalFromScaled (638083737062410281/500000000000000000:ℚ) (14325206158065,14333092248486), powerIntervalFromScaled (1338906616058626159/1000000000000000000:ℚ) (15375226203568,15385356623321)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (33537316709305,33731125147981), powerIntervalFromScaled (734362748689/411159552000:ℚ) (33805746814076,34002397261841)⟩,⟨powerIntervalFromScaled (629219106283760281/500000000000000000:ℚ) (14032840616042,14040122462418), powerIntervalFromScaled (1322715688323626159/1000000000000000000:ℚ) (15101968789776,15111504238015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (38041131863487,38283932504590), powerIntervalFromScaled (22934955059/12092928000:ℚ) (38346832397570,38593055104208)⟩,⟨powerIntervalFromScaled (854409863992860281/500000000000000000:ℚ) (22028190915021,22054843832680), powerIntervalFromScaled (1781781472560326159/1000000000000000000:ℚ) (23428409064794,23458969647112)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8574149518257,8580402933102), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (10823793191/6046464000:ℚ) (33965954991074,34164306539191), powerIntervalFromScaled (7693922341/4282912000:ℚ) (34218278705858,34419316810422)⟩,⟨powerIntervalFromScaled (1284147743823444583/1000000000000000000:ℚ) (14457436488052,14465598882517), powerIntervalFromScaled (1347343414017876367/1000000000000000000:ℚ) (15518238735475,15528683519938)⟩⟩,
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (33805746814076,34002397261841), powerIntervalFromScaled (92143158281/51394944000:ℚ) (34075298051541,34274812700096)⟩,⟨powerIntervalFromScaled (1268126926123644583/1000000000000000000:ℚ) (14192372792001,14199983203951), powerIntervalFromScaled (1332893002985276367/1000000000000000000:ℚ) (15273549419524,15283457577666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (38346832397570,38593055104208), powerIntervalFromScaled (16307393737/8565824000:ℚ) (38653814834896,38903485765920)⟩,⟨powerIntervalFromScaled (1722235484473044583/1000000000000000000:ℚ) (22283567918700,22310923588734), powerIntervalFromScaled (1795760309567676367/1000000000000000000:ℚ) (23699829710190,23731162875334)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346)⟩ ![
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (34218278705858,34419316810422), powerIntervalFromScaled (92976720029/51394944000:ℚ) (34725861659164,34932331190353)⟩,⟨powerIntervalFromScaled (637298737941929963/500000000000000000:ℚ) (14299237850014,14307069897402), powerIntervalFromScaled (138142070680115469/100000000000000000:ℚ) (16100195761654,16111940449477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (34075298051541,34274812700096), powerIntervalFromScaled (371355150683/205579776000:ℚ) (34617765619427,34823075451111)⟩,⟨powerIntervalFromScaled (630149705226079963/500000000000000000:ℚ) (14063441665409,14070786321661), powerIntervalFromScaled (137049513287695469/100000000000000000:ℚ) (15912863940650,15924186609568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (38653814834896,38903485765920), powerIntervalFromScaled (197171938529/102789888000:ℚ) (39271627364909,39528273459556)⟩,⟨powerIntervalFromScaled (859075544393829963/500000000000000000:ℚ) (22205718799709,22232859764216), powerIntervalFromScaled (184101493372145469/100000000000000000:ℚ) (24585378015547,24619264752065)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346), powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001)⟩ ![
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (34725861659164,34932331190353), powerIntervalFromScaled (46813185983/25697472000:ℚ) (35237360929888,35449339917948)⟩,⟨powerIntervalFromScaled (1289940201518471231/1000000000000000000:ℚ) (14553659889717,14562024516849), powerIntervalFromScaled (139819295299857789/100000000000000000:ℚ) (16389143583880,16401545755185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (34617765619427,34823075451111), powerIntervalFromScaled (187068834121/102789888000:ℚ) (35164722788391,35375917187773)⟩,⟨powerIntervalFromScaled (1279130597544771231/1000000000000000000:ℚ) (14374258491866,14382246862803), powerIntervalFromScaled (139085067998107789/100000000000000000:ℚ) (16262449494692,16274562410521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (39271627364909,39528273459556), powerIntervalFromScaled (99327576107/51394944000:ℚ) (39894573328286,40158299935041)⟩,⟨powerIntervalFromScaled (1744516772092971231/1000000000000000000:ℚ) (22709790853256,22738329396894), powerIntervalFromScaled (186908895470787789/100000000000000000:ℚ) (25139958387349,25175469373054)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001), powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368)⟩ ![
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (35237360929888,35449339917948), powerIntervalFromScaled (31425341301/17131648000:ℚ) (35752779245915,35970346053772)⟩,⟨powerIntervalFromScaled (40782518705035969/31250000000000000:ℚ) (14805467906930,14814366362328), powerIntervalFromScaled (1414723522603078729/1000000000000000000:ℚ) (16675539897397,16688601461928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (35164722788391,35375917187773), powerIntervalFromScaled (376920185801/205579776000:ℚ) (35716172911173,35933341671664)⟩,⟨powerIntervalFromScaled (10138881128214461/7812500000000000:ℚ) (14684166169669,14692806640378), powerIntervalFromScaled (1411023084392278729/1000000000000000000:ℚ) (16611290356896,16624203333126)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (39894573328286,40158299935041), powerIntervalFromScaled (66712788633/34263296000:ℚ) (40522656573644,40793569512894)⟩,⟨powerIntervalFromScaled (55336307450029719/31250000000000000:ℚ) (23215155730424,23245112684060), powerIntervalFromScaled (1897045868515278729/1000000000000000000:ℚ) (25696162698089,25733321560091)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (31425341301/17131648000:ℚ) (35752779245915,35970346053772), powerIntervalFromScaled (296642737/160609200:ℚ) (36272119318146,36495352639548)⟩,⟨powerIntervalFromScaled (659948962295637231/500000000000000000:ℚ) (15054574043775,15064007066288), powerIntervalFromScaled (286202314287805927/200000000000000000:ℚ) (16959290115112,16973012425841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (35716172911173,35933341671664), powerIntervalFromScaled (296642737/160609200:ℚ) (36272119318146,36495352639548)⟩,⟨powerIntervalFromScaled (658118645558537231/500000000000000000:ℚ) (14993073826310,15002374280896), powerIntervalFromScaled (286202314287805927/200000000000000000:ℚ) (16959290115112,16973012425841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (40522656573644,40793569512894), powerIntervalFromScaled (3150337181/1606092000:ℚ) (41155880923823,41434086485016)⟩,⟨powerIntervalFromScaled (898442828682087231/500000000000000000:ℚ) (23721723756708,23753119450733), powerIntervalFromScaled (384976991197165927/200000000000000000:ℚ) (26253896736540,26292726573391)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB0T2Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB0T2Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB0T2Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB0T2Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB0T2Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB0T2Pack4Fast.wy smallRowParametersB0T2Pack4Fast.wz smallRowParametersB0T2Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB0T3Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(31/10:ℚ), (311/100:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)],![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(5632087273129/8000000000000:ℚ),(5193903273129/8000000000000:ℚ),(12657/250000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (103309616914,105572889041), powerIntervalFromScaled (747574441/6424368000:ℚ) (106878097120,109201969874)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (52368063065047577/100000000000000000:ℚ) (3848474905694,3854097324061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (343089543322,348617094185)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (51312334174637577/100000000000000000:ℚ) (3734497199411,3740125002087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (453646633003,460345559956)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (51312334174637577/100000000000000000:ℚ) (3734497199411,3740125002087)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (106878097120,109201969874), powerIntervalFromScaled (2978362567/12848736000:ℚ) (457506433527,464243716139)⟩,⟨powerIntervalFromScaled (464928426485933111/1000000000000000000:ℚ) (3228483188474,3234068253606), powerIntervalFromScaled (349346904690715257/500000000000000000:ℚ) (5890305199245,5895073379022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (343089543322,348617094185), powerIntervalFromScaled (649651937/2141456000:ℚ) (807160756032,816846255659)⟩,⟨powerIntervalFromScaled (429668172533933111/1000000000000000000:ℚ) (2873655489989,2879139157482), powerIntervalFromScaled (337536332380615257/500000000000000000:ℚ) (5598721528822,5603688599565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (453646633003,460345559956), powerIntervalFromScaled (296642737/856582400:ℚ) (1067260038648,1078637718092)⟩,⟨powerIntervalFromScaled (403489026290633111/1000000000000000000:ℚ) (2618982222095,2624352206368), powerIntervalFromScaled (332008477896565257/500000000000000000:ℚ) (5463897998810,5468949260027)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (2978362567/12848736000:ℚ) (457506433527,464243716139), powerIntervalFromScaled (371798021/1070728000:ℚ) (1073309314924,1084722426785)⟩,⟨powerIntervalFromScaled (299469342154260337/500000000000000000:ℚ) (4692172461158,4697603697482), powerIntervalFromScaled (205178333442307311/250000000000000000:ℚ) (7470166705074,7473498447571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/2141456000:ℚ) (807160756032,816846255659), powerIntervalFromScaled (649651937/1606092000:ℚ) (1481087691215,1494554200532)⟩,⟨powerIntervalFromScaled (278977753466910337/500000000000000000:ℚ) (4226031171817,4231599694040), powerIntervalFromScaled (196436975379682311/250000000000000000:ℚ) (7005160677827,7008973674689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1067260038648,1078637718092), powerIntervalFromScaled (296642737/642436800:ℚ) (1958353022931,1973544619024)⟩,⟨powerIntervalFromScaled (255028232542310337/500000000000000000:ℚ) (3701594618988,3707222993848), powerIntervalFromScaled (189934493314282311/250000000000000000:ℚ) (6665566845558,6669701676674)⟩⟩]))

private theorem firstLLChecked : firstLL.check smallRowParametersB0T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1073309314924,1084722426785), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1484678305752,1498160269495)⟩,⟨powerIntervalFromScaled (178707744873435241/250000000000000000:ℚ) (6092231489995,6096848941719), powerIntervalFromScaled (823274132676469547/1000000000000000000:ℚ) (7504600035069,7507894348263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1481087691215,1494554200532), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1898945912981,1913956075347)⟩,⟨powerIntervalFromScaled (168312849727135241/250000000000000000:ℚ) (5576438465379,5581419796183), powerIntervalFromScaled (782496295047369547/1000000000000000000:ℚ) (6962409624327,6966264545774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1958353022931,1973544619024), powerIntervalFromScaled (889928211/1713164800:ℚ) (2510861774847,2527360809133)⟩,⟨powerIntervalFromScaled (152977731382485241/250000000000000000:ℚ) (4842963137985,4848334453868), powerIntervalFromScaled (734769761875769547/1000000000000000000:ℚ) (6344739380147,6349153996922)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1484678305752,1498160269495), powerIntervalFromScaled (437175413/1007744000:ℚ) (1716779906805,1731177370942)⟩,⟨powerIntervalFromScaled (15117026303518403/20000000000000000:ℚ) (6615290673575,6619470937488), powerIntervalFromScaled (101333293888145701/125000000000000000:ℚ) (7335566277141,7339041995204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1898945912981,1913956075347), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2128421843290,2144086330084)⟩,⟨powerIntervalFromScaled (14291208385234403/20000000000000000:ℚ) (6088827876390,6093447954429), powerIntervalFromScaled (96154948797783201/125000000000000000:ℚ) (6788991427450,6793012276648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2510861774847,2527360809133), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2814283972247,2831245623582)⟩,⟨powerIntervalFromScaled (12916889798238403/20000000000000000:ℚ) (5244603989002,5249781272314), powerIntervalFromScaled (88506000524458201/125000000000000000:ℚ) (6007087944002,6011770217833)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1716779906805,1731177370942), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1966674951232,1981891272991)⟩,⟨powerIntervalFromScaled (379709933610398771/500000000000000000:ℚ) (6661447347876,6665585923482), powerIntervalFromScaled (406824738563099861/500000000000000000:ℚ) (7375449073042,7378882520549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2128421843290,2144086330084), powerIntervalFromScaled (649651937/1284873600:ℚ) (2371706261371,2387936076433)⟩,⟨powerIntervalFromScaled (359407693438298771/500000000000000000:ℚ) (6142425811435,6147004195497), powerIntervalFromScaled (386242641738849861/500000000000000000:ℚ) (6831319572728,6835300539708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2814283972247,2831245623582), powerIntervalFromScaled (296642737/513949440:ℚ) (3135964301106,3153246896326)⟩,⟨powerIntervalFromScaled (321142152443648771/500000000000000000:ℚ) (5201982484169,5207182652582), powerIntervalFromScaled (351949535290999861/500000000000000000:ℚ) (5955199193144,5959920068814)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB0T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (23/64:ℚ) (1154000478481,1165871028251)⟩ ![
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1966674951232,1981891272991), powerIntervalFromScaled (16347177727/34263296000:ℚ) (2098334849075,2113920532028)⟩,⟨powerIntervalFromScaled (772532210976032831/1000000000000000000:ℚ) (6831932191741,6835912578555), powerIntervalFromScaled (800887024918976111/1000000000000000000:ℚ) (7205312298127,7208923751950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2371706261371,2387936076433), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2498551215736,2515027940290)⟩,⟨powerIntervalFromScaled (732421470149832831/1000000000000000000:ℚ) (6314828707784,6319268164894), powerIntervalFromScaled (760383893905076111/1000000000000000000:ℚ) (6673934094909,6678061308500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3135964301106,3153246896326), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3303683742230,3321070494792)⟩,⟨powerIntervalFromScaled (651817214699632831/1000000000000000000:ℚ) (5316359180260,5321496742128), powerIntervalFromScaled (683958089931576111/1000000000000000000:ℚ) (5707844137767,5712739428925)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1154000478481,1165871028251), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (16347177727/34263296000:ℚ) (2098334849075,2113920532028), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2234490022858,2250416390706)⟩,⟨powerIntervalFromScaled (771174250944562981/1000000000000000000:ℚ) (6814211752584,6818208887185), powerIntervalFromScaled (799371933106381887/1000000000000000000:ℚ) (7185199746230,7188831840157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2498551215736,2515027940290), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2628877329173,2645575894936)⟩,⟨powerIntervalFromScaled (731658300521562981/1000000000000000000:ℚ) (6305117880987,6309565356296), powerIntervalFromScaled (759350296440281887/1000000000000000000:ℚ) (6660546510397,6664685904316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3303683742230,3321070494792), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3476006110264,3493457828303)⟩,⟨powerIntervalFromScaled (646870107184862981/1000000000000000000:ℚ) (5256903181491,5262073762310), powerIntervalFromScaled (678837043790881887/1000000000000000000:ℚ) (5644869195920,5649806304162)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (21/64:ℚ) (952451712028,963124817071)⟩ ![
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2234490022858,2250416390706), powerIntervalFromScaled (52007960551/102789888000:ℚ) (2375155232085,2391392179195)⟩,⟨powerIntervalFromScaled (768794194176382227/1000000000000000000:ℚ) (6783189495069,6787215779579), powerIntervalFromScaled (199208492650128617/250000000000000000:ℚ) (7151549445923,7155215880404)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2628877329173,2645575894936), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2762693842335,2779588279476)⟩,⟨powerIntervalFromScaled (729974584148282227/1000000000000000000:ℚ) (6283710766853,6288175837206), powerIntervalFromScaled (189348809992253617/250000000000000000:ℚ) (6635247532510,6639409831725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3476006110264,3493457828303), powerIntervalFromScaled (12755637691/20557977600:ℚ) (3652943623567,3670419908565)⟩,⟨powerIntervalFromScaled (640891421239382227/1000000000000000000:ℚ) (5185337843374,5190546804286), powerIntervalFromScaled (168170590464978617/250000000000000000:ℚ) (5569482215518,5574467970141)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (952451712028,963124817071), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (52007960551/102789888000:ℚ) (2375155232085,2391392179195), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2520344855457,2536860879923)⟩,⟨powerIntervalFromScaled (765393289511420401/1000000000000000000:ℚ) (6738940573367,6743008060922), powerIntervalFromScaled (396637294403730749/500000000000000000:ℚ) (7104442301533,7108156402977)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2762693842335,2779588279476), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2900009802060,2917073256161)⟩,⟨powerIntervalFromScaled (727372051887620401/1000000000000000000:ℚ) (6250667884527,6255159894826), powerIntervalFromScaled (377260363891230749/500000000000000000:ℚ) (6598106991128,6602302649720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12755637691/20557977600:ℚ) (3652943623567,3670419908565), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3834508244230,3851967513756)⟩,⟨powerIntervalFromScaled (633882626128120401/1000000000000000000:ℚ) (5101846030174,5107097858281), powerIntervalFromScaled (332747874829630749/500000000000000000:ℚ) (5481870295813,5486910625160)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB0T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308)⟩ ![
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2520344855457,2536860879923), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2824353075463,2841327319291)⟩,⟨powerIntervalFromScaled (745523707877367579/1000000000000000000:ℚ) (6482295428707,6486593049861), powerIntervalFromScaled (79807101368679719/100000000000000000:ℚ) (7167944769257,7171594502242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2900009802060,2917073256161), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3185175329545,3202492796651)⟩,⟨powerIntervalFromScaled (709407160141367579/1000000000000000000:ℚ) (6024117814880,6028787270070), powerIntervalFromScaled (76010451902649719/100000000000000000:ℚ) (6670314660095,6674445170779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3834508244230,3851967513756), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4211565440842,4228861304626)⟩,⟨powerIntervalFromScaled (606770309343867579/1000000000000000000:ℚ) (4783024109529,4788420115544), powerIntervalFromScaled (66665467480949719/100000000000000000:ℚ) (5495968416887,5501000107856)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2824353075463,2841327319291), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3146622828131,3163913284954)⟩,⟨powerIntervalFromScaled (183180933484340787/250000000000000000:ℚ) (6318676146364,6323112420345), powerIntervalFromScaled (196185615972587333/250000000000000000:ℚ) (6991932499499,6995758511498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3185175329545,3202492796651), powerIntervalFromScaled (649651937/1070728000:ℚ) (3484442717239,3501896559146)⟩,⟨powerIntervalFromScaled (174731351629540787/250000000000000000:ℚ) (5893187642455,5897953744181), powerIntervalFromScaled (187165059620537333/250000000000000000:ℚ) (6522594383969,6526856880887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4211565440842,4228861304626), powerIntervalFromScaled (296642737/428291200:ℚ) (4607268677612,4624221127760)⟩,⟨powerIntervalFromScaled (146673237414190787/250000000000000000:ℚ) (4551246215969,4556726761585), powerIntervalFromScaled (161505306838112333/250000000000000000:ℚ) (5246722759890,5251898891709)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB0T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB0T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB0T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3146622828131,3163913284954), powerIntervalFromScaled (16339220929/25697472000:ℚ) (3846355229066,3863811951120)⟩,⟨powerIntervalFromScaled (339975928546285161/500000000000000000:ℚ) (5658559169872,5663487278492), powerIntervalFromScaled (780049861489369033/1000000000000000000:ℚ) (6930300421556,6934186567953)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3484442717239,3501896559146), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4125545426479,4142893189847)⟩,⟨powerIntervalFromScaled (326021866609935161/500000000000000000:ℚ) (5319086716531,5324222739198), powerIntervalFromScaled (746267872578569033/1000000000000000000:ℚ) (6491849357738,6496138686285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4607268677612,4624221127760), powerIntervalFromScaled (3856355581/5139494400:ℚ) (5454960165494,5470651087197)⟩,⟨powerIntervalFromScaled (259633971742435161/500000000000000000:ℚ) (3800700618611,3806325930976), powerIntervalFromScaled (633985276541269033/1000000000000000000:ℚ) (5103065688947,5108316905790)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (16339220929/25697472000:ℚ) (3846355229066,3863811951120), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4620316071327,4637254378480)⟩,⟨powerIntervalFromScaled (630430018508433071/1000000000000000000:ℚ) (5060878101553,5066150202341), powerIntervalFromScaled (145807399989451027/200000000000000000:ℚ) (6271800314262,6276275125904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4125545426479,4142893189847), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4823819573551,4840515016394)⟩,⟨powerIntervalFromScaled (610103954717033071/1000000000000000000:ℚ) (4821866615269,4827246751261), powerIntervalFromScaled (140223596041191027/200000000000000000:ℚ) (5920498801018,5925245106484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/5139494400:ℚ) (5454960165494,5470651087197), powerIntervalFromScaled (2076499159/2569747200:ℚ) (6378246001211,6391854079639)⟩,⟨powerIntervalFromScaled (454970048392533071/1000000000000000000:ℚ) (3126925089557,3132487529670), powerIntervalFromScaled (113635301260891027/200000000000000000:ℚ) (4340807675690,4346349371010)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4620316071327,4637254378480), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (118162143420328823/250000000000000000:ℚ) (3307932312399,3313531663238), powerIntervalFromScaled (332829196433762769/500000000000000000:ℚ) (5483848117208,5488887238016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4823819573551,4840515016394), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (118162143420328823/250000000000000000:ℚ) (3307932312399,3313531663238), powerIntervalFromScaled (322654021322562769/500000000000000000:ℚ) (5238174621230,5243355390716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/2569747200:ℚ) (6378246001211,6391854079639), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (66825221485428823/250000000000000000:ℚ) (1426078541258,1430331179546), powerIntervalFromScaled (244932699939562769/500000000000000000:ℚ) (3487339852848,3492960833833)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB0T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB0T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB0T3Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10855386824439,10859630370220)⟩,⟨powerIntervalFromScaled (20863481489/500000000000:ℚ) (91933201509,92594643709), powerIntervalFromScaled (274837142477714839/500000000000000000:ℚ) (4133767975030,4139354613391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (649651937/642436800:ℚ) (10237306067809,10238449463870)⟩,⟨powerIntervalFromScaled (103845053613/1000000000000:ℚ) (353181630899,354991500254), powerIntervalFromScaled (274837142477714839/500000000000000000:ℚ) (4133767975030,4139354613391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (296642737/256974720:ℚ) (13518265377222,13537684889703)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171821498019264839/500000000000000000:ℚ) (2066361515135,2071348765439)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10855386824439,10859630370220), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16539125138817,16578799107919)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (117419420557137333/250000000000000000:ℚ) (3277284725304,3282878914984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10237306067809,10238449463870), powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (91750596693964759/250000000000000000:ℚ) (2277027939233,2282184894094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13518265377222,13537684889703), powerIntervalFromScaled (296642737/214145600:ℚ) (19824469958525,19889177800175)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (200178887863537333/250000000000000000:ℚ) (7203035110931,7206648905980)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB0T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16539125138817,16578799107919), powerIntervalFromScaled (34137785149/25697472000:ℚ) (18156175516221,18207814568985)⟩,⟨powerIntervalFromScaled (23670547782758131/125000000000000000:ℚ) (857343040150,860568884484), powerIntervalFromScaled (107966358505107311/250000000000000000:ℚ) (2895375181731,2900866901891)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713), powerIntervalFromScaled (649651937/513949440:ℚ) (16356738669045,16395109380896)⟩,⟨powerIntervalFromScaled (4593473579445631/125000000000000000:ℚ) (76209300657,76779627558), powerIntervalFromScaled (62648728802882311/250000000000000000:ℚ) (1296488193523,1300543796288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19824469958525,19889177800175), powerIntervalFromScaled (296642737/205579776:ℚ) (21598917974067,21678265377392)⟩,⟨powerIntervalFromScaled (64737358029108131/125000000000000000:ℚ) (3785917355839,3791543378267), powerIntervalFromScaled (194727628715282311/250000000000000000:ℚ) (6915362957576,6919263552700)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (34137785149/25697472000:ℚ) (18156175516221,18207814568985), powerIntervalFromScaled (5936833139/4282912000:ℚ) (19852397046237,19917329557571)⟩,⟨powerIntervalFromScaled (133824239304560337/500000000000000000:ℚ) (1428816900768,1433073502022), powerIntervalFromScaled (264558709991575019/500000000000000000:ℚ) (3907600744665,3913218327249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16356738669045,16395109380896), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17760971915992,17809620460959)⟩,⟨powerIntervalFromScaled (43852396945760337/500000000000000000:ℚ) (275233383839,276749294832), powerIntervalFromScaled (159173255160975019/500000000000000000:ℚ) (1845805145688,1850579388772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21598917974067,21678265377392), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23453194632204,23548588158440)⟩,⟨powerIntervalFromScaled (305961362196860337/500000000000000000:ℚ) (4843100988228,4848472246016), powerIntervalFromScaled (446121640035025019/500000000000000000:ℚ) (8450918200142,8453093031231)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB0T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (19852397046237,19917329557571), powerIntervalFromScaled (37104212519/25697472000:ℚ) (21628127256481,21707721662816)⟩,⟨powerIntervalFromScaled (172070986553088767/500000000000000000:ℚ) (2070792210323,2075783356957), powerIntervalFromScaled (312386892687515257/500000000000000000:ℚ) (4993993137014,4999297244403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17760971915992,17809620460959), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19225896567985,19285834808099)⟩,⟨powerIntervalFromScaled (67499730040838767/500000000000000000:ℚ) (520240822434,522597247077), powerIntervalFromScaled (191292549951665257/500000000000000000:ℚ) (2421180260204,2426435967775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23453194632204,23548588158440), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25387613713953,25500497452105)⟩,⟨powerIntervalFromScaled (352110865851438767/500000000000000000:ℚ) (5959229353540,5963947255697), powerIntervalFromScaled (502025682151965257/500000000000000000:ℚ) (10059771709234,10059863502624)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273)⟩ ![
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (21628127256481,21707721662816), powerIntervalFromScaled (25230546241/17131648000:ℚ) (22545910170066,22633360842332)⟩,⟨powerIntervalFromScaled (471480877279279063/1000000000000000000:ℚ) (3295875431909,3301472804358), powerIntervalFromScaled (624158458353416347/1000000000000000000:ℚ) (4986734222878,4992041721876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19225896567985,19285834808099), powerIntervalFromScaled (7146171307/5139494400:ℚ) (19981190200352,20047161271546)⟩,⟨powerIntervalFromScaled (231257808429679063/1000000000000000000:ℚ) (1151556285637,1155367892926), powerIntervalFromScaled (365538501274816347/1000000000000000000:ℚ) (2263633145093,2268780227954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25387613713953,25500497452105), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26384971777924,26507153567048)⟩,⟨powerIntervalFromScaled (847429523026479063/1000000000000000000:ℚ) (7831901274732,7834827915918), powerIntervalFromScaled (1011537730825016347/1000000000000000000:ℚ) (10170522510459,10170785824562)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (25230546241/17131648000:ℚ) (22545910170066,22633360842332), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23483691248017,23579354724059)⟩,⟨powerIntervalFromScaled (510563815106433111/1000000000000000000:ℚ) (3707031170478,3712659481524), powerIntervalFromScaled (83557741779872729/125000000000000000:ℚ) (5517976706651,5522994802021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (19981190200352,20047161271546), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20751742158312,20824009166325)⟩,⟨powerIntervalFromScaled (254091818135033111/1000000000000000000:ℚ) (1323283537912,1327381445931), powerIntervalFromScaled (49115922308197729/125000000000000000:ℚ) (2518417144698,2523731998474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26384971777924,26507153567048), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27402478315840,27534332735520)⟩,⟨powerIntervalFromScaled (894469975892233111/1000000000000000000:ℚ) (8482069901586,8484205024415), powerIntervalFromScaled (132994966923135229/125000000000000000:ℚ) (10956855840073,10958389005762)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB0T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB0T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627)⟩ ![
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23483691248017,23579354724059), powerIntervalFromScaled (78658066093/51394944000:ℚ) (24441509338560,24545746807110)⟩,⟨powerIntervalFromScaled (549174832578082837/1000000000000000000:ℚ) (4128224486169,4133812113462), powerIntervalFromScaled (71231802245737577/100000000000000000:ℚ) (6060642436894,6065284151697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20751742158312,20824009166325), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21537579961213,21616409288457)⟩,⟨powerIntervalFromScaled (275979923607582837/1000000000000000000:ℚ) (1494956913212,1499306827164), powerIntervalFromScaled (41938427059207577/100000000000000000:ℚ) (2772704785601,2778147698920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27402478315840,27534332735520), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28440169666738,28582075677246)⟩,⟨powerIntervalFromScaled (941053539360382837/1000000000000000000:ℚ) (9142179179161,9143432786509), powerIntervalFromScaled (111595090947097577/100000000000000000:ℚ) (11755083057770,11757993852376)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627), powerIntervalFromScaled (51/64:ℚ) (6193459848544,6207538537893)⟩ ![
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (24441509338560,24545746807110), powerIntervalFromScaled (158799345871/102789888000:ℚ) (24927944220773,25036605565121)⟩,⟨powerIntervalFromScaled (616443020476344283/1000000000000000000:ℚ) (4896006195290,4901354715646), powerIntervalFromScaled (176530473980078119/250000000000000000:ℚ) (5982980960579,5987681253952)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21537579961213,21616409288457), powerIntervalFromScaled (14941994551/10278988800:ℚ) (21936239533921,22018450925299)⟩,⟨powerIntervalFromScaled (326050082741644283/1000000000000000000:ℚ) (1912119105201,1916961425964), powerIntervalFromScaled (101076607984528119/250000000000000000:ℚ) (2626818146010,2632192174951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28440169666738,28582075677246), powerIntervalFromScaled (6822782951/4111595520:ℚ) (28966595844030,29113671111820)⟩,⟨powerIntervalFromScaled (1016309053294144283/1000000000000000000:ℚ) (10241310999461,10241684914433), powerIntervalFromScaled (278457112647553119/250000000000000000:ℚ) (11722144696608,11724996959506)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6193459848544,6207538537893), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (158799345871/102789888000:ℚ) (24927944220773,25036605565121), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25419402623608,25532579852730)⟩,⟨powerIntervalFromScaled (6359511894575721/10000000000000000:ℚ) (5126442163340,5131681578472), powerIntervalFromScaled (22723053487891927/31250000000000000:ℚ) (6247695357365,6252189778113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (21936239533921,22018450925299), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22338730689585,22424391948311)⟩,⟨powerIntervalFromScaled (3367807207723721/10000000000000000:ℚ) (2005739238236,2010671704020), powerIntervalFromScaled (1626245785822819/3906250000000000:ℚ) (2742840202250,2748269990645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (28966595844030,29113671111820), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29498081590202,29650422469800)⟩,⟨powerIntervalFromScaled (10398163517832721/10000000000000000:ℚ) (10592365699014,10593299094959), powerIntervalFromScaled (35591311666235677/31250000000000000:ℚ) (12113464368664,12117021076281)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB0T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493)⟩ ![
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25419402623608,25532579852730), powerIntervalFromScaled (161765773241/102789888000:ℚ) (25915889219577,26033674904080)⟩,⟨powerIntervalFromScaled (655338803956733883/1000000000000000000:ℚ) (5358814035487,5363927397583), powerIntervalFromScaled (374018348088463171/500000000000000000:ℚ) (6514576536615,6518846052203)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22338730689585,22424391948311), powerIntervalFromScaled (25336425543/17131648000:ℚ) (22745056747087,22834236073028)⟩,⟨powerIntervalFromScaled (347271610554433883/1000000000000000000:ℚ) (2098651700191,2103667015192), powerIntervalFromScaled (214046406535863171/500000000000000000:ℚ) (2858115739247,2863593491345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29498081590202,29650422469800), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30034631287809,30192334664014)⟩,⟨powerIntervalFromScaled (1063206700616133883/1000000000000000000:ℚ) (10945427560301,10946941635041), powerIntervalFromScaled (581951336085163171/500000000000000000:ℚ) (12507104859849,12511389756403)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493), powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396)⟩ ![
    ⟨⟨powerIntervalFromScaled (161765773241/102789888000:ℚ) (25915889219577,26033674904080), powerIntervalFromScaled (81624493463/51394944000:ℚ) (26417408642436,26539895910383)⟩,⟨powerIntervalFromScaled (168651285876346119/250000000000000000:ℚ) (5592998703665,5597969449687), powerIntervalFromScaled (30752720955348467/40000000000000000:ℚ) (6783499871094,6787525865033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (22745056747087,22834236073028), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23155220999658,23247986986585)⟩,⟨powerIntervalFromScaled (89380474064096119/250000000000000000:ℚ) (2190733850972,2195825061963), powerIntervalFromScaled (17585085260156467/40000000000000000:ℚ) (2972519544913,2978037865064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30034631287809,30192334664014), powerIntervalFromScaled (17501921483/10278988800:ℚ) (30576249285530,30739412569739)⟩,⟨powerIntervalFromScaled (271619837582146119/250000000000000000:ℚ) (11300385685470,11302501167614), powerIntervalFromScaled (47550787592772467/40000000000000000:ℚ) (12902951396908,12907987730807)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396), powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764)⟩ ![
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (26417408642436,26539895910383), powerIntervalFromScaled (54910733537/34263296000:ℚ) (26923965487860,27051248020658)⟩,⟨powerIntervalFromScaled (173437375940300871/250000000000000000:ℚ) (5828877344333,5833689295492), powerIntervalFromScaled (12335638868914747/15625000000000000:ℚ) (7054344719602,7058108990472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23155220999658,23247986986585), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23569226715292,23665648348176)⟩,⟨powerIntervalFromScaled (91882684870850871/250000000000000000:ℚ) (2281868711017,2287029203846), powerIntervalFromScaled (3522819690330811/7812500000000000:ℚ) (3085931504851,3091483392594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (30576249285530,30739412569739), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31122939898720,31291661025305)⟩,⟨powerIntervalFromScaled (277408392017650871/250000000000000000:ℚ) (11657131954054,11659869105856), powerIntervalFromScaled (37922568377351369/31250000000000000:ℚ) (13300891926466,13306702453036)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (54910733537/34263296000:ℚ) (26923965487860,27051248020658), powerIntervalFromScaled (20776926787/12848736000:ℚ) (27435564314096,27567736342454)⟩,⟨powerIntervalFromScaled (712771195878808391/1000000000000000000:ℚ) (6066335124239,6070972485115), powerIntervalFromScaled (3240097992427571/4000000000000000:ℚ) (7326994170167,7330478930368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23569226715292,23665648348176), powerIntervalFromScaled (649651937/428291200:ℚ) (23987077137153,24087223789497)⟩,⟨powerIntervalFromScaled (377297318622008391/1000000000000000000:ℚ) (2371944577909,2377168073251), powerIntervalFromScaled (1847892971244771/4000000000000000:ℚ) (3198236291821,3203815136460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31122939898720,31291661025305), powerIntervalFromScaled (296642737/171316480:ℚ) (31674707409947,31849084832688)⟩,⟨powerIntervalFromScaled (1132668636964808391/1000000000000000000:ℚ) (12015560884030,12018939504317), powerIntervalFromScaled (4952637388521171/4000000000000000:ℚ) (13700816983666,13707423967940)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB0T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB0T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (113/128:ℚ) (7687453110036,7697040913564)⟩ ![
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (27435564314096,27567736342454), powerIntervalFromScaled (111304680759/68526592000:ℚ) (27693255884394,27827908167616)⟩,⟨powerIntervalFromScaled (186969706156975321/250000000000000000:ℚ) (6512547042799,6516818332578), powerIntervalFromScaled (804302305806416861/1000000000000000000:ℚ) (7250715949241,7254280493586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (23987077137153,24087223789497), powerIntervalFromScaled (156566116817/102789888000:ℚ) (24197445119714,24299480417551)⟩,⟨powerIntervalFromScaled (100757526733400321/250000000000000000:ℚ) (2614586178909,2619953878381), powerIntervalFromScaled (451459530799916861/1000000000000000000:ℚ) (3091374356917,3096927693438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (31674707409947,31849084832688), powerIntervalFromScaled (71490899617/41115955200:ℚ) (31952496331789,32129738984127)⟩,⟨powerIntervalFromScaled (292948283553250321/250000000000000000:ℚ) (12632279626619,12636800093536), powerIntervalFromScaled (1234485387457516861/1000000000000000000:ℚ) (13640937698905,13647424279545)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7687453110036,7697040913564), powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637)⟩ ![
    ⟨⟨powerIntervalFromScaled (111304680759/68526592000:ℚ) (27693255884394,27827908167616), powerIntervalFromScaled (167698627981/102789888000:ℚ) (27952209642602,28089365942554)⟩,⟨powerIntervalFromScaled (757438702942111147/1000000000000000000:ℚ) (6635809617932,6639971409842), powerIntervalFromScaled (203585048622437579/250000000000000000:ℚ) (7384693535227,7388117137725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (24197445119714,24299480417551), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24408775483967,24512716915185)⟩,⟨powerIntervalFromScaled (407857626474111147/1000000000000000000:ℚ) (2660948604529,2666339834944), powerIntervalFromScaled (114168822938212579/250000000000000000:ℚ) (3144241208894,3149807858916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (31952496331789,32129738984127), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32231556069508,32411688758079)⟩,⟨powerIntervalFromScaled (1183362747681611147/1000000000000000000:ℚ) (12816543729635,12821414425853), powerIntervalFromScaled (311643119010562579/250000000000000000:ℚ) (13838253865220,13845138719379)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637), powerIntervalFromScaled (115/128:ℚ) (7977363967232,7985912151966)⟩ ![
    ⟨⟨powerIntervalFromScaled (167698627981/102789888000:ℚ) (27952209642602,28089365942554), powerIntervalFromScaled (336880469647/205579776000:ℚ) (28212426148255,28352110294359)⟩,⟨powerIntervalFromScaled (383483818397573073/500000000000000000:ℚ) (6759412677319,6763461156956), powerIntervalFromScaled (412173866154629091/500000000000000000:ℚ) (7519051192330,7522329725059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24408775483967,24512716915185), powerIntervalFromScaled (52621806897/34263296000:ℚ) (24621068628497,24726933728819)⟩,⟨powerIntervalFromScaled (206312110465823073/500000000000000000:ℚ) (2706983042120,2712396414412), powerIntervalFromScaled (230915037877629091/500000000000000000:ℚ) (3196773282240,3202351814943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32231556069508,32411688758079), powerIntervalFromScaled (24028061697/13705318400:ℚ) (32511887149434,32694934744817)⟩,⟨powerIntervalFromScaled (597451139742873073/500000000000000000:ℚ) (13001181201970,13006406913671), powerIntervalFromScaled (629315088677529091/500000000000000000:ℚ) (14035995830618,14043284148468)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7977363967232,7985912151966), powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289)⟩ ![
    ⟨⟨powerIntervalFromScaled (336880469647/205579776000:ℚ) (28212426148255,28352110294359), powerIntervalFromScaled (28196973611/17131648000:ℚ) (28473905958667,28616141847657)⟩,⟨powerIntervalFromScaled (776465544817409759/1000000000000000000:ℚ) (6883343167880,6887274568966), powerIntervalFromScaled (26072650860778581/31250000000000000:ℚ) (7653775568084,7656904953504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (24621068628497,24726933728819), powerIntervalFromScaled (39628768157/25697472000:ℚ) (24834324950410,24942131303238)⟩,⟨powerIntervalFromScaled (417329792841609759/1000000000000000000:ℚ) (2752677225070,2758111391319), powerIntervalFromScaled (7295683954734603/15625000000000000:ℚ) (3248957834311,3254546864014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (32511887149434,32694934744817), powerIntervalFromScaled (18095206957/10278988800:ℚ) (32793490095941,32979477532452)⟩,⟨powerIntervalFromScaled (1206411644935309759/1000000000000000000:ℚ) (13186179702809,13191765158761), powerIntervalFromScaled (9927018718940739/7812500000000000:ℚ) (14234150855544,14241847767670)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB0T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289), powerIntervalFromScaled (117/128:ℚ) (8272925860508,8280362948847)⟩ ![
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (28473905958667,28616141847657), powerIntervalFromScaled (339846897017/205579776000:ℚ) (28736649628947,28881461224634)⟩,⟨powerIntervalFromScaled (785932346488172657/1000000000000000000:ℚ) (7007588228791,7011398833053), powerIntervalFromScaled (844271389431653687/1000000000000000000:ℚ) (7788853497394,7791829708226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (24834324950410,24942131303238), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25048544845345,25158310081595)⟩,⟨powerIntervalFromScaled (421974245662472657/1000000000000000000:ℚ) (2798019142966,2803472795996), powerIntervalFromScaled (471956275127753687/1000000000000000000:ℚ) (3300782369663,3306380555406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (32793490095941,32979477532452), powerIntervalFromScaled (14535494113/8223191040:ℚ) (33076365431466,33265317706940)⟩,⟨powerIntervalFromScaled (1217890760215572657/1000000000000000000:ℚ) (13371527028465,13377476900210), powerIntervalFromScaled (1282657037662253687/1000000000000000000:ℚ) (14432706336822,14440816914411)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8272925860508,8280362948847), powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546)⟩ ![
    ⟨⟨powerIntervalFromScaled (339846897017/205579776000:ℚ) (28736649628947,28881461224634), powerIntervalFromScaled (10039120903/6046464000:ℚ) (29000657712017,29148069045051)⟩,⟨powerIntervalFromScaled (397683981059452063/500000000000000000:ℚ) (7132135185836,7135821322882), powerIntervalFromScaled (213546832035368337/250000000000000000:ℚ) (7924271997207,7927091056306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25048544845345,25158310081595), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25263728707483,25375470505434)⟩,⟨powerIntervalFromScaled (213278741879352063/500000000000000000:ℚ) (2842997034910,2848468907879), powerIntervalFromScaled (119231868544943337/250000000000000000:ℚ) (3352234633924,3357840679039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (33076365431466,33265317706940), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33360513676523,33552455852107)⟩,⟨powerIntervalFromScaled (614669771185402063/500000000000000000:ℚ) (13557211109328,13563530011385), powerIntervalFromScaled (323656502211768337/250000000000000000:ℚ) (14631649804711,14640179059734)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546), powerIntervalFromScaled (119/128:ℚ) (8574149518257,8580402933102)⟩ ![
    ⟨⟨powerIntervalFromScaled (10039120903/6046464000:ℚ) (29000657712017,29148069045051), powerIntervalFromScaled (114271108129/68526592000:ℚ) (29265930758635,29415965926266)⟩,⟨powerIntervalFromScaled (402386156419360281/500000000000000000:ℚ) (7256971546031,7260529593216), powerIntervalFromScaled (864072554766126159/1000000000000000000:ℚ) (8060018261409,8062676241641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25263728707483,25375470505434), powerIntervalFromScaled (160464028439/102789888000:ℚ) (25479876929560,25593613014696)⟩,⟨powerIntervalFromScaled (215539706192660281/500000000000000000:ℚ) (2887599383188,2893088249171), powerIntervalFromScaled (481837263609126159/1000000000000000000:ℚ) (3403302607961,3408915259636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33360513676523,33552455852107), powerIntervalFromScaled (73270756039/41115955200:ℚ) (33645935349715,33840892549662)⟩,⟨powerIntervalFromScaled (620378954644660281/500000000000000000:ℚ) (13743220006949,13749912497007), powerIntervalFromScaled (1306565217105726159/1000000000000000000:ℚ) (14830968920024,14839921805422)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8574149518257,8580402933102), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (114271108129/68526592000:ℚ) (29265930758635,29415965926266), powerIntervalFromScaled (43037067259/25697472000:ℚ) (29532469317405,29685152483255)⟩,⟨powerIntervalFromScaled (814145320579544583/1000000000000000000:ℚ) (7382084992483,7385511374772), powerIntervalFromScaled (873926981301176367/1000000000000000000:ℚ) (8196079655969,8198572680071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (25479876929560,25593613014696), powerIntervalFromScaled (20139210047/12848736000:ℚ) (25696989902878,25812738047733)⟩,⟨powerIntervalFromScaled (435539937672044583/1000000000000000000:ℚ) (2931814907275,2937319578830), powerIntervalFromScaled (486685537748976367/1000000000000000000:ℚ) (3453974502346,3459592551184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (33645935349715,33840892549662), powerIntervalFromScaled (9195924847/5139494400:ℚ) (33932630967752,34130628379210)⟩,⟨powerIntervalFromScaled (1252145779687544583/1000000000000000000:ℚ) (13929541911192,13936612490310), powerIntervalFromScaled (1318474570896676367/1000000000000000000:ℚ) (15030651471371,15040032881242)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB0T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB0T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (121/128:ℚ) (8881045506860,8886041586599)⟩ ![
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (29532469317405,29685152483255), powerIntervalFromScaled (345779751757/205579776000:ℚ) (29800273934802,29955629328631)⟩,⟨powerIntervalFromScaled (823486908061317369/1000000000000000000:ℚ) (7507463379468,7510754569303), powerIntervalFromScaled (88375052062895469/100000000000000000:ℚ) (8332443714261,8334767954710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (25696989902878,25812738047733), powerIntervalFromScaled (53921110771/34263296000:ℚ) (25915068017316,26032846041322)⟩,⟨powerIntervalFromScaled (439938966608617369/1000000000000000000:ℚ) (2975632558138,2981151886869), powerIntervalFromScaled (49147219189805469/100000000000000000:ℚ) (3504238752090,3509861031653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (33932630967752,34130628379210), powerIntervalFromScaled (24621347171/13705318400:ℚ) (34220601045467,34421663918276)⟩,⟨powerIntervalFromScaled (1263503073096017369/1000000000000000000:ℚ) (14116165137519,14123618250323), powerIntervalFromScaled (133035397959345469/100000000000000000:ℚ) (15230685372482,15240500142269)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8881045506860,8886041586599), powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346)⟩ ![
    ⟨⟨powerIntervalFromScaled (345779751757/205579776000:ℚ) (29800273934802,29955629328631), powerIntervalFromScaled (57877160907/34263296000:ℚ) (30069345155186,30227397072663)⟩,⟨powerIntervalFromScaled (416398499389129963/500000000000000000:ℚ) (7633094727738,7636247244886), powerIntervalFromScaled (44677154325160233/50000000000000000:ℚ) (8469098132610,8471249811476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (25915068017316,26032846041322), powerIntervalFromScaled (649651937/411159552:ℚ) (26134111661340,26253937430674)⟩,⟨powerIntervalFromScaled (222138203514829963/500000000000000000:ℚ) (3019041512831,3024574388943), powerIntervalFromScaled (24809856115215233/50000000000000000:ℚ) (3554084011633,3559709397988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (34220601045467,34421663918276), powerIntervalFromScaled (1483213685/822319104:ℚ) (34509846095825,34713999742312)⟩,⟨powerIntervalFromScaled (637414854922379963/500000000000000000:ℚ) (14303078124343,14310918159227), powerIntervalFromScaled (67110167673405233/50000000000000000:ℚ) (15431058659626,15441311566303)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346), powerIntervalFromScaled (123/128:ℚ) (9193624235800,9197288248839)⟩ ![
    ⟨⟨powerIntervalFromScaled (57877160907/34263296000:ℚ) (30069345155186,30227397072663), powerIntervalFromScaled (348746179127/205579776000:ℚ) (30339683520818,30500456323291)⟩,⟨powerIntervalFromScaled (842075516985274809/1000000000000000000:ℚ) (7758967220022,7761977631436), powerIntervalFromScaled (90330459353287789/100000000000000000:ℚ) (8606030766001,8608006154810)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26134111661340,26253937430674), powerIntervalFromScaled (163062636187/102789888000:ℚ) (26354121222015,26476012649447)⟩,⟨powerIntervalFromScaled (448552167600674809/1000000000000000000:ℚ) (3062031169363,3067576521207), powerIntervalFromScaled (50086022614847789/100000000000000000:ℚ) (3603499150075,3609126561326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (34509846095825,34713999742312), powerIntervalFromScaled (74457326987/41115955200:ℚ) (34800366629942,35007636424719)⟩,⟨powerIntervalFromScaled (1286125611049174809/1000000000000000000:ℚ) (14490269430480,14498500719804), powerIntervalFromScaled (135402260367567789/100000000000000000:ℚ) (15631759489109,15642455251374)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9193624235800,9197288248839), powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001)⟩ ![
    ⟨⟨powerIntervalFromScaled (348746179127/205579776000:ℚ) (30339683520818,30500456323291), powerIntervalFromScaled (87557348203/51394944000:ℚ) (30611289571879,30774807686154)⟩,⟨powerIntervalFromScaled (851322387683871231/1000000000000000000:ℚ) (7885069196711,7887934116372), powerIntervalFromScaled (4565174785842349/5000000000000000:ℚ) (8743229624003,8745025043585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (26354121222015,26476012649447), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26575097085016,26699072129759)⟩,⟨powerIntervalFromScaled (452766157803571231/1000000000000000000:ℚ) (3104591141812,3110147935426), powerIntervalFromScaled (2527307007644849/5000000000000000:ℚ) (3652473246642,3658101642460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (34800366629942,35007636424719), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35092163157096,35302574536860)⟩,⟨powerIntervalFromScaled (1297390698596271231/1000000000000000000:ℚ) (14677727732676,14686354552968), powerIntervalFromScaled (6829058211195349/5000000000000000:ℚ) (15832776134872,15843919413333)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB0T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001), powerIntervalFromScaled (125/128:ℚ) (9511895962526,9514152121397)⟩ ![
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (30611289571879,30774807686154), powerIntervalFromScaled (117237535499/68526592000:ℚ) (30884163846488,31050451764598)⟩,⟨powerIntervalFromScaled (860537536610081707/1000000000000000000:ℚ) (8011389151743,8014105240511), powerIntervalFromScaled (922734093685678729/1000000000000000000:ℚ) (8880682866808,8882294687150)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26575097085016,26699072129759), powerIntervalFromScaled (164361940061/102789888000:ℚ) (26797039634634,26923116302197)⟩,⟨powerIntervalFromScaled (456918287923781707/1000000000000000000:ℚ) (3146711255694,3152278494332), powerIntervalFromScaled (510000547445578729/1000000000000000000:ℚ) (3700995586347,3706623967492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35092163157096,35302574536860), powerIntervalFromScaled (75050612461/41115955200:ℚ) (35385236184743,35598814648074)⟩,⟨powerIntervalFromScaled (1308624895131781707/1000000000000000000:ℚ) (14865441823240,14874468395394), powerIntervalFromScaled (1377570382033278729/1000000000000000000:ℚ) (16034096986136,16045692383503)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9511895962526,9514152121397), powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368)⟩ ![
    ⟨⟨powerIntervalFromScaled (117237535499/68526592000:ℚ) (30884163846488,31050451764598), powerIntervalFromScaled (176597910091/102789888000:ℚ) (31158306880714,31327389159701)⟩,⟨powerIntervalFromScaled (27178777819410969/31250000000000000:ℚ) (8137915728636,8140479694093), powerIntervalFromScaled (466200960086002753/500000000000000000:ℚ) (9018378801477,9019803441568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (26797039634634,26923116302197), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27019949253795,27148145595832)⟩,⟨powerIntervalFromScaled (14406514657367219/31250000000000000:ℚ) (3188381543529,3193958267193), powerIntervalFromScaled (257238781892552753/500000000000000000:ℚ) (3749055655872,3754683063711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (35385236184743,35598814648074), powerIntervalFromScaled (37673627599/20557977600:ℚ) (35679586218530,35896357325696)⟩,⟨powerIntervalFromScaled (10311157219114461/7812500000000000:ℚ) (15053400607719,15062831097197), powerIntervalFromScaled (694649368385752753/500000000000000000:ℚ) (16235710545156,16247762606431)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368), powerIntervalFromScaled (127/128:ℚ) (9835870797092,9836642272150)⟩ ![
    ⟨⟨powerIntervalFromScaled (176597910091/102789888000:ℚ) (31158306880714,31327389159701), powerIntervalFromScaled (354679033867/205579776000:ℚ) (31433719208597,31605620470291)⟩,⟨powerIntervalFromScaled (17577447513666333/20000000000000000:ℚ) (8264637716702,8267046312993), powerIntervalFromScaled (188407670902665927/200000000000000000:ℚ) (9156305878320,9157539805999)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27019949253795,27148145595832), powerIntervalFromScaled (649651937/403097600:ℚ) (27243826324061,27374160438226)⟩,⟨powerIntervalFromScaled (9300732259828333/20000000000000000:ℚ) (3229592240656,3235177525612), powerIntervalFromScaled (103778470261365927/200000000000000000:ℚ) (3796643139632,3802268655651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (35679586218530,35896357325696), powerIntervalFromScaled (296642737/161239040:ℚ) (35975213762308,36195203135066)⟩,⟨powerIntervalFromScaled (26620006189298333/20000000000000000:ℚ) (15241593102682,15251431619717), powerIntervalFromScaled (280199324198165927/200000000000000000:ℚ) (16437605425033,16450118637700)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9835870797092,9836642272150), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (354679033867/205579776000:ℚ) (31433719208597,31605620470291), powerIntervalFromScaled (927505853/535364000:ℚ) (31710401362163,31885146292959)⟩,⟨powerIntervalFromScaled (443995960429737231/500000000000000000:ℚ) (8391544047396,8393794075067), powerIntervalFromScaled (237910828844658063/250000000000000000:ℚ) (9294452687394,9295492419189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (27243826324061,27374160438226), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (234501316202937231/500000000000000000:ℚ) (3270333781208,3275926739504), powerIntervalFromScaled (130811202906833063/250000000000000000:ℚ) (3843747916012,3849370661323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (35975213762308,36195203135066), powerIntervalFromScaled (296642737/160609200:ℚ) (36272119318146,36495352639548)⟩,⟨powerIntervalFromScaled (671070688115287231/500000000000000000:ℚ) (15430008433545,15440259033341), powerIntervalFromScaled (353165987509383063/250000000000000000:ℚ) (16639770347575,16652749141793)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB0T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB0T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB0T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB0T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB0T3Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB0T3Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB0T3Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (103309616914,105572889041), powerIntervalFromScaled (1017471559/3212184000:ℚ) (884144262009,894367304176)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (50279238005497577/100000000000000000:ℚ) (3624038677188,3629666624465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (649651937/3212184000:ℚ) (343089543322,348617094185)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (51312334174637577/100000000000000000:ℚ) (3734497199411,3740125002087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (453646633003,460345559956)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (51312334174637577/100000000000000000:ℚ) (3734497199411,3740125002087)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (884144262009,894367304176), powerIntervalFromScaled (536919011/1284873600:ℚ) (1586397704233,1600300676944)⟩,⟨powerIntervalFromScaled (351322730405433111/1000000000000000000:ℚ) (2134891911852,2139937819823), powerIntervalFromScaled (310483596446265257/500000000000000000:ℚ) (4949142069408,4954466873857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/3212184000:ℚ) (343089543322,348617094185), powerIntervalFromScaled (649651937/2141456000:ℚ) (807160756032,816846255659)⟩,⟨powerIntervalFromScaled (429668172533933111/1000000000000000000:ℚ) (2873655489989,2879139157482), powerIntervalFromScaled (337536332380615257/500000000000000000:ℚ) (5598721528822,5603688599565)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (453646633003,460345559956), powerIntervalFromScaled (296642737/856582400:ℚ) (1067260038648,1078637718092)⟩,⟨powerIntervalFromScaled (403489026290633111/1000000000000000000:ℚ) (2618982222095,2624352206368), powerIntervalFromScaled (332008477896565257/500000000000000000:ℚ) (5463897998810,5468949260027)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1586397704233,1600300676944), powerIntervalFromScaled (519/1000:ℚ) (2506127286349,2522617774579)⟩,⟨powerIntervalFromScaled (227574574764560337/500000000000000000:ℚ) (3128742345558,3134305234356), powerIntervalFromScaled (176956051674657311/250000000000000000:ℚ) (6004285311044,6008969687397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/2141456000:ℚ) (807160756032,816846255659), powerIntervalFromScaled (649651937/1606092000:ℚ) (1481087691215,1494554200532)⟩,⟨powerIntervalFromScaled (278977753466910337/500000000000000000:ℚ) (4226031171817,4231599694040), powerIntervalFromScaled (196436975379682311/250000000000000000:ℚ) (7005160677827,7008973674689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1067260038648,1078637718092), powerIntervalFromScaled (296642737/642436800:ℚ) (1958353022931,1973544619024)⟩,⟨powerIntervalFromScaled (255028232542310337/500000000000000000:ℚ) (3701594618988,3707222993848), powerIntervalFromScaled (189934493314282311/250000000000000000:ℚ) (6665566845558,6669701676674)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2506127286349,2522617774579), powerIntervalFromScaled (7318145921/12848736000:ℚ) (3049234259218,3066446443453)⟩,⟨powerIntervalFromScaled (139500590524485241/250000000000000000:ℚ) (4226555063705,4232123474205), powerIntervalFromScaled (679992335533969547/1000000000000000000:ℚ) (5659056448774,5663984229536)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1481087691215,1494554200532), powerIntervalFromScaled (1948955811/4282912000:ℚ) (1898945912981,1913956075347)⟩,⟨powerIntervalFromScaled (168312849727135241/250000000000000000:ℚ) (5576438465379,5581419796183), powerIntervalFromScaled (782496295047369547/1000000000000000000:ℚ) (6962409624327,6966264545774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1958353022931,1973544619024), powerIntervalFromScaled (889928211/1713164800:ℚ) (2510861774847,2527360809133)⟩,⟨powerIntervalFromScaled (152977731382485241/250000000000000000:ℚ) (4842963137985,4848334453868), powerIntervalFromScaled (734769761875769547/1000000000000000000:ℚ) (6344739380147,6349153996922)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682)⟩ ![
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (3049234259218,3066446443453), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3341857421595,3359262164257)⟩,⟨powerIntervalFromScaled (11860856716888403/20000000000000000:ℚ) (4624148882930,4629604740130), powerIntervalFromScaled (81776344469820701/125000000000000000:ℚ) (5345202886846,5350324063624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1948955811/4282912000:ℚ) (1898945912981,1913956075347), powerIntervalFromScaled (12343386803/25697472000:ℚ) (2128421843290,2144086330084)⟩,⟨powerIntervalFromScaled (14291208385234403/20000000000000000:ℚ) (6088827876390,6093447954429), powerIntervalFromScaled (96154948797783201/125000000000000000:ℚ) (6788991427450,6793012276648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2510861774847,2527360809133), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2814283972247,2831245623582)⟩,⟨powerIntervalFromScaled (12916889798238403/20000000000000000:ℚ) (5244603989002,5249781272314), powerIntervalFromScaled (88506000524458201/125000000000000000:ℚ) (6007087944002,6011770217833)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3341857421595,3359262164257), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3648617800465,3666093977482)⟩,⟨powerIntervalFromScaled (295499798385848771/500000000000000000:ℚ) (4600649811201,4606113819530), powerIntervalFromScaled (325570862823599861/500000000000000000:ℚ) (5308228216765,5313370354398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/25697472000:ℚ) (2128421843290,2144086330084), powerIntervalFromScaled (649651937/1284873600:ℚ) (2371706261371,2387936076433)⟩,⟨powerIntervalFromScaled (359407693438298771/500000000000000000:ℚ) (6142425811435,6147004195497), powerIntervalFromScaled (386242641738849861/500000000000000000:ℚ) (6831319572728,6835300539708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2814283972247,2831245623582), powerIntervalFromScaled (296642737/513949440:ℚ) (3135964301106,3153246896326)⟩,⟨powerIntervalFromScaled (321142152443648771/500000000000000000:ℚ) (5201982484169,5207182652582), powerIntervalFromScaled (351949535290999861/500000000000000000:ℚ) (5955199193144,5959920068814)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (23/64:ℚ) (1154000478481,1165871028251)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3648617800465,3666093977482), powerIntervalFromScaled (10840281123/17131648000:ℚ) (3807319816892,3824784276160)⟩,⟨powerIntervalFromScaled (601445836562832831/1000000000000000000:ℚ) (4721195776770,4726616048241), powerIntervalFromScaled (632692739995676111/1000000000000000000:ℚ) (5087715056358,5092973934072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1284873600:ℚ) (2371706261371,2387936076433), powerIntervalFromScaled (26635729417/51394944000:ℚ) (2498551215736,2515027940290)⟩,⟨powerIntervalFromScaled (732421470149832831/1000000000000000000:ℚ) (6314828707784,6319268164894), powerIntervalFromScaled (760383893905076111/1000000000000000000:ℚ) (6673934094909,6678061308500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3135964301106,3153246896326), powerIntervalFromScaled (12162352217/20557977600:ℚ) (3303683742230,3321070494792)⟩,⟨powerIntervalFromScaled (651817214699632831/1000000000000000000:ℚ) (5316359180260,5321496742128), powerIntervalFromScaled (683958089931576111/1000000000000000000:ℚ) (5707844137767,5712739428925)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1154000478481,1165871028251), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (10840281123/17131648000:ℚ) (3807319816892,3824784276160), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3969580286493,3987000357204)⟩,⟨powerIntervalFromScaled (597515854294762981/1000000000000000000:ℚ) (4675727183755,4681164511355), powerIntervalFromScaled (628473436324681887/1000000000000000000:ℚ) (5037709049046,5042992390794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/51394944000:ℚ) (2498551215736,2515027940290), powerIntervalFromScaled (4547563559/8565824000:ℚ) (2628877329173,2645575894936)⟩,⟨powerIntervalFromScaled (731658300521562981/1000000000000000000:ℚ) (6305117880987,6309565356296), powerIntervalFromScaled (759350296440281887/1000000000000000000:ℚ) (6660546510397,6664685904316)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/20557977600:ℚ) (3303683742230,3321070494792), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3476006110264,3493457828303)⟩,⟨powerIntervalFromScaled (646870107184862981/1000000000000000000:ℚ) (5256903181491,5262073762310), powerIntervalFromScaled (678837043790881887/1000000000000000000:ℚ) (5644869195920,5649806304162)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (21/64:ℚ) (952451712028,963124817071)⟩ ![
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3969580286493,3987000357204), powerIntervalFromScaled (33820147243/51394944000:ℚ) (4135406960461,4152749201769)⟩,⟨powerIntervalFromScaled (592658491918982227/1000000000000000000:ℚ) (4619725636477,4625183041941), powerIntervalFromScaled (155831236059253617/250000000000000000:ℚ) (4976906824100,4982218889055)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/8565824000:ℚ) (2628877329173,2645575894936), powerIntervalFromScaled (27935033291/51394944000:ℚ) (2762693842335,2779588279476)⟩,⟨powerIntervalFromScaled (729974584148282227/1000000000000000000:ℚ) (6283710766853,6288175837206), powerIntervalFromScaled (189348809992253617/250000000000000000:ℚ) (6635247532510,6639409831725)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3476006110264,3493457828303), powerIntervalFromScaled (12755637691/20557977600:ℚ) (3652943623567,3670419908565)⟩,⟨powerIntervalFromScaled (640891421239382227/1000000000000000000:ℚ) (5185337843374,5190546804286), powerIntervalFromScaled (168170590464978617/250000000000000000:ℚ) (5569482215518,5574467970141)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (952451712028,963124817071), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (33820147243/51394944000:ℚ) (4135406960461,4152749201769), powerIntervalFromScaled (574496653/856582400:ℚ) (4304807456019,4322037669009)⟩,⟨powerIntervalFromScaled (586875610602820401/1000000000000000000:ℚ) (4553338110353,4558817972286), powerIntervalFromScaled (308624707984930749/500000000000000000:ℚ) (4905463659896,4910808023336)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27935033291/51394944000:ℚ) (2762693842335,2779588279476), powerIntervalFromScaled (7146171307/12848736000:ℚ) (2900009802060,2917073256161)⟩,⟨powerIntervalFromScaled (727372051887620401/1000000000000000000:ℚ) (6250667884527,6255159894826), powerIntervalFromScaled (377260363891230749/500000000000000000:ℚ) (6598106991128,6602302649720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12755637691/20557977600:ℚ) (3652943623567,3670419908565), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3834508244230,3851967513756)⟩,⟨powerIntervalFromScaled (633882626128120401/1000000000000000000:ℚ) (5101846030174,5107097858281), powerIntervalFromScaled (332747874829630749/500000000000000000:ℚ) (5481870295813,5486910625160)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4304807456019,4322037669009), powerIntervalFromScaled (17884551527/25697472000:ℚ) (4654359739653,4671260324375)⟩,⟨powerIntervalFromScaled (562530407368967579/1000000000000000000:ℚ) (4277282247588,4282839371985), powerIntervalFromScaled (61962475363059719/100000000000000000:ℚ) (4933355977601,4938687919239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/12848736000:ℚ) (2900009802060,2917073256161), powerIntervalFromScaled (14941994551/25697472000:ℚ) (3185175329545,3202492796651)⟩,⟨powerIntervalFromScaled (709407160141367579/1000000000000000000:ℚ) (6024117814880,6028787270070), powerIntervalFromScaled (76010451902649719/100000000000000000:ℚ) (6670314660095,6674445170779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3834508244230,3851967513756), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4211565440842,4228861304626)⟩,⟨powerIntervalFromScaled (606770309343867579/1000000000000000000:ℚ) (4783024109529,4788420115544), powerIntervalFromScaled (66665467480949719/100000000000000000:ℚ) (5495968416887,5501000107856)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/25697472000:ℚ) (4654359739653,4671260324375), powerIntervalFromScaled (2316775433/3212184000:ℚ) (5018295572775,5034720918434)⟩,⟨powerIntervalFromScaled (136410742647340787/250000000000000000:ℚ) (4089092442122,4094686725835), powerIntervalFromScaled (150435449367837333/250000000000000000:ℚ) (4724625689844,4730044647464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/25697472000:ℚ) (3185175329545,3202492796651), powerIntervalFromScaled (649651937/1070728000:ℚ) (3484442717239,3501896559146)⟩,⟨powerIntervalFromScaled (174731351629540787/250000000000000000:ℚ) (5893187642455,5897953744181), powerIntervalFromScaled (187165059620537333/250000000000000000:ℚ) (6522594383969,6526856880887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4211565440842,4228861304626), powerIntervalFromScaled (296642737/428291200:ℚ) (4607268677612,4624221127760)⟩,⟨powerIntervalFromScaled (146673237414190787/250000000000000000:ℚ) (4551246215969,4556726761585), powerIntervalFromScaled (161505306838112333/250000000000000000:ℚ) (5246722759890,5251898891709)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (5018295572775,5034720918434), powerIntervalFromScaled (9916753669/12848736000:ℚ) (5789542449011,5804557949849)⟩,⟨powerIntervalFromScaled (242938628609835161/500000000000000000:ℚ) (3445509961838,3451127188632), powerIntervalFromScaled (592882587024969033/1000000000000000000:ℚ) (4622304483246,4627760986825)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1070728000:ℚ) (3484442717239,3501896559146), powerIntervalFromScaled (8445475181/12848736000:ℚ) (4125545426479,4142893189847)⟩,⟨powerIntervalFromScaled (326021866609935161/500000000000000000:ℚ) (5319086716531,5324222739198), powerIntervalFromScaled (746267872578569033/1000000000000000000:ℚ) (6491849357738,6496138686285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4607268677612,4624221127760), powerIntervalFromScaled (3856355581/5139494400:ℚ) (5454960165494,5470651087197)⟩,⟨powerIntervalFromScaled (259633971742435161/500000000000000000:ℚ) (3800700618611,3806325930976), powerIntervalFromScaled (633985276541269033/1000000000000000000:ℚ) (5103065688947,5108316905790)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (292437245143,297373778641), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/12848736000:ℚ) (5789542449011,5804557949849), powerIntervalFromScaled (1761067601/2141456000:ℚ) (6618980467603,6631937592444)⟩,⟨powerIntervalFromScaled (430961697112033071/1000000000000000000:ℚ) (2886435453800,2891923889799), powerIntervalFromScaled (106943655590551027/200000000000000000:ℚ) (3968814109176,3974425244560)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/12848736000:ℚ) (4125545426479,4142893189847), powerIntervalFromScaled (4547563559/6424368000:ℚ) (4823819573551,4840515016394)⟩,⟨powerIntervalFromScaled (610103954717033071/1000000000000000000:ℚ) (4821866615269,4827246751261), powerIntervalFromScaled (140223596041191027/200000000000000000:ℚ) (5920498801018,5925245106484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/5139494400:ℚ) (5454960165494,5470651087197), powerIntervalFromScaled (2076499159/2569747200:ℚ) (6378246001211,6391854079639)⟩,⟨powerIntervalFromScaled (454970048392533071/1000000000000000000:ℚ) (3126925089557,3132487529670), powerIntervalFromScaled (113635301260891027/200000000000000000:ℚ) (4340807675690,4346349371010)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/2141456000:ℚ) (6618980467603,6631937592444), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (66825221485428823/250000000000000000:ℚ) (1426078541258,1430331179546), powerIntervalFromScaled (232895976619962769/500000000000000000:ℚ) (3237338881941,3242925686122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/6424368000:ℚ) (4823819573551,4840515016394), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (118162143420328823/250000000000000000:ℚ) (3307932312399,3313531663238), powerIntervalFromScaled (322654021322562769/500000000000000000:ℚ) (5238174621230,5243355390716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/2569747200:ℚ) (6378246001211,6391854079639), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (66825221485428823/250000000000000000:ℚ) (1426078541258,1430331179546), powerIntervalFromScaled (244932699939562769/500000000000000000:ℚ) (3487339852848,3492960833833)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12823861463064,12839058952287)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171821498019264839/500000000000000000:ℚ) (2066361515135,2071348765439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (649651937/642436800:ℚ) (10237306067809,10238449463870)⟩,⟨powerIntervalFromScaled (103845053613/1000000000000:ℚ) (353181630899,354991500254), powerIntervalFromScaled (274837142477714839/500000000000000000:ℚ) (4133767975030,4139354613391)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (296642737/256974720:ℚ) (13518265377222,13537684889703)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171821498019264839/500000000000000000:ℚ) (2066361515135,2071348765439)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12823861463064,12839058952287), powerIntervalFromScaled (1066432811/803046000:ℚ) (18142847841012,18194385365599)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (157809076999137333/250000000000000000:ℚ) (5070435827811,5075703244200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/642436800:ℚ) (10237306067809,10238449463870), powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (91750596693964759/250000000000000000:ℚ) (2277027939233,2282184894094)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13518265377222,13537684889703), powerIntervalFromScaled (296642737/214145600:ℚ) (19824469958525,19889177800175)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (200178887863537333/250000000000000000:ℚ) (7203035110931,7206648905980)⟩⟩])

private theorem secondRLChecked : secondRL.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18142847841012,18194385365599), powerIntervalFromScaled (1041916289/755808000:ℚ) (19623877346884,19686977013585)⟩,⟨powerIntervalFromScaled (43717081560195631/125000000000000000:ℚ) (2120679456355,2125713479653), powerIntervalFromScaled (144945419620107311/250000000000000000:ℚ) (4472324328808,4477829588422)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15012959202552,15042035875713), powerIntervalFromScaled (649651937/513949440:ℚ) (16356738669045,16395109380896)⟩,⟨powerIntervalFromScaled (4593473579445631/125000000000000000:ℚ) (76209300657,76779627558), powerIntervalFromScaled (62648728802882311/250000000000000000:ℚ) (1296488193523,1300543796288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19824469958525,19889177800175), powerIntervalFromScaled (296642737/205579776:ℚ) (21598917974067,21678265377392)⟩,⟨powerIntervalFromScaled (64737358029108131/125000000000000000:ℚ) (3785917355839,3791543378267), powerIntervalFromScaled (194727628715282311/250000000000000000:ℚ) (6915362957576,6919263552700)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19623877346884,19686977013585), powerIntervalFromScaled (122414859/85658240:ℚ) (21165887270483,21241595219020)⟩,⟨powerIntervalFromScaled (207209330837710337/500000000000000000:ℚ) (2724379124329,2729800551024), powerIntervalFromScaled (330771993064025019/500000000000000000:ℚ) (5433885712609,5438955027662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/513949440:ℚ) (16356738669045,16395109380896), powerIntervalFromScaled (8445475181/6424368000:ℚ) (17760971915992,17809620460959)⟩,⟨powerIntervalFromScaled (43852396945760337/500000000000000000:ℚ) (275233383839,276749294832), powerIntervalFromScaled (159173255160975019/500000000000000000:ℚ) (1845805145688,1850579388772)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21598917974067,21678265377392), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23453194632204,23548588158440)⟩,⟨powerIntervalFromScaled (305961362196860337/500000000000000000:ℚ) (4843100988228,4848472246016), powerIntervalFromScaled (446121640035025019/500000000000000000:ℚ) (8450918200142,8453093031231)⟩⟩])

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182)⟩ ![
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21165887270483,21241595219020), powerIntervalFromScaled (37374109637/25697472000:ℚ) (21959828943813,22042241554640)⟩,⟨powerIntervalFromScaled (261637397642328021/500000000000000000:ℚ) (3844073065367,3849695788474), powerIntervalFromScaled (329112887278715257/500000000000000000:ℚ) (5393699338409,5398792430644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8445475181/6424368000:ℚ) (17760971915992,17809620460959), powerIntervalFromScaled (34431552661/25697472000:ℚ) (18485833287757,18539998477478)⟩,⟨powerIntervalFromScaled (91391629917778021/500000000000000000:ℚ) (813724833447,816851765127), powerIntervalFromScaled (154000733420615257/500000000000000000:ℚ) (1757949891715,1762628304101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23453194632204,23548588158440), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24410367185248,24514323006563)⟩,⟨powerIntervalFromScaled (376002765728378021/500000000000000000:ℚ) (6565664258000,6569888795191), powerIntervalFromScaled (452716959874865257/500000000000000000:ℚ) (8635994563717,8637930931012)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (21959828943813,22042241554640), powerIntervalFromScaled (19011880787/12848736000:ℚ) (22769097707346,22858486284250)⟩,⟨powerIntervalFromScaled (277442581431888767/500000000000000000:ℚ) (4191747080903,4197322698013), powerIntervalFromScaled (138898368516827513/200000000000000000:ℚ) (5838086873235,5842892324768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34431552661/25697472000:ℚ) (18485833287757,18539998477478), powerIntervalFromScaled (5846867433/4282912000:ℚ) (19225896567985,19285834808099)⟩,⟨powerIntervalFromScaled (103742798629088767/500000000000000000:ℚ) (981169691814,984658341597), powerIntervalFromScaled (67445338993807513/200000000000000000:ℚ) (2009661316504,2014597410614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24410367185248,24514323006563), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25387613713953,25500497452105)⟩,⟨powerIntervalFromScaled (399969493503638767/500000000000000000:ℚ) (7192725153840,7196349535022), powerIntervalFromScaled (191738591873927513/200000000000000000:ℚ) (9396270448267,9397165043428)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273)⟩ ![
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (22769097707346,22858486284250), powerIntervalFromScaled (12891137837/8565824000:ℚ) (23593719998302,23690359006084)⟩,⟨powerIntervalFromScaled (585577922365779063/1000000000000000000:ℚ) (4538483275994,4543967960996), powerIntervalFromScaled (729858274728616347/1000000000000000000:ℚ) (6282232852528,6286699133509)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5846867433/4282912000:ℚ) (19225896567985,19285834808099), powerIntervalFromScaled (7146171307/5139494400:ℚ) (19981190200352,20047161271546)⟩,⟨powerIntervalFromScaled (231257808429679063/1000000000000000000:ℚ) (1151556285637,1155367892926), powerIntervalFromScaled (365538501274816347/1000000000000000000:ℚ) (2263633145093,2268780227954)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25387613713953,25500497452105), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26384971777924,26507153567048)⟩,⟨powerIntervalFromScaled (847429523026479063/1000000000000000000:ℚ) (7831901274732,7834827915918), powerIntervalFromScaled (1011537730825016347/1000000000000000000:ℚ) (10170522510459,10170785824562)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (23593719998302,23690359006084), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24433721850419,24537888871639)⟩,⟨powerIntervalFromScaled (615344797930033111/1000000000000000000:ℚ) (4883135634835,4888489767436), powerIntervalFromScaled (95539418624622729/125000000000000000:ℚ) (6724935077739,6729015514397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7146171307/5139494400:ℚ) (19981190200352,20047161271546), powerIntervalFromScaled (4547563559/3212184000:ℚ) (20751742158312,20824009166325)⟩,⟨powerIntervalFromScaled (254091818135033111/1000000000000000000:ℚ) (1323283537912,1327381445931), powerIntervalFromScaled (49115922308197729/125000000000000000:ℚ) (2518417144698,2523731998474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26384971777924,26507153567048), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27402478315840,27534332735520)⟩,⟨powerIntervalFromScaled (894469975892233111/1000000000000000000:ℚ) (8482069901586,8484205024415), powerIntervalFromScaled (132994966923135229/125000000000000000:ℚ) (10956855840073,10958389005762)⟩⟩]))

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (49/64:ℚ) (5692119168337,5707341017231)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24433721850419,24537888871639), powerIntervalFromScaled (26431927611/17131648000:ℚ) (24859498140290,24967534224479)⟩,⟨powerIntervalFromScaled (672071045869777361/1000000000000000000:ℚ) (5562012244092,5567002734453), powerIntervalFromScaled (75449676419427577/100000000000000000:ℚ) (6597797648949,6601993584051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3212184000:ℚ) (20751742158312,20824009166325), powerIntervalFromScaled (73410668881/51394944000:ℚ) (21142748626501,21218263293383)⟩,⟨powerIntervalFromScaled (303873076659077361/1000000000000000000:ℚ) (1723277375785,1727916136821), powerIntervalFromScaled (37956967108467577/100000000000000000:ℚ) (2393062957088,2398300458653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27402478315840,27534332735520), powerIntervalFromScaled (33520629281/20557977600:ℚ) (27918798641340,28055631215081)⟩,⟨powerIntervalFromScaled (968946692411877361/1000000000000000000:ℚ) (9545001919309,9545681482187), powerIntervalFromScaled (106330646325447577/100000000000000000:ℚ) (10946941367416,10948457969921)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5692119168337,5707341017231), powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627)⟩ ![
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (24859498140290,24967534224479), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25289128906744,25401104599755)⟩,⟨powerIntervalFromScaled (686755521805382837/1000000000000000000:ℚ) (5742339995833,5747211930051), powerIntervalFromScaled (770525873481304847/1000000000000000000:ℚ) (6805756113153,6809761214480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73410668881/51394944000:ℚ) (21142748626501,21218263293383), powerIntervalFromScaled (12343386803/8565824000:ℚ) (21537579961213,21616409288457)⟩,⟨powerIntervalFromScaled (315080570426482837/1000000000000000000:ℚ) (1817920038876,1822664573632), powerIntervalFromScaled (392056342351504847/1000000000000000000:ℚ) (2510180230073,2515490299402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (27918798641340,28055631215081), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28440169666738,28582075677246)⟩,⟨powerIntervalFromScaled (992685571910382837/1000000000000000000:ℚ) (9892213391541,9892377287738), powerIntervalFromScaled (1088622981230404847/1000000000000000000:ℚ) (11333263478998,11335435539853)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627), powerIntervalFromScaled (51/64:ℚ) (6193459848544,6207538537893)⟩ ![
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25289128906744,25401104599755), powerIntervalFromScaled (80595086707/51394944000:ℚ) (25722617296114,25838603521919)⟩,⟨powerIntervalFromScaled (701204977294744283/1000000000000000000:ℚ) (5921583294989,5926328810389), powerIntervalFromScaled (196580422900028119/250000000000000000:ℚ) (7012713439852,7016518988476)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12343386803/8565824000:ℚ) (21537579961213,21616409288457), powerIntervalFromScaled (14941994551/10278988800:ℚ) (21936239533921,22018450925299)⟩,⟨powerIntervalFromScaled (326050082741644283/1000000000000000000:ℚ) (1912119105201,1916961425964), powerIntervalFromScaled (101076607984528119/250000000000000000:ℚ) (2626818146010,2632192174951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28440169666738,28582075677246), powerIntervalFromScaled (6822782951/4111595520:ℚ) (28966595844030,29113671111820)⟩,⟨powerIntervalFromScaled (1016309053294144283/1000000000000000000:ℚ) (10241310999461,10241684914433), powerIntervalFromScaled (278457112647553119/250000000000000000:ℚ) (11722144696608,11724996959506)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6193459848544,6207538537893), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (25722617296114,25838603521919), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26159966431805,26280034490025)⟩,⟨powerIntervalFromScaled (7154184969916721/10000000000000000:ℚ) (6099624498445,6104236235529), powerIntervalFromScaled (12529424614719401/15625000000000000:ℚ) (7218545880997,7222143707338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14941994551/10278988800:ℚ) (21936239533921,22018450925299), powerIntervalFromScaled (18839906173/12848736000:ℚ) (22338730689585,22424391948311)⟩,⟨powerIntervalFromScaled (3367807207723721/10000000000000000:ℚ) (2005739238236,2010671704020), powerIntervalFromScaled (1626245785822819/3906250000000000:ℚ) (2742840202250,2748269990645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (28966595844030,29113671111820), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29498081590202,29650422469800)⟩,⟨powerIntervalFromScaled (10398163517832721/10000000000000000:ℚ) (10592365699014,10593299094959), powerIntervalFromScaled (35591311666235677/31250000000000000:ℚ) (12113464368664,12117021076281)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493)⟩ ![
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26159966431805,26280034490025), powerIntervalFromScaled (4817317093/3023232000:ℚ) (26601179414642,26725400978114)⟩,⟨powerIntervalFromScaled (729395184776433883/1000000000000000000:ℚ) (6276349598110,6280820693071), powerIntervalFromScaled (408604651790163171/500000000000000000:ℚ) (7423133236500,7426515712864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18839906173/12848736000:ℚ) (22338730689585,22424391948311), powerIntervalFromScaled (25336425543/17131648000:ℚ) (22745056747087,22834236073028)⟩,⟨powerIntervalFromScaled (347271610554433883/1000000000000000000:ℚ) (2098651700191,2103667015192), powerIntervalFromScaled (214046406535863171/500000000000000000:ℚ) (2858115739247,2863593491345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29498081590202,29650422469800), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30034631287809,30192334664014)⟩,⟨powerIntervalFromScaled (1063206700616133883/1000000000000000000:ℚ) (10945427560301,10946941635041), powerIntervalFromScaled (581951336085163171/500000000000000000:ℚ) (12507104859849,12511389756403)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493), powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396)⟩ ![
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (26601179414642,26725400978114), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27046259323217,27174706435590)⟩,⟨powerIntervalFromScaled (185783540752971119/250000000000000000:ℚ) (6451648058852,6455972135945), powerIntervalFromScaled (33291963056176467/40000000000000000:ℚ) (7626358702489,7629518735488)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25336425543/17131648000:ℚ) (22745056747087,22834236073028), powerIntervalFromScaled (38329464283/25697472000:ℚ) (23155220999658,23247986986585)⟩,⟨powerIntervalFromScaled (89380474064096119/250000000000000000:ℚ) (2190733850972,2195825061963), powerIntervalFromScaled (17585085260156467/40000000000000000:ℚ) (2972519544913,2978037865064)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30034631287809,30192334664014), powerIntervalFromScaled (17501921483/10278988800:ℚ) (30576249285530,30739412569739)⟩,⟨powerIntervalFromScaled (271619837582146119/250000000000000000:ℚ) (11300385685470,11302501167614), powerIntervalFromScaled (47550787592772467/40000000000000000:ℚ) (12902951396908,12907987730807)⟩⟩])

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396), powerIntervalFromScaled (109/128:ℚ) (7124540747791,7135997831845)⟩ ![
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27046259323217,27174706435590), powerIntervalFromScaled (165737736973/102789888000:ℚ) (27270250330718,27400837349141)⟩,⟨powerIntervalFromScaled (154443318564474239/200000000000000000:ℚ) (6827812268979,6831796555849), powerIntervalFromScaled (25763744389338869/31250000000000000:ℚ) (7520291159796,7523568336521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38329464283/25697472000:ℚ) (23155220999658,23247986986585), powerIntervalFromScaled (51322503023/34263296000:ℚ) (23361743471317,23456328633756)⟩,⟨powerIntervalFromScaled (76622552093294239/200000000000000000:ℚ) (2426111301779,2431370150560), powerIntervalFromScaled (1679644331720093/3906250000000000:ℚ) (2876823040048,2882307897516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (30576249285530,30739412569739), powerIntervalFromScaled (23434776223/13705318400:ℚ) (30848960246769,31014890177823)⟩,⟨powerIntervalFromScaled (225043117810734239/200000000000000000:ℚ) (11899208702953,11902377269651), powerIntervalFromScaled (37057659478970119/31250000000000000:ℚ) (12856190764833,12861137351157)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7124540747791,7135997831845), powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764)⟩ ![
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (27270250330718,27400837349141), powerIntervalFromScaled (5546246297/3426329600:ℚ) (27495209214218,27627954287587)⟩,⟨powerIntervalFromScaled (194758418147350871/250000000000000000:ℚ) (6916977122219,6920876158365), powerIntervalFromScaled (831678093171056721/1000000000000000000:ℚ) (7617960566126,7621129956780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51322503023/34263296000:ℚ) (23361743471317,23456328633756), powerIntervalFromScaled (4547563559/3023232000:ℚ) (23569226715292,23665648348176)⟩,⟨powerIntervalFromScaled (97045746662325871/250000000000000000:ℚ) (2473657633904,2478945988935), powerIntervalFromScaled (435447499229956721/1000000000000000000:ℚ) (2930896402046,2936400755692)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (30848960246769,31014890177823), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31122939898720,31291661025305)⟩,⟨powerIntervalFromScaled (284226166048625871/250000000000000000:ℚ) (12081853065393,12085352138603), powerIntervalFromScaled (1198048766942856721/1000000000000000000:ℚ) (13051673501326,13056997001009)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764), powerIntervalFromScaled (111/128:ℚ) (7403182393152,7413739452822)⟩ ![
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (27495209214218,27627954287587), powerIntervalFromScaled (167037040847/102789888000:ℚ) (27721136352434,27856057675339)⟩,⟨powerIntervalFromScaled (392895468533257941/500000000000000000:ℚ) (7005727060904,7009539499654), powerIntervalFromScaled (3355426525581571/4000000000000000:ℚ) (7715224568410,7718284719918)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4547563559/3023232000:ℚ) (23569226715292,23665648348176), powerIntervalFromScaled (155266812943/102789888000:ℚ) (23777671136205,23875946582951)⟩,⟨powerIntervalFromScaled (196596343586957941/500000000000000000:ℚ) (2520927753726,2526244057598), powerIntervalFromScaled (1763382088626371/4000000000000000:ℚ) (2984688562836,2990210797308)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31122939898720,31291661025305), powerIntervalFromScaled (70897614143/41115955200:ℚ) (31398188775685,31569725711301)⟩,⟨powerIntervalFromScaled (574282002758357941/500000000000000000:ℚ) (12264921596410,12268756193922), powerIntervalFromScaled (4840893739966371/4000000000000000:ℚ) (13247634422295,13253340265659)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7403182393152,7413739452822), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (167037040847/102789888000:ℚ) (27721136352434,27856057675339), powerIntervalFromScaled (10480418299/6424368000:ℚ) (27948032122757,28085147935333)⟩,⟨powerIntervalFromScaled (792488282336208391/1000000000000000000:ℚ) (7094049367448,7097773921212), powerIntervalFromScaled (26436728694998191/31250000000000000:ℚ) (7812069843813,7815019365957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155266812943/102789888000:ℚ) (23777671136205,23875946582951), powerIntervalFromScaled (649651937/428291200:ℚ) (23987077137153,24087223789497)⟩,⟨powerIntervalFromScaled (398141760713308391/1000000000000000000:ℚ) (2567908295116,2573251033044), powerIntervalFromScaled (13943215739260691/31250000000000000:ℚ) (3038185722627,3043724269280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (31398188775685,31569725711301), powerIntervalFromScaled (296642737/171316480:ℚ) (31674707409947,31849084832688)⟩,⟨powerIntervalFromScaled (1160193524661308391/1000000000000000000:ℚ) (12448401374002,12452576455415), powerIntervalFromScaled (19099515749616283/15625000000000000:ℚ) (13444060210704,13450153767762)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (113/128:ℚ) (7687453110036,7697040913564)⟩ ![
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (27948032122757,28085147935333), powerIntervalFromScaled (56112114907/34263296000:ℚ) (28175896901255,28315225489044)⟩,⟨powerIntervalFromScaled (199781401373500321/250000000000000000:ℚ) (7181931508948,7185566948723), powerIntervalFromScaled (853034037949216861/1000000000000000000:ℚ) (7908483253287,7911320818214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/428291200:ℚ) (23987077137153,24087223789497), powerIntervalFromScaled (156566116817/102789888000:ℚ) (24197445119714,24299480417551)⟩,⟨powerIntervalFromScaled (100757526733400321/250000000000000000:ℚ) (2614586178909,2619953878381), powerIntervalFromScaled (451459530799916861/1000000000000000000:ℚ) (3091374356917,3096927693438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (31674707409947,31849084832688), powerIntervalFromScaled (71490899617/41115955200:ℚ) (31952496331789,32129738984127)⟩,⟨powerIntervalFromScaled (292948283553250321/250000000000000000:ℚ) (12632279626619,12636800093536), powerIntervalFromScaled (1234485387457516861/1000000000000000000:ℚ) (13640937698905,13647424279545)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7687453110036,7697040913564), powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637)⟩ ![
    ⟨⟨powerIntervalFromScaled (56112114907/34263296000:ℚ) (28175896901255,28315225489044), powerIntervalFromScaled (84492998329/51394944000:ℚ) (28404731062690,28546290756496)⟩,⟨powerIntervalFromScaled (805702804628211147/1000000000000000000:ℚ) (7269361133736,7272906288600), powerIntervalFromScaled (215008168970987579/250000000000000000:ℚ) (8004451838249,8007176179970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156566116817/102789888000:ℚ) (24197445119714,24299480417551), powerIntervalFromScaled (78607884377/51394944000:ℚ) (24408775483967,24512716915185)⟩,⟨powerIntervalFromScaled (407857626474111147/1000000000000000000:ℚ) (2660948604529,2666339834944), powerIntervalFromScaled (114168822938212579/250000000000000000:ℚ) (3144241208894,3149807858916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (31952496331789,32129738984127), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32231556069508,32411688758079)⟩,⟨powerIntervalFromScaled (1183362747681611147/1000000000000000000:ℚ) (12816543729635,12821414425853), powerIntervalFromScaled (311643119010562579/250000000000000000:ℚ) (13838253865220,13845138719379)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637), powerIntervalFromScaled (115/128:ℚ) (7977363967232,7985912151966)⟩ ![
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (28404731062690,28546290756496), powerIntervalFromScaled (33927129719/20557977600:ℚ) (28634534980523,28778344156274)⟩,⟨powerIntervalFromScaled (406109889401973073/500000000000000000:ℚ) (7356326068109,7359779824715), powerIntervalFromScaled (433485559250379091/500000000000000000:ℚ) (8099962817361,8102572731252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78607884377/51394944000:ℚ) (24408775483967,24512716915185), powerIntervalFromScaled (52621806897/34263296000:ℚ) (24621068628497,24726933728819)⟩,⟨powerIntervalFromScaled (206312110465823073/500000000000000000:ℚ) (2706983042120,2712396414412), powerIntervalFromScaled (230915037877629091/500000000000000000:ℚ) (3196773282240,3202351814943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32231556069508,32411688758079), powerIntervalFromScaled (24028061697/13705318400:ℚ) (32511887149434,32694934744817)⟩,⟨powerIntervalFromScaled (597451139742873073/500000000000000000:ℚ) (13001181201970,13006406913671), powerIntervalFromScaled (629315088677529091/500000000000000000:ℚ) (14035995830618,14043284148468)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7977363967232,7985912151966), powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289)⟩ ![
    ⟨⟨powerIntervalFromScaled (33927129719/20557977600:ℚ) (28634534980523,28778344156274), powerIntervalFromScaled (14190441711/8565824000:ℚ) (28865309026927,29011386105533)⟩,⟨powerIntervalFromScaled (818676428044209759/1000000000000000000:ℚ) (7442814313135,7446175615206), powerIntervalFromScaled (27307789166641081/31250000000000000:ℚ) (8195003583444,8197497925746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52621806897/34263296000:ℚ) (24621068628497,24726933728819), powerIntervalFromScaled (39628768157/25697472000:ℚ) (24834324950410,24942131303238)⟩,⟨powerIntervalFromScaled (417329792841609759/1000000000000000000:ℚ) (2752677225070,2758111391319), powerIntervalFromScaled (7295683954734603/15625000000000000:ℚ) (3248957834311,3254546864014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (32511887149434,32694934744817), powerIntervalFromScaled (18095206957/10278988800:ℚ) (32793490095941,32979477532452)⟩,⟨powerIntervalFromScaled (1206411644935309759/1000000000000000000:ℚ) (13186179702809,13191765158761), powerIntervalFromScaled (9927018718940739/7812500000000000:ℚ) (14234150855544,14241847767670)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289), powerIntervalFromScaled (117/128:ℚ) (8272925860508,8280362948847)⟩ ![
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (28865309026927,29011386105533), powerIntervalFromScaled (170934952469/102789888000:ℚ) (29097053572793,29245417020007)⟩,⟨powerIntervalFromScaled (825072653314172657/1000000000000000000:ℚ) (7528814041622,7532081889443), powerIntervalFromScaled (880666968968953687/1000000000000000000:ℚ) (8289561700494,8291939387808)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39628768157/25697472000:ℚ) (24834324950410,24942131303238), powerIntervalFromScaled (31832944913/20557977600:ℚ) (25048544845345,25158310081595)⟩,⟨powerIntervalFromScaled (421974245662472657/1000000000000000000:ℚ) (2798019142966,2803472795996), powerIntervalFromScaled (471956275127753687/1000000000000000000:ℚ) (3300782369663,3306380555406)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (32793490095941,32979477532452), powerIntervalFromScaled (14535494113/8223191040:ℚ) (33076365431466,33265317706940)⟩,⟨powerIntervalFromScaled (1217890760215572657/1000000000000000000:ℚ) (13371527028465,13377476900210), powerIntervalFromScaled (1282657037662253687/1000000000000000000:ℚ) (14432706336822,14440816914411)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8272925860508,8280362948847), powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546)⟩ ![
    ⟨⟨powerIntervalFromScaled (170934952469/102789888000:ℚ) (29097053572793,29245417020007), powerIntervalFromScaled (85792302203/51394944000:ℚ) (29329768987741,29480437314023)⟩,⟨powerIntervalFromScaled (415704178251752063/500000000000000000:ℚ) (7614313595166,7617487045069), powerIntervalFromScaled (221856038759668337/250000000000000000:ℚ) (8383624900825,8385884909607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31832944913/20557977600:ℚ) (25048544845345,25158310081595), powerIntervalFromScaled (26635729417/17131648000:ℚ) (25263728707483,25375470505434)⟩,⟨powerIntervalFromScaled (213278741879352063/500000000000000000:ℚ) (2842997034910,2848468907879), powerIntervalFromScaled (119231868544943337/250000000000000000:ℚ) (3352234633924,3357840679039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (33076365431466,33265317706940), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33360513676523,33552455852107)⟩,⟨powerIntervalFromScaled (614669771185402063/500000000000000000:ℚ) (13557211109328,13563530011385), powerIntervalFromScaled (323656502211768337/250000000000000000:ℚ) (14631649804711,14640179059734)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546), powerIntervalFromScaled (119/128:ℚ) (8574149518257,8580402933102)⟩ ![
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (29329768987741,29480437314023), powerIntervalFromScaled (57411418781/34263296000:ℚ) (29563455640128,29716447400506)⟩,⟨powerIntervalFromScaled (418841720205560281/500000000000000000:ℚ) (7699301481329,7702379645186), powerIntervalFromScaled (894120702190126159/1000000000000000000:ℚ) (8477181082293,8479322448345)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26635729417/17131648000:ℚ) (25263728707483,25375470505434), powerIntervalFromScaled (160464028439/102789888000:ℚ) (25479876929560,25593613014696)⟩,⟨powerIntervalFromScaled (215539706192660281/500000000000000000:ℚ) (2887599383188,2893088249171), powerIntervalFromScaled (481837263609126159/1000000000000000000:ℚ) (3403302607961,3408915259636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33360513676523,33552455852107), powerIntervalFromScaled (73270756039/41115955200:ℚ) (33645935349715,33840892549662)⟩,⟨powerIntervalFromScaled (620378954644660281/500000000000000000:ℚ) (13743220006949,13749912497007), powerIntervalFromScaled (1306565217105726159/1000000000000000000:ℚ) (14830968920024,14839921805422)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8574149518257,8580402933102), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (57411418781/34263296000:ℚ) (29563455640128,29716447400506), powerIntervalFromScaled (4322097707/2569747200:ℚ) (29798113897059,29953447690995)⟩,⟨powerIntervalFromScaled (843897808728844583/1000000000000000000:ℚ) (7783766370908,7786748415616), powerIntervalFromScaled (900756502075176367/1000000000000000000:ℚ) (8570218305647,8572240123609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (160464028439/102789888000:ℚ) (25479876929560,25593613014696), powerIntervalFromScaled (20139210047/12848736000:ℚ) (25696989902878,25812738047733)⟩,⟨powerIntervalFromScaled (435539937672044583/1000000000000000000:ℚ) (2931814907275,2937319578830), powerIntervalFromScaled (486685537748976367/1000000000000000000:ℚ) (3453974502346,3459592551184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (33645935349715,33840892549662), powerIntervalFromScaled (9195924847/5139494400:ℚ) (33932630967752,34130628379210)⟩,⟨powerIntervalFromScaled (1252145779687544583/1000000000000000000:ℚ) (13929541911192,13936612490310), powerIntervalFromScaled (1318474570896676367/1000000000000000000:ℚ) (15030651471371,15040032881242)⟩⟩]))

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (121/128:ℚ) (8881045506860,8886041586599)⟩ ![
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (29798113897059,29953447690995), powerIntervalFromScaled (173533560217/102789888000:ℚ) (30033744124395,30191438595649)⟩,⟨powerIntervalFromScaled (850051366026717369/1000000000000000000:ℚ) (7867697095319,7870582242282), powerIntervalFromScaled (90733144733075469/100000000000000000:ℚ) (8662724791944,8664626214787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20139210047/12848736000:ℚ) (25696989902878,25812738047733), powerIntervalFromScaled (53921110771/34263296000:ℚ) (25915068017316,26032846041322)⟩,⟨powerIntervalFromScaled (439938966608617369/1000000000000000000:ℚ) (2975632558138,2981151886869), powerIntervalFromScaled (49147219189805469/100000000000000000:ℚ) (3504238752090,3509861031653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (33932630967752,34130628379210), powerIntervalFromScaled (24621347171/13705318400:ℚ) (34220601045467,34421663918276)⟩,⟨powerIntervalFromScaled (1263503073096017369/1000000000000000000:ℚ) (14116165137519,14123618250323), powerIntervalFromScaled (133035397959345469/100000000000000000:ℚ) (15230685372482,15240500142269)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8881045506860,8886041586599), powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346)⟩ ![
    ⟨⟨powerIntervalFromScaled (173533560217/102789888000:ℚ) (30033744124395,30191438595649), powerIntervalFromScaled (29030535359/17131648000:ℚ) (30270346686762,30430420523255)⟩,⟨powerIntervalFromScaled (428072008868779963/500000000000000000:ℚ) (7951082644051,7953870168668), powerIntervalFromScaled (45692271578120233/50000000000000000:ℚ) (8754688920080,8756469158587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53921110771/34263296000:ℚ) (25915068017316,26032846041322), powerIntervalFromScaled (649651937/411159552:ℚ) (26134111661340,26253937430674)⟩,⟨powerIntervalFromScaled (222138203514829963/500000000000000000:ℚ) (3019041512831,3024574388943), powerIntervalFromScaled (24809856115215233/50000000000000000:ℚ) (3554084011633,3559709397988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (34220601045467,34421663918276), powerIntervalFromScaled (1483213685/822319104:ℚ) (34509846095825,34713999742312)⟩,⟨powerIntervalFromScaled (637414854922379963/500000000000000000:ℚ) (14303078124343,14310918159227), powerIntervalFromScaled (67110167673405233/50000000000000000:ℚ) (15431058659626,15441311566303)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346), powerIntervalFromScaled (123/128:ℚ) (9193624235800,9197288248839)⟩ ![
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (30270346686762,30430420523255), powerIntervalFromScaled (10284286123/6046464000:ℚ) (30507921947557,30670393881244)⟩,⟨powerIntervalFromScaled (862175670142874809/1000000000000000000:ℚ) (8033912162237,8036601393383), powerIntervalFromScaled (92029834932817789/100000000000000000:ℚ) (8846099224396,8847757546654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/411159552:ℚ) (26134111661340,26253937430674), powerIntervalFromScaled (163062636187/102789888000:ℚ) (26354121222015,26476012649447)⟩,⟨powerIntervalFromScaled (448552167600674809/1000000000000000000:ℚ) (3062031169363,3067576521207), powerIntervalFromScaled (50086022614847789/100000000000000000:ℚ) (3603499150075,3609126561326)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (34509846095825,34713999742312), powerIntervalFromScaled (74457326987/41115955200:ℚ) (34800366629942,35007636424719)⟩,⟨powerIntervalFromScaled (1286125611049174809/1000000000000000000:ℚ) (14490269430480,14498500719804), powerIntervalFromScaled (135402260367567789/100000000000000000:ℚ) (15631759489109,15642455251374)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9193624235800,9197288248839), powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001)⟩ ![
    ⟨⟨powerIntervalFromScaled (10284286123/6046464000:ℚ) (30507921947557,30670393881244), powerIntervalFromScaled (43870629007/25697472000:ℚ) (30746470268962,30911359075695)⟩,⟨powerIntervalFromScaled (868146230357771231/1000000000000000000:ℚ) (8116174948285,8118765267791), powerIntervalFromScaled (4633450480612849/5000000000000000:ℚ) (8936944392370,8938480123254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (163062636187/102789888000:ℚ) (26354121222015,26476012649447), powerIntervalFromScaled (13642690677/8565824000:ℚ) (26575097085016,26699072129759)⟩,⟨powerIntervalFromScaled (452766157803571231/1000000000000000000:ℚ) (3104591141812,3110147935426), powerIntervalFromScaled (2527307007644849/5000000000000000:ℚ) (3652473246642,3658101642460)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (34800366629942,35007636424719), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35092163157096,35302574536860)⟩,⟨powerIntervalFromScaled (1297390698596271231/1000000000000000000:ℚ) (14677727732676,14686354552968), powerIntervalFromScaled (6829058211195349/5000000000000000:ℚ) (15832776134872,15843919413333)⟩⟩]))

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001), powerIntervalFromScaled (125/128:ℚ) (9511895962526,9514152121397)⟩ ![
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (30746470268962,30911359075695), powerIntervalFromScaled (11742144531/6852659200:ℚ) (30985992011950,31153316511344)⟩,⟨powerIntervalFromScaled (874055606318381707/1000000000000000000:ℚ) (8197860451619,8200351293754), powerIntervalFromScaled (933020568360278729/1000000000000000000:ℚ) (9027213262382,9028625783037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13642690677/8565824000:ℚ) (26575097085016,26699072129759), powerIntervalFromScaled (164361940061/102789888000:ℚ) (26797039634634,26923116302197)⟩,⟨powerIntervalFromScaled (456918287923781707/1000000000000000000:ℚ) (3146711255694,3152278494332), powerIntervalFromScaled (510000547445578729/1000000000000000000:ℚ) (3700995586347,3706623967492)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35092163157096,35302574536860), powerIntervalFromScaled (75050612461/41115955200:ℚ) (35385236184743,35598814648074)⟩,⟨powerIntervalFromScaled (1308624895131781707/1000000000000000000:ℚ) (14865441823240,14874468395394), powerIntervalFromScaled (1377570382033278729/1000000000000000000:ℚ) (16034096986136,16045692383503)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9511895962526,9514152121397), powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368)⟩ ![
    ⟨⟨powerIntervalFromScaled (11742144531/6852659200:ℚ) (30985992011950,31153316511344), powerIntervalFromScaled (88390909951/51394944000:ℚ) (31226487536291,31396266591601)⟩,⟨powerIntervalFromScaled (27496990836479719/31250000000000000:ℚ) (8278958270476,8281349121426), powerIntervalFromScaled (469644831681002753/500000000000000000:ℚ) (9116894821571,9118183568898)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164361940061/102789888000:ℚ) (26797039634634,26923116302197), powerIntervalFromScaled (82505795999/51394944000:ℚ) (27019949253795,27148145595832)⟩,⟨powerIntervalFromScaled (14406514657367219/31250000000000000:ℚ) (3188381543529,3193958267193), powerIntervalFromScaled (257238781892552753/500000000000000000:ℚ) (3749055655872,3754683063711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (35385236184743,35598814648074), powerIntervalFromScaled (37673627599/20557977600:ℚ) (35679586218530,35896357325696)⟩,⟨powerIntervalFromScaled (10311157219114461/7812500000000000:ℚ) (15053400607719,15062831097197), powerIntervalFromScaled (694649368385752753/500000000000000000:ℚ) (16235710545156,16247762606431)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368), powerIntervalFromScaled (127/128:ℚ) (9835870797092,9836642272150)⟩ ![
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (31226487536291,31396266591601), powerIntervalFromScaled (177431471839/102789888000:ℚ) (31467957200563,31640209718548)⟩,⟨powerIntervalFromScaled (17713808824820333/20000000000000000:ℚ) (8359458149794,8361748547137), powerIntervalFromScaled (189099455867805927/200000000000000000:ℚ) (9205978203749,9207142669885)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82505795999/51394944000:ℚ) (27019949253795,27148145595832), powerIntervalFromScaled (649651937/403097600:ℚ) (27243826324061,27374160438226)⟩,⟨powerIntervalFromScaled (9300732259828333/20000000000000000:ℚ) (3229592240656,3235177525612), powerIntervalFromScaled (103778470261365927/200000000000000000:ℚ) (3796643139632,3802268655651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (35679586218530,35896357325696), powerIntervalFromScaled (296642737/161239040:ℚ) (35975213762308,36195203135066)⟩,⟨powerIntervalFromScaled (26620006189298333/20000000000000000:ℚ) (15241593102682,15251431619717), powerIntervalFromScaled (280199324198165927/200000000000000000:ℚ) (16437605425033,16450118637700)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9835870797092,9836642272150), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (177431471839/102789888000:ℚ) (31467957200563,31640209718548), powerIntervalFromScaled (927505853/535364000:ℚ) (31710401362163,31885146292959)⟩,⟨powerIntervalFromScaled (445707860028037231/500000000000000000:ℚ) (8439349979156,8441539511344), powerIntervalFromScaled (237910828844658063/250000000000000000:ℚ) (9294452687394,9295492419189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/403097600:ℚ) (27243826324061,27374160438226), powerIntervalFromScaled (649651937/401523000:ℚ) (27468671225647,27601161255446)⟩,⟨powerIntervalFromScaled (234501316202937231/500000000000000000:ℚ) (3270333781208,3275926739504), powerIntervalFromScaled (130811202906833063/250000000000000000:ℚ) (3843747916012,3849370661323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (35975213762308,36195203135066), powerIntervalFromScaled (296642737/160609200:ℚ) (36272119318146,36495352639548)⟩,⟨powerIntervalFromScaled (671070688115287231/500000000000000000:ℚ) (15430008433545,15440259033341), powerIntervalFromScaled (353165987509383063/250000000000000000:ℚ) (16639770347575,16652749141793)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB0T3Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB0T3Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB0T3Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB0T3Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB0T3Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB0T3Pack4Fast.wy smallRowParametersB0T3Pack4Fast.wz smallRowParametersB0T3Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB0T4Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(31/10:ℚ), (311/100:ℚ)⟩ : RatInterval),⟨![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)]⟩,(6135521273129/8000000000000:ℚ),(4403921273129/8000000000000:ℚ),(78979/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (12240313/401523000:ℚ) (6330138645,6554995553)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (55838343008077577/100000000000000000:ℚ) (4230816597685,4236384095703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (103309616914,105572889041), powerIntervalFromScaled (747574441/6424368000:ℚ) (106878097120,109201969874)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (52368063065047577/100000000000000000:ℚ) (3848474905694,3854097324061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (453646633003,460345559956)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (51312334174637577/100000000000000000:ℚ) (3734497199411,3740125002087)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (6330138645,6554995553), powerIntervalFromScaled (232871063/803046000:ℚ) (733857042165,742998120388)⟩,⟨powerIntervalFromScaled (437052986061033111/1000000000000000000:ℚ) (2946862347758,2952372164903), powerIntervalFromScaled (216457740814357311/250000000000000000:ℚ) (8084242954804,8086871820799)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/6424368000:ℚ) (106878097120,109201969874), powerIntervalFromScaled (371798021/1070728000:ℚ) (1073309314924,1084722426785)⟩,⟨powerIntervalFromScaled (402880555421333111/1000000000000000000:ℚ) (2613154121905,2618521074639), powerIntervalFromScaled (213944041852482311/250000000000000000:ℚ) (7946040113320,7948833579479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (453646633003,460345559956), powerIntervalFromScaled (296642737/642436800:ℚ) (1958353022931,1973544619024)⟩,⟨powerIntervalFromScaled (313998336197433111/1000000000000000000:ℚ) (1808710003651,1813444582864), powerIntervalFromScaled (205274828455407311/250000000000000000:ℚ) (7475353447578,7478679567523)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB0T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (733857042165,742998120388), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1123620432172,1135322019253)⟩,⟨powerIntervalFromScaled (187778701129485241/250000000000000000:ℚ) (6554187423969,6558422118587), powerIntervalFromScaled (857219359952369547/1000000000000000000:ℚ) (7965829463581,7968599584222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/1070728000:ℚ) (1073309314924,1084722426785), powerIntervalFromScaled (10406366189/25697472000:ℚ) (1484678305752,1498160269495)⟩,⟨powerIntervalFromScaled (178707744873435241/250000000000000000:ℚ) (6092231489995,6096848941719), powerIntervalFromScaled (823274132676469547/1000000000000000000:ℚ) (7504600035069,7507894348263)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1958353022931,1973544619024), powerIntervalFromScaled (889928211/1713164800:ℚ) (2510861774847,2527360809133)⟩,⟨powerIntervalFromScaled (152977731382485241/250000000000000000:ℚ) (4842963137985,4848334453868), powerIntervalFromScaled (734769761875769547/1000000000000000000:ℚ) (6344739380147,6349153996922)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1123620432172,1135322019253), powerIntervalFromScaled (497627963/1284873600:ℚ) (1351367972926,1364247536853)⟩,⟨powerIntervalFromScaled (15850885971696403/20000000000000000:ℚ) (7094789594727,7098513404803), powerIntervalFromScaled (105846517307895701/125000000000000000:ℚ) (7822934313694,7825871310222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10406366189/25697472000:ℚ) (1484678305752,1498160269495), powerIntervalFromScaled (437175413/1007744000:ℚ) (1716779906805,1731177370942)⟩,⟨powerIntervalFromScaled (15117026303518403/20000000000000000:ℚ) (6615290673575,6619470937488), powerIntervalFromScaled (101333293888145701/125000000000000000:ℚ) (7335566277141,7339041995204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2510861774847,2527360809133), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2814283972247,2831245623582)⟩,⟨powerIntervalFromScaled (12916889798238403/20000000000000000:ℚ) (5244603989002,5249781272314), powerIntervalFromScaled (88506000524458201/125000000000000000:ℚ) (6007087944002,6011770217833)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1351367972926,1364247536853), powerIntervalFromScaled (674132563/1606092000:ℚ) (1601315881959,1615277940939)⟩,⟨powerIntervalFromScaled (398040600212998771/500000000000000000:ℚ) (7141578430333,7145254993969), powerIntervalFromScaled (425095335257049861/500000000000000000:ℚ) (7869600481500,7872483415100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (437175413/1007744000:ℚ) (1716779906805,1731177370942), powerIntervalFromScaled (5944789937/12848736000:ℚ) (1966674951232,1981891272991)⟩,⟨powerIntervalFromScaled (379709933610398771/500000000000000000:ℚ) (6661447347876,6665585923482), powerIntervalFromScaled (406824738563099861/500000000000000000:ℚ) (7375449073042,7378882520549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2814283972247,2831245623582), powerIntervalFromScaled (296642737/513949440:ℚ) (3135964301106,3153246896326)⟩,⟨powerIntervalFromScaled (321142152443648771/500000000000000000:ℚ) (5201982484169,5207182652582), powerIntervalFromScaled (351949535290999861/500000000000000000:ℚ) (5955199193144,5959920068814)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB0T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1601315881959,1615277940939), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1873661636139,1888591913719)⟩,⟨powerIntervalFromScaled (795065072806932831/1000000000000000000:ℚ) (7128126163843,7131816359399), powerIntervalFromScaled (849073829817981887/1000000000000000000:ℚ) (7854344712894,7857245366972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5944789937/12848736000:ℚ) (1966674951232,1981891272991), powerIntervalFromScaled (25262373433/51394944000:ℚ) (2234490022858,2250416390706)⟩,⟨powerIntervalFromScaled (758882625108232831/1000000000000000000:ℚ) (6654491886783,6658636775845), powerIntervalFromScaled (812537922890681887/1000000000000000000:ℚ) (7360580035562,7364029280909)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3135964301106,3153246896326), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3476006110264,3493457828303)⟩,⟨powerIntervalFromScaled (634578481348532831/1000000000000000000:ℚ) (5110115797000,5115363471765), powerIntervalFromScaled (695608987903281887/1000000000000000000:ℚ) (5851955125332,5856750747481)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1873661636139,1888591913719), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2168589544018,2184356092932)⟩,⟨powerIntervalFromScaled (789497802802682227/1000000000000000000:ℚ) (7054567838629,7058331887262), powerIntervalFromScaled (421711974201030749/500000000000000000:ℚ) (7777315258497,7780304693987)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25262373433/51394944000:ℚ) (2234490022858,2250416390706), powerIntervalFromScaled (4457597853/8565824000:ℚ) (2520344855457,2536860879923)⟩,⟨powerIntervalFromScaled (754247324103582227/1000000000000000000:ℚ) (6594577943992,6598776755765), powerIntervalFromScaled (403670554865080749/500000000000000000:ℚ) (7291191885221,7294714245065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3476006110264,3493457828303), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3834508244230,3851967513756)⟩,⟨powerIntervalFromScaled (622736660720282227/1000000000000000000:ℚ) (4969974538211,4975289806177), powerIntervalFromScaled (341594750494780749/500000000000000000:ℚ) (5698378216041,5703279860907)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308)⟩ ![
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2168589544018,2184356092932), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2486272482784,2502726668407)⟩,⟨powerIntervalFromScaled (779383772965767579/1000000000000000000:ℚ) (6921566370458,6925460971115), powerIntervalFromScaled (83324654483069719/100000000000000000:ℚ) (7639177952972,7642323674845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4457597853/8565824000:ℚ) (2520344855457,2536860879923), powerIntervalFromScaled (28228800803/51394944000:ℚ) (2824353075463,2841327319291)⟩,⟨powerIntervalFromScaled (745523707877367579/1000000000000000000:ℚ) (6482295428707,6486593049861), powerIntervalFromScaled (79807101368679719/100000000000000000:ℚ) (7167944769257,7171594502242)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3834508244230,3851967513756), powerIntervalFromScaled (6822782951/10278988800:ℚ) (4211565440842,4228861304626)⟩,⟨powerIntervalFromScaled (606770309343867579/1000000000000000000:ℚ) (4783024109529,4788420115544), powerIntervalFromScaled (66665467480949719/100000000000000000:ℚ) (5495968416887,5501000107856)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (687994934490,696777816308), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2486272482784,2502726668407), powerIntervalFromScaled (882523/1606092:ℚ) (2826873307364,2843850676334)⟩,⟨powerIntervalFromScaled (191182498699840787/250000000000000000:ℚ) (6730321386875,6734396848765), powerIntervalFromScaled (204637630789562333/250000000000000000:ℚ) (7441124673929,7444487796956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28228800803/51394944000:ℚ) (2824353075463,2841327319291), powerIntervalFromScaled (3714001811/6424368000:ℚ) (3146622828131,3163913284954)⟩,⟨powerIntervalFromScaled (183180933484340787/250000000000000000:ℚ) (6318676146364,6323112420345), powerIntervalFromScaled (196185615972587333/250000000000000000:ℚ) (6991932499499,6995758511498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/10278988800:ℚ) (4211565440842,4228861304626), powerIntervalFromScaled (296642737/428291200:ℚ) (4607268677612,4624221127760)⟩,⟨powerIntervalFromScaled (146673237414190787/250000000000000000:ℚ) (4551246215969,4556726761585), powerIntervalFromScaled (161505306838112333/250000000000000000:ℚ) (5246722759890,5251898891709)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB0T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB0T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2826873307364,2843850676334), powerIntervalFromScaled (1090913437/1606092000:ℚ) (4421421618243,4438556286393)⟩,⟨powerIntervalFromScaled (311238711782635161/500000000000000000:ℚ) (4966920697888,4972237372171), powerIntervalFromScaled (166197038423491027/200000000000000000:ℚ) (7608593342061,7611773153500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/6424368000:ℚ) (3146622828131,3163913284954), powerIntervalFromScaled (2970405769/4282912000:ℚ) (4620316071327,4637254378480)⟩,⟨powerIntervalFromScaled (301303807178285161/500000000000000000:ℚ) (4734664318694,4740079409095), powerIntervalFromScaled (159802048008151027/200000000000000000:ℚ) (7180401022600,7184038028425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4607268677612,4624221127760), powerIntervalFromScaled (2076499159/2569747200:ℚ) (6378246001211,6391854079639)⟩,⟨powerIntervalFromScaled (213573822120335161/500000000000000000:ℚ) (2848805406200,2854279552349), powerIntervalFromScaled (130589131018531027/200000000000000000:ℚ) (5329951338898,5335081209252)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (124302575585,126914436932), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1090913437/1606092000:ℚ) (4421421618243,4438556286393), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (118162143420328823/250000000000000000:ℚ) (3307932312399,3313531663238), powerIntervalFromScaled (342773919087962769/500000000000000000:ℚ) (5727439511377,5732321573578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/4282912000:ℚ) (4620316071327,4637254378480), powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803)⟩,⟨powerIntervalFromScaled (118162143420328823/250000000000000000:ℚ) (3307932312399,3313531663238), powerIntervalFromScaled (332829196433762769/500000000000000000:ℚ) (5483848117208,5488887238016)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/2569747200:ℚ) (6378246001211,6391854079639), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (66825221485428823/250000000000000000:ℚ) (1426078541258,1430331179546), powerIntervalFromScaled (244932699939562769/500000000000000000:ℚ) (3487339852848,3492960833833)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB0T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB0T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB0T4Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (1066432811/803046000:ℚ) (18142847841012,18194385365599)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (187840082679189759/250000000000000000:ℚ) (6557350332053,6561582230440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6393726628400,6407294121803), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16539125138817,16578799107919)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (187840082679189759/250000000000000000:ℚ) (6557350332053,6561582230440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (296642737/214145600:ℚ) (19824469958525,19889177800175)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (344491112007/400000000000:ℚ) (8020876953387,8023581740173)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB0T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18142847841012,18194385365599), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22066062321191,22149382616959)⟩,⟨powerIntervalFromScaled (133157855544110337/500000000000000000:ℚ) (1418326479163,1422567854929), powerIntervalFromScaled (206505559704457311/250000000000000000:ℚ) (7541608733178,7544862548635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16539125138817,16578799107919), powerIntervalFromScaled (5936833139/4282912000:ℚ) (19852397046237,19917329557571)⟩,⟨powerIntervalFromScaled (52971720434360337/500000000000000000:ℚ) (363767280263,365614888016), powerIntervalFromScaled (150704233219757311/250000000000000000:ℚ) (4737092273241,4742506423423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19824469958525,19889177800175), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23453194632204,23548588158440)⟩,⟨powerIntervalFromScaled (217238961419760337/500000000000000000:ℚ) (2921267900446,2926768894998), powerIntervalFromScaled (241485698241482311/250000000000000000:ℚ) (9501352038224,9502095078307)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22066062321191,22149382616959), powerIntervalFromScaled (978180511/642436800:ℚ) (24178872814146,24280741018433)⟩,⟨powerIntervalFromScaled (282754250300788767/500000000000000000:ℚ) (4310751743720,4316300917422), powerIntervalFromScaled (441037860468365257/500000000000000000:ℚ) (8309143929558,8311497252080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5936833139/4282912000:ℚ) (19852397046237,19917329557571), powerIntervalFromScaled (37104212519/25697472000:ℚ) (21628127256481,21707721662816)⟩,⟨powerIntervalFromScaled (172070986553088767/500000000000000000:ℚ) (2070792210323,2075783356957), powerIntervalFromScaled (312386892687515257/500000000000000000:ℚ) (4993993137014,4999297244403)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23453194632204,23548588158440), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25387613713953,25500497452105)⟩,⟨powerIntervalFromScaled (352110865851438767/500000000000000000:ℚ) (5959229353540,5963947255697), powerIntervalFromScaled (502025682151965257/500000000000000000:ℚ) (10059771709234,10059863502624)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (978180511/642436800:ℚ) (24178872814146,24280741018433), powerIntervalFromScaled (79676453/50190375:ℚ) (26393079037025,26515337159467)⟩,⟨powerIntervalFromScaled (673860079514433111/1000000000000000000:ℚ) (5583882441553,5588859023685), powerIntervalFromScaled (1012356090066916347/1000000000000000000:ℚ) (10182652665264,10182934878182)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37104212519/25697472000:ℚ) (21628127256481,21707721662816), powerIntervalFromScaled (9646856551/6424368000:ℚ) (23483691248017,23579354724059)⟩,⟨powerIntervalFromScaled (418785523747933111/1000000000000000000:ℚ) (2766863217533,2772303602465), powerIntervalFromScaled (718757846526116347/1000000000000000000:ℚ) (6141699991021,6146278944486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25387613713953,25500497452105), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27402478315840,27534332735520)⟩,⟨powerIntervalFromScaled (794734169495133111/1000000000000000000:ℚ) (7123747181703,7127441806360), powerIntervalFromScaled (1114255647672216347/1000000000000000000:ℚ) (11728771963324,11731635991528)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB0T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627)⟩ ![
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (26393079037025,26515337159467), powerIntervalFromScaled (10406976421/6424368000:ℚ) (27538338681333,27671498513463)⟩,⟨powerIntervalFromScaled (840113611478882837/1000000000000000000:ℚ) (7732296650931,7735337434590), powerIntervalFromScaled (102489319309267577/100000000000000000:ℚ) (10369064136321,10369639550059)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9646856551/6424368000:ℚ) (23483691248017,23579354724059), powerIntervalFromScaled (78658066093/51394944000:ℚ) (24441509338560,24545746807110)⟩,⟨powerIntervalFromScaled (549174832578082837/1000000000000000000:ℚ) (4128224486169,4133812113462), powerIntervalFromScaled (71231802245737577/100000000000000000:ℚ) (6060642436894,6065284151697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27402478315840,27534332735520), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28440169666738,28582075677246)⟩,⟨powerIntervalFromScaled (941053539360382837/1000000000000000000:ℚ) (9142179179161,9143432786509), powerIntervalFromScaled (111595090947097577/100000000000000000:ℚ) (11755083057770,11757993852376)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (10406976421/6424368000:ℚ) (27538338681333,27671498513463), powerIntervalFromScaled (5307683429/3212184000:ℚ) (28709105058882,28853646088086)⟩,⟨powerIntervalFromScaled (8969906355135721/10000000000000000:ℚ) (8517378773165,8519468677520), powerIntervalFromScaled (271956487054203119/250000000000000000:ℚ) (11321035452603,11323186453393)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78658066093/51394944000:ℚ) (24441509338560,24545746807110), powerIntervalFromScaled (13356879963/8565824000:ℚ) (25419402623608,25532579852730)⟩,⟨powerIntervalFromScaled (5873077012362721/10000000000000000:ℚ) (4558287791294,4563766029701), powerIntervalFromScaled (188929831170303119/250000000000000000:ℚ) (6613585456956,6617767251605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28440169666738,28582075677246), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29498081590202,29650422469800)⟩,⟨powerIntervalFromScaled (9871737340540721/10000000000000000:ℚ) (9811239405591,9811525249461), powerIntervalFromScaled (291875896597053119/250000000000000000:ℚ) (12564180257014,12568572328354)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396)⟩ ![
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (28709105058882,28853646088086), powerIntervalFromScaled (2164751459/1284873600:ℚ) (29905428793149,30061836621554)⟩,⟨powerIntervalFromScaled (238481681858971119/250000000000000000:ℚ) (9327392736676,9328385699350), powerIntervalFromScaled (575426433962163171/500000000000000000:ℚ) (12300963868475,12304865019377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13356879963/8565824000:ℚ) (25419402623608,25532579852730), powerIntervalFromScaled (81624493463/51394944000:ℚ) (26417408642436,26539895910383)⟩,⟨powerIntervalFromScaled (156239120977121119/250000000000000000:ℚ) (4996149057988,5001452154953), powerIntervalFromScaled (399329398403613171/500000000000000000:ℚ) (7175739278258,7179381051082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29498081590202,29650422469800), powerIntervalFromScaled (17501921483/10278988800:ℚ) (30576249285530,30739412569739)⟩,⟨powerIntervalFromScaled (258206095141971119/250000000000000000:ℚ) (10487551407339,10488315863536), powerIntervalFromScaled (609305231371413171/500000000000000000:ℚ) (13383175379166,13389148285224)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (2164751459/1284873600:ℚ) (29905428793149,30061836621554), powerIntervalFromScaled (2758036933/1606092000:ℚ) (31127359620862,31296125869182)⟩,⟨powerIntervalFromScaled (1010917526407708391/1000000000000000000:ℚ) (10161332608955,10161581619935), powerIntervalFromScaled (18968260507233497/15625000000000000:ℚ) (13308105577260,13313930308204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81624493463/51394944000:ℚ) (26417408642436,26539895910383), powerIntervalFromScaled (20776926787/12848736000:ℚ) (27435564314096,27567736342454)⟩,⟨powerIntervalFromScaled (662115511336408391/1000000000000000000:ℚ) (5440817079287,5445882247231), powerIntervalFromScaled (13142651871720997/15625000000000000:ℚ) (7746106149521,7749131224533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (30576249285530,30739412569739), powerIntervalFromScaled (296642737/171316480:ℚ) (31674707409947,31849084832688)⟩,⟨powerIntervalFromScaled (1077999575645808391/1000000000000000000:ℚ) (11170629231762,11172522854966), powerIntervalFromScaled (9916129443855811/7812500000000000:ℚ) (14211142970397,14218792222105)⟩⟩]))

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB0T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289)⟩ ![
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (31127359620862,31296125869182), powerIntervalFromScaled (11240538169/6424368000:ℚ) (32374946424174,32556568638846)⟩,⟨powerIntervalFromScaled (1067958892078109759/1000000000000000000:ℚ) (11017612446511,11019247412648), powerIntervalFromScaled (1277168352929416861/1000000000000000000:ℚ) (14341768941761,14349689538973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20776926787/12848736000:ℚ) (27435564314096,27567736342454), powerIntervalFromScaled (28196973611/17131648000:ℚ) (28473905958667,28616141847657)⟩,⟨powerIntervalFromScaled (698779361401509759/1000000000000000000:ℚ) (5891369921254,5896137333687), powerIntervalFromScaled (883125673810516861/1000000000000000000:ℚ) (8323748394799,8326083500128)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (31674707409947,31849084832688), powerIntervalFromScaled (18095206957/10278988800:ℚ) (32793490095941,32979477532452)⟩,⟨powerIntervalFromScaled (1122693670986609759/1000000000000000000:ℚ) (11859920656121,11863018688379), powerIntervalFromScaled (1319459242290016861/1000000000000000000:ℚ) (15047199724017,15056616830306)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (32374946424174,32556568638846), powerIntervalFromScaled (5724464303/3212184000:ℚ) (33648237261080,33843218824543)⟩,⟨powerIntervalFromScaled (1125046887133444583/1000000000000000000:ℚ) (11896579253233,11899743093019), powerIntervalFromScaled (1340447149422553687/1000000000000000000:ℚ) (15401308068388,15411495668669)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28196973611/17131648000:ℚ) (28473905958667,28616141847657), powerIntervalFromScaled (43037067259/25697472000:ℚ) (29532469317405,29685152483255)⟩,⟨powerIntervalFromScaled (734942840582744583/1000000000000000000:ℚ) (6346945722535,6351358498435), powerIntervalFromScaled (924640515293753687/1000000000000000000:ℚ) (8907781329441,8909356568881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (32793490095941,32979477532452), powerIntervalFromScaled (9195924847/5139494400:ℚ) (33932630967752,34130628379210)⟩,⟨powerIntervalFromScaled (1166901254310144583/1000000000000000000:ℚ) (12554627323412,12559001428724), powerIntervalFromScaled (1369188104889253687/1000000000000000000:ℚ) (15890500660829,15901773175359)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001)⟩ ![
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (33648237261080,33843218824543), powerIntervalFromScaled (11657319043/6424368000:ℚ) (34947279394215,35156129438152)⟩,⟨powerIntervalFromScaled (1182177761710071231/1000000000000000000:ℚ) (12797631571616,12802466133498), powerIntervalFromScaled (140380053158105469/100000000000000000:ℚ) (16486117450174,16498742038800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43037067259/25697472000:ℚ) (29532469317405,29685152483255), powerIntervalFromScaled (87557348203/51394944000:ℚ) (30611289571879,30774807686154)⟩,⟨powerIntervalFromScaled (770600967342571231/1000000000000000000:ℚ) (6806735256027,6810739435648), powerIntervalFromScaled (96566835638125469/100000000000000000:ℚ) (9497367398801,9498116218261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (33932630967752,34130628379210), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35092163157096,35302574536860)⟩,⟨powerIntervalFromScaled (1210617132377271231/1000000000000000000:ℚ) (13253986952178,13259705264877), powerIntervalFromScaled (141844504145185469/100000000000000000:ℚ) (16740235832873,16753447401951)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (34947279394215,35156129438152), powerIntervalFromScaled (296642737/160609200:ℚ) (36272119318146,36495352639548)⟩,⟨powerIntervalFromScaled (619673969710637231/500000000000000000:ℚ) (13720207060633,13726853120090), powerIntervalFromScaled (1467224181180678729/1000000000000000000:ℚ) (17595627460194,17610857871549)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87557348203/51394944000:ℚ) (30611289571879,30774807686154), powerIntervalFromScaled (927505853/535364000:ℚ) (31710401362163,31885146292959)⟩,⟨powerIntervalFromScaled (402874478593837231/500000000000000000:ℚ) (7269975836947,7273520351325), powerIntervalFromScaled (1006203546521778729/1000000000000000000:ℚ) (10091570428087,10091711277965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35092163157096,35302574536860), powerIntervalFromScaled (296642737/160609200:ℚ) (36272119318146,36495352639548)⟩,⟨powerIntervalFromScaled (626918157854687231/500000000000000000:ℚ) (13957270207900,13964397382089), powerIntervalFromScaled (1467224181180678729/1000000000000000000:ℚ) (17595627460194,17610857871549)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB0T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB0T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB0T4Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB0T4Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB0T4Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (445978622709,452600883344), powerIntervalFromScaled (461763727/1070728000:ℚ) (1695519472392,1709839616336)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (46852547947547577/100000000000000000:ℚ) (3265423441227,3271015516025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (103309616914,105572889041), powerIntervalFromScaled (1017471559/3212184000:ℚ) (884144262009,894367304176)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (50279238005497577/100000000000000000:ℚ) (3624038677188,3629666624465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (453646633003,460345559956)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (51312334174637577/100000000000000000:ℚ) (3734497199411,3740125002087)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1695519472392,1709839616336), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2644452037637,2661175032360)⟩,⟨powerIntervalFromScaled (245235294863833111/1000000000000000000:ℚ) (1255764499253,1259754176491), powerIntervalFromScaled (269914835927115257/500000000000000000:ℚ) (4024945157401,4030549111814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/3212184000:ℚ) (884144262009,894367304176), powerIntervalFromScaled (536919011/1284873600:ℚ) (1586397704233,1600300676944)⟩,⟨powerIntervalFromScaled (351322730405433111/1000000000000000000:ℚ) (2134891911852,2139937819823), powerIntervalFromScaled (310483596446265257/500000000000000000:ℚ) (4949142069408,4954466873857)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (453646633003,460345559956), powerIntervalFromScaled (296642737/856582400:ℚ) (1067260038648,1078637718092)⟩,⟨powerIntervalFromScaled (403489026290633111/1000000000000000000:ℚ) (2618982222095,2624352206368), powerIntervalFromScaled (332008477896565257/500000000000000000:ℚ) (5463897998810,5468949260027)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2644452037637,2661175032360), powerIntervalFromScaled (499341369/856582400:ℚ) (3202402570337,3219731390028)⟩,⟨powerIntervalFromScaled (192718893992110337/500000000000000000:ℚ) (2447877421693,2453149953313), powerIntervalFromScaled (264159630231175019/500000000000000000:ℚ) (3898902448898,3904520829197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/1284873600:ℚ) (1586397704233,1600300676944), powerIntervalFromScaled (6018842047/12848736000:ℚ) (2018723600089,2034090796598)⟩,⟨powerIntervalFromScaled (252000923663610337/500000000000000000:ℚ) (3636914921799,3642543114288), powerIntervalFromScaled (317062346901375019/500000000000000000:ℚ) (5104722350034,5109972735883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (1067260038648,1078637718092), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1477501650129,1490952683349)⟩,⟨powerIntervalFromScaled (279157829326060337/500000000000000000:ℚ) (4230058599498,4235626260299), powerIntervalFromScaled (343019230180625019/500000000000000000:ℚ) (5733491335719,5738369291578)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3202402570337,3219731390028), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3816773810817,3834236569501)⟩,⟨powerIntervalFromScaled (50926026428783131/125000000000000000:ℚ) (2656621434826,2662010521629), powerIntervalFromScaled (136555930022057311/250000000000000000:ℚ) (4095518721895,4101111951626)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6018842047/12848736000:ℚ) (2018723600089,2034090796598), powerIntervalFromScaled (519/1000:ℚ) (2506127286349,2522617774579)⟩,⟨powerIntervalFromScaled (67321261365308131/125000000000000000:ℚ) (4011089400479,4016695239371), powerIntervalFromScaled (166147904278257311/250000000000000000:ℚ) (5470879796255,5475926821420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1477501650129,1490952683349), powerIntervalFromScaled (296642737/642436800:ℚ) (1958353022931,1973544619024)⟩,⟨powerIntervalFromScaled (74184675809745631/125000000000000000:ℚ) (4629151811184,4634605909421), powerIntervalFromScaled (179678453027257311/250000000000000000:ℚ) (6141144554649,6145723943764)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3816773810817,3834236569501), powerIntervalFromScaled (5643065627/8565824000:ℚ) (4145280881169,4162617481881)⟩,⟨powerIntervalFromScaled (112096314563785241/250000000000000000:ℚ) (3060349342753,3065894223959), powerIntervalFromScaled (518043599264669039/1000000000000000000:ℚ) (3787479320220,3793105271788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2506127286349,2522617774579), powerIntervalFromScaled (2797327981/5139494400:ℚ) (2770680918606,2787586058687)⟩,⟨powerIntervalFromScaled (146472100143635241/250000000000000000:ℚ) (4542035942038,4547519480312), powerIntervalFromScaled (649108251711469039/1000000000000000000:ℚ) (5283775233511,5288931017466)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1958353022931,1973544619024), powerIntervalFromScaled (296642737/604646400:ℚ) (2225589395976,2241494723848)⟩,⟨powerIntervalFromScaled (160124383514610241/250000000000000000:ℚ) (5180634103648,5185845534518), powerIntervalFromScaled (703885678053269039/1000000000000000000:ℚ) (5955031934366,5959752933352)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (2021557517169,2036932743822), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (4145280881169,4162617481881), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4488084886506,4505158368059)⟩,⟨powerIntervalFromScaled (223735647303018441/500000000000000000:ℚ) (3051145268729,3056687549236), powerIntervalFromScaled (516076976051969547/1000000000000000000:ℚ) (3766273526400,3771900355752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2797327981/5139494400:ℚ) (2770680918606,2787586058687), powerIntervalFromScaled (7318145921/12848736000:ℚ) (3049234259218,3066446443453)⟩,⟨powerIntervalFromScaled (295671243533318441/500000000000000000:ℚ) (4604590658146,4610053312289), powerIntervalFromScaled (653536972308269547/1000000000000000000:ℚ) (5337078273094,5342204089293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2225589395976,2241494723848), powerIntervalFromScaled (889928211/1713164800:ℚ) (2510861774847,2527360809133)⟩,⟨powerIntervalFromScaled (322625525249318441/500000000000000000:ℚ) (5237491714842,5242672853910), powerIntervalFromScaled (708046124571269547/1000000000000000000:ℚ) (6007064403567,6011746695066)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682)⟩ ![
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4488084886506,4505158368059), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4845245183388,4861912661668)⟩,⟨powerIntervalFromScaled (8855555722066403/20000000000000000:ℚ) (3004020442419,3009548739349), powerIntervalFromScaled (63790711628720701/125000000000000000:ℚ) (3704479232982,3710107575501)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7318145921/12848736000:ℚ) (3049234259218,3066446443453), powerIntervalFromScaled (5095314593/8565824000:ℚ) (3341857421595,3359262164257)⟩,⟨powerIntervalFromScaled (11860856716888403/20000000000000000:ℚ) (4624148882930,4629604740130), powerIntervalFromScaled (81776344469820701/125000000000000000:ℚ) (5345202886846,5350324063624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2510861774847,2527360809133), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2814283972247,2831245623582)⟩,⟨powerIntervalFromScaled (12916889798238403/20000000000000000:ℚ) (5244603989002,5249781272314), powerIntervalFromScaled (88506000524458201/125000000000000000:ℚ) (6007087944002,6011770217833)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1494699946968,1508224826682), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4845245183388,4861912661668), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5216819206382,5232932047015)⟩,⟨powerIntervalFromScaled (217157894909198771/500000000000000000:ℚ) (2919658815557,2925159244019), powerIntervalFromScaled (250401474733949861/500000000000000000:ℚ) (3602890852208,3608518244861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5095314593/8565824000:ℚ) (3341857421595,3359262164257), powerIntervalFromScaled (3983898929/6424368000:ℚ) (3648617800465,3666093977482)⟩,⟨powerIntervalFromScaled (295499798385848771/500000000000000000:ℚ) (4600649811201,4606113819530), powerIntervalFromScaled (325570862823599861/500000000000000000:ℚ) (5308228216765,5313370354398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2814283972247,2831245623582), powerIntervalFromScaled (296642737/513949440:ℚ) (3135964301106,3153246896326)⟩,⟨powerIntervalFromScaled (321142152443648771/500000000000000000:ℚ) (5201982484169,5207182652582), powerIntervalFromScaled (351949535290999861/500000000000000000:ℚ) (5955199193144,5959920068814)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317)⟩ ![
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5216819206382,5232932047015), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5602862595629,5618266575777)⟩,⟨powerIntervalFromScaled (422097606601132831/1000000000000000000:ℚ) (2799226720506,2804680877077), powerIntervalFromScaled (487523497375681887/1000000000000000000:ℚ) (3462756920815,3468375789044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/6424368000:ℚ) (3648617800465,3666093977482), powerIntervalFromScaled (16585247653/25697472000:ℚ) (3969580286493,3987000357204)⟩,⟨powerIntervalFromScaled (585224228458432831/1000000000000000000:ℚ) (4534437204474,4539923190289), powerIntervalFromScaled (644343637967381887/1000000000000000000:ℚ) (5226622546264,5231809549286)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (3135964301106,3153246896326), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3476006110264,3493457828303)⟩,⟨powerIntervalFromScaled (634578481348532831/1000000000000000000:ℚ) (5110115797000,5115363471765), powerIntervalFromScaled (695608987903281887/1000000000000000000:ℚ) (5851955125332,5856750747481)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (1050683982177,1061963730317), powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509)⟩ ![
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5602862595629,5618266575777), powerIntervalFromScaled (10088728283/12848736000:ℚ) (6003429311894,6017964772213)⟩,⟨powerIntervalFromScaled (406136934874582227/1000000000000000000:ℚ) (2644393323745,2649776294595), powerIntervalFromScaled (235251926226530749/500000000000000000:ℚ) (3285798222197,3291393889365)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16585247653/25697472000:ℚ) (3969580286493,3987000357204), powerIntervalFromScaled (574496653/856582400:ℚ) (4304807456019,4322037669009)⟩,⟨powerIntervalFromScaled (575729645194982227/1000000000000000000:ℚ) (4426260498967,4431779201869), powerIntervalFromScaled (316916041683330749/500000000000000000:ℚ) (5101245532098,5106497660998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3476006110264,3493457828303), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3834508244230,3851967513756)⟩,⟨powerIntervalFromScaled (622736660720282227/1000000000000000000:ℚ) (4969974538211,4975289806177), powerIntervalFromScaled (341594750494780749/500000000000000000:ℚ) (5698378216041,5703279860907)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (859277709158,869330757509), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (6003429311894,6017964772213), powerIntervalFromScaled (536919011/642436800:ℚ) (6848340786942,6860639190504)⟩,⟨powerIntervalFromScaled (343592520756067579/1000000000000000000:ℚ) (2065913487527,2070900343029), powerIntervalFromScaled (116708710061812333/250000000000000000:ℚ) (3248044387992,3253633245035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/856582400:ℚ) (4304807456019,4322037669009), powerIntervalFromScaled (2316775433/3212184000:ℚ) (5018295572775,5034720918434)⟩,⟨powerIntervalFromScaled (526184347963067579/1000000000000000000:ℚ) (3875667053915,3881287419475), powerIntervalFromScaled (159174256458687333/250000000000000000:ℚ) (5135319842949,5140554733432)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3834508244230,3851967513756), powerIntervalFromScaled (296642737/428291200:ℚ) (4607268677612,4624221127760)⟩,⟨powerIntervalFromScaled (567234327030467579/1000000000000000000:ℚ) (4330186033545,4335730408150), powerIntervalFromScaled (170931736753412333/250000000000000000:ℚ) (5704996854625,5709894059459)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6848340786942,6860639190504), powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (221427960653012769/500000000000000000:ℚ) (3004803014676,3010331553005)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (5018295572775,5034720918434), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (110127976142335161/500000000000000000:ℚ) (1071608279363,1075273539886), powerIntervalFromScaled (312930221361362769/500000000000000000:ℚ) (5006820574837,5012118649414)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4607268677612,4624221127760), powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199)⟩,⟨powerIntervalFromScaled (110127976142335161/500000000000000000:ℚ) (1071608279363,1075273539886), powerIntervalFromScaled (333481566119512769/500000000000000000:ℚ) (5499722715141,5504752096407)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10814699147655,10818733326815), powerIntervalFromScaled (3983898929/3212184000:ℚ) (15716888944907,15750765417907)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (4473865417907/10000000000000:ℚ) (3050292218407,3055834255728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12823861463064,12839058952287)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171821498019264839/500000000000000000:ℚ) (2066361515135,2071348765439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8454039517569,8460770999199), powerIntervalFromScaled (296642737/256974720:ℚ) (13518265377222,13537684889703)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171821498019264839/500000000000000000:ℚ) (2066361515135,2071348765439)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (536603397772,544094102062), powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601)⟩ ![
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (15716888944907,15750765417907), powerIntervalFromScaled (574496653/428291200:ℚ) (18528981110897,18583479037012)⟩,⟨powerIntervalFromScaled (300233158669532831/1000000000000000000:ℚ) (1692892744385,1697495880500), powerIntervalFromScaled (167536418784462333/250000000000000000:ℚ) (5538506335835,5543511628134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12823861463064,12839058952287), powerIntervalFromScaled (7881810551/6424368000:ℚ) (15362812194740,15394255038682)⟩,⟨powerIntervalFromScaled (10930410485232831/1000000000000000000:ℚ) (12724884219,12855243210), powerIntervalFromScaled (87805818826212333/250000000000000000:ℚ) (2133999819475,2139044985734)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13518265377222,13537684889703), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16513746239175,16553238281135)⟩,⟨powerIntervalFromScaled (80370801901032831/1000000000000000000:ℚ) (241944938095,243325454898), powerIntervalFromScaled (116780399887537333/250000000000000000:ℚ) (3250990044590,3256579457013)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1262426129462,1274869297601), powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650)⟩ ![
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (18528981110897,18583479037012), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20026131409048,20092465815538)⟩,⟨powerIntervalFromScaled (10529743267196403/20000000000000000:ℚ) (3878960028555,3884580125681), powerIntervalFromScaled (369597024680249861/500000000000000000:ℚ) (6401216140693,6405583267923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7881810551/6424368000:ℚ) (15362812194740,15394255038682), powerIntervalFromScaled (5471091013/4282912000:ℚ) (16722571265151,16763565793804)⟩,⟨powerIntervalFromScaled (4197405434882403/20000000000000000:ℚ) (997861835685,1001384009826), powerIntervalFromScaled (203152023593549861/500000000000000000:ℚ) (2645999698814,2651383478027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16513746239175,16553238281135), powerIntervalFromScaled (6822782951/5139494400:ℚ) (18129525292170,18180961374580)⟩,⟨powerIntervalFromScaled (6499273523752403/20000000000000000:ℚ) (1902721428036,1907554318101), powerIntervalFromScaled (274021802632349861/500000000000000000:ℚ) (4115677719125,4121267542654)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1747687182037,1762194820650), powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844)⟩ ![
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20026131409048,20092465815538), powerIntervalFromScaled (2316775433/1606092000:ℚ) (21584321086607,21663545125063)⟩,⟨powerIntervalFromScaled (152970036837010241/250000000000000000:ℚ) (4842603551702,4847975019101), powerIntervalFromScaled (841579576675169547/1000000000000000000:ℚ) (7752222502356,7755240607848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5471091013/4282912000:ℚ) (16722571265151,16763565793804), powerIntervalFromScaled (1066432811/803046000:ℚ) (18142847841012,18194385365599)⟩,⟨powerIntervalFromScaled (70381033239585241/250000000000000000:ℚ) (1539501849996,1543912072175), powerIntervalFromScaled (494663600728769547/1000000000000000000:ℚ) (3537881368225,3543505862668)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/5139494400:ℚ) (18129525292170,18180961374580), powerIntervalFromScaled (296642737/214145600:ℚ) (19824469958525,19889177800175)⟩,⟨powerIntervalFromScaled (105554883915060241/250000000000000000:ℚ) (2800420446564,2805875100116), powerIntervalFromScaled (664142844186369547/1000000000000000000:ℚ) (5465427222814,5470477557372)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2316470154724,2332582478844), powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (21584321086607,21663545125063), powerIntervalFromScaled (443741869/302323200:ℚ) (22386374157411,22472446099742)⟩,⟨powerIntervalFromScaled (182996376927682519/250000000000000000:ℚ) (6309280784837,6313724825645), powerIntervalFromScaled (214582146774032311/250000000000000000:ℚ) (7981050200269,7983802313904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18142847841012,18194385365599), powerIntervalFromScaled (11591833963/8565824000:ℚ) (18875754080366,18932943576588)⟩,⟨powerIntervalFromScaled (96959545787807519/250000000000000000:ℚ) (2470414795675,2475701183001), powerIntervalFromScaled (126094583695182311/250000000000000000:ℚ) (3640926092509,3646554347138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (19824469958525,19889177800175), powerIntervalFromScaled (14535494113/10278988800:ℚ) (20701735436628,20773589631486)⟩,⟨powerIntervalFromScaled (139000098725632519/250000000000000000:ℚ) (4204189570806,4209762662382), powerIntervalFromScaled (172110735067632311/250000000000000000:ℚ) (5763180385134,5768038054916)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2632575103713,2649279508996), powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208)⟩ ![
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (22386374157411,22472446099742), powerIntervalFromScaled (6394618467/4282912000:ℚ) (23203768366303,23296961195322)⟩,⟨powerIntervalFromScaled (96761160515183131/125000000000000000:ℚ) (6852269180820,6856230260411), powerIntervalFromScaled (905133257661588703/1000000000000000000:ℚ) (8631761621611,8633703511060)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11591833963/8565824000:ℚ) (18875754080366,18932943576588), powerIntervalFromScaled (1041916289/755808000:ℚ) (19623877346884,19686977013585)⟩,⟨powerIntervalFromScaled (52878409552120631/125000000000000000:ℚ) (2808332642261,2813790570223), powerIntervalFromScaled (544134839487888703/1000000000000000000:ℚ) (4072419439247,4078016385474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/10278988800:ℚ) (20701735436628,20773589631486), powerIntervalFromScaled (296642737/205579776:ℚ) (21598917974067,21678265377392)⟩,⟨powerIntervalFromScaled (75703176505395631/125000000000000000:ℚ) (4769707552241,4775108888285), powerIntervalFromScaled (743263675868588703/1000000000000000000:ℚ) (6453307939048,6457630588958)⟩⟩])

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2970014239498,2987151891208), powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780)⟩ ![
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (23203768366303,23296961195322), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24036529935253,24137119771721)⟩,⟨powerIntervalFromScaled (40766277812529309/50000000000000000:ℚ) (7397887939421,7401297459762), powerIntervalFromScaled (475548220699075019/500000000000000000:ℚ) (9286569173318,9287620071920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1041916289/755808000:ℚ) (19623877346884,19686977013585), powerIntervalFromScaled (36074805763/25697472000:ℚ) (20387245833230,20456517217621)⟩,⟨powerIntervalFromScaled (22866822715434309/50000000000000000:ℚ) (3150963365571,3156531610551), powerIntervalFromScaled (291518092994075019/500000000000000000:ℚ) (4509433047903,4514926949957)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (21598917974067,21678265377392), powerIntervalFromScaled (296642737/201548800:ℚ) (22516057851838,22603250123154)⟩,⟨powerIntervalFromScaled (32742025851349309/50000000000000000:ℚ) (5352800275982,5357917097329), powerIntervalFromScaled (398854738270725019/500000000000000000:ℚ) (7163151833728,7166806455084)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3328922187314,3346321066780), powerIntervalFromScaled (39/64:ℚ) (3516467239286,3533928263758)⟩ ![
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24036529935253,24137119771721), powerIntervalFromScaled (5245625161/3426329600:ℚ) (24458681565318,24563074419730)⟩,⟨powerIntervalFromScaled (438722718574787049/500000000000000000:ℚ) (8244837146097,8247270215878), powerIntervalFromScaled (476609107915893767/500000000000000000:ℚ) (9317167866673,9318175365915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36074805763/25697472000:ℚ) (20387245833230,20456517217621), powerIntervalFromScaled (72799263463/51394944000:ℚ) (20774655717397,20847112073727)⟩,⟨powerIntervalFromScaled (256258513473637049/500000000000000000:ℚ) (3727984984725,3733612935951), powerIntervalFromScaled (290810990615743767/500000000000000000:ℚ) (4493295775385,4498794674017)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (22516057851838,22603250123154), powerIntervalFromScaled (30554201911/20557977600:ℚ) (22982124183894,23073372241769)⟩,⟨powerIntervalFromScaled (362699114404037049/500000000000000000:ℚ) (6225644870868,6230157105026), powerIntervalFromScaled (402123999017843767/500000000000000000:ℚ) (7249993247716,7253558542140)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3516467239286,3533928263758), powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254)⟩ ![
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (24458681565318,24563074419730), powerIntervalFromScaled (9916753669/6424368000:ℚ) (24884684689601,24992950749662)⟩,⟨powerIntervalFromScaled (448949541759410337/500000000000000000:ℚ) (8530115716591,8532189254420), powerIntervalFromScaled (487528290429578533/500000000000000000:ℚ) (9633984017646,9634533237315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72799263463/51394944000:ℚ) (20774655717397,20847112073727), powerIntervalFromScaled (122414859/85658240:ℚ) (21165887270483,21241595219020)⟩,⟨powerIntervalFromScaled (264748249363360337/500000000000000000:ℚ) (3911734112178,3917351305316), powerIntervalFromScaled (299960513897478533/500000000000000000:ℚ) (4703537394308,4708964369610)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30554201911/20557977600:ℚ) (22982124183894,23073372241769), powerIntervalFromScaled (3856355581/2569747200:ℚ) (23453194632204,23548588158440)⟩,⟨powerIntervalFromScaled (375121672688210337/500000000000000000:ℚ) (6542965121971,6547209719062), powerIntervalFromScaled (415310160868478533/500000000000000000:ℚ) (7603662209378,7606847499496)⟩⟩]))

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3709427066894,3726902544254), powerIntervalFromScaled (41/64:ℚ) (3907816772519,3925257515074)⟩ ![
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (24884684689601,24992950749662), powerIntervalFromScaled (79983681289/51394944000:ℚ) (25314542476342,25426752310232)⟩,⟨powerIntervalFromScaled (459065552121360047/500000000000000000:ℚ) (8815364458319,8817063933992), powerIntervalFromScaled (498338425058315257/500000000000000000:ℚ) (9950982814869,9951057569554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (122414859/85658240:ℚ) (21165887270483,21241595219020), powerIntervalFromScaled (74098567337/51394944000:ℚ) (21560943889322,21639970455322)⟩,⟨powerIntervalFromScaled (273125681165460047/500000000000000000:ℚ) (4095824678101,4101417857268), powerIntervalFromScaled (308999332312815257/500000000000000000:ℚ) (4914256176928,4919596650726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (23453194632204,23548588158440), powerIntervalFromScaled (2076499159/1370531840:ℚ) (23929274034104,24028903289860)⟩,⟨powerIntervalFromScaled (387491049251510047/500000000000000000:ℚ) (6863939054595,6867889013572), powerIntervalFromScaled (428445974039715257/500000000000000000:ℚ) (7961338532834,7964113958022)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3907816772519,3925257515074), powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182)⟩ ![
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (25314542476342,25426752310232), powerIntervalFromScaled (13438888871/8565824000:ℚ) (25748258070513,25864482624389)⟩,⟨powerIntervalFromScaled (469070157935278021/500000000000000000:ℚ) (9100431609245,9101743179473), powerIntervalFromScaled (1018077672818704889/1000000000000000000:ℚ) (10267590742317,10268005908374)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74098567337/51394944000:ℚ) (21560943889322,21639970455322), powerIntervalFromScaled (37374109637/25697472000:ℚ) (21959828943813,22042241554640)⟩,⟨powerIntervalFromScaled (281390228584278021/500000000000000000:ℚ) (4280089211143,4285645684079), powerIntervalFromScaled (635853565843804889/1000000000000000000:ℚ) (5125280517656,5130520523102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1370531840:ℚ) (23929274034104,24028903289860), powerIntervalFromScaled (15722065061/10278988800:ℚ) (24410367185248,24514323006563)⟩,⟨powerIntervalFromScaled (399806735823378021/500000000000000000:ℚ) (7188404908550,7192033718997), powerIntervalFromScaled (883061711036104889/1000000000000000000:ℚ) (8322858459083,8325194675613)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4111651126115,4129006480182), powerIntervalFromScaled (43/64:ℚ) (4320944580369,4338162454595)⟩ ![
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (25748258070513,25864482624389), powerIntervalFromScaled (81282985163/51394944000:ℚ) (26185834594179,26306145189701)⟩,⟨powerIntervalFromScaled (191585113041815289/200000000000000000:ℚ) (9385169653587,9386080154568), powerIntervalFromScaled (207851546625847513/200000000000000000:ℚ) (10583979321764,10584899141788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37374109637/25697472000:ℚ) (21959828943813,22042241554640), powerIntervalFromScaled (25132623737/17131648000:ℚ) (22362545777367,22448412259667)⟩,⟨powerIntervalFromScaled (115816530507815289/200000000000000000:ℚ) (4464366771392,4469874405366), powerIntervalFromScaled (130696888025167513/200000000000000000:ℚ) (5336444997222,5341571174249)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (24410367185248,24514323006563), powerIntervalFromScaled (31740772859/20557977600:ℚ) (24896478840358,25004852633753)⟩,⟨powerIntervalFromScaled (164827295336515289/200000000000000000:ℚ) (7516206883320,7519488525351), powerIntervalFromScaled (181825695506887513/200000000000000000:ℚ) (8688063881596,8689932062344)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4320944580369,4338162454595), powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314)⟩ ![
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (26185834594179,26306145189701), powerIntervalFromScaled (819326371/513949440:ℚ) (26627275146848,26751743478750)⟩,⟨powerIntervalFromScaled (488742863950188767/500000000000000000:ℚ) (9669435118575,9669932058432), powerIntervalFromScaled (1060215748491368239/1000000000000000000:ℚ) (10900073865669,10901512357644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25132623737/17131648000:ℚ) (22362545777367,22448412259667), powerIntervalFromScaled (19011880787/12848736000:ℚ) (22769097707346,22858486284250)⟩,⟨powerIntervalFromScaled (297578423109588767/500000000000000000:ℚ) (4648502500027,4653949717112), powerIntervalFromScaled (670890029041368239/1000000000000000000:ℚ) (5547589980212,5552589570472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31740772859/20557977600:ℚ) (24896478840358,25004852633753), powerIntervalFromScaled (2669784633/1713164800:ℚ) (25387613713953,25500497452105)⟩,⟨powerIntervalFromScaled (424275076259138767/500000000000000000:ℚ) (7847194699371,7850103643046), powerIntervalFromScaled (935091145826868239/1000000000000000000:ℚ) (9056801949315,9058173783064)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4535711284837,4552738177314), powerIntervalFromScaled (45/64:ℚ) (4755965099134,4772746123403)⟩ ![
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (26627275146848,26751743478750), powerIntervalFromScaled (27527429679/17131648000:ℚ) (27072582805813,27201280939499)⟩,⟨powerIntervalFromScaled (996819707094767093/1000000000000000000:ℚ) (9953088387777,9953159938878), powerIntervalFromScaled (1080950468070116347/1000000000000000000:ℚ) (11215728744013,11217699218081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19011880787/12848736000:ℚ) (22769097707346,22858486284250), powerIntervalFromScaled (15339435017/10278988800:ℚ) (23179488025484,23272467313868)⟩,⟨powerIntervalFromScaled (611001963144567093/1000000000000000000:ℚ) (4832347218913,4837722990730), powerIntervalFromScaled (688069105507016347/1000000000000000000:ℚ) (5758561255109,5763422096452)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (25387613713953,25500497452105), powerIntervalFromScaled (32334058333/20557977600:ℚ) (25883776481065,26001262698552)⟩,⟨powerIntervalFromScaled (872853563805267093/1000000000000000000:ℚ) (8181223206215,8183734410538), powerIntervalFromScaled (960948643975416347/1000000000000000000:ℚ) (9428924710242,9429772400628)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4755965099134,4772746123403), powerIntervalFromScaled (91/128:ℚ) (4868153927370,4884791009290)⟩ ![
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (27072582805813,27201280939499), powerIntervalFromScaled (165814230011/102789888000:ℚ) (27296687755817,27427527930111)⟩,⟨powerIntervalFromScaled (102871528325467599/100000000000000000:ℚ) (10426109871836,10426776042384), powerIntervalFromScaled (539368682373428977/500000000000000000:ℚ) (11181899639724,11183812441896)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15339435017/10278988800:ℚ) (23179488025484,23272467313868), powerIntervalFromScaled (154044002107/102789888000:ℚ) (23386123601874,23480924099632)⟩,⟨powerIntervalFromScaled (63940580522177599/100000000000000000:ℚ) (5167604047131,5172822286053), powerIntervalFromScaled (342038490849478977/500000000000000000:ℚ) (5709308858302,5714203164169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (25883776481065,26001262698552), powerIntervalFromScaled (21654919801/13705318400:ℚ) (26133744775009,26253567107081)⟩,⟨powerIntervalFromScaled (90983465077987599/100000000000000000:ℚ) (8698027835360,8699882913571), powerIntervalFromScaled (480670641221928977/500000000000000000:ℚ) (9434612446906,9435451949722)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4868153927370,4884791009290), powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273)⟩ ![
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (27296687755817,27427527930111), powerIntervalFromScaled (41615970487/25697472000:ℚ) (27521760626482,27654760995668)⟩,⟨powerIntervalFromScaled (1038336927212879063/1000000000000000000:ℚ) (10570160196760,10571057668532), powerIntervalFromScaled (108880924933121247/100000000000000000:ℚ) (11336121803391,11338298789995)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154044002107/102789888000:ℚ) (23386123601874,23480924099632), powerIntervalFromScaled (12891137837/8565824000:ℚ) (23593719998302,23690359006084)⟩,⟨powerIntervalFromScaled (647280511818579063/1000000000000000000:ℚ) (5261827352679,5266995237721), powerIntervalFromScaled (69236905037281247/100000000000000000:ℚ) (5811763778877,5816587748873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21654919801/13705318400:ℚ) (26133744775009,26253567107081), powerIntervalFromScaled (3263070107/2055797760:ℚ) (26384971777924,26507153567048)⟩,⟨powerIntervalFromScaled (922042629132079063/1000000000000000000:ℚ) (8870860760937,8872485809237), powerIntervalFromScaled (97404850646921247/100000000000000000:ℚ) (9619284464016,9619855302783)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4981719605272,4998198515273), powerIntervalFromScaled (93/128:ℚ) (5096663789109,5112970131409)⟩ ![
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (27521760626482,27654760995668), powerIntervalFromScaled (11140902259/6852659200:ℚ) (27747801796368,27882980560404)⟩,⟨powerIntervalFromScaled (1047901533899338479/1000000000000000000:ℚ) (10713984986221,10715116400829), powerIntervalFromScaled (137353064734185229/125000000000000000:ℚ) (11490148968153,11492593017253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12891137837/8565824000:ℚ) (23593719998302,23690359006084), powerIntervalFromScaled (155343305981/102789888000:ℚ) (23802277619210,23900772486131)⟩,⟨powerIntervalFromScaled (655097471081338479/1000000000000000000:ℚ) (5355901148701,5361016187645), powerIntervalFromScaled (87575463805772729/125000000000000000:ℚ) (5914089292683,5918840261343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (26384971777924,26507153567048), powerIntervalFromScaled (3856355581/2418585600:ℚ) (26637458063388,26762022721104)⟩,⟨powerIntervalFromScaled (934222649043538479/1000000000000000000:ℚ) (9044387270910,9045776193873), powerIntervalFromScaled (123341091742935229/125000000000000000:ℚ) (9804711314872,9805006945789)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (5096663789109,5112970131409), powerIntervalFromScaled (47/64:ℚ) (5212988119207,5229107333251)⟩ ![
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (27747801796368,27882980560404), powerIntervalFromScaled (83881592911/51394944000:ℚ) (27974811642708,28112187047085)⟩,⟨powerIntervalFromScaled (1057408974773417981/1000000000000000000:ℚ) (10857568098014,10858936016061), powerIntervalFromScaled (1108783025874467179/1000000000000000000:ℚ) (11643964342009,11646678246960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (155343305981/102789888000:ℚ) (23802277619210,23900772486131), powerIntervalFromScaled (77996478959/51394944000:ℚ) (24011796867514,24112164990989)⟩,⟨powerIntervalFromScaled (662856557057617981/1000000000000000000:ℚ) (5449808606399,5454868374516), powerIntervalFromScaled (708780820264867179/1000000000000000000:ℚ) (6016268006931,6020943379940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2418585600:ℚ) (26637458063388,26762022721104), powerIntervalFromScaled (10975781269/6852659200:ℚ) (26891204202636,27018175209305)⟩,⟨powerIntervalFromScaled (946374601475417981/1000000000000000000:ℚ) (9218590874734,9219737638144), powerIntervalFromScaled (999381842096467179/1000000000000000000:ℚ) (9990876155093,9990890097441)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5212988119207,5229107333251), powerIntervalFromScaled (95/128:ℚ) (5330694220264,5346611582137)⟩ ![
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (27974811642708,28112187047085), powerIntervalFromScaled (168412837759/102789888000:ℚ) (28202790541418,28342380877013)⟩,⟨powerIntervalFromScaled (1066859122764792647/1000000000000000000:ℚ) (11000893593643,11002500495218), powerIntervalFromScaled (1118684630486445817/1000000000000000000:ℚ) (11797551336608,11800537806534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77996478959/51394944000:ℚ) (24011796867514,24112164990989), powerIntervalFromScaled (10442840657/6852659200:ℚ) (24222278144617,24324536970200)⟩,⟨powerIntervalFromScaled (670557645245392647/1000000000000000000:ℚ) (5543533176239,5548535315870), powerIntervalFromScaled (716900239805145817/1000000000000000000:ℚ) (6118282803900,6122880057676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (26891204202636,27018175209305), powerIntervalFromScaled (66151330351/41115955200:ℚ) (27146210764583,27275611669133)⟩,⟨powerIntervalFromScaled (958498378757592647/1000000000000000000:ℚ) (9393455328047,9394353958760), powerIntervalFromScaled (1012007709698445817/1000000000000000000:ℚ) (10177488218332,10177762382317)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5330694220264,5346611582137), powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481)⟩ ![
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (28202790541418,28342380877013), powerIntervalFromScaled (1761067601/1070728000:ℚ) (28431738867105,28573562470044)⟩,⟨powerIntervalFromScaled (1076251852241633111/1000000000000000000:ℚ) (11143945734252,11145794019436), powerIntervalFromScaled (141066148809931123/125000000000000000:ℚ) (11950893563290,11954155223578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10442840657/6852659200:ℚ) (24222278144617,24324536970200), powerIntervalFromScaled (4915383181/3212184000:ℚ) (24433721850419,24537888871639)⟩,⟨powerIntervalFromScaled (678200612561533111/1000000000000000000:ℚ) (5637058580405,5642000800531), powerIntervalFromScaled (90620228829868623/125000000000000000:ℚ) (6220116833712,6224633514988)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66151330351/41115955200:ℚ) (27146210764583,27275611669133), powerIntervalFromScaled (2076499159/1284873600:ℚ) (27402478315840,27534332735520)⟩,⟨powerIntervalFromScaled (970593874558133111/1000000000000000000:ℚ) (9568964625133,9569609210942), powerIntervalFromScaled (128075777128381123/125000000000000000:ℚ) (10364785003723,10365353628955)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5449783701670,5465484325481), powerIntervalFromScaled (97/128:ℚ) (5570258157805,5585726997051)⟩ ![
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (28431738867105,28573562470044), powerIntervalFromScaled (169712141633/102789888000:ℚ) (28661656993079,28805732244592)⟩,⟨powerIntervalFromScaled (1085587038980055781/1000000000000000000:ℚ) (11286708976734,11288800966099), powerIntervalFromScaled (113831656620557577/100000000000000000:ℚ) (12103974829236,12107514222014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/3212184000:ℚ) (24433721850419,24537888871639), powerIntervalFromScaled (157941913729/102789888000:ℚ) (24646128383333,24752221141536)⟩,⟨powerIntervalFromScaled (685785337311455781/1000000000000000000:ℚ) (5730368805613,5735248881420), powerIntervalFromScaled (73296545589997577/100000000000000000:ℚ) (6321753507449,6326187232838)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (27402478315840,27534332735520), powerIntervalFromScaled (889928211/548212736:ℚ) (27660007420736,27794339040871)⟩,⟨powerIntervalFromScaled (982660983853555781/1000000000000000000:ℚ) (9745102991736,9745487681222), powerIntervalFromScaled (103717724583347577/100000000000000000:ℚ) (10552764376590,10553633755285)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5570258157805,5585726997051), powerIntervalFromScaled (49/64:ℚ) (5692119168337,5707341017231)⟩ ![
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (28661656993079,28805732244592), powerIntervalFromScaled (17036179357/10278988800:ℚ) (28892545291360,29038890617645)⟩,⟨powerIntervalFromScaled (1094864560135777361/1000000000000000000:ℚ) (11429167969977,11431505905092), powerIntervalFromScaled (229609323913397591/200000000000000000:ℚ) (12256779133781,12260598718415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157941913729/102789888000:ℚ) (24646128383333,24752221141536), powerIntervalFromScaled (26431927611/17131648000:ℚ) (24859498140290,24967534224479)⟩,⟨powerIntervalFromScaled (693311699161177361/1000000000000000000:ℚ) (5823448096287,5828263868724), powerIntervalFromScaled (148182196050077591/200000000000000000:ℚ) (6423176490571,6427524946135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/548212736:ℚ) (27660007420736,27794339040871), powerIntervalFromScaled (33520629281/20557977600:ℚ) (27918798641340,28055631215081)⟩,⟨powerIntervalFromScaled (994699602901477361/1000000000000000000:ℚ) (9921854878219,9921973880602), powerIntervalFromScaled (209944135862117591/200000000000000000:ℚ) (10741410481028,10742586842832)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5692119168337,5707341017231), powerIntervalFromScaled (99/128:ℚ) (5815368298505,5830327793289)⟩ ![
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (28892545291360,29038890617645), powerIntervalFromScaled (57003815169/34263296000:ℚ) (29124404132689,29273038004771)⟩,⟨powerIntervalFromScaled (1104084294214592759/1000000000000000000:ℚ) (11571307551232,11573893595168), powerIntervalFromScaled (1157719213982904847/1000000000000000000:ℚ) (12409290664838,12413392818418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26431927611/17131648000:ℚ) (24859498140290,24967534224479), powerIntervalFromScaled (159241217603/102789888000:ℚ) (25073831516757,25183828563434)⟩,⟨powerIntervalFromScaled (700779579107592759/1000000000000000000:ℚ) (5916280948014,5921030323344), powerIntervalFromScaled (748798269849204847/1000000000000000000:ℚ) (6524369696653,6528630637459)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (27918798641340,28055631215081), powerIntervalFromScaled (67337901299/41115955200:ℚ) (28178852537475,28318209885558)⟩,⟨powerIntervalFromScaled (1006709629212592759/1000000000000000000:ℚ) (10099052537989,10099204953009), powerIntervalFromScaled (1062236402061604847/1000000000000000000:ℚ) (10930707675924,10932197188056)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5815368298505,5830327793289), powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627)⟩ ![
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (29124404132689,29273038004771), powerIntervalFromScaled (42915274361/25697472000:ℚ) (29357233886538,29508174820130)⟩,⟨powerIntervalFromScaled (1113246121045282837/1000000000000000000:ℚ) (11713112742620,11715948980455), powerIntervalFromScaled (233466842871777931/200000000000000000:ℚ) (12561493795461,12565880813296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (159241217603/102789888000:ℚ) (25073831516757,25183828563434), powerIntervalFromScaled (7994543477/5139494400:ℚ) (25289128906744,25401104599755)⟩,⟨powerIntervalFromScaled (708188859452082837/1000000000000000000:ℚ) (6008852101335,6013533050679), powerIntervalFromScaled (151325438464277931/200000000000000000:ℚ) (6625317281391,6629488531062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67337901299/41115955200:ℚ) (28178852537475,28318209885558), powerIntervalFromScaled (5636212003/3426329600:ℚ) (28440169666738,28582075677246)⟩,⟨powerIntervalFromScaled (1018690961523882837/1000000000000000000:ℚ) (10276708593942,10277138096329), powerIntervalFromScaled (214944860014097931/200000000000000000:ℚ) (11120640528920,11122449296313)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5940007099396,5954688719627), powerIntervalFromScaled (101/128:ℚ) (6066037108214,6080425178028)⟩ ![
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (29357233886538,29508174820130), powerIntervalFromScaled (172310749381/102789888000:ℚ) (29591034921116,29744301476486)⟩,⟨powerIntervalFromScaled (280587480438190117/250000000000000000:ℚ) (11854568747759,11857657187087), powerIntervalFromScaled (294222871764203119/250000000000000000:ℚ) (12713373080525,12718047176634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7994543477/5139494400:ℚ) (25289128906744,25401104599755), powerIntervalFromScaled (53513507159/34263296000:ℚ) (25505390702819,25619362773194)⟩,⟨powerIntervalFromScaled (178884855943340117/250000000000000000:ℚ) (6101146535784,6105757094665), powerIntervalFromScaled (191099404181903119/250000000000000000:ℚ) (6726003636873,6730083087139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (28440169666738,28582075677246), powerIntervalFromScaled (67931186773/41115955200:ℚ) (28702750584522,28847229212643)⟩,⟨powerIntervalFromScaled (257660874943190117/250000000000000000:ℚ) (10454927194669,10455639394229), powerIntervalFromScaled (271796065168128119/250000000000000000:ℚ) (11311193810618,11313327876073)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (6066037108214,6080425178028), powerIntervalFromScaled (51/64:ℚ) (6193459848544,6207538537893)⟩ ![
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (29591034921116,29744301476486), powerIntervalFromScaled (1695690209/1007744000:ℚ) (29825807603380,29981418385213)⟩,⟨powerIntervalFromScaled (1131395578731944283/1000000000000000000:ℚ) (11995660948503,11999003519942), powerIntervalFromScaled (593195449932557717/500000000000000000:ℚ) (12864913253509,12869876561118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53513507159/34263296000:ℚ) (25505390702819,25619362773194), powerIntervalFromScaled (80595086707/51394944000:ℚ) (25722617296114,25838603521919)⟩,⟨powerIntervalFromScaled (722831156902244283/1000000000000000000:ℚ) (6193149464225,6197687732103), powerIntervalFromScaled (386054706767857717/500000000000000000:ℚ) (6826413386111,6830398996347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67931186773/41115955200:ℚ) (28702750584522,28847229212643), powerIntervalFromScaled (6822782951/4111595520:ℚ) (28966595844030,29113671111820)⟩,⟨powerIntervalFromScaled (1042567145072544283/1000000000000000000:ℚ) (10633693686316,10634694132859), powerIntervalFromScaled (549808086262907717/500000000000000000:ℚ) (11502352489046,11504817833379)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6193459848544,6207538537893), powerIntervalFromScaled (103/128:ℚ) (6322276830601,6336030156474)⟩ ![
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (29825807603380,29981418385213), powerIntervalFromScaled (34722010651/20557977600:ℚ) (30061552299046,30219525956308)⟩,⟨powerIntervalFromScaled (570191487811291747/500000000000000000:ℚ) (12136374901799,12139973459501), powerIntervalFromScaled (37369760061573177/31250000000000000:ℚ) (13016099223394,13021353795435)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80595086707/51394944000:ℚ) (25722617296114,25838603521919), powerIntervalFromScaled (161839825351/102789888000:ℚ) (25940809076343,26058827282520)⟩,⟨powerIntervalFromScaled (365031972447991747/500000000000000000:ℚ) (6284846327408,6289310467210), powerIntervalFromScaled (24367576705985677/31250000000000000:ℚ) (6926531377789,6930421174554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (28966595844030,29113671111820), powerIntervalFromScaled (22841490749/13705318400:ℚ) (29231705996296,29381401992445)⟩,⟨powerIntervalFromScaled (527230899843791747/500000000000000000:ℚ) (10812993609469,10814287792976), powerIntervalFromScaled (17375311337250651/15625000000000000:ℚ) (11694101724345,11696904266547)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6322276830601,6336030156474), powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100)⟩ ![
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (30061552299046,30219525956308), powerIntervalFromScaled (21782463149/12848736000:ℚ) (30298269372594,30458624598399)⟩,⟨powerIntervalFromScaled (11493119972848721/10000000000000000:ℚ) (12276696336651,12280552658810), powerIntervalFromScaled (1205215623929855831/1000000000000000000:ℚ) (13166916071677,13172463881281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161839825351/102789888000:ℚ) (25940809076343,26058827282520), powerIntervalFromScaled (6770394887/4282912000:ℚ) (26159966431805,26280034490025)⟩,⟨powerIntervalFromScaled (7372376750145721/10000000000000000:ℚ) (6376222788784,6380611026430), powerIntervalFromScaled (787356613092455831/1000000000000000000:ℚ) (7026342681258,7030134757829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (29231705996296,29381401992445), powerIntervalFromScaled (8602639373/5139494400:ℚ) (29498081590202,29650422469800)⟩,⟨powerIntervalFromScaled (10663273670098721/10000000000000000:ℚ) (10992812693903,10994406044703), powerIntervalFromScaled (1124395411069955831/1000000000000000000:ℚ) (11886426863686,11889572461081)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6452489551482,6465901379100), powerIntervalFromScaled (105/128:ℚ) (6584099495401,6597153539396)⟩ ![
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (30298269372594,30458624598399), powerIntervalFromScaled (58303119043/34263296000:ℚ) (30535959187279,30698714718756)⟩,⟨powerIntervalFromScaled (289545632443813119/250000000000000000:ℚ) (12416611151173,12420726940541), powerIntervalFromScaled (607270338822263171/500000000000000000:ℚ) (13317349049460,13323191990458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6770394887/4282912000:ℚ) (26159966431805,26280034490025), powerIntervalFromScaled (6525565169/4111595520:ℚ) (26380089749401,26502225577911)⟩,⟨powerIntervalFromScaled (186088058924088119/250000000000000000:ℚ) (6467264729525,6471575353454), powerIntervalFromScaled (397445881780013171/500000000000000000:ℚ) (7125832581718,7129525097620)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (29498081590202,29650422469800), powerIntervalFromScaled (69117757721/41115955200:ℚ) (29765723172497,29920733156800)⟩,⟨powerIntervalFromScaled (269540937884013119/250000000000000000:ℚ) (11173136853544,11175034742486), powerIntervalFromScaled (568371260724463171/500000000000000000:ℚ) (12079313436379,12082807884784)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6584099495401,6597153539396), powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493)⟩ ![
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (30535959187279,30698714718756), powerIntervalFromScaled (87779504533/51394944000:ℚ) (30774622105140,30939796723300)⟩,⟨powerIntervalFromScaled (1166994460323833883/1000000000000000000:ℚ) (12556105409763,12560482294156), powerIntervalFromScaled (1223807356333124631/1000000000000000000:ℚ) (13467383574656,13473523462081)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6525565169/4111595520:ℚ) (26380089749401,26502225577911), powerIntervalFromScaled (4817317093/3023232000:ℚ) (26601179414642,26725400978114)⟩,⟨powerIntervalFromScaled (751407516536033883/1000000000000000000:ℚ) (6557958243774,6562189604459), powerIntervalFromScaled (802367781814524631/1000000000000000000:ℚ) (7224986575625,7228577756154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (29765723172497,29920733156800), powerIntervalFromScaled (11569066743/6852659200:ℚ) (30034631287809,30192334664014)⟩,⟨powerIntervalFromScaled (1089970858845633883/1000000000000000000:ℚ) (11353952181645,11356159920277), powerIntervalFromScaled (1149061150404524631/1000000000000000000:ℚ) (12272747149199,12276596183091)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6717108133925,6729787959493), powerIntervalFromScaled (107/128:ℚ) (6851516926199,6863805950238)⟩ ![
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (30774622105140,30939796723300), powerIntervalFromScaled (176208661003/102789888000:ℚ) (31014258487005,31181871016611)⟩,⟨powerIntervalFromScaled (587873838655805489/500000000000000000:ℚ) (12695165340351,12699804873163), powerIntervalFromScaled (49320621380260467/40000000000000000:ℚ) (13617005229277,13623443799861)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817317093/3023232000:ℚ) (26601179414642,26725400978114), powerIntervalFromScaled (54812811033/34263296000:ℚ) (26823235811660,26949561121043)⟩,⟨powerIntervalFromScaled (379201704130905489/500000000000000000:ℚ) (6648289634077,6652440143543), powerIntervalFromScaled (32391381797988467/40000000000000000:ℚ) (7323790366265,7327278502012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (30034631287809,30192334664014), powerIntervalFromScaled (13942208639/8223191040:ℚ) (30304806478671,30465227599683)⟩,⟨powerIntervalFromScaled (550874297789255489/500000000000000000:ℚ) (11535244946139,11537767786889), powerIntervalFromScaled (46454047712548467/40000000000000000:ℚ) (12466713881881,12470923174564)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6851516926199,6863805950238), powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396)⟩ ![
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (31014258487005,31181871016611), powerIntervalFromScaled (2947638549/1713164800:ℚ) (31254868692507,31424938001941)⟩,⟨powerIntervalFromScaled (296110517562046119/250000000000000000:ℚ) (12833777331735,12838680992453), powerIntervalFromScaled (1242165087943564969/1000000000000000000:ℚ) (13766199756812,13772938669489)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54812811033/34263296000:ℚ) (26823235811660,26949561121043), powerIntervalFromScaled (41272021259/25697472000:ℚ) (27046259323217,27174706435590)⟩,⟨powerIntervalFromScaled (191334950678421119/250000000000000000:ℚ) (6738245407009,6742313538345), powerIntervalFromScaled (817141931308464969/1000000000000000000:ℚ) (7422229859519,7425613305889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (30304806478671,30465227599683), powerIntervalFromScaled (17501921483/10278988800:ℚ) (30576249285530,30739412569739)⟩,⟨powerIntervalFromScaled (278374217353696119/250000000000000000:ℚ) (11717001585198,11719844721555), powerIntervalFromScaled (1173612544723364969/1000000000000000000:ℚ) (12661199682805,12665774846575)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6987327319168,6999208811396), powerIntervalFromScaled (109/128:ℚ) (7124540747791,7135997831845)⟩ ![
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (31254868692507,31424938001941), powerIntervalFromScaled (177507964877/102789888000:ℚ) (31496453080083,31668998081218)⟩,⟨powerIntervalFromScaled (238615505950274239/200000000000000000:ℚ) (12971927931026,12977097125741), powerIntervalFromScaled (19550873338539747/15625000000000000:ℚ) (13914953059680,13921993896091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41272021259/25697472000:ℚ) (27046259323217,27174706435590), powerIntervalFromScaled (165737736973/102789888000:ℚ) (27270250330718,27400837349141)⟩,⟨powerIntervalFromScaled (154443318564474239/200000000000000000:ℚ) (6827812268979,6831796555849), powerIntervalFromScaled (25763744389338869/31250000000000000:ℚ) (7520291159796,7523568336521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (30576249285530,30739412569739), powerIntervalFromScaled (23434776223/13705318400:ℚ) (30848960246769,31014890177823)⟩,⟨powerIntervalFromScaled (225043117810734239/200000000000000000:ℚ) (11899208702953,11902377269651), powerIntervalFromScaled (37057659478970119/31250000000000000:ℚ) (12856190764833,12861137351157)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7124540747791,7135997831845), powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764)⟩ ![
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (31496453080083,31668998081218), powerIntervalFromScaled (89078808407/51394944000:ℚ) (31739012006989,31914051655062)⟩,⟨powerIntervalFromScaled (300413486881475871/250000000000000000:ℚ) (13109603841151,13115039903073), powerIntervalFromScaled (1260287829918556721/1000000000000000000:ℚ) (14063251196786,14070595461777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165737736973/102789888000:ℚ) (27270250330718,27400837349141), powerIntervalFromScaled (5546246297/3426329600:ℚ) (27495209214218,27627954287587)⟩,⟨powerIntervalFromScaled (194758418147350871/250000000000000000:ℚ) (6916977122219,6920876158365), powerIntervalFromScaled (831678093171056721/1000000000000000000:ℚ) (7617960566126,7621129956780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (30848960246769,31014890177823), powerIntervalFromScaled (2076499159/1209292800:ℚ) (31122939898720,31291661025305)⟩,⟨powerIntervalFromScaled (284226166048625871/250000000000000000:ℚ) (12081853065393,12085352138603), powerIntervalFromScaled (1198048766942856721/1000000000000000000:ℚ) (13051673501326,13056997001009)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7263158635250,7274174289764), powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361)⟩ ![
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (31739012006989,31914051655062), powerIntervalFromScaled (11216057543/6424368000:ℚ) (32227054901952,32407140882413)⟩,⟨powerIntervalFromScaled (1194275847791708391/1000000000000000000:ℚ) (12991136244163,12996342537725), powerIntervalFromScaled (5175859808411171/4000000000000000:ℚ) (14620639151422,14629145125453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5546246297/3426329600:ℚ) (27495209214218,27627954287587), powerIntervalFromScaled (10480418299/6424368000:ℚ) (27948032122757,28085147935333)⟩,⟨powerIntervalFromScaled (769895568514608391/1000000000000000000:ℚ) (6797539408483,6801552236046), powerIntervalFromScaled (3447062629579171/4000000000000000:ℚ) (8028272905151,8030968869903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (31122939898720,31291661025305), powerIntervalFromScaled (296642737/171316480:ℚ) (31674707409947,31849084832688)⟩,⟨powerIntervalFromScaled (1132668636964808391/1000000000000000000:ℚ) (12015560884030,12018939504317), powerIntervalFromScaled (4952637388521171/4000000000000000:ℚ) (13700816983666,13707423967940)⟩⟩])

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7544613421731,7554694578361), powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637)⟩ ![
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (32227054901952,32407140882413), powerIntervalFromScaled (30126037427/17131648000:ℚ) (32719000212091,32904208863041)⟩,⟨powerIntervalFromScaled (1210818604697911147/1000000000000000000:ℚ) (13257238200730,13262962897089), powerIntervalFromScaled (1311932375348916861/1000000000000000000:ℚ) (14920853047774,14929998319840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10480418299/6424368000:ℚ) (27948032122757,28085147935333), powerIntervalFromScaled (84492998329/51394944000:ℚ) (28404731062690,28546290756496)⟩,⟨powerIntervalFromScaled (782916326778411147/1000000000000000000:ℚ) (6967927314071,6971776846979), powerIntervalFromScaled (876140564694416861/1000000000000000000:ℚ) (8226743812802,8229199182444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (31674707409947,31849084832688), powerIntervalFromScaled (35893771177/20557977600:ℚ) (32231556069508,32411688758079)⟩,⟨powerIntervalFromScaled (1155583855497411147/1000000000000000000:ℚ) (12375569503491,12379608930645), powerIntervalFromScaled (1262680364852716861/1000000000000000000:ℚ) (14102619570567,14110044790132)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7831702836122,7840779695637), powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289)⟩ ![
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (32719000212091,32904208863041), powerIntervalFromScaled (45513882109/25697472000:ℚ) (33214850753692,33405258755575)⟩,⟨powerIntervalFromScaled (1227122951201009759/1000000000000000000:ℚ) (13521196692954,13527443712947), powerIntervalFromScaled (664831289215429091/500000000000000000:ℚ) (15219019780581,15228809166441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (84492998329/51394944000:ℚ) (28404731062690,28546290756496), powerIntervalFromScaled (14190441711/8565824000:ℚ) (28865309026927,29011386105533)⟩,⟨powerIntervalFromScaled (795696036260909759/1000000000000000000:ℚ) (7136478372755,7140160109118), powerIntervalFromScaled (445137656713329091/500000000000000000:ℚ) (8423416944333,8425626684858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (32231556069508,32411688758079), powerIntervalFromScaled (18095206957/10278988800:ℚ) (32793490095941,32979477532452)⟩,⟨powerIntervalFromScaled (1178378536942709759/1000000000000000000:ℚ) (12737057231947,12741776346938), powerIntervalFromScaled (643542228059279091/500000000000000000:ℚ) (14506195043389,14514459791280)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8124437859977,8132439500289), powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546)⟩ ![
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (33214850753692,33405258755575), powerIntervalFromScaled (18335483231/10278988800:ℚ) (33714609324878,33910293698498)⟩,⟨powerIntervalFromScaled (621594037296702063/500000000000000000:ℚ) (13782913255903,13789685969386), powerIntervalFromScaled (1347154636818053687/1000000000000000000:ℚ) (15515034110753,15525471828710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14190441711/8565824000:ℚ) (28865309026927,29011386105533), powerIntervalFromScaled (85792302203/51394944000:ℚ) (29329768987741,29480437314023)⟩,⟨powerIntervalFromScaled (404116950958452063/500000000000000000:ℚ) (7303097410224,7306607296589), powerIntervalFromScaled (904168998370553687/1000000000000000000:ℚ) (8618190587120,8620150159506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (32793490095941,32979477532452), powerIntervalFromScaled (12162352217/6852659200:ℚ) (33360513676523,33552455852107)⟩,⟨powerIntervalFromScaled (600526004409152063/500000000000000000:ℚ) (13099925770322,13105342999781), powerIntervalFromScaled (1311370852178953687/1000000000000000000:ℚ) (14911441007764,14920566095405)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8422829304689,8429683696546), powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193)⟩ ![
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (33714609324878,33910293698498), powerIntervalFromScaled (7693922341/4282912000:ℚ) (34218278705858,34419316810422)⟩,⟨powerIntervalFromScaled (1259013177203844583/1000000000000000000:ℚ) (14042291659856,14049592893959), powerIntervalFromScaled (1364407643181726159/1000000000000000000:ℚ) (15808793042067,15819882721082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85792302203/51394944000:ℚ) (29329768987741,29480437314023), powerIntervalFromScaled (4322097707/2569747200:ℚ) (29798113897059,29953447690995)⟩,⟨powerIntervalFromScaled (820529143490144583/1000000000000000000:ℚ) (7467691992862,7471026416068), powerIntervalFromScaled (917820731239026159/1000000000000000000:ℚ) (8810965731905,8812671084040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (33360513676523,33552455852107), powerIntervalFromScaled (9195924847/5139494400:ℚ) (33932630967752,34130628379210)⟩,⟨powerIntervalFromScaled (1223603612368344583/1000000000000000000:ℚ) (13464078998820,13470212318146), powerIntervalFromScaled (1335538800060526159/1000000000000000000:ℚ) (15318257221274,15328262981446)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8726887816990,8732521839193), powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346)⟩ ![
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (34218278705858,34419316810422), powerIntervalFromScaled (92976720029/51394944000:ℚ) (34725861659164,34932331190353)⟩,⟨powerIntervalFromScaled (637298737941929963/500000000000000000:ℚ) (14299237850014,14307069897402), powerIntervalFromScaled (138142070680115469/100000000000000000:ℚ) (16100195761654,16111940449477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4322097707/2569747200:ℚ) (29798113897059,29953447690995), powerIntervalFromScaled (29030535359/17131648000:ℚ) (30270346686762,30430420523255)⟩,⟨powerIntervalFromScaled (416290497501979963/500000000000000000:ℚ) (7630172336092,7633328115071), powerIntervalFromScaled (93122964009135469/100000000000000000:ℚ) (9001645985125,9003093543682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (33932630967752,34130628379210), powerIntervalFromScaled (1483213685/822319104:ℚ) (34509846095825,34713999742312)⟩,⟨powerIntervalFromScaled (623016351036629963/500000000000000000:ℚ) (13829422881942,13836289818437), powerIntervalFromScaled (135958756199705469/100000000000000000:ℚ) (15726545502616,15737451792455)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (9036623884190,9040963338346), powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001)⟩ ![
    ⟨⟨powerIntervalFromScaled (92976720029/51394944000:ℚ) (34725861659164,34932331190353), powerIntervalFromScaled (46813185983/25697472000:ℚ) (35237360929888,35449339917948)⟩,⟨powerIntervalFromScaled (1289940201518471231/1000000000000000000:ℚ) (14553659889717,14562024516849), powerIntervalFromScaled (139819295299857789/100000000000000000:ℚ) (16389143583880,16401545755185)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29030535359/17131648000:ℚ) (30270346686762,30430420523255), powerIntervalFromScaled (43870629007/25697472000:ℚ) (30746470268962,30911359075695)⟩,⟨powerIntervalFromScaled (844388704278271231/1000000000000000000:ℚ) (7790451219363,7793425596893), powerIntervalFromScaled (94439486877327789/100000000000000000:ℚ) (9190137487324,9191324149585)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (34509846095825,34713999742312), powerIntervalFromScaled (6229497477/3426329600:ℚ) (35092163157096,35302574536860)⟩,⟨powerIntervalFromScaled (1268338645184571231/1000000000000000000:ℚ) (14195865380021,14203483016045), powerIntervalFromScaled (138351641488977789/100000000000000000:ℚ) (16136209646813,16148035850840)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9352047839159,9355017464001), powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368)⟩ ![
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (35237360929888,35449339917948), powerIntervalFromScaled (31425341301/17131648000:ℚ) (35752779245915,35970346053772)⟩,⟨powerIntervalFromScaled (40782518705035969/31250000000000000:ℚ) (14805467906930,14814366362328), powerIntervalFromScaled (1414723522603078729/1000000000000000000:ℚ) (16675539897397,16688601461928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43870629007/25697472000:ℚ) (30746470268962,30911359075695), powerIntervalFromScaled (88390909951/51394944000:ℚ) (31226487536291,31396266591601)⟩,⟨powerIntervalFromScaled (26748485389642219/31250000000000000:ℚ) (7948443907158,7951234541571), powerIntervalFromScaled (957315576385978729/1000000000000000000:ℚ) (9376348837186,9377271962819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (35092163157096,35302574536860), powerIntervalFromScaled (37673627599/20557977600:ℚ) (35679586218530,35896357325696)⟩,⟨powerIntervalFromScaled (40328775665060969/31250000000000000:ℚ) (14563316366673,14571701342821), powerIntervalFromScaled (1407324649795478729/1000000000000000000:ℚ) (16547155345977,16559920379137)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9673169865085,9674693350368), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (31425341301/17131648000:ℚ) (35752779245915,35970346053772), powerIntervalFromScaled (296642737/160609200:ℚ) (36272119318146,36495352639548)⟩,⟨powerIntervalFromScaled (659948962295637231/500000000000000000:ℚ) (15054574043775,15064007066288), powerIntervalFromScaled (286202314287805927/200000000000000000:ℚ) (16959290115112,16973012425841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88390909951/51394944000:ℚ) (31226487536291,31396266591601), powerIntervalFromScaled (927505853/535364000:ℚ) (31710401362163,31885146292959)⟩,⟨powerIntervalFromScaled (433634376814437231/500000000000000000:ℚ) (8104068075557,8106673032411), powerIntervalFromScaled (193998187356025927/200000000000000000:ℚ) (9560191020664,9560848423472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (35679586218530,35896357325696), powerIntervalFromScaled (296642737/160609200:ℚ) (36272119318146,36495352639548)⟩,⟨powerIntervalFromScaled (656289310926387231/500000000000000000:ℚ) (14931687551689,14940856069978), powerIntervalFromScaled (286202314287805927/200000000000000000:ℚ) (16959290115112,16973012425841)⟩⟩]))

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB0T4Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB0T4Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB0T4Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB0T4Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB0T4Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB0T4Pack4Fast.wy smallRowParametersB0T4Pack4Fast.wz smallRowParametersB0T4Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((31/10:ℚ)):ℝ)≤p → p≤(((311/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(927505853/1070728000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6222953273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3342873273129/8000000000000:ℚ)):ℝ)*|v|^p+(((192333/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((31/10:ℚ)):ℝ)≤p → p≤(((311/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(296642737/321218400:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5632087273129/8000000000000:ℚ)):ℝ)*|u|^p+(((5193903273129/8000000000000:ℚ)):ℝ)*|v|^p+(((12657/250000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((31/10:ℚ)):ℝ)≤p → p≤(((311/100:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(649651937/803046000:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((6135521273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4403921273129/8000000000000:ℚ)):ℝ)*|v|^p+(((78979/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB0T2Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB0T3Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB0T4Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
